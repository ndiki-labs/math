module
import Std
import Mathlib.Logic.Equiv.Fin.Basic

/-! Private structural RUP certificate checker, chosen for the C5 obligation.
Christian Hissibini. Solver/parser outputs are untrusted data. Every added
clause must pass propagation; successful termination requires an empty clause.
This file supplies no concrete C5 certificate and closes no Ramsey case. -/
namespace Erdos556External.KernelRupCertificate
set_option autoImplicit false
abbrev Literal := Nat × Bool
abbrev Clause := List Literal

/-- The C5 certificates store each clause as a list of edge labels and
signs, as in the Lean 4.34.1 archive. Keeping that representation local
allows the proof to read the original table without a conversion. -/
structure CycleFormula where
  clauses : Array Clause

def CycleFormula.evalClause (a : Nat → Bool) (xs : Clause) : Bool :=
  xs.any fun x => a x.1 == x.2

def CycleFormula.eval (a : Nat → Bool) (f : CycleFormula) : Bool :=
  f.clauses.all (CycleFormula.evalClause a)

def CycleFormula.Sat (a : Nat → Bool) (f : CycleFormula) : Prop :=
  f.eval a = true

def CycleFormula.Unsat (f : CycleFormula) : Prop :=
  ∀ a : Nat → Bool, f.eval a = false


def negate (lit : Literal) : Literal := (lit.1,!lit.2)

def member (lit : Literal) : Clause → Bool
  | [] => false
  | head::tail =>
    if lit.1 == head.1 && lit.2 == head.2 then true else member lit tail

def trim (known : Clause) : Clause → Clause
  | [] => []
  | head::tail =>
    if member (negate head) known then trim known tail else head::trim known tail

def propagate (formula : Array Clause) (known : Clause) : List Nat → Bool
  | [] => false
  | index::rest =>
    match formula[index]? with
    | none => false
    | some clause =>
      match trim known clause with
      | [] => true
      | [lit] => propagate formula (lit::known) rest
      | _ => false

structure Step where
  clause : Clause
  hints : List Nat

def check (formula : Array Clause) : List Step → Bool
  | [] => false
  | step::rest =>
    if propagate formula (step.clause.map negate) step.hints then
      match step.clause with
      | [] => true
      | _ => check (formula.push step.clause) rest
    else false

def ClauseModel (a : Nat → Bool) (clause : Clause) : Prop :=
  ∃ lit ∈ clause,a lit.1 = lit.2

def Model (formula : Array Clause) (a : Nat → Bool) : Prop :=
  ∀ clause ∈ formula,ClauseModel a clause

def KnownHolds (a : Nat → Bool) (known : Clause) : Prop :=
  ∀ lit ∈ known,a lit.1 = lit.2

theorem member_iff (lit : Literal) (known : Clause) :
    member lit known = true ↔ lit ∈ known := by
  induction known with
  | nil => simp [member]
  | cons head tail ih =>
    by_cases same : lit = head
    · subst lit
      simp [member]
    · have different : ¬(lit.1 = head.1 ∧ lit.2 = head.2) := by
        simpa only [Prod.ext_iff] using same
      simp [member,Bool.and_eq_true,different,same,ih]

theorem trim_retains (known clause : Clause) (lit : Literal)
    (mem : lit ∈ clause) (notNeg : member (negate lit) known = false) :
    lit ∈ trim known clause := by
  induction clause with
  | nil => simp at mem
  | cons head tail ih =>
    rcases List.mem_cons.mp mem with same | later
    · subst head
      simp [trim,notNeg]
    · have retained := ih later
      cases h : member (negate head) known <;> simp [trim,h,retained]

theorem trim_preserves_model (formulaKnown clause : Clause) (a : Nat → Bool)
    (known : KnownHolds a formulaKnown) (model : ClauseModel a clause) :
    ClauseModel a (trim formulaKnown clause) := by
  rcases model with ⟨lit,mem,trueLit⟩
  have notNeg : member (negate lit) formulaKnown = false := by
    cases found : member (negate lit) formulaKnown with
    | false => rfl
    | true =>
      have falseLit := known (negate lit) ((member_iff _ _).1 found)
      rcases lit with ⟨index,sign⟩
      cases sign <;> simp [negate] at falseLit trueLit
      all_goals simp_all
  exact ⟨lit,trim_retains _ _ _ mem notNeg,trueLit⟩

theorem propagate_contradiction (formula : Array Clause) (a : Nat → Bool)
    (model : Model formula a) (hints : List Nat) :
    ∀ known,KnownHolds a known → propagate formula known hints = true → False := by
  induction hints with
  | nil => simp [propagate]
  | cons index rest ih =>
    intro known holds accepted
    cases lookup : formula[index]? with
    | none => simp [propagate,lookup] at accepted
    | some clause =>
      have clauseModel := model clause (Array.mem_of_getElem? lookup)
      have trimmed := trim_preserves_model known clause a holds clauseModel
      cases reduced : trim known clause with
      | nil => simpa [ClauseModel,reduced] using trimmed
      | cons lit tail =>
        cases tail with
        | nil =>
          have trueLit : a lit.1 = lit.2 := by
            simpa [ClauseModel,reduced] using trimmed
          have next : propagate formula (lit::known) rest = true := by
            simpa [propagate,lookup,reduced] using accepted
          apply ih (lit::known) ?_ next
          intro other mem
          rcases List.mem_cons.mp mem with same | old
          · simpa [same] using trueLit
          · exact holds other old
        | cons second tail => simp [propagate,lookup,reduced] at accepted

theorem learned_clause (formula : Array Clause) (clause : Clause)
    (hints : List Nat) (accepted : propagate formula (clause.map negate) hints = true)
    (a : Nat → Bool) (model : Model formula a) : ClauseModel a clause := by
  by_contra absent
  apply propagate_contradiction formula a model hints (clause.map negate) ?_ accepted
  intro lit mem
  rcases List.mem_map.mp mem with ⟨original,originalMem,rfl⟩
  have unequal : a original.1 ≠ original.2 := by
    intro eq
    exact absent ⟨original,originalMem,eq⟩
  rcases original with ⟨index,sign⟩
  cases sign <;> cases value : a index <;> simp_all [negate]

theorem model_push (formula : Array Clause) (clause : Clause) (a : Nat → Bool)
    (old : Model formula a) (learned : ClauseModel a clause) :
    Model (formula.push clause) a := by
  intro c mem
  rcases Array.mem_push.mp mem with prior | same
  · exact old c prior
  · simpa [same] using learned

theorem check_contradiction (formula : Array Clause) (certificate : List Step)
    (accepted : check formula certificate = true) :
    ∀ a,Model formula a → False := by
  induction certificate generalizing formula with
  | nil => simp [check] at accepted
  | cons step rest ih =>
    intro a model
    by_cases passed : propagate formula (step.clause.map negate) step.hints = true
    · have learned := learned_clause formula step.clause step.hints passed a model
      have tailCheck : (match step.clause with
          | [] => true
          | _ => check (formula.push step.clause) rest) = true := by
        simpa only [check,if_pos passed] using accepted
      cases target : step.clause with
      | nil => simpa [ClauseModel,target] using learned
      | cons lit tail =>
        have next : check (formula.push step.clause) rest = true := by
          simpa only [target] using tailCheck
        exact ih _ next a (model_push formula step.clause a model learned)
    · simp [check,passed] at accepted

theorem check_sound (cnf : CycleFormula) (certificate : List Step)
    (accepted : check cnf.clauses certificate = true) : cnf.Unsat := by
  intro a
  apply Bool.eq_false_of_ne_true
  intro sat
  apply check_contradiction cnf.clauses certificate accepted a
  intro clause mem
  have all := (Array.all_eq_true_iff_forall_mem).1 sat
  have clauseTrue := all clause mem
  rcases List.any_eq_true.mp clauseTrue with ⟨lit,litMem,litTrue⟩
  exact ⟨lit,litMem,by simpa using litTrue⟩

theorem tiny_accepted :
    check #[[(0,true)],[(0,false)]] [⟨[],[0,1]⟩] = true := by decide +kernel

theorem wrong_hints_rejected :
    check #[[(0,true)],[(0,false)]] [⟨[],[0,0]⟩] = false := by decide +kernel

theorem absent_clause_rejected :
    check #[[(0,true)],[(0,false)]] [⟨[],[2]⟩] = false := by decide +kernel

#print axioms check_sound
#print axioms tiny_accepted
#print axioms wrong_hints_rejected
#print axioms absent_clause_rejected
end Erdos556External.KernelRupCertificate
