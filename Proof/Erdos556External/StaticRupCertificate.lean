module
import all Erdos556External.KernelRupCertificate
import Lean.Elab.Tactic.Omega

/-! Christian Hissibini, private. Check every RUP hint against one clause
table. A step may refer only to base clauses or strictly earlier steps. -/
namespace Erdos556External.StaticRupCertificate

open KernelRupCertificate
set_option autoImplicit false

def table (initial : Array Clause) (steps : Array Step) : Array Clause :=
  initial ++ steps.map Step.clause

def propagateBy (lookup : Nat → Option Clause) (known : Clause) : List Nat → Bool
  | [] => false
  | index::rest =>
    match lookup index with
    | none => false
    | some clause =>
      match trim known clause with
      | [] => true
      | [lit] => propagateBy lookup (lit::known) rest
      | _ => false

def checkRowBy (initialSize : Nat) (stepAt : Nat → Option Step)
    (clauseAt : Nat → Option Clause) (row : Nat) : Bool :=
  match stepAt row with
  | none => false
  | some step =>
    step.hints.all (fun index => index < initialSize + row) &&
      propagateBy clauseAt (step.clause.map negate) step.hints

def checkRow (initial : Array Clause) (steps : Array Step) : Nat → Bool :=
  checkRowBy initial.size (fun i => steps[i]?) (fun i => (table initial steps)[i]?)

private theorem refute (clauseAt : Nat → Option Clause) (a : Nat → Bool) (hints : List Nat)
    (available : ∀ index ∈ hints, ∀ clause,
      clauseAt index = some clause → ClauseModel a clause) :
    ∀ known, KnownHolds a known → propagateBy clauseAt known hints = true → False := by
  induction hints with
  | nil => simp [propagateBy]
  | cons index rest ih =>
    intro known holds accepted
    cases lookup : clauseAt index with
    | none => simp [propagateBy,lookup] at accepted
    | some clause =>
      have satisfies := available index (by simp) clause lookup
      have trimmed := trim_preserves_model known clause a holds satisfies
      cases reduced : trim known clause with
      | nil => simp [ClauseModel,reduced] at trimmed
      | cons lit tail =>
        cases tail with
        | nil =>
          have trueLit : a lit.1 = lit.2 := by
            simpa [ClauseModel,reduced] using trimmed
          have next : propagateBy clauseAt (lit::known) rest = true := by
            simpa [propagateBy,lookup,reduced] using accepted
          apply ih (fun i mem => available i (List.mem_cons_of_mem _ mem)) (lit::known) ?_ next
          intro other mem
          rcases List.mem_cons.mp mem with same | old
          · simpa [same] using trueLit
          · exact holds other old
        | cons second tail => simp [propagateBy,lookup,reduced] at accepted

private theorem learned_clause (clauseAt : Nat → Option Clause) (a : Nat → Bool)
    (step : Step)
    (available : ∀ index ∈ step.hints, ∀ clause,
      clauseAt index = some clause → ClauseModel a clause)
    (accepted : propagateBy clauseAt (step.clause.map negate) step.hints = true) :
    ClauseModel a step.clause := by
  by_contra absent
  apply refute clauseAt a step.hints available (step.clause.map negate) ?_ accepted
  intro lit mem
  rcases List.mem_map.mp mem with ⟨original,originalMem,rfl⟩
  have unequal : a original.1 ≠ original.2 := by
    intro eq
    exact absent ⟨original,originalMem,eq⟩
  rcases original with ⟨index,sign⟩
  cases sign <;> cases value : a index <;> simp_all [negate]

theorem model_of_rows (initial : Array Clause) (steps : Array Step)
    (allRows : (List.range steps.size).all (checkRow initial steps) = true)
    (a : Nat → Bool) (base : Model initial a) :
    ∀ (index : Nat) clause, (table initial steps)[index]? = some clause → ClauseModel a clause := by
  intro index
  induction index using Nat.strong_induction_on with
  | ind index prior =>
    intro clause lookup
    by_cases original : index < initial.size
    · rw [table,Array.getElem?_append_left original] at lookup
      exact base clause (Array.mem_of_getElem? lookup)
    · have later : initial.size ≤ index := by omega
      let row := index-initial.size
      have pos : initial.size+row=index := by dsimp [row]; omega
      have found : (steps[row]?).map Step.clause = some clause := by
        simpa only [table,Array.getElem?_append_right later,Array.getElem?_map,row] using lookup
      cases entry : steps[row]? with
      | none => simp [entry] at found
      | some step =>
        have rowBound : row < steps.size := (Array.getElem?_eq_some_iff.mp entry).1
        have rowCheck := List.all_eq_true.mp allRows row (List.mem_range.mpr rowBound)
        simp only [checkRow,checkRowBy,entry,Bool.and_eq_true] at rowCheck
        have eq : step.clause=clause := by simpa [entry] using found
        rw [← eq]
        apply learned_clause _ a step ?_ rowCheck.2
        intro i mem C present
        have precedes : i < initial.size+row := by
          simpa using (List.all_eq_true.mp rowCheck.1 i mem)
        exact prior i (by omega) C present

theorem unsat_of_rows (cnf : Std.Sat.CNF Nat) (steps : Array Step)
    (allRows : (List.range steps.size).all (checkRow cnf.clauses steps) = true)
    (empty : (table cnf.clauses steps)[cnf.clauses.size + (steps.size-1)]? = some []) :
    cnf.Unsat := by
  intro a
  apply Bool.eq_false_of_ne_true
  intro sat
  have base : Model cnf.clauses a := by
    intro clause mem
    have value := (Array.all_eq_true_iff_forall_mem).1 sat clause mem
    rcases List.any_eq_true.mp value with ⟨lit,litMem,litTrue⟩
    exact ⟨lit,litMem,by simpa using litTrue⟩
  have impossible := model_of_rows cnf.clauses steps allRows a base _ [] empty
  simp [ClauseModel] at impossible

theorem unsat_of_verified_lookups (cnf : Std.Sat.CNF Nat) (steps : Array Step)
    (stepAt : Nat → Option Step) (clauseAt : Nat → Option Clause)
    (stepExact : ∀ (i : Nat), stepAt i = steps[i]?)
    (clauseExact : ∀ (i : Nat), clauseAt i = (table cnf.clauses steps)[i]?)
    (allRows : (List.range steps.size).all (checkRowBy cnf.clauses.size stepAt clauseAt) = true)
    (empty : clauseAt (cnf.clauses.size + (steps.size-1)) = some []) :
    cnf.Unsat := by
  have same : checkRowBy cnf.clauses.size stepAt clauseAt = checkRow cnf.clauses steps := by
    rw [funext stepExact,funext clauseExact]
    rfl
  exact unsat_of_rows cnf steps (same ▸ allRows) (clauseExact _ ▸ empty)

theorem rejects_future_hint :
    checkRow #[[(0,true)],[(0,false)]] #[⟨[],[0,2]⟩] 0 = false := by decide +kernel

#print axioms unsat_of_verified_lookups

end Erdos556External.StaticRupCertificate
