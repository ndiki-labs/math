module
import all Erdos556External.KernelRupCertificate
import all Erdos556.Statement

/-! Christian Hissibini, private candidate. A Boolean variable records
the first colour of an allowed edge of the complete multipartite graph
with shores 2,2,2,2,1. Every clause comes from an actual pentagon. -/
namespace Erdos556External.C5NineMatchingCertificate

open Erdos556
open KernelRupCertificate (Clause CycleFormula)
set_option autoImplicit false

def Allowed (a b : Fin 9) : Prop := a.val/2≠b.val/2

instance (a b : Fin 9) : Decidable (Allowed a b) := by
  unfold Allowed
  infer_instance

abbrev Witness :=
  {f : Fin 5 → Fin 9 // Function.Injective f ∧ ∀ i, Allowed (f i) (f (next i))}

def TwoColourBound : Prop :=
  ∀ colour : EdgeColouring 9, (∀ a b, colour a b=colour b a) →
    (∀ a b, Allowed a b → colour a b≠2) →
    ∃ witness : Witness, ∃ c : Fin 3, ∀ i, colour (witness.val i) (witness.val (next i))=c

def edgeNumber (a b : Fin 9) : Nat := 9*min a.val b.val+max a.val b.val

def assignment (colour : EdgeColouring 9) (j : Nat) : Bool :=
  decide (colour ⟨(j/9)%9,Nat.mod_lt _ (by decide)⟩ ⟨j%9,Nat.mod_lt _ (by decide)⟩=0)

private theorem ordered_index (colour : EdgeColouring 9) (a b : Fin 9) (forward : a.val≤b.val) :
    assignment colour (edgeNumber a b)=decide (colour a b=0) := by
  unfold edgeNumber assignment
  rw [Nat.min_eq_left forward,Nat.max_eq_right forward]
  have lower : ((9*a.val+b.val)/9)%9=a.val := by have := a.isLt; have := b.isLt; omega
  have upper : (9*a.val+b.val)%9=b.val := by have := b.isLt; omega
  have first : (⟨((9*a.val+b.val)/9)%9,Nat.mod_lt _ (by decide)⟩ : Fin 9)=a := Fin.ext lower
  have last : (⟨(9*a.val+b.val)%9,Nat.mod_lt _ (by decide)⟩ : Fin 9)=b := Fin.ext upper
  rw [first,last]

private theorem assignment_at_edge (colour : EdgeColouring 9)
    (sym : ∀ a b, colour a b=colour b a) (a b : Fin 9) :
    assignment colour (edgeNumber a b)=decide (colour a b=0) := by
  by_cases forward : a.val≤b.val
  · exact ordered_index colour a b forward
  have swap : edgeNumber a b=edgeNumber b a := by
    unfold edgeNumber
    rw [Nat.min_comm,Nat.max_comm]
  rw [swap,ordered_index colour b a (by omega),sym b a]

def clause (w : Witness) (sign : Bool) : Clause :=
  (List.finRange 5).map fun i => (edgeNumber (w.val i) (w.val (next i)),sign)

def formula (cycles : Array Witness) : CycleFormula :=
  ⟨(cycles.toList.flatMap fun w => [clause w false,clause w true]).toArray⟩

private theorem clause_satisfied (colour : EdgeColouring 9) (w : Witness) (sign : Bool)
    (witness : ∃ i, assignment colour (edgeNumber (w.val i) (w.val (next i)))=sign) :
    CycleFormula.evalClause (assignment colour) (clause w sign)=true := by
  obtain ⟨i,same⟩ := witness
  simp only [clause,CycleFormula.evalClause,List.any_map,List.any_eq_true]
  exact ⟨i,List.mem_finRange _,by simp [same]⟩

theorem of_unsat (cycles : Array Witness) (unsat : (formula cycles).Unsat) : TwoColourBound := by
  intro colour symmetrical missing
  apply Classical.byContradiction
  intro absent
  have witness (w : Witness) (c : Fin 3) :
      ∃ i, colour (w.val i) (w.val (next i))≠c := by
    apply Classical.byContradiction
    intro noWitness
    exact absent ⟨w,c,fun i => Classical.byContradiction fun ne => noWitness ⟨i,ne⟩⟩
  have negative (w : Witness) : CycleFormula.evalClause (assignment colour) (clause w false)=true := by
    obtain ⟨i,ne⟩ := witness w 0
    apply clause_satisfied
    exact ⟨i,by simp only [assignment_at_edge colour symmetrical,ne,decide_false]⟩
  have positive (w : Witness) : CycleFormula.evalClause (assignment colour) (clause w true)=true := by
    obtain ⟨i,ne⟩ := witness w 1
    have notTwo := missing _ _ (w.property.2 i)
    have options : ∀ c : Fin 3, c≠1 → c≠2 → c=0 := by decide
    have zero := options _ ne notTwo
    apply clause_satisfied
    exact ⟨i,by simp only [assignment_at_edge colour symmetrical,zero,decide_true]⟩
  have model : (formula cycles).Sat (assignment colour) := by
    simp only [CycleFormula.Sat,CycleFormula.eval,formula,List.all_toArray,List.all_flatMap,List.all_eq_true]
    intro w _ C mem
    simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl | rfl
    · exact negative w
    · exact positive w
  have impossible := unsat (assignment colour)
  rw [show (formula cycles).eval (assignment colour)=true from model] at impossible
  contradiction

#print axioms of_unsat

end Erdos556External.C5NineMatchingCertificate
