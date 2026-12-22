module
import all C13RimAnchoredEars
import all C13PartitionEdgeLedger

/-! Christian Hissibini, private. Express each physical rim cut as a
sum of actual anchor-row sizes and exclude incompatible adjacent rows. -/
namespace Erdos556External.C13RimCutContacts

open RamseyC12 C12RostaFrame C12RostaRed C13ShortestOddRim
open C12ShortCircumference (relation)
open C13PartitionEdgeLedger (directed)
open RamseyC9 (cycleStep)
open scoped BigOperators
set_option autoImplicit false

def count {n k l : Nat} {G : Graph n} (R : Rim G k) (S : Rim G l) : Nat :=
  ∑ i : Fin k,(touches S (R.vertices i)).card

theorem cut {n k l : Nat} {G : Graph n} (R : Rim G k) (S : Rim G l) :
    directed G (Finset.univ.map R.vertices) (Finset.univ.map S.vertices)=count R S := by
  classical
  unfold directed count
  simp only [Finset.sum_map]
  apply Finset.sum_congr rfl
  intro i _
  have same : touches S (R.vertices i)=Finset.univ.filter (fun j=>G.adj (R.vertices i) (S.vertices j)=true) := by
    ext j
    rw [touches_iff,Finset.mem_filter]
    simp [G.symm (S.vertices j) (R.vertices i)]
  rw [same,Finset.card_eq_sum_ones,Finset.sum_filter]

theorem symmetric {n k l : Nat} {G : Graph n} (R : Rim G k) (S : Rim G l) : count R S=count S R := by
  rw [←cut,←cut,C13PartitionEdgeLedger.symmetric]

theorem independent {n k : Nat} (G : Graph n) (S : Rim G k) (x : Fin n)
    (tri : ¬G.ContainsCycle 3) :
    ∀ a∈touches S x,cycleStep a 1∉touches S x := by
  intro a first next
  have check := C13OddRimBudget.triangle_free_of_no_three G tri
  have one : G.adj (S.vertices a) x=true := (touches_iff S _ _).mp first
  have two : G.adj (S.vertices (cycleStep a 1)) x=true := (touches_iff S _ _).mp next
  have rim := S.follows a (cycleStep a 1) rfl
  have impossible := check _ _ _ rim two
  exact Bool.false_ne_true (impossible.symm.trans ((G.symm _ _).trans one))

theorem separate {n k l : Nat} (G : Graph n) (R : Rim G k) (S : Rim G l)
    (tri : ¬G.ContainsCycle 3) (i : Fin k) :
    Disjoint (touches S (R.vertices i)) (touches S (R.vertices (cycleStep i 1))) := by
  apply Finset.disjoint_left.mpr
  intro a first next
  have one : G.adj (S.vertices a) (R.vertices i)=true := (touches_iff S _ _).mp first
  have two : G.adj (S.vertices a) (R.vertices (cycleStep i 1))=true := (touches_iff S _ _).mp next
  have rim := R.follows i (cycleStep i 1) rfl
  have impossible := C13OddRimBudget.triangle_free_of_no_three G tri _ _ _ one rim
  exact Bool.false_ne_true (impossible.symm.trans ((G.symm _ _).trans two))

#print axioms cut
#print axioms independent
#print axioms separate
end Erdos556External.C13RimCutContacts
