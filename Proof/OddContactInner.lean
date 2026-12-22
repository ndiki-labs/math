module
import all C13TriangleBook
import all C13OddRimBudget

namespace Erdos556External.OddContactStrong
open RamseyC9
open OddContactPath (Rim TriangleFree)
open C12ShortCircumference (relation edge_count)
open scoped Classical BigOperators
set_option autoImplicit false
set_option maxHeartbeats 1900000

variable {n c : Nat} {G : Graph n} {L : List (Fin n)}

private noncomputable def lift (R : Rim G L c) : RamseyC12.Graph c where
  adj i j := decide (G.Adj (R.C i) (R.C j))
  symm i j := by
    have h : G.Adj (R.C i) (R.C j) ↔ G.Adj (R.C j) (R.C i) :=
      ⟨fun a=>G.symmetric a,fun a=>G.symmetric a⟩
    by_cases first : G.Adj (R.C i) (R.C j)
    · simp [first,h.mp first]
    simp [first,mt h.mpr first]
  loopless i := by simp [G.loopless]

private theorem count (R : Rim G L c) :
    G.edgeCountIn ((List.finRange c).map R.C)=(lift R).edgeCount := by
  classical
  let J := relation (lift R)
  have same (i j : Fin c) : J.Adj i j ↔ G.Adj (R.C i) (R.C j) := by
    simp [J,relation,lift]
  have row (i : Fin c) : G.degreeIn ((List.finRange c).map R.C) (R.C i)=J.degreeIn (List.finRange c) i := by
    unfold Graph.degreeIn
    rw [List.countP_map]
    apply List.countP_congr
    intro j _
    simp [same]
  have total : G.edgeCountIn ((List.finRange c).map R.C)=J.edgeCountIn (List.finRange c) := by
    have degreeEq : 2*G.edgeCountIn ((List.finRange c).map R.C)=2*J.edgeCountIn (List.finRange c) := by
      rw [←G.degree_sum,←J.degree_sum,List.map_map]
      simp only [Function.comp_def,row]
    omega
  exact total.trans (J.edgeCountIn_finRange.trans (edge_count (lift R)))

theorem inner (tri : TriangleFree G L) (R : Rim G L c) (odd : c%2=1) :
    G.edgeCountIn ((List.finRange c).map R.C)≤(c-1)*(c-1)/4+1 := by
  rw [count]
  apply C13OddRimBudget.triangle_free_odd_ceiling
  · intro i j k ij jk
    change decide (G.Adj (R.C k) (R.C i))=false
    apply decide_eq_false
    intro ki
    exact tri _ (R.inside i) _ (R.inside j) _ (R.inside k)
      (of_decide_eq_true ij) (of_decide_eq_true jk) ki
  refine ⟨c,R.good,odd,(C12RimSplice.exact_iff _).mp ?_⟩
  refine ⟨id,Function.injective_id,?_⟩
  intro i
  exact decide_eq_true (R.edge i)

#print axioms inner
end Erdos556External.OddContactStrong
