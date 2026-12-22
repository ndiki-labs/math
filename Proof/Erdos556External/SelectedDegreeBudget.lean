module
import all Erdos556External.EdgeDeficitBudget
import all Erdos556External.ActualOddBase
import Mathlib.Combinatorics.SimpleGraph.DegreeSum

/-! Christian Hissibini, private. Degrees at arbitrary selected
vertices overcount only the edges whose two endpoints are selected.
The label equivalence retains the exact graph and all the degrees. -/
namespace Erdos556External.SelectedDegreeBudget

open RamseyC9 SimpleGraph
open scoped Classical BigOperators
set_option autoImplicit false
universe u

theorem list_rows {N : Nat} (G : Graph N) (full chosen : List (Fin N))
    (once : full.Nodup) (onceChosen : chosen.Nodup) (within : chosen⊆full) :
    (chosen.map (G.degreeIn full)).sum≤G.edgeCountIn full+Nat.choose chosen.length 2 := by
  classical
  let rest := full.filter (fun v=>decide (v∉chosen))
  have disjoint : ∀ x∈chosen,∀ y∈rest,x≠y := by
    intro x hx y hy same
    exact (of_decide_eq_true (List.mem_filter.mp hy).2) (same ▸ hx)
  have together : (chosen++rest).Nodup := List.nodup_append.mpr ⟨onceChosen,once.filter _,disjoint⟩
  have partition : (chosen++rest).Perm full := by
    apply (List.perm_ext_iff_of_nodup together once).mpr
    intro x
    constructor
    · intro member
      exact (List.mem_append.mp member).elim (within ·) (fun h=>(List.mem_filter.mp h).1)
    intro member
    by_cases head : x∈chosen
    · exact List.mem_append_left _ head
    exact List.mem_append_right _ (List.mem_filter.mpr ⟨member,decide_eq_true head⟩)
  have moved : ∀ x,G.degreeIn full x=G.degreeIn (chosen++rest) x :=
    fun _=>partition.symm.countP_eq _
  have mapped : chosen.map (G.degreeIn full)=chosen.map (G.degreeIn (chosen++rest)) :=
    List.map_congr_left (fun x _=>moved x)
  rw [mapped]
  have rows (ys : List (Fin N)) : (ys.map (G.degreeIn (chosen++rest))).sum=
      (ys.map (G.degreeIn chosen)).sum+(ys.map (G.degreeIn rest)).sum := by
    induction ys with
    | nil => simp
    | cons x xs ih =>
      simp only [List.map_cons,List.sum_cons]
      rw [G.degreeIn_append]
      omega
  have inside := G.degree_sum chosen
  have total := G.edgeCountIn_append chosen rest
  rw [G.edgeCountIn_perm partition] at total
  have complete := InitialHereditaryCore.complete_bound G chosen
  rw [rows]
  omega

theorem labelled_edges {V : Type u} [Fintype V] (G : SimpleGraph V) :
    (ActualOddBase.labelled G).edgeCount=G.edgeFinset.card := by
  classical
  let n := Fintype.card V
  let Q := ActualOddBase.labelled G
  let labels := (Fintype.equivFin V).symm
  have row (i : Fin n) : Q.degreeIn (List.finRange n) i=G.degree (labels i) := by
    rw [ActualOddBase.labelled_degree]
    have same : TwoPathExtension.degree G.Adj (labels i)=
        Fintype.card ↥(G.neighborSet (labels i)) :=
      Fintype.card_congr (Equiv.refl ↥(G.neighborSet (labels i)))
    exact same.trans (G.card_neighborSet_eq_degree (labels i))
  have constant : (∑ i : Fin n,Q.degreeIn (List.finRange n) i)=∑ v : V,G.degree v := by
    calc
      _ = ∑ i : Fin n,G.degree (labels i) := Finset.sum_congr rfl (fun i _=>row i)
      _ = _ := Fintype.sum_equiv labels _ _ (fun _=>rfl)
  have count := Q.degree_sum (List.finRange n)
  rw [Q.edgeCountIn_finRange] at count
  have finite : (∑ i : Fin n,Q.degreeIn (List.finRange n) i)=
      ((List.finRange n).map (Q.degreeIn (List.finRange n))).sum := by
    rw [←List.sum_toFinset _ (List.nodup_finRange _),List.toFinset_finRange]
  rw [G.sum_degrees_eq_twice_card_edges,finite] at constant
  change ((List.finRange n).map (Q.degreeIn (List.finRange n))).sum=2*Q.edgeCount at count
  change Q.edgeCount=G.edgeFinset.card
  omega

#print axioms list_rows
#print axioms labelled_edges

end Erdos556External.SelectedDegreeBudget
