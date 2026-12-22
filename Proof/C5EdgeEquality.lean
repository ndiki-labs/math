module
import all C5NeighbourhoodEdges

/-! Christian Hissibini, private. Edge-count equality on the three
and seven vertex sets used by the degree-nine profiles supplies a
real clique, and a real pentagon in the seven vertex case. -/
namespace Erdos556External.C5EdgeEquality

open RamseyC12 C12RimSplice C12ShortCircumference C5NeighbourhoodEdges
open scoped BigOperators
set_option autoImplicit false

private theorem cut_cap {n : Nat} (G : Graph n) (A B : Finset (Fin n)) :
    G.cutCount A.toList B.toList≤A.card*B.card := by
  have term (x : Fin n) (_ : x∈A.toList) : G.degreeIn B.toList x≤B.card := by
    rw [degree_card]
    exact Finset.card_le_card (Finset.filter_subset _ _)
  have paid := sum_map_le A.toList (G.degreeIn B.toList) (fun _=>B.card) term
  simpa [Graph.cutCount,Nat.mul_comm] using paid

theorem complete {n : Nat} (G : Graph n) (S : Finset (Fin n))
    (sizes : S.card=3 ∨ S.card=7) (dense : pairBudget S.card≤G.edgeCountIn S.toList) :
    ∀ x∈S,∀ y∈S,x≠y → (relation G).Adj x y := by
  classical
  intro x hx y hy apart
  by_contra! missing
  let A : Finset (Fin n) := {x,y}
  let B := S \ A
  have aInside : A⊆S := by simp [A,Finset.insert_subset_iff,hx,hy]
  have cover : A∪B=S := by
    ext z
    by_cases yes : z∈A
    · simp [B,yes,aInside yes]
    simp [B,yes]
  have split : Disjoint A B := Finset.disjoint_left.mpr (fun x ha hb=>(Finset.mem_sdiff.mp hb).2 ha)
  have aCount : A.card=2 := by simp [A,apart]
  have bCount : B.card+2=S.card := by
    have cardinal := Finset.card_union_of_disjoint split
    rw [cover,aCount] at cardinal
    omega
  have empty : G.edgeCountIn A.toList=0 := by
    apply no_edges
    intro a ha b hb
    have ha' : a=x ∨ a=y := by simpa [A] using Finset.mem_toList.mp ha
    have hb' : b=x ∨ b=y := by simpa [A] using Finset.mem_toList.mp hb
    rcases ha' with rfl|rfl <;> rcases hb' with rfl|rfl
    · exact G.loopless _
    · exact Bool.eq_false_of_not_eq_true missing
    · exact Bool.eq_false_of_not_eq_true (fun edge=>missing ((relation G).symmetric edge))
    exact G.loopless _
  have all := edge_split G A B split
  rw [cover,empty,Nat.zero_add] at all
  have cross := cut_cap G A B
  rw [aCount] at cross
  have bound := G.edgeCountIn_le_pairBudget B.toList
  rw [Finset.length_toList] at bound
  rcases sizes with three|seven
  · have size : B.card=1 := by omega
    rw [three] at dense
    rw [size] at cross bound
    have budget : pairBudget 3=3 := by decide +kernel
    have rest : pairBudget 1=0 := by decide +kernel
    omega
  have size : B.card=5 := by omega
  rw [seven] at dense
  rw [size] at cross bound
  have budget : pairBudget 7=21 := by decide +kernel
  have rest : pairBudget 5=10 := by decide +kernel
  omega

theorem seven_pentagon {n : Nat} (G : Graph n) (S : Finset (Fin n))
    (size : S.card=7) (dense : 21≤G.edgeCountIn S.toList) : G.ContainsCycle 5 := by
  classical
  have cap : pairBudget S.card=21 := by rw [size];decide +kernel
  have all := complete G S (.inr size) (cap.symm ▸ dense)
  let labels (i : Fin 5) : Fin n :=
    (S.equivFin.symm ⟨i.val,by have lt := i.isLt;omega⟩).val
  have once : Function.Injective labels := by
    intro i j same
    apply Fin.ext
    exact congrArg (fun r : Fin S.card=>r.val) (S.equivFin.symm.injective (Subtype.ext same))
  have inside (i : Fin 5) : labels i∈S := (S.equivFin.symm ⟨i.val,_⟩).property
  apply (exact_iff G).mp
  refine ⟨labels,once,?_⟩
  intro i
  apply all _ (inside i) _ (inside (Erdos556.next i))
  intro same
  have eq := once same
  have distinct : ∀ i : Fin 5,i≠Erdos556.next i := by decide +kernel
  exact distinct i eq

#print axioms complete
#print axioms seven_pentagon

end Erdos556External.C5EdgeEquality
