module
import all Erdos556External.UniformAlternating
import all Erdos556.SevenPivotOrder

/-! Private #556, Christian Hissibini.
Orders used in the rare-bridge concentration argument. The exceptional
bridge slots are actual consecutive indices of the constructed list.
-/
namespace Erdos556External.BridgeOrders

open Erdos556 Erdos556Splices

def Internal {V : Type u} (A B : List V) (x y : V) : Prop :=
  x ≠ y ∧ ((x ∈ A ∧ y ∈ A) ∨ (x ∈ B ∧ y ∈ B))

theorem complete_chain {V : Type u} (family order : List V) (edge : V → V → Prop)
    (distinct : order.Nodup) (subset : order ⊆ family)
    (complete : ∀ x ∈ family,∀ y ∈ family,x ≠ y → edge x y) : Chain edge order := by
  apply SevenPivotOrder.chain_of_steps
  intro i hi
  apply complete _ (subset (List.getElem_mem _)) _ (subset (List.getElem_mem _))
  intro equal
  have index := distinct.eq_of_getElem_eq (by omega) hi equal
  omega

theorem append_bridge_slot {V : Type u} (P Q : List V) (x y : V)
    (last : P.getLast?=some x) (first : Q.head?=some y) :
    ∃ i : Fin ((P++Q).length-1),(P++Q)[i.val]=x ∧ (P++Q)[i.val+1]=y := by
  have pPositive : 0 < P.length := by
    by_cases empty : P=[]
    · simp [empty] at last
    · exact List.length_pos_iff.mpr empty
  have qPositive : 0 < Q.length := by
    obtain ⟨tail,eq⟩ := List.head?_eq_some_iff.mp first
    simp [eq]
  have pLast : P[P.length-1]?=some x := by simpa only [List.getLast?_eq_getElem?] using last
  have qFirst : Q[0]?=some y := by simpa only [List.head?_eq_getElem?] using first
  have left : (P++Q)[P.length-1]?=some x :=
    (List.getElem?_append_left (by omega)).trans pLast
  have right : (P++Q)[P.length-1+1]?=some y := by
    have index : P.length-1+1=P.length := by omega
    rw [index,List.getElem?_append_right (by omega)]
    simpa only [Nat.sub_self] using qFirst
  refine ⟨⟨P.length-1,by simp only [List.length_append]; omega⟩,?_,?_⟩
  · rw [List.getElem?_eq_getElem (by simp only [List.length_append]; omega)] at left
    exact Option.some.inj left
  · rw [List.getElem?_eq_getElem (by simp only [List.length_append]; omega)] at right
    exact Option.some.inj right

theorem cross_marked_order {V : Type u} (A B : List V) (aDistinct : A.Nodup) (bDistinct : B.Nodup)
    (apart : Disjoint A B) (aTwo : 2 ≤ A.length) (bTwo : 2 ≤ B.length)
    (u x y v : V) (uIn : u ∈ A) (xIn : x ∈ A) (yIn : y ∈ B) (vIn : v ∈ B)
    (ux : u ≠ x) (yv : y ≠ v) :
    ∃ order : List V,order.Nodup ∧ order ⊆ A++B ∧ order.length=A.length+B.length ∧
      order.head?=some u ∧ order.getLast?=some v ∧
      Chain (fun p q => Internal A B p q ∨ (p=x ∧ q=y)) order ∧
      ∃ i : Fin (order.length-1),order[i.val]=x ∧ order[i.val+1]=y := by
  obtain ⟨left,leftDistinct,leftSize,leftSubset,leftFirst,leftLast⟩ :=
    UniformAlternating.prescribed_order A aDistinct A.length aTwo (Nat.le_refl _) u x uIn xIn ux
  obtain ⟨right,rightDistinct,rightSize,rightSubset,rightFirst,rightLast⟩ :=
    UniformAlternating.prescribed_order B bDistinct B.length bTwo (Nat.le_refl _) y v yIn vIn yv
  have leftChain : Chain (fun p q => Internal A B p q ∨ (p=x ∧ q=y)) left := by
    apply complete_chain A left _ leftDistinct leftSubset
    intro p hp q hq diff
    exact Or.inl ⟨diff,Or.inl ⟨hp,hq⟩⟩
  have rightChain : Chain (fun p q => Internal A B p q ∨ (p=x ∧ q=y)) right := by
    apply complete_chain B right _ rightDistinct rightSubset
    intro p hp q hq diff
    exact Or.inl ⟨diff,Or.inr ⟨hp,hq⟩⟩
  have combinedDistinct : (left++right).Nodup := List.nodup_append.mpr
    ⟨leftDistinct,rightDistinct,fun p hp q hq => apart p (leftSubset hp) q (rightSubset hq)⟩
  refine ⟨left++right,combinedDistinct,?_,?_,?_,?_,
    joinChain leftChain rightChain leftLast rightFirst (Or.inr ⟨rfl,rfl⟩),
    append_bridge_slot left right x y leftLast rightFirst⟩
  · intro p hp
    rcases List.mem_append.mp hp with l | r
    · exact List.mem_append_left _ (leftSubset l)
    · exact List.mem_append_right _ (rightSubset r)
  · simp only [List.length_append,leftSize,rightSize]
  · simp [List.head?_append,leftFirst]
  · obtain ⟨tail,rfl⟩ := List.head?_eq_some_iff.mp rightFirst
    simpa [List.getLast?_append] using rightLast

#check complete_chain
#print axioms complete_chain
#check append_bridge_slot
#print axioms append_bridge_slot
#check cross_marked_order
#print axioms cross_marked_order

end Erdos556External.BridgeOrders
