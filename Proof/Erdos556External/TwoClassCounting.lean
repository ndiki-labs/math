module
import all Erdos556External.TwoColourConcentration

/-! Private #556, Christian Hissibini.
Actual deletions in two complementary anchor classes are restricted to
one real side without increasing the deletion budget. Three actual
disjoint pairs in a complete two-colour cut contain two of one colour.
-/
namespace Erdos556External.TwoClassCounting

open Erdos556 Erdos556Splices DistinctRepresentatives

theorem restriction_loss {V : Type u} (pool kept : List V) (p : V → Bool) (loss : Nat)
    (distinct : pool.Nodup) (keptDistinct : kept.Nodup) (subset : kept ⊆ pool)
    (budget : pool.length ≤ kept.length+loss) :
    (pool.filter p).length ≤ (kept.filter p).length+loss := by
  classical
  let missing := available pool kept
  have split := List.length_eq_countP_add_countP (fun x => decide (x ∈ kept)) (l := pool)
  simp only [List.countP_eq_length_filter] at split
  have count := TwoColourConcentration.filter_card_of_subset pool kept distinct keptDistinct subset
  have complement : pool.filter (fun x => decide (¬ decide (x ∈ kept)=true))=missing := by
    apply List.filter_congr
    intro x _
    simp [missing,available]
  rw [count,complement] at split
  have cover : pool.filter p ⊆ kept.filter p++missing := by
    intro x hx
    have info := List.mem_filter.mp hx
    by_cases inKept : x ∈ kept
    · exact List.mem_append_left _ (List.mem_filter.mpr ⟨inKept,info.2⟩)
    · exact List.mem_append_right _ ((mem_available x pool kept).mpr ⟨info.1,inKept⟩)
  have filteredDistinct : (pool.filter p).Nodup := distinct.filter _
  have bound := filteredDistinct.length_le_of_subset cover
  rw [List.length_append] at bound
  omega

theorem remaining_side_size {V : Type u} [DecidableEq V]
    (vertices side X Y P Q : List V) (loss : Nat)
    (verticesDistinct : vertices.Nodup) (sideDistinct : side.Nodup) (sideSubset : side ⊆ vertices)
    (partition : (X++Y).Perm vertices) (pDistinct : P.Nodup) (qDistinct : Q.Nodup)
    (pSubset : P ⊆ X) (qSubset : Q ⊆ Y)
    (xBudget : X.length ≤ P.length+loss) (yBudget : Y.length ≤ Q.length+loss) :
    side.length ≤ (P.filter (fun x => decide (x ∈ side))).length+
      (Q.filter (fun x => decide (x ∈ side))).length+2*loss := by
  have allDistinct := partition.symm.nodup verticesDistinct
  have split := List.nodup_append.mp allDistinct
  have count := (partition.filter (fun x => decide (x ∈ side))).length_eq
  have sideCount := TwoColourConcentration.filter_card_of_subset vertices side verticesDistinct sideDistinct sideSubset
  simp only [List.filter_append,List.length_append,sideCount] at count
  have xLoss := restriction_loss X P (fun x => decide (x ∈ side)) loss split.1 pDistinct pSubset xBudget
  have yLoss := restriction_loss Y Q (fun x => decide (x ∈ side)) loss split.2.1 qDistinct qSubset yBudget
  omega

theorem two_disjoint_same_colour {N : Nat} (P Q : List (Fin N))
    (pDistinct : P.Nodup) (qDistinct : Q.Nodup) (pThree : 3 ≤ P.length) (qThree : 3 ≤ Q.length)
    (colour : EdgeColouring N) (red green : Fin 3)
    (palette : ∀ x ∈ P,∀ y ∈ Q,colour x y=red ∨ colour x y=green) :
    ∃ x ∈ P,∃ z ∈ P,∃ y ∈ Q,∃ t ∈ Q,x ≠ z ∧ y ≠ t ∧
      ((colour x y=red ∧ colour z t=red) ∨ (colour x y=green ∧ colour z t=green)) := by
  let p : Fin 3 → Fin N := fun i => P[i.val]'(by omega)
  let q : Fin 3 → Fin N := fun i => Q[i.val]'(by omega)
  have pIn : ∀ i,p i ∈ P := fun i => List.getElem_mem _
  have qIn : ∀ i,q i ∈ Q := fun i => List.getElem_mem _
  have pInjective : Function.Injective p := by
    intro i j equal
    exact Fin.ext (pDistinct.eq_of_getElem_eq (by omega) (by omega) equal)
  have qInjective : Function.Injective q := by
    intro i j equal
    exact Fin.ext (qDistinct.eq_of_getElem_eq (by omega) (by omega) equal)
  have finish : ∀ i j : Fin 3,i ≠ j →
      ((colour (p i) (q i)=red ∧ colour (p j) (q j)=red) ∨
        (colour (p i) (q i)=green ∧ colour (p j) (q j)=green)) →
      ∃ x ∈ P,∃ z ∈ P,∃ y ∈ Q,∃ t ∈ Q,x ≠ z ∧ y ≠ t ∧
        ((colour x y=red ∧ colour z t=red) ∨ (colour x y=green ∧ colour z t=green)) := by
    intro i j different same
    exact ⟨p i,pIn i,p j,pIn j,q i,qIn i,q j,qIn j,
      (fun equal => different (pInjective equal)),(fun equal => different (qInjective equal)),same⟩
  rcases palette (p 0) (pIn 0) (q 0) (qIn 0) with r0 | g0
  · rcases palette (p 1) (pIn 1) (q 1) (qIn 1) with r1 | g1
    · exact finish 0 1 (by decide) (Or.inl ⟨r0,r1⟩)
    · rcases palette (p 2) (pIn 2) (q 2) (qIn 2) with r2 | g2
      · exact finish 0 2 (by decide) (Or.inl ⟨r0,r2⟩)
      · exact finish 1 2 (by decide) (Or.inr ⟨g1,g2⟩)
  · rcases palette (p 1) (pIn 1) (q 1) (qIn 1) with r1 | g1
    · rcases palette (p 2) (pIn 2) (q 2) (qIn 2) with r2 | g2
      · exact finish 1 2 (by decide) (Or.inl ⟨r1,r2⟩)
      · exact finish 0 2 (by decide) (Or.inr ⟨g0,g2⟩)
    · exact finish 0 1 (by decide) (Or.inr ⟨g0,g1⟩)

#check restriction_loss
#print axioms restriction_loss
#check remaining_side_size
#print axioms remaining_side_size
#check two_disjoint_same_colour
#print axioms two_disjoint_same_colour

end Erdos556External.TwoClassCounting
