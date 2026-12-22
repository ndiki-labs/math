module
import all Odd29Q3SingleBudget

namespace Erdos556External.Odd29P10Saturation
open SimpleGraph Erdos556.OddWindows PathExtension TwoPathExtension Even47DetourIncidence
open Odd29BlockPartition
open PathDoubleSweep (contacts)
open scoped Classical BigOperators
set_option autoImplicit false
universe u

theorem anchors {V : Type u} (G : SimpleGraph V) (P : Path G.Adj 11) (Q : Path G.Adj 4)
    (heavy : 12≤fourSum (fun r=>contacts P (Q.vertex r)))
    (window : ∀ start,(block G P Q.vertex start 5).card≤4) :
    ∀ i : Fin 11,i=0 ∨ i=5 ∨ i=10 → ∀ q,G.Adj (Q.vertex q) (P.vertex i) := by
  classical
  let T := Fin 4 × Fin 11
  let D : Finset T := Finset.univ.filter (fun u=>G.Adj (Q.vertex u.1) (P.vertex u.2))
  have sizeD : D.card=familyContacts P Q.vertex := (Fintype.card_subtype _).symm
  have total : 12≤D.card := by rwa [sizeD,(fanFact% Erdos556External.TwoPathExtension.familyContacts_eq)]
  let B (s : Nat) := block G P Q.vertex s 5
  have position (s : Nat) (u : T) : u∈B s ↔
      s ≤ u.2.val ∧ u.2.val < s+5 ∧ G.Adj (Q.vertex u.1) (P.vertex u.2) := by
    simp [B,block]
  have covered : D⊆(B 0∪B 5)∪B 10 := by
    intro u hit
    have edge := (Finset.mem_filter.mp hit).2
    have limit := u.2.isLt
    by_cases first : u.2.val < 5
    · exact Finset.mem_union_left _ (Finset.mem_union_left _ ((position _ _).mpr ⟨by omega,by omega,edge⟩))
    by_cases middle : u.2.val < 10
    · exact Finset.mem_union_left _ (Finset.mem_union_right _ ((position _ _).mpr ⟨by omega,by omega,edge⟩))
    exact Finset.mem_union_right _ ((position _ _).mpr ⟨by omega,by omega,edge⟩)
  have counting := (Finset.card_le_card covered).trans
    ((Finset.card_union_le (B 0∪B 5) (B 10)).trans
      (Nat.add_le_add_right (Finset.card_union_le (B 0) (B 5)) _))
  have cap0 := window 0
  have cap5 := window 5
  have cap10 := window 10
  change (B 0).card≤4 at cap0
  change (B 5).card≤4 at cap5
  change (B 10).card≤4 at cap10
  have exact0 : (B 0).card=4 := by omega
  have exact5 : (B 5).card=4 := by omega
  have exact10 : (B 10).card=4 := by omega
  have full (s : Nat) (j : Fin 11) (exactSize : (B s).card=4)
      (supported : ∀ u∈B s,u.2=j) (q : Fin 4) :
      G.Adj (Q.vertex q) (P.vertex j) := by
    let row : Finset T := Finset.univ.image (fun r : Fin 4=>(r,j))
    have sub : B s⊆row := by
      intro u mem
      exact Finset.mem_image.mpr ⟨u.1,Finset.mem_univ _,Prod.ext rfl (supported u mem).symm⟩
    have card : row.card=4 := by
      unfold row
      rw [Finset.card_image_of_injective _ (fun _ _ eq=>congrArg Prod.fst eq),Finset.card_univ,Fintype.card_fin]
    have equal := Finset.eq_of_subset_of_card_le sub (by omega)
    have member : (q,j)∈row := Finset.mem_image.mpr ⟨q,Finset.mem_univ _,rfl⟩
    rw [←equal] at member
    exact ((position s (q,j)).mp member).2.2
  have right : B 10=B 6 := by
    apply Finset.eq_of_subset_of_card_le
    · intro u member
      have pair := (position _ _).mp member
      have limit := u.2.isLt
      exact (position 6 _).mpr ⟨by omega,by omega,pair.2.2⟩
    exact (window 6).trans_eq exact10.symm
  have middle (u : T) (member : u∈B 5) : u.2=5 := by
    have pair := (position 5 u).mp member
    have high : u.2.val < 6 := by
      by_contra! large
      have again : u∈B 6 := (position 6 _).mpr ⟨large,by omega,pair.2.2⟩
      rw [←right] at again
      have impossible := ((position 10 u).mp again).1
      omega
    exact Fin.ext (by omega)
  have near : B 5=B 1 := by
    apply Finset.eq_of_subset_of_card_le
    · intro u member
      have contact := ((position 5 _).mp member).2.2
      have index := middle u member
      exact (position 1 _).mpr ⟨by rw [index];decide,by rw [index];decide,contact⟩
    exact (window 1).trans_eq exact5.symm
  have left (u : T) (member : u∈B 0) : u.2=0 := by
    have pair := (position 0 u).mp member
    have below : u.2.val < 1 := by
      by_contra! large
      have again : u∈B 1 := (position 1 _).mpr ⟨large,by omega,pair.2.2⟩
      rw [←near] at again
      have index := congrArg Fin.val (middle u again)
      change u.2.val=5 at index
      omega
    exact Fin.ext (by omega)
  intro i hi q
  rcases hi with rfl|rfl|rfl
  · exact full 0 0 exact0 left q
  · exact full 5 5 exact5 middle q
  exact full 10 10 exact10 (fun u mem=>Fin.ext (by
    have lo := ((position 10 u).mp mem).1
    have high := u.2.isLt
    change u.2.val=10
    omega)) q

#print axioms anchors
end Erdos556External.Odd29P10Saturation
