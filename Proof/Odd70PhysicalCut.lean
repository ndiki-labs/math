module
import all Erdos556External.OddAdaptiveSeparator

/-! Christian Hissibini, private. List the two real components and
the deleted set exactly once in the original colouring. The component
type cardinalities are the resulting list lengths. -/
namespace Erdos556External.Odd70PhysicalCut

open Erdos556 RamseyC9 SimpleGraph VariableHereditaryCore VariableInitialPaths OddAdaptiveSeparator
set_option autoImplicit false

structure Partition {m C : Nat} {colour : Erdos556.EdgeColouring (8*m+1)}
    {sym : ∀ x y,colour x y=colour y x} {c : Fin 3}
    {K : Core m C colour sym c} (cut : FirstSeparator K) where
  left : List (Fin (8*m+1))
  removed : List (Fin (8*m+1))
  right : List (Fin (8*m+1))
  cover : (left++removed++right).Perm K.vertices
  left_member : ∀ x : Fin (8*m+1),x∈left ↔ ∃ v : cut.A,v.val.val.val=x
  left_size : left.length=Nat.card cut.A
  removed_size : removed.length=cut.removed.ncard
  right_member : ∀ x : Fin (8*m+1),x∈right ↔ ∃ v : cut.B,v.val.val.val=x
  right_size : right.length=Nat.card cut.B
  noCross : ∀ x∈left,∀ y∈right,¬(colourGraph colour sym c).Adj x y

theorem from_cut {m C : Nat} {colour : Erdos556.EdgeColouring (8*m+1)}
    {sym : ∀ x y,colour x y=colour y x} {c : Fin 3}
    {K : Core m C colour sym c} (cut : FirstSeparator K) : Nonempty (Partition cut) := by
  classical
  let V := {v : Fin (8*m+1) // v∈K.vertices}
  let S := cut.removed
  letI : Fintype cut.A := Fintype.ofFinite cut.A
  letI : Fintype cut.B := Fintype.ofFinite cut.B
  letI : Fintype S := Fintype.ofFinite S
  let a := Fintype.equivFin cut.A
  let b := Fintype.equivFin cut.B
  let s := Fintype.equivFin S
  let p (i : Fin (Fintype.card cut.A)) : Fin (8*m+1) := (a.symm i).val.val.val
  let q (i : Fin (Fintype.card cut.B)) : Fin (8*m+1) := (b.symm i).val.val.val
  let r (i : Fin (Fintype.card S)) : Fin (8*m+1) := (s.symm i).val.val
  let U := List.ofFn p
  let W := List.ofFn q
  let R := List.ofFn r
  have uND : U.Nodup := List.nodup_ofFn.mpr (fun _ _ same =>
    a.symm.injective (Subtype.ext (Subtype.ext (Subtype.ext same))))
  have wND : W.Nodup := List.nodup_ofFn.mpr (fun _ _ same =>
    b.symm.injective (Subtype.ext (Subtype.ext (Subtype.ext same))))
  have rND : R.Nodup := List.nodup_ofFn.mpr (fun _ _ same =>
    s.symm.injective (Subtype.ext (Subtype.ext same)))
  have leftRight (x : Fin (8*m+1)) (u : x∈U) (y : Fin (8*m+1)) (w : y∈W) : x≠y := by
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp u
    obtain ⟨j,rfl⟩ := List.mem_ofFn.mp w
    intro same
    have sameVertex : (a.symm i).val=(b.symm j).val := Subtype.ext (Subtype.ext same)
    exact cut.distinct ((sameVertex ▸ (a.symm i).property).symm.trans (b.symm j).property)
  have leftRemoved {x y : Fin (8*m+1)} (u : x∈U) (rIn : y∈R) : x≠y := by
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp u
    obtain ⟨j,rfl⟩ := List.mem_ofFn.mp rIn
    intro same
    have sameVertex : (a.symm i).val.val=(s.symm j).val := Subtype.ext same
    exact (a.symm i).val.property (sameVertex.symm ▸ (s.symm j).property)
  have removedRight {x y : Fin (8*m+1)} (rIn : x∈R) (w : y∈W) : x≠y := by
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp rIn
    obtain ⟨j,rfl⟩ := List.mem_ofFn.mp w
    intro same
    have sameVertex : (s.symm i).val=(b.symm j).val.val := Subtype.ext same
    exact (b.symm j).val.property (sameVertex ▸ (s.symm i).property)
  have distinct : (U++R++W).Nodup := by
    refine List.nodup_append.mpr ⟨List.nodup_append.mpr ⟨uND,rND,fun _ u _ rIn=>leftRemoved u rIn⟩,
      wND,?_⟩
    intro x hx y hy
    exact (List.mem_append.mp hx).elim (fun u=>leftRight x u y hy) (fun rIn=>removedRight rIn hy)
  have cover : (U++R++W).Perm K.vertices := by
    apply (List.perm_ext_iff_of_nodup distinct K.distinct).mpr
    intro x
    constructor
    · intro inside
      rcases List.mem_append.mp inside with first | w
      · rcases List.mem_append.mp first with u | rIn
        · obtain ⟨i,rfl⟩ := List.mem_ofFn.mp u
          exact (a.symm i).val.val.property
        · obtain ⟨i,rfl⟩ := List.mem_ofFn.mp rIn
          exact (s.symm i).val.property
      · obtain ⟨i,rfl⟩ := List.mem_ofFn.mp w
        exact (b.symm i).val.val.property
    intro inside
    let v : V := ⟨x,inside⟩
    by_cases inS : v∈S
    · have rIn : x∈R := List.mem_ofFn.mpr ⟨s ⟨v,inS⟩,by simp [r,v]⟩
      exact List.mem_append_left _ (List.mem_append_right _ rIn)
    rcases cut.exhaustive ⟨v,inS⟩ with inA | inB
    · have u : x∈U := List.mem_ofFn.mpr ⟨a ⟨⟨v,inS⟩,inA⟩,by simp [p,v]⟩
      exact List.mem_append_left _ (List.mem_append_left _ u)
    · have w : x∈W := List.mem_ofFn.mpr ⟨b ⟨⟨v,inS⟩,inB⟩,by simp [q,v]⟩
      exact List.mem_append_right _ w
  refine ⟨⟨U,R,W,cover,?_,?_,?_,?_,?_,?_⟩⟩
  · intro x
    constructor
    · intro hx
      obtain ⟨i,same⟩ := List.mem_ofFn.mp hx
      exact ⟨a.symm i,same⟩
    · rintro ⟨v,rfl⟩
      exact List.mem_ofFn.mpr ⟨a v,by simp [p]⟩
  · simp only [U,List.length_ofFn,Fintype.card_eq_nat_card]
  · simp only [R,S,List.length_ofFn,Set.fintypeCard_eq_ncard]
  · intro x
    constructor
    · intro hx
      obtain ⟨i,same⟩ := List.mem_ofFn.mp hx
      exact ⟨b.symm i,same⟩
    · rintro ⟨v,rfl⟩
      exact List.mem_ofFn.mpr ⟨b v,by simp [q]⟩
  · simp only [W,List.length_ofFn,Fintype.card_eq_nat_card]
  intro x hx y hy edge
  obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hx
  obtain ⟨j,rfl⟩ := List.mem_ofFn.mp hy
  have stored : ((coreGraph K).induce Sᶜ).Adj (a.symm i).val (b.symm j).val := edge
  exact cut.distinct ((a.symm i).property.symm.trans
    ((ConnectedComponent.connectedComponentMk_eq_of_adj stored).trans (b.symm j).property))

#print axioms from_cut

end Erdos556External.Odd70PhysicalCut
