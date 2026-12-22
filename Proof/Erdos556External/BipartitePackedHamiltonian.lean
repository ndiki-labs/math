module
import all Erdos556External.BipartitePackingCounts
import all Erdos556External.BipartitePackedCycle

/-! Christian Hissibini. Actual within-block degree sums force a
closed traversal by reversing a suffix at a matched pair of chords. -/
namespace Erdos556External.BipartitePackedHamiltonian

open SimpleGraph Erdos556.OddWindows BipartiteMaximumPathPacking BipartitePackingResidue
open BipartitePackingCounts BipartiteForwardPacking BipartitePackedCycle
open scoped Classical
set_option autoImplicit false
universe u

noncomputable def verticesOf {V : Type u} {G : SimpleGraph V} {side : V → Bool}
    (P : PairedPath G side) (b : Bool) : Finset V := Finset.univ.image (slot P b)

theorem verticesOf_iff {V : Type u} {G : SimpleGraph V} {side : V → Bool}
    (P : PairedPath G side) (b : Bool) (x : V) :
    x∈verticesOf P b ↔ x∈P.support ∧ side x=b := by
  classical
  constructor
  · intro witness
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.1 witness
    exact ⟨slot_in_support P b i,slot_part P b i⟩
  · rintro ⟨member,part⟩
    obtain ⟨i,rfl⟩ := slot_of_member P b member part
    exact Finset.mem_image.2 ⟨i,Finset.mem_univ _,rfl⟩

theorem verticesOf_card {V : Type u} {G : SimpleGraph V} {side : V → Bool}
    (P : PairedPath G side) (b : Bool) : (verticesOf P b).card=P.pairs := by
  classical
  simp only [verticesOf,Finset.card_image_of_injective _ (slot_injective P b),
    Finset.card_univ,Fintype.card_fin]

noncomputable def contactSlots {V : Type u} {G : SimpleGraph V} {side : V → Bool}
    (P : PairedPath G side) (v : V) (b : Bool) : Finset (Fin P.pairs) :=
  Finset.univ.filter fun i => G.Adj v (slot P b i)

@[simp] theorem mem_contactSlots {V : Type u} {G : SimpleGraph V} {side : V → Bool}
    (P : PairedPath G side) (v : V) (b : Bool) (i : Fin P.pairs) :
    i∈contactSlots P v b ↔ G.Adj v (slot P b i) := by
  classical
  simp [contactSlots]

theorem contact_count {V : Type u} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {side : V → Bool} (P : PairedPath G side) (v : V) (b : Bool) :
    (contactSlots P v b).card=(G.neighborFinset v∩verticesOf P b).card := by
  classical
  have result : (contactSlots P v b).image (slot P b)=G.neighborFinset v∩verticesOf P b := by
    ext w
    constructor
    · intro yes
      obtain ⟨i,hit,rfl⟩ := Finset.mem_image.1 yes
      exact Finset.mem_inter.2 ⟨(G.mem_neighborFinset v _).2 ((mem_contactSlots P v b i).1 hit),
        Finset.mem_image.2 ⟨i,Finset.mem_univ _,rfl⟩⟩
    · intro yes
      obtain ⟨neighbour,place⟩ := Finset.mem_inter.1 yes
      obtain ⟨i,_,rfl⟩ := Finset.mem_image.1 place
      exact Finset.mem_image.2 ⟨i,(mem_contactSlots P v b i).2
        ((G.mem_neighborFinset v _).1 neighbour),rfl⟩
  rw [←result,Finset.card_image_of_injective _ (slot_injective P b)]

def Hamiltonian {V : Type u} {G : SimpleGraph V} {side : V → Bool}
    (P : PairedPath G side) : Prop :=
  ∃ R : PairedPath G side,R.pairs=P.pairs ∧ R.support.Perm P.support ∧ Closed R

private def flippedIndex {n : Nat} (cut : Fin n) (i : Fin n) : Fin n :=
  if early : i.val≤cut.val then i else ⟨cut.val+n-i.val,by have := i.isLt;omega⟩

private theorem flipped_once {n : Nat} (j : Fin n) : Function.Injective (flippedIndex j) := by
  intro i k equal
  have hi := i.isLt
  have hk := k.isLt
  have values := congrArg Fin.val equal
  by_cases ie : i.val≤j.val <;> by_cases ke : k.val≤j.val
  · exact (by simpa only [flippedIndex,dite_eq_left ie,dite_eq_left ke] using equal)
  · rw [flippedIndex,dite_eq_left ie,flippedIndex,dite_eq_right ke] at values
    change i.val=j.val+n-k.val at values
    omega
  · rw [flippedIndex,dite_eq_right ie,flippedIndex,dite_eq_left ke] at values
    change j.val+n-i.val=k.val at values
    omega
  · rw [flippedIndex,dite_eq_right ie,flippedIndex,dite_eq_right ke] at values
    change j.val+n-i.val=j.val+n-k.val at values
    exact Fin.ext (by omega)

private theorem from_paired_chords {V : Type u} {G : SimpleGraph V} {side : V → Bool}
    (P : PairedPath G side) (j : Fin P.pairs)
    (firstChord : G.Adj (first P) (ySlot P j)) (secondChord : G.Adj (last P) (xSlot P j)) :
    Hamiltonian P := by
  have jLt := j.isLt
  have positive := P.positive
  let n := 2*P.pairs
  let turn : Fin n := ⟨2*j.val,by dsimp only [n];omega⟩
  let R : PairedPath G side :=
    { pairs := P.pairs
      positive := positive
      path :=
        { vertex := P.path.vertex ∘ flippedIndex turn
          injective := P.path.injective.comp (flipped_once turn)
          step := by
            intro i
            have ilt := i.isLt
            by_cases atTurn : i.val=2*j.val
            · have left : flippedIndex turn ⟨i.val,by omega⟩=turn := by
                unfold flippedIndex
                rw [dif_pos (by dsimp only [turn];omega)]
                exact Fin.ext atTurn
              have right : flippedIndex turn ⟨i.val+1,by omega⟩=⟨2*P.pairs-1,by omega⟩ := by
                unfold flippedIndex
                rw [dif_neg (by dsimp only [turn];omega)]
                apply Fin.ext
                dsimp only [turn,n]
                omega
              simpa only [Function.comp_apply,left,right,last,xSlot] using secondChord.symm
            by_cases before : i.val<2*j.val
            · have h0 : i.val≤turn.val := by dsimp only [turn];omega
              have h1 : i.val+1≤turn.val := by dsimp only [turn];omega
              simpa only [Function.comp_apply,flippedIndex,dif_pos h0,dif_pos h1] using P.path.step i
            have after := (P.path.step ⟨turn.val+n-(i.val+1),by dsimp only [turn,n];omega⟩).symm
            have position : turn.val+n-(i.val+1)+1=turn.val+n-i.val := by dsimp only [n,turn];omega
            have h0 : ¬i.val≤turn.val := by dsimp only [turn];omega
            have h1 : ¬i.val+1≤turn.val := by dsimp only [turn];omega
            simpa only [Function.comp_apply,flippedIndex,dif_neg h0,dif_neg h1,position] using after }
      phase := by
        intro i
        have earlier := P.phase (flippedIndex turn i)
        have phase : (flippedIndex turn i).val%2=i.val%2 := by
          have bound := i.isLt
          unfold flippedIndex
          split
          · rfl
          dsimp only [turn,n]
          omega
        simpa only [Function.comp_apply,phase] using earlier }
  have onto := Finite.surjective_of_injective (flipped_once turn)
  have same : R.support.Perm P.support := by
    apply (List.perm_ext_iff_of_nodup R.support_nodup P.support_nodup).2
    intro v
    constructor
    · intro mem
      obtain ⟨i,rfl⟩ := List.mem_ofFn.1 mem
      exact List.mem_ofFn.2 ⟨flippedIndex turn i,rfl⟩
    · intro mem
      obtain ⟨i,rfl⟩ := List.mem_ofFn.1 mem
      obtain ⟨z,hit⟩ := onto i
      exact List.mem_ofFn.2 ⟨z,congrArg P.path.vertex hit⟩
  have lastR : flippedIndex turn ⟨2*P.pairs-1,by omega⟩=⟨2*j.val+1,by omega⟩ := by
    unfold flippedIndex
    rw [dif_neg (by dsimp only [turn];omega)]
    apply Fin.ext
    dsimp only [turn,n]
    omega
  have firstR : flippedIndex turn ⟨0,by omega⟩=⟨0,by omega⟩ := by
    unfold flippedIndex
    rw [dif_pos (Nat.zero_le _)]
  refine ⟨R,rfl,same,?_⟩
  change G.Adj (P.path.vertex (flippedIndex turn ⟨2*P.pairs-1,by omega⟩))
    (P.path.vertex (flippedIndex turn ⟨0,by omega⟩))
  rw [firstR,lastR]
  exact firstChord.symm

theorem too_many_inner_contacts {V : Type u} {G : SimpleGraph V} {side : V → Bool}
    (P : PairedPath G side)
    (large : P.pairs<(contactSlots P (first P) true).card+(contactSlots P (last P) false).card) :
    Hamiltonian P := by
  classical
  let A := contactSlots P (first P) true
  let B := contactSlots P (last P) false
  change P.pairs<A.card+B.card at large
  have total := Finset.card_union_add_card_inter A B
  have stock := Finset.card_le_univ (A∪B)
  rw [Fintype.card_fin] at stock
  obtain ⟨j,returns⟩ := Finset.card_pos.1 (by omega : 0<(A∩B).card)
  obtain ⟨first,second⟩ := Finset.mem_inter.1 returns
  exact from_paired_chords P j (Finset.mem_filter.1 first).2 (Finset.mem_filter.1 second).2

#check too_many_inner_contacts
#print axioms too_many_inner_contacts

end Erdos556External.BipartitePackedHamiltonian
