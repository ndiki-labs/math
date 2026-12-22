module
import all NearQuarterAlternatingPair
import all NearQuarterRimContacts
import all OddHFSOneHoleEach

namespace Erdos556External.NearQuarterPureContacts

open RamseyC12 C12RostaFrame C12ShortCircumference
open RamseyC9 (cycleStep)
open NearQuarterLowPair NearQuarterRimContacts Finset
set_option autoImplicit false
set_option maxHeartbeats 280000

theorem bipartite {rim : Nat} [NeZero rim] (large : 10 ≤ rim) (G : Graph (rim+2)) (R : Rim G rim)
    (a b : Fin (rim+2)) (diff : a ≠ b) (ao : a ∉ Set.range R.vertices) (bo : b ∉ Set.range R.vertices)
    (ab : (relation G).Adj a b) (avoid : ¬ G.ContainsCycle (rim+1))
    (aSize : 2*(contacts G R a).card+2 = rim) (bSize : 2*(contacts G R b).card+2 = rim) :
    (relation G).Bipartite := by
  classical
  let A := contacts G R a
  let B := contacts G R b
  change 2*A.card+2 = rim at aSize
  change 2*B.card+2 = rim at bSize
  obtain ⟨r, notA, alternate, half, awayB⟩ := NearQuarterAlternatingPair.completes (by omega : 7 ≤ rim)
    (separated (by omega) G R a ao avoid) aSize (by omega : A.card+B.card+2=rim)
    (cross (by omega) G R a b diff ao bo ab avoid)
    (cross_negative (by omega) G R a b diff ao bo ab avoid)
  let F := insert r A
  have fSize : F.card = A.card+1 := card_insert_of_notMem notA
  change 2*F.card = rim at half
  let S := F.map (coords (rim := rim)).toEmbedding
  have aIncluded : A ⊆ F := subset_insert r A
  have bIncluded : B ⊆ Fᶜ := fun _ hm => mem_compl.mpr (fun hf => disjoint_left.mp awayB hf hm)
  have whole : F ∪ shift F 1 = univ := by
    apply eq_univ_of_card
    rw [ZMod.card, card_union_of_disjoint alternate, shift_card]
    change F.card + F.card = rim
    rw [← two_mul, half]
  have next_phase (x : ZMod rim) : x ∈ F ↔ x+1 ∉ F := by
    constructor
    · intro on nextOn
      exact disjoint_left.mp alternate nextOn (shifted.mpr (by rw [add_sub_cancel_right]; exact on))
    · intro away
      have inUnion : x+1 ∈ F ∪ shift F 1 := by rw [whole]; simp
      have after := shifted.mp ((mem_union.mp inUnion).resolve_left away)
      simpa using after
  have mapped (i : Fin rim) : i ∈ S ↔ label i ∈ F := by
    change i ∈ F.map (coords (rim := rim)).toEmbedding ↔ label i ∈ F
    rw [mem_map]
    constructor
    · rintro ⟨z,hz,eq⟩
      change index z = i at eq
      rw [←eq,label_index]
      exact hz
    · intro yes
      exact ⟨label i,yes,index_label i⟩
  have labelStep (i : Fin rim) : label (cycleStep i 1) = label i + 1 := by
    apply (coords (rim := rim)).injective
    change index (label (cycleStep i 1)) = index (label i + 1)
    rw [index_label, ← show cycleStep (index (label i)) 1 = index (label i+1)
      from by simpa only [Nat.cast_one] using index_step (label i) 1, index_label]
  have mappedContact (x : Fin (rim+2)) {i : Fin rim} (hi : i ∈ OddHFSMaxContact.contacts G R x) :
      label i ∈ contacts G R x := by
    rw [corresponding]
    exact mem_map.mpr ⟨i,hi,rfl⟩
  have flip (i : Fin rim) : i ∈ S ↔ cycleStep i 1 ∉ S := by
    rw [mapped, mapped, labelStep]
    exact next_phase _
  have aOn : OddHFSMaxContact.contacts G R a ⊆ S := fun i hx =>
    (mapped i).mpr (aIncluded (mappedContact a hx))
  have bOn : OddHFSMaxContact.contacts G R b ⊆ Sᶜ := fun i hx =>
    mem_compl.mpr (fun active => (mem_compl.mp (bIncluded (mappedContact b hx))) ((mapped i).mp active))
  have sizeA : (OddHFSMaxContact.contacts G R a).card = A.card := by
    rw [show A.card = (contacts G R a).card from rfl, corresponding, card_map]
    rfl
  have sizeB : (OddHFSMaxContact.contacts G R b).card = B.card := by
    rw [show B.card = (contacts G R b).card from rfl, corresponding, card_map]
    rfl
  have sSize : S.card = F.card := card_map _
  have aFew : (S \ OddHFSMaxContact.contacts G R a).card ≤ 1 := by
    rw [card_sdiff_of_subset aOn, sSize, sizeA]
    omega
  have bFew : (Sᶜ \ OddHFSMaxContact.contacts G R b).card ≤ 1 := by
    rw [card_sdiff_of_subset bOn, card_compl, Fintype.card_fin, sSize, sizeB]
    omega
  exact OddHFSOneHoleEach.bipartite G R rfl large a b diff ao bo ab avoid S flip aOn bOn aFew bFew

#print axioms bipartite
end Erdos556External.NearQuarterPureContacts
