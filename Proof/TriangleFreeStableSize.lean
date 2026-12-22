module
import all C13BipartiteBlock

/-! Christian Hissibini, private. The triangular-order independence
bound for an actual triangle-free subgraph of the dense colour block. -/
namespace Erdos556External.TriangleFreeStableSize

open RamseyC9
set_option autoImplicit false

def order : Nat→Nat
  | 0 => 0
  | k+1 => order k+(k+1)

theorem recruit {n : Nat} (G : Graph n) (without : ∀ x y z,G.Adj x y → G.Adj x z → ¬G.Adj y z)
    (k : Nat) (S : Finset (Fin n)) (large : order k≤S.card) :
    ∃ U : Finset (Fin n), U⊆S ∧ k≤U.card ∧ ∀ x∈U,∀ y∈U,¬G.Adj x y := by
  classical
  induction k generalizing S with
  | zero =>
    exact ⟨∅,Finset.empty_subset _,by simp, by simp⟩
  | succ k ih =>
    have positive : 0<S.card := by
      change order k+(k+1)≤S.card at large
      omega
    obtain ⟨x,hx⟩ := Finset.card_pos.mp positive
    let N := S.filter (G.Adj x)
    have sub : N⊆S := Finset.filter_subset _ _
    by_cases many : k+1≤N.card
    · refine ⟨N,sub,many,?_⟩
      intro y hy z hz edge
      have xy := (Finset.mem_filter.mp hy).2
      have xz := (Finset.mem_filter.mp hz).2
      exact without x y z xy xz edge
    let excluded := insert x N
    let T := S \ excluded
    have xFree : x∉N := fun bad=>G.loopless x (Finset.mem_filter.mp bad).2
    have allExcluded : excluded⊆S := Finset.insert_subset_iff.mpr ⟨hx,sub⟩
    have exactCount : T.card+excluded.card=S.card := Finset.card_sdiff_add_card_eq_card allExcluded
    have loss : excluded.card=N.card+1 := Finset.card_insert_of_notMem xFree
    have rest : order k≤T.card := by
      change order k+(k+1)≤S.card at large
      omega
    obtain ⟨U,whereU,size,stable⟩ := ih T rest
    have xOutside : x∉T := fun has=>(Finset.mem_sdiff.mp has).2 (Finset.mem_insert_self _ _)
    have xOutsideU : x∉U := fun has=>xOutside (whereU has)
    have noCross (y : Fin n) (hy : y∈U) : ¬G.Adj x y := by
      intro edge
      obtain ⟨inside,free⟩ := Finset.mem_sdiff.mp (whereU hy)
      exact free (Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨inside,edge⟩))
    refine ⟨insert x U,Finset.insert_subset_iff.mpr ⟨hx,whereU.trans Finset.sdiff_subset⟩,?_,?_⟩
    · rw [Finset.card_insert_of_notMem xOutsideU]
      omega
    intro y hy z hz
    rcases Finset.mem_insert.mp hy with rfl|outsideY
    · rcases Finset.mem_insert.mp hz with rfl|outsideZ
      · exact G.loopless _
      exact noCross z outsideZ
    rcases Finset.mem_insert.mp hz with rfl|outsideZ
    · exact fun edge=>noCross y outsideY (G.symmetric edge)
    exact stable y outsideY z outsideZ

theorem small_thresholds {n : Nat} (G : Graph n) (without : ∀ x y z,G.Adj x y → G.Adj x z → ¬G.Adj y z)
    (S : Finset (Fin n)) :
    (∀ k : Fin 7,k.val≥3 → (if k.val=3 then 6 else if k.val=4 then 10 else if k.val=5 then 15 else 21)≤S.card →
      ∃ U : Finset (Fin n),U⊆S ∧ k.val≤U.card ∧ ∀ x∈U,∀ y∈U,¬G.Adj x y) := by
  intro k lo room
  have table : ∀ i : Fin 7, i.val≥3 →
      order i.val=(if i.val=3 then 6 else if i.val=4 then 10 else if i.val=5 then 15 else 21) := by
    decide +kernel
  exact recruit G without k.val S ((table k lo).symm ▸ room)

set_option pp.fullNames true in
#check @small_thresholds
#print axioms recruit
#print axioms small_thresholds

end Erdos556External.TriangleFreeStableSize
