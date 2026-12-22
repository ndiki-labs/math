module
import all C5ExteriorSideCounts

namespace Erdos556External.C5DegreeSevenPathReserve

open RamseyC12 C12ShortCircumference C5ArrangeMatching
open C5NeighbourhoodReserve C5NeighbourhoodExterior C5NeighbourhoodBudget C5ExteriorSideCounts
open scoped BigOperators
set_option autoImplicit false

theorem excluded (G : Graph 17) (v b : Fin 17) (avoid : ¬ G.ContainsCycle 5)
    (noMatching : ∀ U : Finset (Fin 17), U.card = 9 → ¬ UniqueNeighbour (relation G) U)
    (bZero : b ∈ zeroRows G v) (eSize : (exterior G v).card = 9)
    (zSize : (zeroRows G v).card = 3) (aSize : (active G v).card = 3)
    (lSize : (singleRows G v).card ≤ 1)
    (off : ∀ x ∈ multiple G v, ¬ (relation G).Adj b x) : False := by
  classical
  let H := relation G
  let E := exterior G v
  let Z := zeroRows G v
  let M := multiple G v
  let L := singleRows G v
  let A := active G v
  let P := E \ Z
  let K := insert b P
  let Anchors := L.biUnion (row G v)
  have anchorCap : Anchors.card ≤ L.card := by
    have card := Finset.card_biUnion_le (s := L) (t := row G v)
    have sum : (∑ x ∈ L, (row G v x).card) = L.card := by
      calc
        _ = ∑ _x ∈ L, (1 : Nat) :=
          Finset.sum_congr rfl (fun x hx => C5ExteriorSingles.single_size G v x hx)
        _ = _ := by simp
    exact card.trans (Nat.le_of_eq sum)
  obtain ⟨a, aActive, noAnchor⟩ : ∃ a ∈ A, a ∉ Anchors := by
    by_contra! contained
    have card := Finset.card_le_card contained
    change A.card = 3 at aSize
    change L.card ≤ 1 at lSize
    omega
  have aNear : a ∈ near G v := (Finset.mem_sdiff.mp aActive).1
  have bOuter : b ∈ E := zero_subset G v bZero
  have pSize : P.card = 6 := by
    change (E \ Z).card = 6
    rw [Finset.card_sdiff_of_subset (zero_subset G v), eSize, zSize]
  have nonzero (x : Fin 17) (hx : x ∈ P) : (row G v x).Nonempty := by
    by_contra missing
    have rowZero := Finset.card_eq_zero.mpr (Finset.not_nonempty_iff_eq_empty.mp missing)
    have xE := (Finset.mem_sdiff.mp hx).1
    have xM : x ∉ M := fun hm => by
      have h := (Finset.mem_filter.mp hm).2
      omega
    exact (Finset.mem_sdiff.mp hx).2
      (Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨xE, xM⟩, rowZero⟩)
  have single (x : Fin 17) (hx : x ∈ P) (outside : x ∉ M) : x ∈ L :=
    Finset.mem_sdiff.mpr ⟨Finset.mem_sdiff.mpr ⟨(Finset.mem_sdiff.mp hx).1, outside⟩,
      (Finset.mem_sdiff.mp hx).2⟩
  have vAway (x : Fin 17) (hx : x ∈ E) : ¬ H.Adj v x := by
    intro link
    exact (Finset.mem_sdiff.mp hx).2
      (Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨Finset.mem_univ _, link⟩))
  have aAwayP (x : Fin 17) (hx : x ∈ P) : ¬ H.Adj a x := by
    intro link
    by_cases multi : x ∈ M
    · exact C5ExteriorSingles.multi_avoids_active_three G v avoid aSize multi aActive link
    · exact noAnchor (Finset.mem_biUnion.mpr ⟨x, single x hx multi, Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, (Finset.mem_filter.mp aNear).2, H.symmetric link⟩⟩)
  have aAwayB : ¬ H.Adj a b := by
    intro edge
    have empty := Finset.card_eq_zero.mp (Finset.mem_filter.mp bZero).2
    have joined : a ∈ row G v b := Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, (Finset.mem_filter.mp aNear).2, H.symmetric edge⟩
    simp [empty] at joined
  have pIndependent (x y : Fin 17) (hx : x ∈ P) (hy : y ∈ P) : ¬ H.Adj x y := by
    intro edge
    have noMulti (s t : Fin 17) (ht : t ∈ P) (st : H.Adj s t) : s ∉ M :=
      fun hs => C5ExteriorSingles.nonlink_of_multiple G v avoid hs
        (Finset.mem_sdiff.mp ht).1 (nonzero t ht) st
    have eq := Finset.card_le_one.mp lSize x (single x hx (noMulti x y hy edge))
      y (single y hy (noMulti y x hx (H.symmetric edge)))
    exact H.loopless y (eq ▸ edge)
  have bHitsSingle (x : Fin 17) (hx : x ∈ P) (edge : H.Adj b x) : x ∈ L :=
    single x hx (fun hm => off x hm edge)
  have kGood : UniqueNeighbour H K := by
    intro x hx y hy z hz xy xz
    rcases Finset.mem_insert.mp hx with rfl | xp
    · have yP : y ∈ P := by
        rcases Finset.mem_insert.mp hy with rfl | py
        · exact (H.loopless _ xy).elim
        · exact py
      have zP : z ∈ P := by
        rcases Finset.mem_insert.mp hz with rfl | pz
        · exact (H.loopless _ xz).elim
        · exact pz
      exact Finset.card_le_one.mp lSize y (bHitsSingle y yP xy) z (bHitsSingle z zP xz)
    · rcases Finset.mem_insert.mp hy with rfl | yp
      · rcases Finset.mem_insert.mp hz with rfl | zp
        · rfl
        · exact (pIndependent x z xp zp xz).elim
      · exact (pIndependent x y xp yp xy).elim
  have kOuter : K ⊆ E := by
    intro x hx
    rcases Finset.mem_insert.mp hx with rfl | hp
    · exact bOuter
    · exact (Finset.mem_sdiff.mp hp).1
  have two : ({v, a} : Finset (Fin 17)).card = 2 :=
    Finset.card_pair (fun eq => H.loopless v (eq.symm ▸ (Finset.mem_filter.mp aNear).2))
  have separated : Disjoint ({v, a} : Finset (Fin 17)) K := by
    apply Finset.disjoint_left.mpr
    intro x hx hk
    have forbidden := (Finset.mem_sdiff.mp (kOuter hk)).2
    apply forbidden
    rcases Finset.mem_insert.mp hx with rfl | ha
    · exact Finset.mem_insert_self _ _
    · exact Finset.mem_insert_of_mem ((Finset.mem_singleton.mp ha).symm ▸ aNear)
  have kSize : K.card = 7 := by
    have fresh : b ∉ P := fun hb => (Finset.mem_sdiff.mp hb).2 bZero
    change (insert b P).card = 7
    rw [Finset.card_insert_of_notMem fresh, pSize]
  have separatedEdges (x : Fin 17) (hx : x ∈ ({v, a} : Finset (Fin 17))) (y : Fin 17)
      (hy : y ∈ K) : ¬ H.Adj x y := by
    rcases Finset.mem_insert.mp hx with rfl | xa
    · exact vAway y (kOuter hy)
    · have eq := Finset.mem_singleton.mp xa
      subst x
      rcases Finset.mem_insert.mp hy with rfl | yp
      · exact aAwayB
      · exact aAwayP y yp
  have joined := C5ZeroAttachmentReserve.union_matching H {v, a} K
    (C5ZeroAttachmentReserve.two_vertices H {v, a} two.le) kGood separatedEdges
  exact noMatching _ (by rw [Finset.card_union_of_disjoint separated, two, kSize]) joined

end Erdos556External.C5DegreeSevenPathReserve

#print axioms Erdos556External.C5DegreeSevenPathReserve.excluded
