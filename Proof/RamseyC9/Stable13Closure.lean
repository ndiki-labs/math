module
import all RamseyC9.Stable13Reduction
import all RamseyC9.IndependentMultipartite

namespace RamseyC9

private theorem same_singleton_requires_edge {G : Graph n}
    (hcap : ¬ G.HasIndependentSet 14) (X : Fin 13 → Fin n)
    (hinj : Function.Injective X) (hX : ∀ i j, ¬ G.Adj (X i) (X j))
    (a : Fin 13) (u v : Fin n) (hne : u ≠ v)
    (hu : ∀ i, X i ≠ u) (hv : ∀ i, X i ≠ v)
    (hu' : ∀ i, G.Adj u (X i) ↔ i = a) (hv' : ∀ i, G.Adj v (X i) ↔ i = a) :
    G.Adj u v := by
  classical
  exact Classical.byContradiction fun hadj => by
    apply hcap
    let keep := (List.finRange 13).filter fun i => decide (i ≠ a)
    have hkeep {i} (hi : i ∈ keep) : i ≠ a := of_decide_eq_true (List.mem_filter.mp hi).2
    have hsize : 12 ≤ keep.length := by
      have hsub : List.finRange 13 ⊆ a :: keep := by
        intro i _
        by_cases hi : i = a <;> simp [hi, keep]
      have hs := (List.nodup_finRange 13).length_le_of_subset hsub
      simp only [List.length_finRange, List.length_cons] at hs
      omega
    have hnodup : keep.Nodup := List.Pairwise.filter _ (List.nodup_finRange 13)
    refine G.hasIndependentSet_of_disjoint_lists (keep.map X) [u, v]
      (hnodup.map _ (fun _ _ h heq => h (hinj heq))) (by simp [List.nodup_cons, hne])
      (by simp only [List.length_map, List.length_cons, List.length_nil]; omega) ?_ ?_ ?_ ?_
    · intro p hp q hq
      obtain ⟨i, _, rfl⟩ := List.mem_map.mp hp
      obtain ⟨j, _, rfl⟩ := List.mem_map.mp hq
      exact hX i j
    · intro p hp q hq
      simp at hp hq
      rcases hp with rfl | rfl <;> rcases hq with rfl | rfl
      · exact G.loopless _
      · exact hadj
      · exact fun h => hadj (G.symmetric h)
      · exact G.loopless _
    · intro p hp q hq
      obtain ⟨i, _, rfl⟩ := List.mem_map.mp hp
      simp at hq
      rcases hq with rfl | rfl
      · exact hu i
      · exact hv i
    · intro p hp q hq h
      obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hp
      simp at hq
      rcases hq with rfl | rfl
      · exact hkeep hi ((hu' i).mp (G.symmetric h))
      · exact hkeep hi ((hv' i).mp (G.symmetric h))

private theorem Graph.containsC9_of_nine_clique {G : Graph n}
    (h : G.ContainsClique 9) : G.ContainsC9 := by
  obtain ⟨vertices, hinj, hadj⟩ := h
  have hd : ∀ i : Fin 9, i ≠ next i := by decide
  exact ⟨vertices, hinj, fun i => hadj i (next i) (hd i)⟩

private theorem third_colour_of_distinct : ∀ (r b g c : Fin 3), r ≠ b → r ≠ g → b ≠ g →
    c ≠ r → c ≠ g → c = b := by
  intro r b g c hrb hrg hbg hcr hcg
  apply Fin.ext
  have vrb : r.val ≠ b.val := fun h => hrb (Fin.ext h)
  have vrg : r.val ≠ g.val := fun h => hrg (Fin.ext h)
  have vbg : b.val ≠ g.val := fun h => hbg (Fin.ext h)
  have vcr : c.val ≠ r.val := fun h => hcr (Fin.ext h)
  have vcg : c.val ≠ g.val := fun h => hcg (Fin.ext h)
  omega

set_option maxHeartbeats 1200000 in
/-- If the red stable in `answer-33` has 13 vertices, the other stable
has 12 vertices and its red attachment classes yield a blue 9-cycle. -/
theorem stable13_excludes_large_red_set (colour : EdgeColouring 33)
    (hsym : ∀ u v, colour u v = colour v u) (havoid : ¬ MonochromaticC9 colour)
    (red blue green : Fin 3) (hrb : red ≠ blue) (hrg : red ≠ green) (hbg : blue ≠ green)
    (M : Stable13Model colour blue green)
    (T : Stable13Stables (colourGraph colour hsym red) (colourGraph colour hsym green)
      M.small M.large) (hsize : T.redSize = 13)
    (hcap : ¬ (colourGraph colour hsym red).HasIndependentSet 14) : False := by
  classical
  let R := colourGraph colour hsym red
  let B := colourGraph colour hsym blue
  have hnof : ¬ R.ContainsC9 := fun hc =>
    havoid ((monochromatic_iff_colour_graph colour hsym).mpr ⟨red, hc⟩)
  have hgsize : 12 = 25 - T.redSize := by omega
  let X (i : Fin 13) := T.red (Fin.cast hsize.symm i)
  let Z (i : Fin 12) := T.green (Fin.cast hgsize i)
  have hXinj : Function.Injective X := fun _ _ h =>
    Fin.ext (congrArg (fun i : Fin T.redSize => i.val) (T.red_injective h))
  have hZinj : Function.Injective Z := fun _ _ h =>
    Fin.ext (congrArg (fun i : Fin (25 - T.redSize) => i.val) (T.green_injective h))
  have hXZ (a i) : X a ≠ Z i := T.disjoint _ _
  have hX (a b) : ¬ R.Adj (X a) (X b) := T.red_independent _ _
  have hTouch (i : Fin 12) : ∃ a, R.Adj (Z i) (X a) := by
    by_cases hex : ∃ a, R.Adj (Z i) (X a)
    · exact hex
    · exact False.elim (hcap (R.contains_larger_independentSet X hXinj hX (Z i)
        (fun a => hXZ a i) (fun a ha => hex ⟨a, ha⟩)))
  have hSame (i j : Fin 12) (h : R.Adj (Z i) (Z j)) (a b : Fin 13)
      (ha : R.Adj (Z i) (X a)) (hb : R.Adj (Z j) (X b)) : a = b :=
    R.dense_seven_attachment_edge_same_neighbour hnof M.large X M.large_injective hXinj
      (fun a b => T.red_disjoint_large _ b) (by decide) (fun a => T.red_dense _)
      (Z i) (Z j) (R.symmetric h)
      ⟨fun a => hXZ a i, fun b => (T.green_disjoint_large _ b).symm⟩
      ⟨fun a => hXZ a j, fun b => (T.green_disjoint_large _ b).symm⟩
      a b ha (R.symmetric hb)
  let sole (i : Fin 12) (a : Fin 13) := ∀ b, R.Adj (Z i) (X b) ↔ b = a
  let group (i : Fin 12) : Fin 25 :=
    if h : ∃ a, sole i a then ⟨(Classical.choose h).val, by
      have := (Classical.choose h).isLt
      omega⟩
    else ⟨13 + i.val, by omega⟩
  have hLabel (i : Fin 12) (a : Fin 13) (ha : sole i a) : (group i).val = a.val := by
    have h : ∃ b, sole i b := ⟨a, ha⟩
    have hc : sole i (Classical.choose h) := Classical.choose_spec h
    have heq : Classical.choose h = a := (ha _).mp ((hc _).mpr rfl)
    simp [group, h, heq]
  have hRedLabel (i j : Fin 12) (h : R.Adj (Z i) (Z j)) : group i = group j := by
    obtain ⟨a, ha⟩ := hTouch i
    obtain ⟨b, hb⟩ := hTouch j
    have heq := hSame i j h a b ha hb
    subst b
    have hi : sole i a := fun b => ⟨fun h' => hSame i j h b a h' hb, fun h' => h'.symm ▸ ha⟩
    have hj : sole j a := fun b => ⟨fun h' => (hSame i j h a b ha h').symm, fun h' => h'.symm ▸ hb⟩
    exact Fin.ext ((hLabel i a hi).trans (hLabel j a hj).symm)
  have hClass (i : Fin 12) (h : (group i).val < 13) :
      sole i ⟨(group i).val, h⟩ := by
    by_cases he : ∃ a, sole i a
    · have hc := Classical.choose_spec he
      have ha : (⟨(group i).val, h⟩ : Fin 13) = Classical.choose he :=
        Fin.ext (hLabel i (Classical.choose he) hc)
      rwa [ha]
    · have hi : (group i).val = 13 + i.val := by simp [group, he]
      omega
  have hNoClass (i : Fin 12) (h : 13 ≤ (group i).val) : (group i).val = 13 + i.val := by
    by_cases he : ∃ a, sole i a
    · obtain ⟨a, ha⟩ := he
      have h' := hLabel i a ha
      omega
    · simp [group, he]
  have hGroupEdge (i j : Fin 12) (hne : i ≠ j) (hij : group i = group j) : R.Adj (Z i) (Z j) := by
    have he := congrArg Fin.val hij
    have hi : (group i).val < 13 := by
      by_cases hi : (group i).val < 13
      · exact hi
      · have hi' := hNoClass i (by omega)
        have hj' := hNoClass j (by omega)
        exact False.elim (hne (Fin.ext (by omega)))
    have hj : (group j).val < 13 := by omega
    have hsame : (⟨(group i).val, hi⟩ : Fin 13) = ⟨(group j).val, hj⟩ := Fin.ext he
    apply same_singleton_requires_edge hcap X hXinj hX ⟨(group i).val, hi⟩
      (Z i) (Z j) (fun h => hne (hZinj h)) (fun a => hXZ a i) (fun a => hXZ a j)
    · exact hClass i hi
    · rw [hsame]
      exact hClass j hj
  have hCap (a : Fin 25) : (partVertices group a).length ≤ 7 := by
    by_cases h : (partVertices group a).length ≤ 7
    · exact h
    · exfalso
      let items := partVertices group a
      let member (i : Fin 8) := items[i.val]'(by change i.val < (partVertices group a).length; omega)
      have hm : Function.Injective member := fun _ _ he =>
        Fin.ext ((partVertices_nodup group a).eq_of_getElem_eq _ _ he)
      have hmLabel (i) : group (member i) = a := (mem_partVertices group a _).mp (List.getElem_mem _)
      have hlt : a.val < 13 := by
        by_cases hlt : a.val < 13
        · exact hlt
        · have h₀ := hNoClass (member 0) (by rw [hmLabel]; omega)
          have h₁ := hNoClass (member 1) (by rw [hmLabel]; omega)
          rw [hmLabel] at h₀ h₁
          have hEq : member 0 = member 1 := Fin.ext (by omega)
          exact False.elim ((by decide : (0 : Fin 8) ≠ 1) (hm hEq))
      apply hnof
      apply Graph.containsC9_of_nine_clique
      refine R.contains_clique_of_complete_attachment (Z ∘ member)
        (fun _ _ he => hm (hZinj he))
        (fun i j hne => hGroupEdge _ _ (fun he => hne (hm he)) ((hmLabel i).trans (hmLabel j).symm))
        (X ⟨a.val, hlt⟩) (fun i => (hXZ _ (member i)).symm) ?_
      intro i
      apply R.symmetric
      have hi : (group (member i)).val < 13 := by rwa [hmLabel]
      have heq : (⟨(group (member i)).val, hi⟩ : Fin 13) = ⟨a.val, hlt⟩ :=
        Fin.ext (congrArg (fun c : Fin 25 => c.val) (hmLabel i))
      exact (hClass (member i) hi _).mpr heq.symm
  have hsmall (i : Fin 5) : ∃ j, Z j = M.small i := by
    obtain ⟨j, hj⟩ := T.contains_small i
    exact ⟨Fin.cast hgsize.symm j, by simpa [Z] using hj⟩
  let rep (i : Fin 5) := Classical.choose (hsmall i)
  have hz (i : Fin 5) : Z (rep i) = M.small i := Classical.choose_spec (hsmall i)
  have hrep : Function.Injective (group ∘ rep) := by
    intro i j h
    by_cases heq : i = j
    · exact heq
    · have hre : rep i ≠ rep j := fun he => heq (M.small_injective
        ((hz i).symm.trans ((congrArg Z he).trans (hz j))))
      have hr := (hGroupEdge (rep i) (rep j) hre h).2
      rw [hz, hz] at hr
      exact False.elim (hrb (hr.symm.trans (M.small_primary i j heq)))
  have hcross (i j) (hne : group i ≠ group j) : B.Adj (Z i) (Z j) := by
    have hne' : Z i ≠ Z j := fun h => hne (congrArg group (hZinj h))
    have hr : colour (Z i) (Z j) ≠ red := fun h => hne (hRedLabel i j ⟨hne', h⟩)
    have hg : colour (Z i) (Z j) ≠ green := fun h =>
      T.green_independent (Fin.cast hgsize i) (Fin.cast hgsize j) ⟨hne', h⟩
    exact ⟨hne', third_colour_of_distinct red blue green _ hrb hrg hbg hr hg⟩
  exact havoid ((monochromatic_iff_colour_graph colour hsym).mpr
    ⟨blue, B.containsC9_of_part_labels Z group hZinj hCap rep hrep hcross⟩)

/-- The reduction in `answer-6` expressed as a hypothesis on a colouring.
The model and the original stable enumerate exactly the same vertices. -/
def Stable13ModelsCover (colour : EdgeColouring 33) (hsym : ∀ u v, colour u v = colour v u) : Prop :=
  ∀ c (vertices : Fin 13 → Fin 33), Function.Injective vertices →
    (∀ i j, ¬ (colourGraph colour hsym c).Adj (vertices i) (vertices j)) →
    ∃ p q, p ≠ c ∧ q ≠ c ∧ p ≠ q ∧
      ∃ M : Stable13Model colour p q,
        ∀ v, (∃ i, M.vertex i = v) ↔ (∃ j, vertices j = v)

private def modelSide (m : Fin 7) (u : Fin 13) : Bool :=
  decide (u.val < (if m.val < 6 then 5 else 6))

set_option maxRecDepth 4096 in
private theorem same_model_side_primary :
    ∀ (m : Fin 7) (u v : Fin 13), u ≠ v → modelSide m u = modelSide m v →
      stable13PrimaryEdge m u v = true := by decide

private theorem two_same_side : ∀ a b c : Bool, a = b ∨ a = c ∨ b = c := by decide

/-- Three vertices with pairwise edges of a common colour fix the
primary colour of a model covering those vertices. -/
private theorem Stable13Model.primary_of_triangle (M : Stable13Model colour p q)
    (triangle : Fin 3 → Fin 13) (hinj : Function.Injective triangle) (c : Fin 3)
    (hcolour : ∀ i j, i ≠ j → colour (M.vertex (triangle i)) (M.vertex (triangle j)) = c) :
    p = c := by
  have compare (i j : Fin 3) (hne : i ≠ j)
      (h : modelSide M.model (triangle i) = modelSide M.model (triangle j)) : p = c :=
    (M.primary _ _ (same_model_side_primary M.model _ _ (fun he => hne (hinj he)) h)).symm.trans
      (hcolour i j hne)
  rcases two_same_side (modelSide M.model (triangle 0)) (modelSide M.model (triangle 1))
      (modelSide M.model (triangle 2)) with h | h | h
  · exact compare 0 1 (by decide) h
  · exact compare 0 2 (by decide) h
  · exact compare 1 2 (by decide) h

private theorem Stable13Model.large_primary (M : Stable13Model colour p q)
    (i j : Fin 7) (hne : i ≠ j) : colour (M.large i) (M.large j) = p := by
  have check : ∀ (m : Fin 7) (i j : Fin 7), i ≠ j →
      stable13PrimaryEdge m (stable13LargeSide i) (stable13LargeSide j) = true := by decide
  exact M.primary _ _ (check M.model i j hne)

private theorem Stable13Model.small_large_cross (M : Stable13Model colour p q)
    (i : Fin 5) (j : Fin 7) : colour (M.small i) (M.large j) = q := by
  have check : ∀ (m : Fin 7) (i : Fin 5) (j : Fin 7),
      stable13CrossEdge m (stable13SmallSide m i) (stable13LargeSide j) = true := by decide
  exact M.cross _ _ (check M.model i j)

/-- In the size-12 case the model on the second stable has the same
primary colour. Its red complete cut yields the other contradiction. -/
theorem stable13_excludes_small_red_set (colour : EdgeColouring 33)
    (hsym : ∀ u v, colour u v = colour v u) (havoid : ¬ MonochromaticC9 colour)
    (red blue green : Fin 3) (hrb : red ≠ blue) (hrg : red ≠ green) (hbg : blue ≠ green)
    (M : Stable13Model colour blue green)
    (T : Stable13Stables (colourGraph colour hsym red) (colourGraph colour hsym green)
      M.small M.large) (hsize : T.redSize = 12)
    (hcap : ¬ (colourGraph colour hsym red).HasIndependentSet 14)
    (hcover : Stable13ModelsCover colour hsym) : False := by
  classical
  let R := colourGraph colour hsym red
  have hnof : ¬ R.ContainsC9 := fun hc =>
    havoid ((monochromatic_iff_colour_graph colour hsym).mpr ⟨red, hc⟩)
  have hgsize : 13 = 25 - T.redSize := by omega
  let X (i : Fin 12) := T.red (Fin.cast hsize.symm i)
  let Z (i : Fin 13) := T.green (Fin.cast hgsize i)
  have hXinj : Function.Injective X := fun _ _ h =>
    Fin.ext (congrArg (fun i : Fin T.redSize => i.val) (T.red_injective h))
  have hZinj : Function.Injective Z := fun _ _ h =>
    Fin.ext (congrArg (fun i : Fin (25 - T.redSize) => i.val) (T.green_injective h))
  obtain ⟨p, q, hpg, hqg, hpq, N, hImage⟩ := hcover green Z hZinj (fun _ _ => T.green_independent _ _)
  have onTriangle (i : Fin 3) : ∃ j, N.vertex j = M.small (Fin.castLE (by decide) i) := by
    obtain ⟨j, hj⟩ := T.contains_small (Fin.castLE (by decide) i)
    exact (hImage _).mpr ⟨Fin.cast hgsize.symm j, by simpa [Z] using hj⟩
  let tri (i : Fin 3) := Classical.choose (onTriangle i)
  have htri (i) : N.vertex (tri i) = M.small (Fin.castLE (by decide) i) :=
    Classical.choose_spec (onTriangle i)
  have hCast : Function.Injective (Fin.castLE (by decide : 3 ≤ 5)) :=
    fun _ _ h => Fin.ext (congrArg (fun i : Fin 5 => i.val) h)
  have hTriInj : Function.Injective tri := fun i j h =>
    hCast (M.small_injective ((htri i).symm.trans ((congrArg N.vertex h).trans (htri j))))
  have heq : p = blue := N.primary_of_triangle tri hTriInj blue (fun i j hij => by
    rw [htri, htri]
    exact M.small_primary _ _ (fun he => hij (hCast he)))
  subst p
  have hRed : q = red := third_colour_of_distinct blue red green _ hrb.symm hbg hrg hpq.symm hqg
  subst q
  have inZ (i : Fin 13) : ∃ j, Z j = N.vertex i := (hImage _).mp ⟨i, rfl⟩
  have hXZ (i : Fin 12) (j : Fin 13) : X i ≠ N.vertex j := by
    obtain ⟨k, hk⟩ := inZ j
    rw [← hk]
    exact T.disjoint _ _
  have hBZ (i : Fin 7) (j : Fin 13) : M.large i ≠ N.vertex j := by
    obtain ⟨k, hk⟩ := inZ j
    rw [← hk]
    exact (T.green_disjoint_large _ _).symm
  apply R.excludes_stable_twelve_cut hnof hcap M.large X M.large_injective hXinj
    (fun _ _ => T.red_disjoint_large _ _) (fun _ => T.red_dense _)
    N.small N.large N.small_injective N.large_injective
    (fun i j => hXZ i (stable13SmallSide N.model j)) (fun i j => hXZ i (stable13LargeSide j))
    (fun i j => hBZ i (stable13SmallSide N.model j)) (fun i j => hBZ i (stable13LargeSide j))
  · intro i j h
    have hne : i ≠ j := fun he => h.1 (congrArg N.small he)
    exact hrb (h.2.symm.trans (N.small_primary i j hne))
  · intro i j h
    have hne : i ≠ j := fun he => h.1 (congrArg N.large he)
    exact hrb (h.2.symm.trans (N.large_primary i j hne))
  · exact fun i j => ⟨N.small_disjoint_large i j, N.small_large_cross i j⟩

/-- The whole closure in `answer-33`, conditional on the two preceding
results. The only inputs beyond the colouring are the bound 13 and the
coverage of the seven models. -/
theorem no_independent_thirteen_of_models (colour : EdgeColouring 33)
    (hsym : ∀ u v, colour u v = colour v u) (havoid : ¬ MonochromaticC9 colour)
    (hcap : ∀ c, ¬ (colourGraph colour hsym c).HasIndependentSet 14)
    (hcover : Stable13ModelsCover colour hsym) (red : Fin 3) :
    ¬ (colourGraph colour hsym red).HasIndependentSet 13 := by
  rintro ⟨S, hS, histable⟩
  obtain ⟨blue, green, hrb, hrg, hbg, M, _⟩ := hcover red S hS histable
  obtain ⟨T⟩ := stable13_two_stables colour hsym havoid red blue green hrb.symm hrg.symm hbg M
    (hcap red) (hcap green)
  rcases T.redSize_cases with hsize | hsize
  · exact stable13_excludes_small_red_set colour hsym havoid red blue green
      hrb.symm hrg.symm hbg M T hsize (hcap red) hcover
  · exact stable13_excludes_large_red_set colour hsym havoid red blue green
      hrb.symm hrg.symm hbg M T hsize (hcap red)

#print axioms stable13_excludes_large_red_set
#print axioms stable13_excludes_small_red_set
#print axioms no_independent_thirteen_of_models

end RamseyC9
