module
import all RamseyC9.Independence
import all RamseyC9.Stable13Models

namespace RamseyC9

/-- A labelled copy of one of the seven configurations of `answer-6`. -/
structure Stable13Model (colour : EdgeColouring 33) (blue green : Fin 3) where
  model : Fin 7
  vertex : Fin 13 → Fin 33
  injective : Function.Injective vertex
  primary : ∀ i j, stable13PrimaryEdge model i j = true → colour (vertex i) (vertex j) = blue
  cross : ∀ i j, stable13CrossEdge model i j = true → colour (vertex i) (vertex j) = green

def Stable13Model.small (M : Stable13Model colour blue green) : Fin 5 → Fin 33 :=
  M.vertex ∘ stable13SmallSide M.model

def Stable13Model.large (M : Stable13Model colour blue green) : Fin 7 → Fin 33 :=
  M.vertex ∘ stable13LargeSide

theorem Stable13Model.large_injective (M : Stable13Model colour blue green) :
    Function.Injective M.large := by
  intro i j h
  have hv := congrArg Fin.val (M.injective h)
  change i.val + 6 = j.val + 6 at hv
  exact Fin.ext (by omega)

theorem Stable13Model.small_injective (M : Stable13Model colour blue green) :
    Function.Injective M.small := by
  intro i j h
  have hv := congrArg Fin.val (M.injective h)
  change i.val + (if M.model.val < 6 then 0 else 1) =
    j.val + (if M.model.val < 6 then 0 else 1) at hv
  exact Fin.ext (by omega)

theorem Stable13Model.small_disjoint_large (M : Stable13Model colour blue green) (i j) :
    M.small i ≠ M.large j := by
  intro h
  have hv := congrArg Fin.val (M.injective h)
  change i.val + (if M.model.val < 6 then 0 else 1) = j.val + 6 at hv
  split at hv <;> omega

theorem Stable13Model.small_primary (M : Stable13Model colour blue green) (i j : Fin 5)
    (hne : i ≠ j) : colour (M.small i) (M.small j) = blue := by
  have finiteCheck : ∀ (m : Fin 7) (i j : Fin 5), i ≠ j →
      stable13PrimaryEdge m (stable13SmallSide m i) (stable13SmallSide m j) = true := by decide
  exact M.primary _ _ (finiteCheck M.model i j hne)

private theorem split_length (vertices : List α) (p : α → Bool) :
    (vertices.filter p).length + (vertices.filter (fun x => !p x)).length = vertices.length := by
  simpa only [List.countP_eq_length_filter, decide_not, Bool.decide_coe] using
     (List.length_eq_countP_add_countP p (l := vertices)).symm

private theorem image_length {vertices : Fin d → Fin n} (hinj : Function.Injective vertices) :
    ((List.finRange n).filter (fun v => ((List.finRange d).map vertices).contains v)).length = d := by
  let image := (List.finRange d).map vertices
  let listed := (List.finRange n).filter (fun v => image.contains v)
  have hn : image.Nodup := (List.nodup_finRange d).map _ (fun _ _ h he => h (hinj he))
  have hn' : listed.Nodup := List.Pairwise.filter _ (List.nodup_finRange n)
  have heq (v : Fin n) : v ∈ listed ↔ v ∈ image := by simp [listed]
  have hl : listed.length = image.length := Nat.le_antisymm
    (hn'.length_le_of_subset fun v hv => (heq v).mp hv)
    (hn.length_le_of_subset fun v hv => (heq v).mpr hv)
  simpa only [listed, image, List.length_map, List.length_finRange] using hl

/-- The two stable sets in `answer-33`, with the disjointness needed by
the closing arguments. The green one contains the five-vertex blue clique. -/
structure Stable13Stables (R G : Graph 33) (small : Fin 5 → Fin 33) (large : Fin 7 → Fin 33) where
  redSize : Nat
  redSize_cases : redSize = 12 ∨ redSize = 13
  red : Fin redSize → Fin 33
  green : Fin (25 - redSize) → Fin 33
  red_injective : Function.Injective red
  green_injective : Function.Injective green
  red_independent : ∀ i j, ¬ R.Adj (red i) (red j)
  green_independent : ∀ i j, ¬ G.Adj (green i) (green j)
  red_dense : ∀ i, 5 ≤ R.neighbourCountOn large (red i)
  red_disjoint_large : ∀ i j, red i ≠ large j
  green_disjoint_large : ∀ i j, green i ≠ large j
  disjoint : ∀ i j, red i ≠ green j
  contains_small : ∀ i, ∃ j, green j = small i

/-- A model inside a colouring with no monochromatic 9-cycle and with
independence number at most 13 in the red and green graphs yields the
two stable sets of the proof. -/
theorem stable13_two_stables (colour : EdgeColouring 33)
    (hsym : ∀ u v, colour u v = colour v u) (havoid : ¬ MonochromaticC9 colour)
    (red blue green : Fin 3) (hrb : red ≠ blue) (hrg : red ≠ green) (hbg : blue ≠ green)
    (M : Stable13Model colour blue green)
    (hRcap : ¬ (colourGraph colour hsym red).HasIndependentSet 14)
    (hGcap : ¬ (colourGraph colour hsym green).HasIndependentSet 14) :
    Nonempty (Stable13Stables (colourGraph colour hsym red) (colourGraph colour hsym green)
      M.small M.large) := by
  classical
  let R := colourGraph colour hsym red
  let B := colourGraph colour hsym blue
  let G := colourGraph colour hsym green
  have noCycle (c : Fin 3) : ¬ (colourGraph colour hsym c).ContainsC9 :=
    fun h => havoid ((monochromatic_iff_colour_graph colour hsym).mpr ⟨c, h⟩)
  have blueEdge : ∀ i j, stable13PrimaryEdge M.model i j = true → B.Adj (M.vertex i) (M.vertex j) := by
    intro i j h
    refine ⟨?_, M.primary i j h⟩
    intro heq
    have hi := M.injective heq
    subst j
    simp [stable13PrimaryEdge] at h
  have greenEdge : ∀ i j, stable13CrossEdge M.model i j = true → G.Adj (M.vertex i) (M.vertex j) := by
    intro i j h
    refine ⟨?_, M.cross i j h⟩
    intro heq
    have hi := M.injective heq
    subst j
    unfold stable13CrossEdge at h
    split at h <;> simp_all <;> omega
  obtain ⟨crossPaths, withinPaths⟩ := stable13_cross_paths M.model M.vertex M.injective greenEdge
  let image := (List.finRange 13).map M.vertex
  let exterior := (List.finRange 33).filter fun v => !image.contains v
  have hfresh {v} (hv : v ∈ exterior) (i : Fin 13) : M.vertex i ≠ v := by
    intro heq
    have h := (List.mem_filter.mp hv).2
    have himage : v ∈ image := List.mem_map.mpr ⟨i, List.mem_finRange i, heq⟩
    simp [himage] at h
  have hExterior : exterior.length = 20 := by
    have h := split_length (List.finRange 33) (fun v => image.contains v)
    rw [List.length_finRange, image_length M.injective] at h
    change 13 + exterior.length = 33 at h
    omega
  let heavy (v : Fin 33) := decide (2 ≤ G.neighbourCountOn M.large v)
  let heavyVertices := exterior.filter heavy
  let redVertices := exterior.filter fun v => !heavy v
  have hsplit : heavyVertices.length + redVertices.length = 20 :=
    (split_length exterior heavy).trans hExterior
  have hGreenCore (i j) : ¬ G.Adj (M.small i) (M.small j) := by
    intro h
    have hne : i ≠ j := fun heq => h.1 (congrArg M.small heq)
    exact hbg ((M.small_primary i j hne).symm.trans h.2)
  have hGreenAcross (i : Fin 5) (v : Fin 33) (hhv : v ∈ heavyVertices) : ¬ G.Adj (M.small i) v := by
    intro hadj
    obtain ⟨hv, hh⟩ := List.mem_filter.mp hhv
    have hc : 2 ≤ G.neighbourCountOn M.large v := of_decide_eq_true hh
    obtain ⟨j, hj, _⟩ := G.exists_neighbourOn_avoiding M.large v [] (by simp; omega)
    obtain ⟨path, hp⟩ := crossPaths i j
    apply noCycle green
    exact G.containsC9_of_seven_path path v (fun k => by
      obtain ⟨l, hl⟩ := hp k
      rw [hl]
      exact hfresh hv l) (G.symmetric hadj) (G.symmetric hj)
  have hGreenHeavy (u : Fin 33) (hhu : u ∈ heavyVertices)
      (v : Fin 33) (hhv : v ∈ heavyVertices) : ¬ G.Adj u v := by
    intro hadj
    obtain ⟨hu, hu'⟩ := List.mem_filter.mp hhu
    obtain ⟨hv, hv'⟩ := List.mem_filter.mp hhv
    have hc₁ : 2 ≤ G.neighbourCountOn M.large u := of_decide_eq_true hu'
    have hc₂ : 2 ≤ G.neighbourCountOn M.large v := of_decide_eq_true hv'
    obtain ⟨i, hi, _⟩ := G.exists_neighbourOn_avoiding M.large u [] (by simp; omega)
    obtain ⟨j, hj, hji⟩ := G.exists_neighbourOn_avoiding M.large v [i] (by simp; omega)
    have hij : i ≠ j := fun h => hji (List.mem_singleton.mpr h.symm)
    obtain ⟨path, hp⟩ := withinPaths i j hij
    apply noCycle green
    exact G.containsC9_of_six_path path
      (fun k => by obtain ⟨l, hl⟩ := hp k; rw [hl]; exact hfresh hu l)
      (fun k => by obtain ⟨l, hl⟩ := hp k; rw [hl]; exact hfresh hv l)
      hi (G.symmetric hj) (G.symmetric hadj)
  let greenCore := (List.finRange 5).map M.small
  let greenVertices := greenCore ++ heavyVertices
  have hnExterior : exterior.Nodup := List.Pairwise.filter _ (List.nodup_finRange 33)
  have hnGreen : greenVertices.Nodup := by
    refine List.nodup_append.mpr ⟨?_, List.Pairwise.filter _ hnExterior, ?_⟩
    · exact (List.nodup_finRange 5).map _ (fun _ _ hn he => hn (M.small_injective he))
    · intro u hu v hv
      obtain ⟨i, _, rfl⟩ := List.mem_map.mp hu
      exact hfresh (List.mem_filter.mp hv).1 _
  have hGreen : ∀ u ∈ greenVertices, ∀ v ∈ greenVertices, ¬ G.Adj u v := by
    intro u hu v hv
    rcases List.mem_append.mp hu with hu | hu <;> rcases List.mem_append.mp hv with hv | hv
    · obtain ⟨i, _, rfl⟩ := List.mem_map.mp hu
      obtain ⟨j, _, rfl⟩ := List.mem_map.mp hv
      exact hGreenCore i j
    · obtain ⟨i, _, rfl⟩ := List.mem_map.mp hu
      exact hGreenAcross i v hv
    · obtain ⟨i, _, rfl⟩ := List.mem_map.mp hv
      exact fun h => hGreenAcross i u hu (G.symmetric h)
    · exact hGreenHeavy u hu v hv
  have hGreenLength : greenVertices.length = 5 + heavyVertices.length := by simp [greenVertices, greenCore]
  have hHeavyBound : heavyVertices.length ≤ 8 := by
    by_cases h : 14 ≤ greenVertices.length
    · exact False.elim (hGcap (G.hasIndependentSet_of_list greenVertices hnGreen h hGreen))
    · omega
  have hRedLength : 12 ≤ redVertices.length := by omega
  have hnRed : redVertices.Nodup := List.Pairwise.filter _ hnExterior
  have hDense (v : Fin 33) (hhv : v ∈ redVertices) : 5 ≤ R.neighbourCountOn M.large v := by
    obtain ⟨hv, hh⟩ := List.mem_filter.mp hhv
    have hg : ¬ 2 ≤ G.neighbourCountOn M.large v := by simpa [heavy] using hh
    have hb : B.neighbourCountOn M.large v ≤ 1 := B.neighbourCountOn_le_one M.large v
      (stable13_primary_attachments (noCycle blue) M.model M.vertex M.injective blueEdge v (hfresh hv))
    have hsum := colour_neighbourCountOn_sum colour hsym M.large v
      (fun i => (hfresh hv (stable13LargeSide i)).symm) red blue green hrb hrg hbg
    change R.neighbourCountOn M.large v + B.neighbourCountOn M.large v +
      G.neighbourCountOn M.large v = 7 at hsum
    omega
  let x (i : Fin redVertices.length) := redVertices[i.val]'i.isLt
  have hx : Function.Injective x := fun _ _ h => Fin.ext (hnRed.eq_of_getElem_eq _ _ h)
  have hxmem (i) : x i ∈ redVertices := List.getElem_mem _
  have hxdis (i j) : x i ≠ M.large j :=
    (hfresh (List.mem_filter.mp (hxmem i)).1 (stable13LargeSide j)).symm
  have hred := R.independent_of_dense_seven_attachment (noCycle red) M.large x
    M.large_injective hx hxdis (by omega) (fun i => hDense (x i) (hxmem i))
  have hRedBound : redVertices.length ≤ 13 := by
    by_cases h : 14 ≤ redVertices.length
    · apply False.elim ∘ hRcap
      exact ⟨x ∘ Fin.castLE h, fun _ _ heq =>
        Fin.ext (congrArg (fun k : Fin redVertices.length => k.val) (hx heq)),
        fun u v => hred (Fin.castLE h u) (Fin.castLE h v)⟩
    · omega
  have hgl : greenVertices.length = 25 - redVertices.length := by omega
  let z (i : Fin (25 - redVertices.length)) := greenVertices[i.val]'(by rw [hgl]; exact i.isLt)
  have hzmem (i) : z i ∈ greenVertices := List.getElem_mem _
  refine ⟨{
    redSize := redVertices.length
    redSize_cases := by omega
    red := x
    green := z
    red_injective := hx
    green_injective := fun _ _ h => Fin.ext (hnGreen.eq_of_getElem_eq _ _ h)
    red_independent := hred
    green_independent := fun i j => hGreen (z i) (hzmem i) (z j) (hzmem j)
    red_dense := fun i => hDense (x i) (hxmem i)
    red_disjoint_large := hxdis
    green_disjoint_large := ?_
    disjoint := ?_
    contains_small := ?_ }⟩
  · intro i j
    rcases List.mem_append.mp (hzmem i) with hc | hv
    · obtain ⟨k, _, hk⟩ := List.mem_map.mp hc
      rw [← hk]
      exact M.small_disjoint_large k j
    · exact (hfresh (List.mem_filter.mp hv).1 (stable13LargeSide j)).symm
  · intro i j
    have hxi := List.mem_filter.mp (hxmem i)
    rcases List.mem_append.mp (hzmem j) with hc | hv
    · obtain ⟨k, _, hk⟩ := List.mem_map.mp hc
      rw [← hk]
      exact (hfresh hxi.1 (stable13SmallSide M.model k)).symm
    · intro heq
      have g := (List.mem_filter.mp hv).2
      simp [heq, g] at hxi
  · intro i
    have hm : M.small i ∈ greenVertices :=
      List.mem_append_left _ (List.mem_map.mpr ⟨i, List.mem_finRange i, rfl⟩)
    obtain ⟨k, hk, heq⟩ := List.mem_iff_getElem.mp hm
    exact ⟨⟨k, by omega⟩, heq⟩

#print axioms stable13_two_stables

end RamseyC9
