module
import all RamseyC9.LowerBound
import all RamseyC9.StableExterior
import all RamseyC9.Stable13Models

namespace RamseyC9

/-- A copy of an exact answer-6 model in a two-colouring. -/
def TwoColouring.HasStable13Model (paint : TwoColouring n) : Prop :=
  ∃ (model : Fin 7) (primary : Bool) (vertices : Fin 13 → Fin n),
    Function.Injective vertices ∧ ∀ i j, i ≠ j →
      paint (vertices i) (vertices j) = if stable13PrimaryEdge model i j then primary else !primary

private def splitSide (x : Fin 13) : Nat := if x.val < 6 then 0 else 1

/-- Disjoint blue cliques of orders six and seven, with every cross edge green. -/
def splitSixSeven : TwoColouring 13 := fun u v => decide (splitSide u = splitSide v)

theorem splitSixSeven_symmetric (u v : Fin 13) : splitSixSeven u v = splitSixSeven v u := by
  simp only [splitSixSeven, eq_comm (a := splitSide u) (b := splitSide v)]

private theorem sideBound : ∀ x : Fin 13, splitSide x ≤ 1 := by decide

private theorem sideCount : ∀ x : Fin 13,
    ((List.finRange 13).filter fun u => decide (splitSide u = splitSide x)).length ≤ 7 := by decide

private theorem same_side_lists_have_at_most_seven {m : Nat} (f : Fin m → Fin 13)
    (hf : Function.Injective f) (hs : ∀ i, splitSide (f i) = splitSide x) : m ≤ 7 := by
  let L := (List.finRange m).map f
  have hn : L.Nodup := List.pairwise_map.mpr
    ((List.nodup_finRange m).imp (fun he h => he (hf h)))
  have hsub : L ⊆ (List.finRange 13).filter (fun u => decide (splitSide u = splitSide x)) := by
    intro u hu
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp hu
    exact List.mem_filter.mpr ⟨List.mem_finRange _, decide_eq_true (hs i)⟩
  have hlength := hn.length_le_of_subset hsub
  exact Nat.le_trans (by simpa only [L, List.length_map, List.length_finRange] using hlength) (sideCount x)

private def inLowerBound (i : Fin 13) : Fin 32 :=
  ⟨if i.val < 6 then i.val else i.val + 2, by split <;> omega⟩

theorem splitSixSeven_avoids_c9 : ¬ splitSixSeven.MonochromaticC9 := by
  rintro ⟨v, hv, c, hc⟩
  have inj : ∀ i j : Fin 13, inLowerBound i = inLowerBound j → i = j := by decide
  have colours : ∀ (i j : Fin 13),
      colouring32 (inLowerBound i) (inLowerBound j) = if splitSixSeven i j then 0 else 1 := by decide
  apply colouring32_avoids_c9
  refine ⟨inLowerBound ∘ v, fun i j he => hv (inj _ _ he), if c then 0 else 1, ?_⟩
  intro i
  exact (colours _ _).trans (congrArg (fun b : Bool => if b then (0 : Fin 3) else 1) (hc i))

private theorem modelTriangle : ∀ m : Fin 7,
    stable13PrimaryEdge m 1 2 = true ∧ stable13PrimaryEdge m 2 3 = true ∧
      stable13PrimaryEdge m 3 1 = true := by decide

private def modelFan (m : Fin 7) (i : Fin 8) : Fin 13 :=
  if m.val < 6 then ⟨5 + i.val, by omega⟩
  else if i = 0 then 0 else if i = 7 then 1 else ⟨5 + i.val, by omega⟩

private theorem modelFanInj : ∀ (m : Fin 7) (i j : Fin 8), modelFan m i = modelFan m j → i = j := by
  decide

private theorem modelFanEdges : ∀ (m : Fin 7) (i : Fin 8), i ≠ 0 →
    stable13PrimaryEdge m (modelFan m i) (modelFan m 0) = true := by decide

theorem splitSixSeven_has_no_stable13_model : ¬ splitSixSeven.HasStable13Model := by
  rintro ⟨m, c, vertices, hv, hcolour⟩
  cases c
  · have t₁ := hcolour 1 2 (by decide)
    have t₂ := hcolour 2 3 (by decide)
    have t₃ := hcolour 3 1 (by decide)
    rw [ite_eq_left (modelTriangle m).1] at t₁
    rw [ite_eq_left (modelTriangle m).2.1] at t₂
    rw [ite_eq_left (modelTriangle m).2.2] at t₃
    have h₁ : splitSide (vertices 1) ≠ splitSide (vertices 2) := by simpa [splitSixSeven] using t₁
    have h₂ : splitSide (vertices 2) ≠ splitSide (vertices 3) := by simpa [splitSixSeven] using t₂
    have h₃ : splitSide (vertices 3) ≠ splitSide (vertices 1) := by simpa [splitSixSeven] using t₃
    have a := sideBound (vertices 1)
    have b := sideBound (vertices 2)
    have c := sideBound (vertices 3)
    omega
  · let f := vertices ∘ modelFan m
    have same (i : Fin 8) : splitSide (f i) = splitSide (f 0) := by
      by_cases hi : i = 0
      · rw [hi]
      have h := hcolour _ _ (fun he => hi (modelFanInj m i 0 he))
      rw [ite_eq_left (modelFanEdges m i hi)] at h
      simpa [splitSixSeven, f] using h
    have h := same_side_lists_have_at_most_seven f (fun i j h => modelFanInj m i j (hv h)) same
    omega

/-- A valid conditional part of the extension argument. Any C9-free
two-colouring containing one of the seven exact models has order at
most sixteen. The model forces all exterior vertices into the same
blue clique together with the retained five-side. -/
theorem order_le_sixteen_of_stable13_model (paint : TwoColouring n)
    (hsym : ∀ i j, paint i j = paint j i) (havoid : ¬ paint.MonochromaticC9)
    (hmodel : paint.HasStable13Model) : n ≤ 16 := by
  classical
  obtain ⟨m, c, vertices, hv, hcolour⟩ := hmodel
  let A := vertices ∘ stable13SmallSide m
  let D := vertices ∘ stable13LargeSide
  let B := paint.graph hsym c
  let G := paint.graph hsym (!c)
  have hB : ¬ B.ContainsC9 := fun h => havoid (paint.monochromatic_of_cycle hsym c h)
  have hG : ¬ G.ContainsC9 := fun h => havoid (paint.monochromatic_of_cycle hsym (!c) h)
  have colours (u v : Fin n) (huv : u ≠ v) : B.Adj u v ∨ G.Adj u v := by
    have eq : ∀ a b : Bool, a = b ∨ a = !b := by decide
    exact (eq (paint u v) c).elim (fun h => Or.inl ⟨huv, h⟩) (fun h => Or.inr ⟨huv, h⟩)
  have greenModel : ∀ (m : Fin 7) (i j : Fin 13),
      stable13CrossEdge m i j = true → i ≠ j ∧ stable13PrimaryEdge m i j = false := by decide +kernel
  have blueModel : ∀ (m : Fin 7) (i j : Fin 13), stable13PrimaryEdge m i j = true → i ≠ j := by decide +kernel
  have hb (i j) (h : stable13PrimaryEdge m i j = true) : B.Adj (vertices i) (vertices j) :=
    ⟨fun e => blueModel m i j h (hv e), (hcolour i j (blueModel m i j h)).trans (by simp [h])⟩
  have hg (i j) (h : stable13CrossEdge m i j = true) : G.Adj (vertices i) (vertices j) :=
    ⟨fun e => (greenModel m i j h).1 (hv e), (hcolour i j (greenModel m i j h).1).trans
      (by simp [(greenModel m i j h).2])⟩
  have blueLimit {u : Fin n} (fresh : ∀ i, vertices i ≠ u) (i j : Fin 7)
      (hi : B.Adj u (D i)) (hj : B.Adj u (D j)) : i = j :=
    stable13_primary_attachments hB m vertices hv hb u fresh i j hi hj
  have greenD {u : Fin n} (fresh : ∀ i, vertices i ≠ u) (excluded : Fin 7) :
      ∃ i, i ≠ excluded ∧ G.Adj u (D i) := by
    obtain ⟨pick, hp, ho⟩ := choose_indices (s := 2) [excluded] (by simp)
    by_cases h₀ : G.Adj u (D (pick 0))
    · exact ⟨pick 0, fun he => ho 0 (List.mem_singleton.mpr he), h₀⟩
    by_cases h₁ : G.Adj u (D (pick 1))
    · exact ⟨pick 1, fun he => ho 1 (List.mem_singleton.mpr he), h₁⟩
    have p₀ := (colours u (D (pick 0)) (fresh _).symm).resolve_right h₀
    have p₁ := (colours u (D (pick 1)) (fresh _).symm).resolve_right h₁
    exact False.elim ((by decide : (0 : Fin 2) ≠ 1) (hp (blueLimit fresh _ _ p₀ p₁)))
  have blueA {u : Fin n} (fresh : ∀ i, vertices i ≠ u) (i : Fin 5) : B.Adj u (A i) := by
    apply (colours u (A i) (fresh _).symm).resolve_right
    intro he
    obtain ⟨j, _, hj⟩ := greenD fresh 0
    obtain ⟨path, hmem⟩ := (stable13_cross_paths m vertices hv hg).1 i j
    exact hG (G.containsC9_of_seven_path path u
      (fun k => by obtain ⟨l, hl⟩ := hmem k; rw [hl]; exact fresh l) he (G.symmetric hj))
  have blueBetween {u v : Fin n} (fu : ∀ i, vertices i ≠ u) (fv : ∀ i, vertices i ≠ v)
      (hne : u ≠ v) : B.Adj u v := by
    apply (colours u v hne).resolve_right
    intro he
    obtain ⟨i, _, hi⟩ := greenD fu 0
    obtain ⟨j, hj', hj⟩ := greenD fv i
    obtain ⟨path, hmem⟩ := (stable13_cross_paths m vertices hv hg).2 i j (fun e => hj' e.symm)
    have f' {w : Fin n} (fw : ∀ i, vertices i ≠ w) (k : Fin 7) : path.vertex k ≠ w := by
      obtain ⟨l, hl⟩ := hmem k
      rw [hl]
      exact fw l
    exact hG (G.containsC9_of_six_path path (f' fu) (f' fv) hi (G.symmetric hj) (G.symmetric he))
  have ainj : Function.Injective A := by
    intro i j hij
    have h := congrArg Fin.val (hv hij)
    change i.val + (if m.val < 6 then 0 else 1) = j.val + (if m.val < 6 then 0 else 1) at h
    exact Fin.ext (by omega)
  have acl (i j : Fin 5) (hne : i ≠ j) : B.Adj (A i) (A j) :=
    hb _ _ ((by decide +kernel : ∀ (m : Fin 7) (i j : Fin 5), i ≠ j →
      stable13PrimaryEdge m (stable13SmallSide m i) (stable13SmallSide m j) = true) m i j hne)
  let outside := (List.finRange n).filter fun v => decide (∀ i, vertices i ≠ v)
  let modelVertices := (List.finRange 13).map vertices
  let smallSide := (List.finRange 5).map A
  have outFresh {u} (hu : u ∈ outside) : ∀ i, vertices i ≠ u :=
    of_decide_eq_true (List.mem_filter.mp hu).2
  have cover : List.finRange n ⊆ modelVertices ++ outside := by
    intro u hu
    by_cases h : ∃ i, vertices i = u
    · obtain ⟨i, hi⟩ := h
      exact List.mem_append_left _ (List.mem_map.mpr ⟨i, List.mem_finRange i, hi⟩)
    · exact List.mem_append_right _ (List.mem_filter.mpr ⟨hu, decide_eq_true (fun i hi => h ⟨i, hi⟩)⟩)
  have count := (List.nodup_finRange n).length_le_of_subset cover
  simp only [modelVertices, List.length_append, List.length_map, List.length_finRange] at count
  by_cases h : n ≤ 16
  · exact h
  have length9 : 9 ≤ (smallSide ++ outside).length := by
    simp only [smallSide, List.length_append, List.length_map, List.length_finRange]
    omega
  have nodup : (smallSide ++ outside).Nodup := by
    refine List.nodup_append.mpr ⟨List.pairwise_map.mpr
      ((List.nodup_finRange 5).imp (fun he e => he (ainj e))),
      List.Pairwise.filter _ (List.nodup_finRange n), ?_⟩
    intro u hu v hv' he
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp hu
    exact outFresh hv' _ he
  apply False.elim
  apply hB
  refine B.containsC9_of_clique_list (smallSide ++ outside) nodup length9 (fun u hu v hv' he => ?_)
  rcases List.mem_append.mp hu with hu | hu <;> rcases List.mem_append.mp hv' with hv' | hv'
  · obtain ⟨i, _, rfl⟩ := List.mem_map.mp hu
    obtain ⟨j, _, rfl⟩ := List.mem_map.mp hv'
    exact acl i j (fun h => he (congrArg A h))
  · obtain ⟨i, _, rfl⟩ := List.mem_map.mp hu
    exact B.symmetric (blueA (outFresh hv') i)
  · obtain ⟨i, _, rfl⟩ := List.mem_map.mp hv'
    exact blueA (outFresh hu) i
  · exact blueBetween (outFresh hu) (outFresh hv') he

#print axioms splitSixSeven_avoids_c9
#print axioms splitSixSeven_has_no_stable13_model
#print axioms order_le_sixteen_of_stable13_model

end RamseyC9
