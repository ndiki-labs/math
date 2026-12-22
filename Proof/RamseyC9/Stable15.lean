module
import all RamseyC9.Independence

namespace RamseyC9

/-- Choose distinct labels outside a given list of excluded indices. -/
theorem choose_indices (excluded : List (Fin n)) (h : s + excluded.length ≤ n) :
    ∃ vertices : Fin s → Fin n, Function.Injective vertices ∧ ∀ i, vertices i ∉ excluded := by
  let available := (List.finRange n).filter fun i => decide (i ∉ excluded)
  have hcover : List.finRange n ⊆ excluded ++ available := by
    intro i hi
    by_cases hm : i ∈ excluded
    · exact List.mem_append_left _ hm
    · exact List.mem_append_right _ (List.mem_filter.mpr ⟨hi, decide_eq_true hm⟩)
  have hlen := (List.nodup_finRange n).length_le_of_subset hcover
  simp only [List.length_finRange, List.length_append] at hlen
  have hnodup : available.Nodup := List.Pairwise.filter _ (List.nodup_finRange n)
  let chosen (i : Fin s) := available[i.val]'(by omega)
  exact ⟨chosen, fun _ _ he => Fin.ext (hnodup.eq_of_getElem_eq _ _ he), fun i =>
    of_decide_eq_true (List.mem_filter.mp (List.getElem_mem (by omega : i.val < available.length))).2⟩

private theorem injective_fin_cases (first : Fin n) (rest : Fin s → Fin n)
    (hinj : Function.Injective rest) (hfresh : ∀ i, rest i ≠ first) :
    Function.Injective (Fin.cases first rest) := by
  intro i j h
  induction i using Fin.cases with
  | zero =>
    induction j using Fin.cases with
    | zero => rfl
    | succ j => exact False.elim (hfresh j (by simpa using h.symm))
  | succ i =>
    induction j using Fin.cases with
    | zero => exact False.elim (hfresh i (by simpa using h))
    | succ j => exact congrArg Fin.succ (hinj (by simpa using h))

/-- Append a fresh vertex to a simple path. -/
def Graph.SimplePath.snoc {G : Graph n} {a b : Fin n} (path : G.SimplePath d a b)
    (finish : Fin n) (hnew : ∀ i, path.vertex i ≠ finish) (hedge : G.Adj b finish) :
    G.SimplePath (d + 1) a finish where
  vertex := Fin.lastCases finish path.vertex
  injective := injective_lastCases finish path.injective hnew
  first := by
    have he : (⟨0, Nat.succ_pos (d + 1)⟩ : Fin (d + 2)) =
        (⟨0, Nat.succ_pos d⟩ : Fin (d + 1)).castSucc := Fin.ext rfl
    rw [he, Fin.lastCases_castSucc, path.first]
  last := Fin.lastCases_last ..
  consecutive i := by
    induction i using Fin.lastCases with
    | last =>
      have hs : (Fin.last d).succ = Fin.last (d + 1) := Fin.ext rfl
      rw [hs, Fin.lastCases_last, Fin.lastCases_castSucc, path.last]
      exact hedge
    | cast i =>
      have hs : i.castSucc.succ = i.succ.castSucc := Fin.ext rfl
      rw [hs, Fin.lastCases_castSucc, Fin.lastCases_castSucc]
      exact path.consecutive i

/-- The alternating path lemma behind the three cuts in `answer-4`.
The construction uses only the two sides and allows one missing edge. -/
theorem Graph.seven_path_of_cut {G : Graph n}
    (A : Fin a → Fin n) (B : Fin b → Fin n) (ha : 5 ≤ a) (hb : 5 ≤ b)
    (hA : Function.Injective A) (hB : Function.Injective B) (hdisj : ∀ i j, A i ≠ B j)
    (exceptionA : Fin a) (exceptionB : Fin b)
    (hcross : ∀ i j, i ≠ exceptionA ∨ j ≠ exceptionB → G.Adj (A i) (B j))
    (i : Fin a) (j : Fin b) :
    ∃ path : G.SimplePath 7 (A i) (B j),
      ∀ k, (∃ l, path.vertex k = A l) ∨ (∃ r, path.vertex k = B r) := by
  obtain ⟨left, hl, heL⟩ := choose_indices (s := 3) [i, exceptionA]
    (show 3 + [i, exceptionA].length ≤ a from ha)
  obtain ⟨right, hr, heR⟩ := choose_indices (s := 3) [j, exceptionB]
    (show 3 + [j, exceptionB].length ≤ b from hb)
  have hlFresh (k) : left k ≠ i ∧ left k ≠ exceptionA := by simpa using heL k
  have hrFresh (k) : right k ≠ j ∧ right k ≠ exceptionB := by simpa using heR k
  let labels : Fin 4 → Fin a := Fin.cases i left
  have hlabels : Function.Injective labels :=
    injective_fin_cases i left hl (fun k => (hlFresh k).1)
  let path := G.alternatingPath (A ∘ labels) (B ∘ right)
    (fun _ _ h => hlabels (hA h)) (fun _ _ h => hr (hB h))
    (fun k l => hdisj (labels k) (right l))
    (fun k => hcross (labels k.castSucc) (right k) (Or.inr (hrFresh k).2))
    (fun k => G.symmetric (hcross (labels k.succ) (right k) (Or.inr (hrFresh k).2)))
  have hmem (k : Fin 7) :
      (∃ l, path.vertex k = A l) ∨ (∃ r, path.vertex k = B r) := by
    by_cases hk : k.val % 2 = 0
    · exact Or.inl ⟨labels ⟨k.val / 2, by omega⟩, by simp [path, Graph.alternatingPath, hk]⟩
    · exact Or.inr ⟨right ⟨k.val / 2, by omega⟩, by simp [path, Graph.alternatingPath, hk]⟩
  have hnew (k) : path.vertex k ≠ B j := by
    by_cases hk : k.val % 2 = 0
    · have hv : path.vertex k = A (labels ⟨k.val / 2, by omega⟩) := by
        simp [path, Graph.alternatingPath, hk]
      rw [hv]
      exact hdisj _ _
    · have hv : path.vertex k = B (right ⟨k.val / 2, by omega⟩) := by
        simp [path, Graph.alternatingPath, hk]
      rw [hv]
      exact fun he => (hrFresh _).1 (hB he)
  have hlast : labels (Fin.last 3) = left 2 := rfl
  have hedge : G.Adj ((A ∘ labels) (Fin.last 3)) (B j) := by
    simp only [Function.comp_apply, hlast]
    exact hcross _ _ (Or.inl (hlFresh 2).2)
  refine ⟨path.snoc (B j) hnew hedge, ?_⟩
  intro k
  induction k using Fin.lastCases with
  | last => exact Or.inr ⟨j, (path.snoc (B j) hnew hedge).last⟩
  | cast k => simpa only [Graph.SimplePath.snoc, Fin.lastCases_castSucc] using hmem k

/-- The same-side path check in `answer-4`. The three internal vertices
on the opposite side avoid the possible missing edge. -/
theorem Graph.six_path_of_cut {G : Graph n}
    (A : Fin a → Fin n) (B : Fin b → Fin n) (ha : 4 ≤ a) (hb : 4 ≤ b)
    (hA : Function.Injective A) (hB : Function.Injective B) (hdisj : ∀ i j, A i ≠ B j)
    (exceptionA : Fin a) (exceptionB : Fin b)
    (hcross : ∀ i j, i ≠ exceptionA ∨ j ≠ exceptionB → G.Adj (A i) (B j))
    (i j : Fin a) (hne : i ≠ j) :
    ∃ path : G.SimplePath 6 (A i) (A j),
      ∀ k, (∃ l, path.vertex k = A l) ∨ (∃ r, path.vertex k = B r) := by
  obtain ⟨left, hl, heL⟩ := choose_indices (s := 2) [i, j] (show 2 + [i, j].length ≤ a from ha)
  obtain ⟨right, hr, heR⟩ := choose_indices (s := 3) [exceptionB]
    (show 3 + [exceptionB].length ≤ b from hb)
  have hlFresh (k) : left k ≠ i ∧ left k ≠ j := by simpa using heL k
  have hrFresh (k) : right k ≠ exceptionB := by simpa using heR k
  let mid : Fin 3 → Fin a := Fin.cases i left
  have hm : Function.Injective mid := injective_fin_cases i left hl (fun k => (hlFresh k).1)
  have hmfresh : ∀ k, mid k ≠ j := by
    intro k
    induction k using Fin.cases with
    | zero => exact hne
    | succ k => exact (hlFresh k).2
  let labels : Fin 4 → Fin a := Fin.lastCases j mid
  have hlabels : Function.Injective labels := injective_lastCases j hm hmfresh
  let path := G.alternatingPath (A ∘ labels) (B ∘ right)
    (fun _ _ h => hlabels (hA h)) (fun _ _ h => hr (hB h))
    (fun k l => hdisj (labels k) (right l))
    (fun k => hcross (labels k.castSucc) (right k) (Or.inr (hrFresh k)))
    (fun k => G.symmetric (hcross (labels k.succ) (right k) (Or.inr (hrFresh k))))
  refine ⟨path, fun k => ?_⟩
  by_cases hk : k.val % 2 = 0
  · exact Or.inl ⟨labels ⟨k.val / 2, by omega⟩, by simp [path, Graph.alternatingPath, hk]⟩
  · exact Or.inr ⟨right ⟨k.val / 2, by omega⟩, by simp [path, Graph.alternatingPath, hk]⟩

/-- A fresh vertex touching both sides closes the cross path. -/
theorem Graph.not_both_sides_of_cut {G : Graph n} (havoid : ¬ G.ContainsC9)
    (A : Fin a → Fin n) (B : Fin b → Fin n) (ha : 5 ≤ a) (hb : 5 ≤ b)
    (hA : Function.Injective A) (hB : Function.Injective B) (hdisj : ∀ i j, A i ≠ B j)
    (x₀ : Fin a) (y₀ : Fin b)
    (hcross : ∀ i j, i ≠ x₀ ∨ j ≠ y₀ → G.Adj (A i) (B j))
    (v : Fin n) (hfA : ∀ i, A i ≠ v) (hfB : ∀ j, B j ≠ v) (i : Fin a) (j : Fin b) :
    ¬ (G.Adj v (A i) ∧ G.Adj v (B j)) := by
  rintro ⟨hi, hj⟩
  obtain ⟨path, hp⟩ := G.seven_path_of_cut A B ha hb hA hB hdisj x₀ y₀ hcross i j
  apply havoid
  refine G.containsC9_of_seven_path path v (fun k => ?_) hi (G.symmetric hj)
  rcases hp k with ⟨l, hl⟩ | ⟨r, hr⟩
  · rw [hl]; exact hfA l
  · rw [hr]; exact hfB r

/-- The same-side attachments used to make `X \ W` a blue clique in
`answer-4`. An edge between the exterior vertices would close a cycle. -/
theorem Graph.not_adj_of_two_neighbours_on_cut {G : Graph n} (havoid : ¬ G.ContainsC9)
    (A : Fin a → Fin n) (B : Fin b → Fin n) (ha : 4 ≤ a) (hb : 4 ≤ b)
    (hA : Function.Injective A) (hB : Function.Injective B) (hdisj : ∀ i j, A i ≠ B j)
    (x₀ : Fin a) (y₀ : Fin b)
    (hcross : ∀ i j, i ≠ x₀ ∨ j ≠ y₀ → G.Adj (A i) (B j))
    (u v : Fin n) (huA : ∀ i, A i ≠ u) (huB : ∀ j, B j ≠ u)
    (hvA : ∀ i, A i ≠ v) (hvB : ∀ j, B j ≠ v)
    (hu : 2 ≤ G.neighbourCountOn A u) (hv : 2 ≤ G.neighbourCountOn A v) : ¬ G.Adj u v := by
  intro hedge
  obtain ⟨i, hi, _⟩ := G.exists_neighbourOn_avoiding A u [] (by simp; omega)
  obtain ⟨j, hj, hji⟩ := G.exists_neighbourOn_avoiding A v [i] (by simp; omega)
  obtain ⟨path, hmem⟩ := G.six_path_of_cut A B ha hb hA hB hdisj x₀ y₀ hcross i j
    (fun heq => hji (List.mem_singleton.mpr heq.symm))
  have fresh {z : Fin n} (hzA : ∀ i, A i ≠ z) (hzB : ∀ j, B j ≠ z) (t) : path.vertex t ≠ z := by
    rcases hmem t with ⟨l, hl⟩ | ⟨r, hr⟩
    · rw [hl]; exact hzA l
    · rw [hr]; exact hzB r
  exact havoid (G.containsC9_of_six_path path (fresh huA huB) (fresh hvA hvB) hi
    (G.symmetric hj) (G.symmetric hedge))

/-- A completely joined clique of eight and an exterior vertex give a
9-cycle. This is used at orders 15 and 17 in the stability reduction. -/
theorem Graph.containsC9_of_eight_clique_attachment {G : Graph n}
    (A : Fin 8 → Fin n) (hA : Function.Injective A)
    (hclique : ∀ i j, i ≠ j → G.Adj (A i) (A j)) (v : Fin n)
    (hfresh : ∀ i, A i ≠ v) (hlinks : ∀ i, G.Adj v (A i)) : G.ContainsC9 := by
  obtain ⟨path, hmem⟩ := G.clique_paths A hA hclique 0 1 (by decide)
    (by decide : 0 < 7) (by decide : 7 < 8)
  exact G.containsC9_of_seven_path path v (fun i => by
    obtain ⟨j, hj⟩ := hmem i
    rw [hj]
    exact hfresh j) (hlinks 0) (G.symmetric (hlinks 1))

/-- A vertex outside an eight-clique cannot attach twice in a graph with no 9-cycle. -/
theorem Graph.clique8_attachment_at_most_one {G : Graph n} (havoid : ¬ G.ContainsC9)
    (A : Fin 8 → Fin n) (hA : Function.Injective A)
    (hclique : ∀ i j, i ≠ j → G.Adj (A i) (A j))
    (v : Fin n) (hfresh : ∀ i, A i ≠ v) (i j)
    (hi : G.Adj v (A i)) (hj : G.Adj v (A j)) : i = j := by
  by_cases hne : i = j
  · exact hne
  · obtain ⟨path, hmem⟩ := G.clique_paths A hA hclique i j hne
      (by decide : 0 < 7) (by decide : 7 < 8)
    exact False.elim (havoid (G.containsC9_of_seven_path path v (fun k => by
      obtain ⟨l, hl⟩ := hmem k
      rw [hl]
      exact hfresh l) hi (G.symmetric hj)))

abbrev TwoColouring (n : Nat) := Fin n → Fin n → Bool

def TwoColouring.MonochromaticC9 (paint : TwoColouring n) : Prop :=
  ∃ cycle : Fin 9 → Fin n, Function.Injective cycle ∧
    ∃ c : Bool, ∀ i, paint (cycle i) (cycle (next i)) = c

def TwoColouring.graph (paint : TwoColouring n)
    (hsym : ∀ u v, paint u v = paint v u) (c : Bool) : Graph n where
  Adj u v := u ≠ v ∧ paint u v = c
  symmetric := fun ⟨hne, hc⟩ => ⟨hne.symm, (hsym _ _).symm.trans hc⟩
  loopless := fun _ h => h.1 rfl

theorem TwoColouring.monochromatic_of_cycle (paint : TwoColouring n)
    (hsym : ∀ u v, paint u v = paint v u) (c : Bool)
    (h : (paint.graph hsym c).ContainsC9) : paint.MonochromaticC9 := by
  obtain ⟨cycle, hinj, hadj⟩ := h
  exact ⟨cycle, hinj, c, fun i => (hadj i).2⟩

/-- The two monochromatic cliques, complete opposite-colour cut and
exceptional vertex supplied by the two-colour stability theorem. -/
structure TwoCliqueSplit (paint : TwoColouring n) (a b : Nat) where
  colour : Bool
  left : Fin a → Fin n
  right : Fin b → Fin n
  left_injective : Function.Injective left
  right_injective : Function.Injective right
  disjoint : ∀ i j, left i ≠ right j
  outside : Fin n
  left_fresh : ∀ i, left i ≠ outside
  right_fresh : ∀ j, right j ≠ outside
  left_clique : ∀ i j, i ≠ j → paint (left i) (left j) = colour
  right_clique : ∀ i j, i ≠ j → paint (right i) (right j) = colour
  cross : ∀ i j, paint (left i) (right j) = !colour

/-- The order-17 instance of Nikiforov–Schelp's stability theorem
at beta (1/9), stated as an explicit proof obligation. -/
def StableSplit17 : Prop :=
  ∀ (paint : TwoColouring 17), (∀ u v, paint u v = paint v u) →
    ¬ paint.MonochromaticC9 → Nonempty (TwoCliqueSplit paint 8 8)

private theorem bool_eq_of_ne_opposite : ∀ a b : Bool, a ≠ !b → a = b := by decide

/-- The stability input at order 17 already suffices for the two-colour
Ramsey bound needed in `answer-4`. -/
theorem two_colour_ramsey17_of_stability (stability : StableSplit17) (paint : TwoColouring 17)
    (hsym : ∀ u v, paint u v = paint v u) : paint.MonochromaticC9 := by
  classical
  by_cases hcycle : paint.MonochromaticC9
  · exact hcycle
  · obtain ⟨S⟩ := stability paint hsym hcycle
    let C := paint.graph hsym S.colour
    let D := paint.graph hsym (!S.colour)
    have hcross (i j) : D.Adj (S.left i) (S.right j) := ⟨S.disjoint i j, S.cross i j⟩
    have cliqueL (i j) (hne : i ≠ j) : C.Adj (S.left i) (S.left j) :=
      ⟨fun he => hne (S.left_injective he), S.left_clique i j hne⟩
    have cliqueR (i j) (hne : i ≠ j) : C.Adj (S.right i) (S.right j) :=
      ⟨fun he => hne (S.right_injective he), S.right_clique i j hne⟩
    by_cases hL : ∃ i, D.Adj S.outside (S.left i)
    · obtain ⟨i, hi⟩ := hL
      by_cases hR : ∃ j, D.Adj S.outside (S.right j)
      · obtain ⟨j, hj⟩ := hR
        obtain ⟨path, hp⟩ := D.seven_path_of_cut S.left S.right (by decide) (by decide)
          S.left_injective S.right_injective S.disjoint 0 0 (fun i j _ => hcross i j) i j
        apply paint.monochromatic_of_cycle hsym (!S.colour)
        apply D.containsC9_of_seven_path path S.outside _ hi (D.symmetric hj)
        intro k
        rcases hp k with ⟨l, hl⟩ | ⟨r, hr⟩
        · rw [hl]; exact S.left_fresh l
        · rw [hr]; exact S.right_fresh r
      · apply paint.monochromatic_of_cycle hsym S.colour
        exact C.containsC9_of_eight_clique_attachment S.right S.right_injective cliqueR S.outside
          S.right_fresh fun j => ⟨(S.right_fresh j).symm,
            bool_eq_of_ne_opposite _ _ (fun he => hR ⟨j, (S.right_fresh j).symm, he⟩)⟩
    · apply paint.monochromatic_of_cycle hsym S.colour
      exact C.containsC9_of_eight_clique_attachment S.left S.left_injective cliqueL S.outside
        S.left_fresh fun i => ⟨(S.left_fresh i).symm,
          bool_eq_of_ne_opposite _ _ (fun he => hL ⟨i, (S.left_fresh i).symm, he⟩)⟩

/-- The two-colour stability input in `answer-4`, at beta (1/3). -/
def StableSplit15 : Prop :=
  ∀ (paint : TwoColouring 15), (∀ u v, paint u v = paint v u) →
    ¬ paint.MonochromaticC9 →
    Nonempty (TwoCliqueSplit paint 7 7) ∨ Nonempty (TwoCliqueSplit paint 6 8)

/-- The two-colour stability input in `answer-5), at beta (4/9). -/
def StableSplit14 : Prop :=
  ∀ (paint : TwoColouring 14), (∀ u v, paint u v = paint v u) →
    ¬ paint.MonochromaticC9 →
    Nonempty (TwoCliqueSplit paint 5 8) ∨ Nonempty (TwoCliqueSplit paint 6 7)

private theorem TwoCliqueSplit.outside_blue_to_right {paint : TwoColouring n}
    (S : TwoCliqueSplit paint a b) (hsym : ∀ u v, paint u v = paint v u)
    (havoid : ¬ paint.MonochromaticC9) (ha : 5 ≤ a) (hb : 5 ≤ b)
    (i : Fin a) (hi : paint S.outside (S.left i) = !S.colour) :
    ∀ j, paint S.outside (S.right j) = S.colour := by
  let D := paint.graph hsym (!S.colour)
  have hD : ¬ D.ContainsC9 := fun h => havoid (paint.monochromatic_of_cycle hsym (!S.colour) h)
  intro j
  apply bool_eq_of_ne_opposite
  intro hj
  exact D.not_both_sides_of_cut hD S.left S.right ha hb S.left_injective S.right_injective
    S.disjoint i j (fun u v _ => ⟨S.disjoint u v, S.cross u v⟩) S.outside S.left_fresh S.right_fresh
    i j ⟨⟨(S.left_fresh i).symm, hi⟩, ⟨(S.right_fresh j).symm, hj⟩⟩

private theorem TwoCliqueSplit.outside_blue_to_left {paint : TwoColouring n}
    (S : TwoCliqueSplit paint a 8) (hsym : ∀ u v, paint u v = paint v u)
    (havoid : ¬ paint.MonochromaticC9) (ha : 5 ≤ a) :
    ∀ i, paint S.outside (S.left i) = S.colour := by
  let C := paint.graph hsym S.colour
  have hC : ¬ C.ContainsC9 := fun h => havoid (paint.monochromatic_of_cycle hsym S.colour h)
  intro i
  apply bool_eq_of_ne_opposite
  intro hg
  apply hC (C.containsC9_of_eight_clique_attachment S.right S.right_injective
    (fun i j h => ⟨fun he => h (S.right_injective he), S.right_clique i j h⟩) S.outside S.right_fresh ?_)
  exact fun j => ⟨(S.right_fresh j).symm, S.outside_blue_to_right hsym havoid ha (by decide) i hg j⟩

private theorem opposite_profile : ∀ a b : Bool, decide (a = !b) = !decide (a = b) := by decide

/-- The initial branching at order 14 in `answer-5`. It identifies when
the exceptional vertex extends a clique and when its large blue
attachment will instead constrain the exterior profiles. -/
theorem stable14_first_split (stability : StableSplit14) (paint : TwoColouring 14)
    (hsym : ∀ u v, paint u v = paint v u) (havoid : ¬ paint.MonochromaticC9) :
    (∃ S : TwoCliqueSplit paint 5 8, ∀ i, paint S.outside (S.left i) = S.colour) ∨
    (∃ S : TwoCliqueSplit paint 6 7,
      4 ≤ (paint.graph hsym S.colour).neighbourCountOn S.left S.outside ∨
      (3 ≤ (paint.graph hsym (!S.colour)).neighbourCountOn S.left S.outside ∧
        ∀ j, paint S.outside (S.right j) = S.colour)) := by
  rcases stability paint hsym havoid with h | h
  · obtain ⟨S⟩ := h
    exact Or.inl ⟨S, S.outside_blue_to_left hsym havoid (by decide)⟩
  · obtain ⟨S⟩ := h
    right
    refine ⟨S, ?_⟩
    let B := paint.graph hsym S.colour
    let G := paint.graph hsym (!S.colour)
    by_cases hg : 3 ≤ G.neighbourCountOn S.left S.outside
    · obtain ⟨i, hi, _⟩ := G.exists_neighbourOn_avoiding S.left S.outside [] (by simp; omega)
      exact Or.inr ⟨hg, S.outside_blue_to_right hsym havoid (by decide) (by decide) i hi.2⟩
    left
    have hop : G.neighbourProfile S.left S.outside =
        fun i => !B.neighbourProfile S.left S.outside i := by
      funext i
      have hf : S.outside ≠ S.left i := (S.left_fresh i).symm
      simp only [G, B, Graph.neighbourProfile, TwoColouring.graph]
      have he (b : Bool) :
          decide (S.outside ≠ S.left i ∧ paint S.outside (S.left i) = b) =
            decide (paint S.outside (S.left i) = b) := by
        apply Bool.eq_iff_iff.mpr
        simp [hf]
      rw [he, he]
      exact opposite_profile _ _
    have hdegree : B.neighbourCountOn S.left S.outside + G.neighbourCountOn S.left S.outside = 6 := by
      simpa only [Graph.neighbourCountOn_eq_countP, hop, List.length_finRange, decide_not,
        Bool.decide_coe] using
        (List.length_eq_countP_add_countP (B.neighbourProfile S.left S.outside) (l := List.finRange 6)).symm
    change 4 ≤ B.neighbourCountOn S.left S.outside
    omega

/-- The two cliques retained from the stable of size 15 in `answer-4`. -/
structure Stable15Core (paint : Fin n → Fin n → α) where
  rightSize : Nat
  right_cases : rightSize = 7 ∨ rightSize = 8
  colour : α
  crossColour : α
  left : Fin 7 → Fin n
  right : Fin rightSize → Fin n
  left_inj : Function.Injective left
  right_inj : Function.Injective right
  disjoint : ∀ i j, left i ≠ right j
  left_clique : ∀ i j, i ≠ j → paint (left i) (left j) = colour
  right_clique : ∀ i j, i ≠ j → paint (right i) (right j) = colour
  leftException : Fin 7
  rightException : Fin rightSize
  cross : ∀ i j, i ≠ leftException ∨ j ≠ rightException → paint (left i) (right j) = crossColour

/-- Pass from stability at order 15 to the two usable cuts of `answer-4`.
In the 6-by-8 case the exceptional vertex completes the seven-clique. -/
theorem stable15_core_of_stability (stability : StableSplit15) (paint : TwoColouring 15)
    (hsym : ∀ u v, paint u v = paint v u) (havoid : ¬ paint.MonochromaticC9) :
    ∃ core : Stable15Core paint, core.crossColour = !core.colour := by
  classical
  rcases stability paint hsym havoid with h | h
  · obtain ⟨S⟩ := h
    exact ⟨⟨7, Or.inl rfl, S.colour, !S.colour, S.left, S.right, S.left_injective, S.right_injective,
      S.disjoint, S.left_clique, S.right_clique, 0, 0, fun i j _ => S.cross i j⟩, rfl⟩
  · obtain ⟨S⟩ := h
    let C := paint.graph hsym S.colour
    have hC : ¬ C.ContainsC9 := fun h => havoid (paint.monochromatic_of_cycle hsym S.colour h)
    have clR (i j) (hne : i ≠ j) : C.Adj (S.right i) (S.right j) :=
      ⟨fun he => hne (S.right_injective he), S.right_clique i j hne⟩
    have leftBlue := S.outside_blue_to_left hsym havoid (by decide)
    have uniqueBlue (i j) (hi : C.Adj S.outside (S.right i)) (hj : C.Adj S.outside (S.right j)) :
        i = j := C.clique8_attachment_at_most_one hC S.right S.right_injective clR S.outside S.right_fresh i j hi hj
    have exception : ∃ k, ∀ j, j ≠ k → paint S.outside (S.right j) = !S.colour := by
      by_cases h : ∃ k, C.Adj S.outside (S.right k)
      · obtain ⟨k, hk⟩ := h
        exact ⟨k, fun j hj => bool_eq_of_ne_opposite _ _ (fun he =>
          hj (uniqueBlue j k ⟨(S.right_fresh j).symm, by simpa using he⟩ hk))⟩
      · exact ⟨0, fun j _ => bool_eq_of_ne_opposite _ _ (fun he =>
          h ⟨j, (S.right_fresh j).symm, by simpa using he⟩)⟩
    obtain ⟨k, hk⟩ := exception
    let left : Fin 7 → Fin 15 := Fin.lastCases S.outside S.left
    refine ⟨⟨8, Or.inr rfl, S.colour, !S.colour, left, S.right,
      injective_lastCases S.outside S.left_injective S.left_fresh, S.right_injective, ?_,
      ?_, S.right_clique, Fin.last 6, k, ?_⟩, rfl⟩
    · intro i j
      induction i using Fin.lastCases with
      | last =>
        change left (Fin.last 6) ≠ S.right j
        rw [show left (Fin.last 6) = S.outside from Fin.lastCases_last ..]
        exact (S.right_fresh j).symm
      | cast i => simpa only [left, Fin.lastCases_castSucc] using S.disjoint i j
    · intro i j hij
      induction i using Fin.lastCases with
      | last =>
        induction j using Fin.lastCases with
        | last => exact False.elim (hij rfl)
        | cast j =>
          rw [show left (Fin.last 6) = S.outside from Fin.lastCases_last ..]
          simpa only [left, Fin.lastCases_castSucc] using leftBlue j
      | cast i =>
        induction j using Fin.lastCases with
        | last =>
          rw [show left (Fin.last 6) = S.outside from Fin.lastCases_last .., hsym]
          simpa only [left, Fin.lastCases_castSucc] using leftBlue i
        | cast j =>
          simpa only [left, Fin.lastCases_castSucc] using S.left_clique i j (fun h => hij (congrArg Fin.castSucc h))
    · intro i j h
      induction i using Fin.lastCases with
      | last =>
        rw [show left (Fin.last 6) = S.outside from Fin.lastCases_last ..]
        exact hk j (h.resolve_left (fun hh => hh rfl))
      | cast i => simpa only [left, Fin.lastCases_castSucc] using S.cross i j

private theorem other_colours : ∀ r : Fin 3, ∃ a b : Fin 3, a ≠ r ∧ b ≠ r ∧ a ≠ b := by decide

private theorem third_colour : ∀ r a b t : Fin 3,
    a ≠ r → b ≠ r → a ≠ b → t ≠ r → t ≠ a → t = b := by decide

private theorem different_opposite : ∀ a : Bool, a ≠ !a := by decide

/-- The two-colour restriction of a colouring to a stable in the
third colour, with the original vertices and colours retained. -/
structure StableTwoColouring (colour : EdgeColouring n) (red : Fin 3) (order : Nat) where
  vertices : Fin order → Fin n
  injective : Function.Injective vertices
  paint : TwoColouring order
  colours : Bool → Fin 3
  colours_injective : Function.Injective colours
  not_red : ∀ c, colours c ≠ red
  edge : ∀ i j, i ≠ j → colour (vertices i) (vertices j) = colours (paint i j)
  symmetric : ∀ i j, paint i j = paint j i
  no_cycle : ¬ paint.MonochromaticC9

theorem stable_two_colouring_on (colour : EdgeColouring n)
    (hsym : ∀ u v, colour u v = colour v u) (havoid : ¬ MonochromaticC9 colour)
    (red : Fin 3) (stable : Fin order → Fin n) (hS : Function.Injective stable)
    (hs : ∀ i j, ¬ (colourGraph colour hsym red).Adj (stable i) (stable j)) :
    ∃ T : StableTwoColouring colour red order, T.vertices = stable := by
  obtain ⟨blue, green, hb, hg, hbg⟩ := other_colours red
  let paint (u v : Fin order) := decide (colour (stable u) (stable v) = blue)
  let selected (c : Bool) := if c then blue else green
  have hselected : Function.Injective selected := by
    intro c d he
    cases c <;> cases d
    · rfl
    · exact False.elim (hbg (by simpa [selected] using he.symm))
    · exact False.elim (hbg (by simpa [selected] using he))
    · rfl
  have hnotRed (c : Bool) : selected c ≠ red := by
    cases c <;> simp [selected, hb, hg]
  have mapEdge (i j : Fin order) (hne : i ≠ j) :
      colour (stable i) (stable j) = selected (paint i j) := by
    by_cases h : colour (stable i) (stable j) = blue
    · simp [paint, selected, h]
    · have hr : colour (stable i) (stable j) ≠ red := fun h =>
        hs i j ⟨fun he => hne (hS he), h⟩
      simpa [paint, selected, h] using third_colour red blue green _ hb hg hbg hr h
  have hno : ¬ TwoColouring.MonochromaticC9 paint := by
    rintro ⟨p, hinj, c, hcol⟩
    apply havoid
    refine ⟨stable ∘ p, fun _ _ h => hinj (hS h), selected c, fun i => ?_⟩
    have different : ∀ i : Fin 9, i ≠ next i := by decide
    exact (mapEdge _ _ (fun h => different i (hinj h))).trans (congrArg selected (hcol i))
  exact ⟨⟨stable, hS, paint, selected, hselected, hnotRed, mapEdge,
    fun u v => by simp [paint, hsym], hno⟩, rfl⟩

theorem stable_two_colouring (colour : EdgeColouring n)
    (hsym : ∀ u v, colour u v = colour v u) (havoid : ¬ MonochromaticC9 colour)
    (red : Fin 3) (hstable : (colourGraph colour hsym red).HasIndependentSet order) :
    Nonempty (StableTwoColouring colour red order) := by
  obtain ⟨stable, hS, hs⟩ := hstable
  obtain ⟨T, _⟩ := stable_two_colouring_on colour hsym havoid red stable hS hs
  exact ⟨T⟩

/-- The usable cut in an arbitrary 3-colouring with a red stable of size
15, under the two-colour stability input used in `answer-4`. -/
theorem stable15_core_in_colouring (stability : StableSplit15) (colour : EdgeColouring n)
    (hsym : ∀ u v, colour u v = colour v u) (havoid : ¬ MonochromaticC9 colour)
    (red : Fin 3) (hstable : (colourGraph colour hsym red).HasIndependentSet 15) :
    ∃ C : Stable15Core colour, C.colour ≠ red ∧ C.crossColour ≠ red ∧ C.colour ≠ C.crossColour := by
  obtain ⟨T⟩ := stable_two_colouring colour hsym havoid red hstable
  obtain ⟨C, hc⟩ := stable15_core_of_stability stability T.paint T.symmetric T.no_cycle
  refine ⟨⟨C.rightSize, C.right_cases, T.colours C.colour, T.colours C.crossColour,
    T.vertices ∘ C.left, T.vertices ∘ C.right, fun _ _ h => C.left_inj (T.injective h),
    fun _ _ h => C.right_inj (T.injective h), fun i j h => C.disjoint i j (T.injective h),
    ?_, ?_, C.leftException, C.rightException, ?_⟩,
    T.not_red _, T.not_red _, fun h => different_opposite C.colour ((T.colours_injective h).trans hc)⟩
  · intro i j h
    exact (T.edge _ _ (fun he => h (C.left_inj he))).trans (congrArg T.colours (C.left_clique i j h))
  · intro i j h
    exact (T.edge _ _ (fun he => h (C.right_inj he))).trans (congrArg T.colours (C.right_clique i j h))
  · intro i j h
    exact (T.edge _ _ (C.disjoint i j)).trans (congrArg T.colours (C.cross i j h))

/-- The auxiliary exclusion on 17 vertices used in `answer-4`, with the
single explicit stability input shared with the order-15 reduction. -/
theorem no_independent_seventeen_of_stability (stability : StableSplit17)
    (colour : EdgeColouring n) (hsym : ∀ u v, colour u v = colour v u)
    (havoid : ¬ MonochromaticC9 colour) (c : Fin 3) :
    ¬ (colourGraph colour hsym c).HasIndependentSet 17 :=
  no_independent_seventeen_of_two_colour_ramsey colour hsym havoid c
    (two_colour_ramsey17_of_stability stability)

#print axioms stable15_core_in_colouring
#print axioms stable14_first_split
#print axioms stable15_core_of_stability
#print axioms Graph.seven_path_of_cut
#print axioms Graph.six_path_of_cut
#print axioms Graph.not_adj_of_two_neighbours_on_cut
#print axioms two_colour_ramsey17_of_stability

end RamseyC9
