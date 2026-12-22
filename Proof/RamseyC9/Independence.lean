module
import all RamseyC9.DensityReduction
import all RamseyC9.Paths

namespace RamseyC9

private def profileSize (p : Fin n → Bool) : Nat := (List.finRange n).countP p

private theorem profileSize_le (p : Fin n → Bool) : profileSize p ≤ n := by
  simpa [profileSize] using
    (List.countP_le_length (l := List.finRange n) (p := p))

private theorem profileSize_complement (p : Fin n → Bool) :
    profileSize p + profileSize (fun i => !p i) = n := by
  simpa [profileSize] using (List.length_eq_countP_add_countP p (l := List.finRange n)).symm

private theorem countP_inter_union (xs : List α) (p q : α → Bool) :
    xs.countP p + xs.countP q =
      xs.countP (fun x => p x && q x) + xs.countP (fun x => p x || q x) := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    cases hp : p x <;> cases hq : q x <;>
      simp [hp, hq] <;> omega

private theorem profileSize_inter_union (p q : Fin n → Bool) :
    profileSize p + profileSize q =
      profileSize (fun x => p x && q x) + profileSize (fun x => p x || q x) :=
  countP_inter_union _ p q

private theorem profileSize_inter_zero {p q : Fin n → Bool}
    (h : ∀ x, (p x && q x) = false) : profileSize (fun x => p x && q x) = 0 := by
  rw [show (fun x => p x && q x) = fun _ => false from funext h]
  simp [profileSize]

private theorem opposite_profiles_disjoint {p q : Fin 7 → Bool}
    (hp : 5 ≤ profileSize p) (hq : 5 ≤ profileSize q)
    (hi : profileSize (fun x => p x && q x) ≤ 3) :
    profileSize (fun x => !p x) = 2 ∧ profileSize (fun x => !q x) = 2 ∧
      ∀ x, (!p x && !q x) = false := by
  have hu := profileSize_le (fun x => p x || q x)
  have hsum := profileSize_inter_union p q
  have hp' := profileSize_complement p
  have hq' := profileSize_complement q
  have hfull : profileSize (fun x => p x || q x) = 7 := by omega
  have hall : ∀ x, (p x || q x) = true := by
    have h := List.countP_eq_length.mp
      (show (List.finRange 7).countP (fun x => p x || q x) = (List.finRange 7).length by
        simpa [profileSize] using hfull)
    exact fun x => h x (List.mem_finRange x)
  refine ⟨by omega, by omega, fun x => ?_⟩
  have h := hall x
  cases hpv : p x <;> cases hqv : q x <;> simp_all

private theorem intersection_at_least_three {p q : Fin 7 → Bool}
    (hp : 5 ≤ profileSize p) (hq : 5 ≤ profileSize q) :
    3 ≤ profileSize (fun x => p x && q x) := by
  have hu := profileSize_le (fun x => p x || q x)
  have hsum := profileSize_inter_union p q
  omega

private theorem four_disjoint_pairs_impossible (f : Fin 4 → Fin 7 → Bool)
    (hs : ∀ i, profileSize (f i) = 2)
    (h : ∀ i j, i ≠ j → ∀ x, (f i x && f j x) = false) : False := by
  let a := f 0
  let b := f 1
  let c := f 2
  let d := f 3
  let ab := fun x => a x || b x
  let cd := fun x => c x || d x
  have hab := profileSize_inter_union a b
  have hcd := profileSize_inter_union c d
  have hall := profileSize_inter_union ab cd
  have hzeroab := profileSize_inter_zero (h 0 1 (by decide))
  have hzerocd := profileSize_inter_zero (h 2 3 (by decide))
  have hzero : profileSize (fun x => ab x && cd x) = 0 := by
    apply profileSize_inter_zero
    intro x
    have h02 := h 0 2 (by decide) x
    have h03 := h 0 3 (by decide) x
    have h12 := h 1 2 (by decide) x
    have h13 := h 1 3 (by decide) x
    have split : ∀ (w x y z : Bool),
        (w && y) = false → (w && z) = false → (x && y) = false → (x && z) = false →
          ((w || x) && (y || z)) = false := by decide
    exact split _ _ _ _ h02 h03 h12 h13
  have ha : profileSize a = 2 := hs 0
  have hb : profileSize b = 2 := hs 1
  have hc : profileSize c = 2 := hs 2
  have hd : profileSize d = 2 := hs 3
  have hu := profileSize_le (fun x => ab x || cd x)
  change profileSize (fun x => a x && b x) = 0 at hzeroab
  change profileSize (fun x => c x && d x) = 0 at hzerocd
  have hab' : profileSize ab = 4 := by
    change profileSize (fun x => a x || b x) = 4
    omega
  have hcd' : profileSize cd = 4 := by
    change profileSize (fun x => c x || d x) = 4
    omega
  change profileSize ab + profileSize cd =
    profileSize (fun x => ab x && cd x) + profileSize (fun x => ab x || cd x) at hall
  omega

/-- The four-neighbourhood test in `answer-33`. Four profiles of size at
least five in a set of size seven have a pair sharing at least four neighbours. -/
private theorem four_neighbourhoods (f : Fin 4 → Fin 7 → Bool)
    (hs : ∀ i, 5 ≤ profileSize (f i)) :
    ∃ i j, i ≠ j ∧ 4 ≤ profileSize (fun x => f i x && f j x) := by
  classical
  by_cases hx : ∃ i j, i ≠ j ∧ 4 ≤ profileSize (fun x => f i x && f j x)
  · exact hx
  · exfalso
    have hbad (i j) (hne : i ≠ j) :
        profileSize (fun x => !f i x) = 2 ∧ profileSize (fun x => !f j x) = 2 ∧
          ∀ x, (!f i x && !f j x) = false := by
      apply opposite_profiles_disjoint (hs i) (hs j)
      have hnot : ¬ 4 ≤ profileSize (fun x => f i x && f j x) :=
        fun h => hx ⟨i, j, hne, h⟩
      omega
    apply four_disjoint_pairs_impossible (fun i x => !f i x)
    · intro i
      by_cases hi : i = 0
      · subst i
        exact (hbad 0 1 (by decide)).1
      · exact (hbad i 0 hi).1
    · exact fun i j hij => (hbad i j hij).2.2

private theorem exists_fresh_of_profileSize (p : Fin n → Bool) (used : List (Fin n))
    (hcount : used.length < profileSize p) : ∃ x, p x = true ∧ x ∉ used := by
  classical
  by_cases hexists : ∃ x, p x = true ∧ x ∉ used
  · exact hexists
  · have hsubset : (List.finRange n).filter p ⊆ used := by
      intro x hx
      have hp := (List.mem_filter.mp hx).2
      exact Classical.byContradiction fun hnot => hexists ⟨x, hp, hnot⟩
    have hnodup : ((List.finRange n).filter p).Nodup :=
      List.Pairwise.filter p (List.nodup_finRange n)
    have hlength := hnodup.length_le_of_subset hsubset
    rw [← List.countP_eq_length_filter] at hlength
    exact False.elim (Nat.not_lt_of_ge hlength hcount)

/-- Greedy representatives for profiles ordered so that the (i)-th
profile has at least (i+1) choices. -/
private theorem profile_representatives (profiles : Fin k → Fin n → Bool)
    (hsize : ∀ i, i.val < profileSize (profiles i)) :
    ∃ chosen : Fin k → Fin n, Function.Injective chosen ∧
      ∀ i, profiles i (chosen i) = true := by
  induction k with
  | zero =>
    exact ⟨Fin.elim0, fun i => Fin.elim0 i, fun i => Fin.elim0 i⟩
  | succ k ih =>
    obtain ⟨chosen, hinj, hchosen⟩ := ih (profiles ∘ Fin.castSucc) fun i => hsize i.castSucc
    obtain ⟨x, hx, hfresh⟩ := exists_fresh_of_profileSize (profiles (Fin.last k))
      ((List.finRange k).map chosen) (by simpa using hsize (Fin.last k))
    refine ⟨Fin.lastCases x chosen, injective_lastCases x hinj (fun i hi =>
      hfresh (List.mem_map.mpr ⟨i, List.mem_finRange i, hi⟩)), ?_⟩
    intro i
    induction i using Fin.lastCases with
    | last => simpa using hx
    | cast i => simpa using hchosen i

private theorem four_representatives (profiles : Fin 4 → Fin n → Bool)
    (hthree : ∀ i, 3 ≤ profileSize (profiles i))
    (big : Fin 4) (hfour : 4 ≤ profileSize (profiles big)) :
    ∃ chosen : Fin 4 → Fin n, Function.Injective chosen ∧
      ∀ i, profiles i (chosen i) = true := by
  let swap (i : Fin 4) := if i = 3 then big else if i = big then 3 else i
  have hswap (i : Fin 4) : swap (swap i) = i := by
    by_cases hbig : big = 3
    · by_cases hi : i = 3 <;> simp [swap, hbig, hi]
    · by_cases hi₃ : i = 3
      · subst i
        simp [swap, hbig]
      · by_cases hibig : i = big
        · subst i
          simp [swap, hbig]
        · simp [swap, hi₃, hibig]
  obtain ⟨ordered, hinj, hordered⟩ := profile_representatives (profiles ∘ swap) (by
    intro i
    by_cases hi : i = 3
    · subst i
      have hlt : (3 : Fin 4).val < profileSize (profiles big) := by
        change 3 < profileSize (profiles big)
        omega
      simpa [swap] using hlt
    · have h := hthree (swap i)
      have hlt : i.val < 3 := by
        have hne : i.val ≠ 3 := fun heq => hi (Fin.ext heq)
        omega
      exact Nat.lt_of_lt_of_le hlt h)
  exact ⟨ordered ∘ swap, fun i j heq => by
    have h := congrArg swap (hinj heq)
    simpa only [hswap] using h, fun i => by simpa only [Function.comp_apply, hswap] using hordered (swap i)⟩

/-- Encode a finite Boolean incidence profile by its low bits. -/
def packMask : {width : Nat} → (Fin width → Bool) → Nat
  | 0, _ => 0
  | _ + 1, bits => (bits 0).toNat + 2 * packMask (bits ∘ Fin.succ)

theorem packMask_bits (bits : Fin width → Bool) (i : Fin width) :
    (packMask bits).testBit i.val = bits i := by
  induction width with
  | zero => exact Fin.elim0 i
  | succ k ih =>
    have hb : (bits 0).toNat ≤ 1 := by cases bits 0 <;> decide
    induction i using Fin.cases with
    | zero =>
      change (packMask bits).testBit 0 = bits 0
      simp only [packMask, Nat.testBit_zero]
      cases bits 0 <;> simp <;> omega
    | succ i =>
      change (packMask bits).testBit (i.val + 1) = bits i.succ
      rw [Nat.testBit_add_one]
      have hdiv : packMask bits / 2 = packMask (bits ∘ Fin.succ) := by
        simp only [packMask]
        omega
      rw [hdiv]
      exact ih (bits ∘ Fin.succ) i

theorem packMask_bound (bits : Fin width → Bool) : packMask bits < 2 ^ width := by
  induction width with
  | zero => simp [packMask]
  | succ k ih =>
    have h := ih (bits ∘ Fin.succ)
    have hb : (bits 0).toNat ≤ 1 := by cases bits 0 <;> decide
    simp only [packMask, Nat.pow_succ]
    omega

noncomputable def Graph.neighbourProfile (G : Graph n) (side : Fin m → Fin n)
    (vertex : Fin n) : Fin m → Bool := by
  classical
  exact fun i => decide (G.Adj vertex (side i))

noncomputable def Graph.neighbourCountOn (G : Graph n) (side : Fin m → Fin n)
    (vertex : Fin n) : Nat := profileSize (G.neighbourProfile side vertex)

theorem Graph.neighbourCountOn_eq_countP (G : Graph n) (side : Fin m → Fin n) (v : Fin n) :
    G.neighbourCountOn side v = (List.finRange m).countP (G.neighbourProfile side v) := rfl

theorem Graph.neighbourCountOn_eq_zero (G : Graph n) (side : Fin m → Fin n) (v : Fin n) :
    G.neighbourCountOn side v = 0 ↔ ∀ i, ¬ G.Adj v (side i) := by
  classical
  simp [Graph.neighbourCountOn_eq_countP, Graph.neighbourProfile]

/-- More neighbours than excluded indices leave a neighbour outside the exclusion list. -/
theorem Graph.exists_neighbourOn_avoiding (G : Graph n) (side : Fin m → Fin n)
    (vertex : Fin n) (used : List (Fin m)) (h : used.length < G.neighbourCountOn side vertex) :
    ∃ i, G.Adj vertex (side i) ∧ i ∉ used := by
  classical
  obtain ⟨i, hi, hf⟩ := exists_fresh_of_profileSize (G.neighbourProfile side vertex) used h
  exact ⟨i, by simpa [Graph.neighbourProfile] using hi, hf⟩

/-- A neighbourhood with no two distinct indices has size at most one. -/
theorem Graph.neighbourCountOn_le_one (G : Graph n) (side : Fin m → Fin n)
    (vertex : Fin n)
    (h : ∀ i j, G.Adj vertex (side i) → G.Adj vertex (side j) → i = j) :
    G.neighbourCountOn side vertex ≤ 1 := by
  by_cases hcount : G.neighbourCountOn side vertex ≤ 1
  · exact hcount
  · exfalso
    obtain ⟨i, hi, _⟩ := G.exists_neighbourOn_avoiding side vertex [] (by simp; omega)
    obtain ⟨j, hj, hne⟩ := G.exists_neighbourOn_avoiding side vertex [i] (by simp; omega)
    exact hne (List.mem_singleton.mpr (h j i hj hi))

private theorem countP_three_parts (vertices : List α) (p q r : α → Bool)
    (hs : ∀ v ∈ vertices, (if p v then 1 else 0) + (if q v then 1 else 0) +
      (if r v then 1 else 0) = (1 : Nat)) :
    vertices.countP p + vertices.countP q + vertices.countP r = vertices.length := by
  induction vertices with
  | nil => simp
  | cons v rest ih =>
    have hv := hs v (by simp)
    have ht := ih (fun a ha => hs a (List.mem_cons_of_mem _ ha))
    cases hp : p v <;> cases hq : q v <;> cases hr : r v <;> simp_all <;> omega

/-- Every edge to a set of fresh vertices has one of the three colours. -/
theorem colour_neighbourCountOn_sum (colour : EdgeColouring n)
    (hsym : ∀ u v, colour u v = colour v u)
    (side : Fin m → Fin n) (x : Fin n) (hfresh : ∀ i, x ≠ side i)
    (red blue green : Fin 3) (hrb : red ≠ blue) (hrg : red ≠ green) (hbg : blue ≠ green) :
    (colourGraph colour hsym red).neighbourCountOn side x +
      (colourGraph colour hsym blue).neighbourCountOn side x +
      (colourGraph colour hsym green).neighbourCountOn side x = m := by
  classical
  let profile (c : Fin 3) := (colourGraph colour hsym c).neighbourProfile side x
  have hcount : ∀ a r b g : Fin 3, r ≠ b → r ≠ g → b ≠ g →
      (if a = r then 1 else 0) + (if a = b then 1 else 0) + (if a = g then 1 else 0) = (1 : Nat) := by
    decide
  have h := countP_three_parts (List.finRange m) (profile red) (profile blue) (profile green) (by
    intro i _
    simpa [profile, Graph.neighbourProfile, colourGraph, hfresh i] using
      hcount (colour x (side i)) red blue green hrb hrg hbg)
  rw [List.length_finRange] at h
  exact h

noncomputable def Graph.commonProfile (G : Graph n) (side : Fin m → Fin n)
    (a b : Fin n) : Fin m → Bool :=
  fun i => G.neighbourProfile side a i && G.neighbourProfile side b i

noncomputable def Graph.commonNeighbourCountOn (G : Graph n) (side : Fin m → Fin n)
    (a b : Fin n) : Nat := profileSize (G.commonProfile side a b)

theorem Graph.commonNeighbourCountOn_lower (G : Graph n) (side : Fin m → Fin n) (u v : Fin n) :
    G.neighbourCountOn side u + G.neighbourCountOn side v ≤
      m + G.commonNeighbourCountOn side u v := by
  have h := profileSize_inter_union (G.neighbourProfile side u) (G.neighbourProfile side v)
  have hm := profileSize_le (fun i => G.neighbourProfile side u i || G.neighbourProfile side v i)
  change profileSize (G.neighbourProfile side u) + profileSize (G.neighbourProfile side v) ≤
    m + profileSize (fun i => G.neighbourProfile side u i && G.neighbourProfile side v i)
  omega

theorem Graph.commonNeighbourCountOn_eq_zero (G : Graph n) (side : Fin m → Fin n)
    (u v : Fin n) : G.commonNeighbourCountOn side u v = 0 ↔
      ¬ ∃ i, G.Adj u (side i) ∧ G.Adj v (side i) := by
  simp only [Graph.commonNeighbourCountOn, profileSize, List.countP_eq_zero,
    Graph.commonProfile, Graph.neighbourProfile, Bool.and_eq_true_iff, decide_eq_true_eq]
  constructor
  · intro h he
    obtain ⟨i, hi⟩ := he
    exact h i (List.mem_finRange i) hi
  · intro h i _ hi
    exact h ⟨i,hi⟩

theorem Graph.commonNeighbourCountOn_eq_one_of_representative (G : Graph n)
    (side : Fin m → Fin n) (u v : Fin n) (d : Fin m)
    (hd : ∀ i, G.Adj u (side i) ∧ G.Adj v (side i) ↔ i = d) :
    G.commonNeighbourCountOn side u v = 1 := by
  classical
  rw [Graph.commonNeighbourCountOn, profileSize]
  rw [show G.commonProfile side u v = (fun i => i == d) from funext (fun i => by
    apply Bool.eq_iff_iff.mpr
    simpa [Graph.commonProfile, Graph.neighbourProfile] using hd i)]
  rw [← List.count_eq_countP]
  exact (List.nodup_finRange m).count_of_mem (List.mem_finRange d)

/-- At equality in the common-neighbour bound, the two profiles cover
the entire side. A specified common singleton then determines either
profile from the other one. -/
theorem Graph.neighbour_of_singleton_overlap {G : Graph n} (side : Fin m → Fin n)
    (u v : Fin n) (d : Fin m)
    (hsize : m + 1 ≤ G.neighbourCountOn side u + G.neighbourCountOn side v)
    (hd : ∀ i, G.Adj u (side i) ∧ G.Adj v (side i) ↔ i = d) :
    G.neighbourCountOn side u + G.neighbourCountOn side v = m + 1 ∧
      ∀ i, G.Adj v (side i) ↔ ¬ G.Adj u (side i) ∨ i = d := by
  classical
  let p := G.neighbourProfile side u
  let q := G.neighbourProfile side v
  have hinter : profileSize (fun i => p i && q i) = 1 :=
    G.commonNeighbourCountOn_eq_one_of_representative side u v d hd
  have hs := profileSize_inter_union p q
  have hm := profileSize_le (fun i => p i || q i)
  change m + 1 ≤ profileSize p + profileSize q at hsize
  have hfull : profileSize (fun i => p i || q i) = m := by omega
  have all (i : Fin m) : G.Adj u (side i) ∨ G.Adj v (side i) := by
    change (List.finRange m).countP (fun i => p i || q i) = m at hfull
    have hlen := hfull.trans (List.length_finRange : (List.finRange m).length = m).symm
    simpa [p, q, Graph.neighbourProfile] using List.countP_eq_length.mp hlen i (List.mem_finRange i)
  refine ⟨by change profileSize p + profileSize q = m + 1; omega, fun i => ⟨?_, ?_⟩⟩
  · intro hv
    by_cases hu : G.Adj u (side i)
    · exact Or.inr ((hd i).mp ⟨hu, hv⟩)
    · exact Or.inl hu
  · rintro (hn | he)
    · exact (all i).resolve_left hn
    · exact ((hd i).mpr he).2

theorem Graph.exists_commonNeighbourOn_avoiding (G : Graph n) (side : Fin m → Fin n)
    (u v : Fin n) (used : List (Fin m)) (h : used.length < G.commonNeighbourCountOn side u v) :
    ∃ i, G.Adj u (side i) ∧ G.Adj v (side i) ∧ i ∉ used := by
  classical
  obtain ⟨i, hi, hf⟩ := exists_fresh_of_profileSize (G.commonProfile side u v) used h
  have he : G.Adj u (side i) ∧ G.Adj v (side i) := by
    simpa [Graph.commonProfile, Graph.neighbourProfile] using hi
  exact ⟨i, he.1, he.2, hf⟩

/-- Choose distinct common neighbours for an ordered list of pairs. -/
theorem Graph.commonNeighbour_representatives (G : Graph n) (side : Fin m → Fin n)
    (a b : Fin k → Fin n)
    (hcounts : ∀ i, i.val < G.commonNeighbourCountOn side (a i) (b i)) :
    ∃ chosen : Fin k → Fin m, Function.Injective chosen ∧
      ∀ i, G.Adj (a i) (side (chosen i)) ∧ G.Adj (b i) (side (chosen i)) := by
  classical
  obtain ⟨chosen, hinj, hchosen⟩ := profile_representatives
    (fun i => G.commonProfile side (a i) (b i)) hcounts
  exact ⟨chosen, hinj, fun i => by
    simpa [Graph.commonProfile, Graph.neighbourProfile] using hchosen i⟩

/-- In a group assigned to a side of size at least seven, the common
neighbourhood has size four or more when at most two vertices are
missing and all profiles missing two vertices coincide. -/
theorem Graph.common_neighbours_four_of_aligned_profiles (G : Graph n)
    (side : Fin m → Fin n) (u v : Fin n) (hm : 7 ≤ m)
    (hu : m ≤ G.neighbourCountOn side u + 2) (hv : m ≤ G.neighbourCountOn side v + 2)
    (haligned : m = G.neighbourCountOn side u + 2 → m = G.neighbourCountOn side v + 2 →
      ∀ i, G.Adj u (side i) ↔ G.Adj v (side i)) :
    4 ≤ G.commonNeighbourCountOn side u v := by
  let p := G.neighbourProfile side u
  let q := G.neighbourProfile side v
  change m ≤ profileSize p + 2 at hu
  change m ≤ profileSize q + 2 at hv
  change 4 ≤ profileSize (fun i => p i && q i)
  have hsum := profileSize_inter_union p q
  have hmax := profileSize_le (fun i => p i || q i)
  by_cases hp : m = profileSize p + 2
  · by_cases hq : m = profileSize q + 2
    · have hs := haligned hp hq
      have heq : p = q := funext (fun i => by
        classical
        have hx : p i = true ↔ q i = true := by simpa [p, q, Graph.neighbourProfile] using hs i
        cases h₁ : p i <;> cases h₂ : q i <;> simp_all)
      rw [heq]
      simp only [Bool.and_self]
      change 4 ≤ profileSize q
      omega
    · omega
  · omega

theorem Graph.alternatingPath_of_representatives (G : Graph n)
    (side : Fin m → Fin n) (outer : Fin (d + 1) → Fin n)
    (hside : Function.Injective side) (houter : Function.Injective outer)
    (hdisj : ∀ i j, outer i ≠ side j)
    (chosen : Fin d → Fin m) (hinj : Function.Injective chosen)
    (hchosen : ∀ i, G.commonProfile side (outer i.castSucc) (outer i.succ) (chosen i) = true) :
    ∃ path : G.SimplePath (2 * d) (outer 0) (outer (Fin.last d)),
      ∀ i, (∃ j, path.vertex i = outer j) ∨ (∃ j, path.vertex i = side j) := by
  classical
  have hadj (i : Fin d) :
      G.Adj (outer i.castSucc) (side (chosen i)) ∧ G.Adj (outer i.succ) (side (chosen i)) := by
    simpa [Graph.commonProfile, Graph.neighbourProfile] using hchosen i
  let path := G.alternatingPath outer (side ∘ chosen) houter
    (fun _ _ heq => hinj (hside heq)) (fun i j => hdisj i (chosen j))
    (fun i => (hadj i).1) (fun i => G.symmetric (hadj i).2)
  refine ⟨path, fun i => ?_⟩
  by_cases hi : i.val % 2 = 0
  · exact Or.inl ⟨⟨i.val / 2, by omega⟩, by simp [path, Graph.alternatingPath, hi]⟩
  · exact Or.inr ⟨chosen ⟨i.val / 2, by omega⟩, by simp [path, Graph.alternatingPath, hi]⟩

/-- Build the path used in a group once all its consecutive pairs have
enough common neighbours for the greedy representative choices. -/
theorem Graph.alternatingPath_of_common_counts (G : Graph n)
    (side : Fin m → Fin n) (outer : Fin (d + 1) → Fin n)
    (hside : Function.Injective side) (houter : Function.Injective outer)
    (hdisj : ∀ i j, outer i ≠ side j)
    (hcounts : ∀ i : Fin d, i.val < G.commonNeighbourCountOn side (outer i.castSucc) (outer i.succ)) :
    ∃ path : G.SimplePath (2 * d) (outer 0) (outer (Fin.last d)),
      ∀ i, (∃ j, path.vertex i = outer j) ∨ (∃ j, path.vertex i = side j) := by
  obtain ⟨chosen, hinj, hchosen⟩ := profile_representatives
    (fun i : Fin d => G.commonProfile side (outer i.castSucc) (outer i.succ)) hcounts
  exact G.alternatingPath_of_representatives side outer hside houter hdisj chosen hinj hchosen

/-- The red path of length eight in a group of at least five assigned
vertices gives the independence test in `answer-4`. -/
theorem Graph.independent_of_four_common_neighbours {G : Graph n} (havoid : ¬ G.ContainsC9)
    (side : Fin m → Fin n) (outer : Fin s → Fin n) (hs : 5 ≤ s)
    (hside : Function.Injective side) (houter : Function.Injective outer)
    (hdisj : ∀ i j, outer i ≠ side j)
    (hcommon : ∀ i j, i ≠ j → 4 ≤ G.commonNeighbourCountOn side (outer i) (outer j)) :
    ∀ i j, ¬ G.Adj (outer i) (outer j) := by
  intro i j he
  have hne : i ≠ j := fun h => G.loopless (outer j) (h ▸ he)
  let complete : Graph s :=
    { Adj := (· ≠ ·), symmetric := Ne.symm, loopless := fun _ h => h rfl }
  obtain ⟨order, _⟩ := complete.clique_paths id (fun _ _ h => h) (fun _ _ h => h)
    i j hne (show 0 < 4 by decide) (by omega)
  obtain ⟨path, _⟩ := G.alternatingPath_of_common_counts side (outer ∘ order.vertex)
    hside (fun _ _ h => order.injective (houter h)) (fun _ _ => hdisj _ _) (by
      intro k
      exact Nat.lt_of_lt_of_le k.isLt (hcommon _ _ (order.consecutive k)))
  have end₁ : order.vertex 0 = i := by simpa using order.first
  have end₂ : order.vertex (Fin.last 4) = j := order.last
  apply havoid (G.containsC9_of_eight_path path ?_)
  simpa only [Function.comp_apply, end₁, end₂] using G.symmetric he

/-- The three representatives used for the red six-edge paths in
`answer-33`. The path stays within the two given vertex sets. -/
theorem Graph.dense_seven_alternating_path (G : Graph n)
    (side : Fin 7 → Fin n) (outer : Fin 4 → Fin n)
    (hside : Function.Injective side) (houter : Function.Injective outer)
    (hdisj : ∀ i j, outer i ≠ side j)
    (hsize : ∀ i, 5 ≤ G.neighbourCountOn side (outer i)) :
    ∃ path : G.SimplePath 6 (outer 0) (outer 3),
      ∀ i, (∃ j, path.vertex i = outer j) ∨ (∃ j, path.vertex i = side j) := by
  apply G.alternatingPath_of_common_counts side outer hside houter hdisj
  intro i
  have hinter := intersection_at_least_three (hsize i.castSucc) (hsize i.succ)
  exact Nat.lt_of_lt_of_le i.isLt hinter

private theorem finFour_has_third (i j : Fin 4) :
    ∃ k : Fin 4, k ≠ i ∧ k ≠ j := by decide +revert

/-- The Hall step of `answer-33`. Two proposed adjacent vertices and four
distinct auxiliary vertices with at least five neighbours on the same
seven-vertex side force a 9-cycle. -/
theorem Graph.containsC9_of_dense_seven_attachment (G : Graph n)
    (side : Fin 7 → Fin n) (hside : Function.Injective side)
    (u v : Fin n) (hclose : G.Adj v u)
    (aux : Fin 4 → Fin n) (haux : Function.Injective aux)
    (hnew : ∀ i, aux i ≠ u ∧ aux i ≠ v)
    (hdisj : ∀ j, u ≠ side j ∧ v ≠ side j ∧ ∀ i, aux i ≠ side j)
    (hu : 5 ≤ G.neighbourCountOn side u) (hv : 5 ≤ G.neighbourCountOn side v)
    (hsize : ∀ i, 5 ≤ G.neighbourCountOn side (aux i)) : G.ContainsC9 := by
  have huv : u ≠ v := fun heq => G.loopless v (heq ▸ hclose)
  obtain ⟨i, j, hij, hbig⟩ := four_neighbourhoods (G.neighbourProfile side ∘ aux) hsize
  obtain ⟨k, hki, hkj⟩ := finFour_has_third i j
  let order := [u, aux i, aux j, aux k, v]
  let outer (i : Fin 5) := order[i.val]'(by exact i.isLt)
  have hnodup : order.Nodup := by
    have hij' : aux i ≠ aux j := fun h => hij (haux h)
    have hik' : aux i ≠ aux k := fun h => hki (haux h).symm
    have hjk' : aux j ≠ aux k := fun h => hkj (haux h).symm
    simp [order, List.nodup_cons, huv, (hnew i).1.symm, (hnew i).2,
      (hnew j).1.symm, (hnew j).2, (hnew k).1.symm, (hnew k).2, hij', hik', hjk']
  have hinj : Function.Injective outer := fun _ _ heq =>
    Fin.ext (hnodup.eq_of_getElem_eq _ _ heq)
  have houter : ∀ k j, outer k ≠ side j := by
    intro k j
    have hm : outer k ∈ order := List.getElem_mem (by simp [order])
    rcases List.mem_cons.mp hm with h | h
    · rw [h]; exact (hdisj j).1
    rcases List.mem_cons.mp h with h | h
    · rw [h]; exact (hdisj j).2.2 i
    rcases List.mem_cons.mp h with h | h
    · rw [h]; exact (hdisj j).2.2 _
    rcases List.mem_cons.mp h with h | h
    · rw [h]; exact (hdisj j).2.2 _
    · rw [List.mem_singleton.mp h]; exact (hdisj j).2.1
  have hs : ∀ k, 5 ≤ G.neighbourCountOn side (outer k) := by
    intro k
    have hm : outer k ∈ order := List.getElem_mem (by simp [order])
    rcases List.mem_cons.mp hm with h | h
    · rwa [h]
    rcases List.mem_cons.mp h with h | h
    · rw [h]; exact hsize i
    rcases List.mem_cons.mp h with h | h
    · rw [h]; exact hsize j
    rcases List.mem_cons.mp h with h | h
    · rw [h]; exact hsize _
    · rwa [List.mem_singleton.mp h]
  obtain ⟨chosen, hchosen, hadj⟩ := four_representatives
    (fun l : Fin 4 => G.commonProfile side (outer l.castSucc) (outer l.succ))
    (fun l => intersection_at_least_three (hs l.castSucc) (hs l.succ)) 1 hbig
  obtain ⟨path, _⟩ := G.alternatingPath_of_representatives side outer hside hinj houter
    chosen hchosen hadj
  exact G.containsC9_of_eight_path path hclose

/-- The exterior vertices of the dense red cut in `answer-33` form an
independent set as soon as there are at least six of them. -/
theorem Graph.independent_of_dense_seven_attachment {G : Graph n} (havoid : ¬ G.ContainsC9)
    (side : Fin 7 → Fin n) (outer : Fin m → Fin n)
    (hside : Function.Injective side) (houter : Function.Injective outer)
    (hdisj : ∀ i j, outer i ≠ side j) (hm : 6 ≤ m)
    (hsize : ∀ i, 5 ≤ G.neighbourCountOn side (outer i)) :
    ∀ i j, ¬ G.Adj (outer i) (outer j) := by
  intro u v huv
  let pool := (List.finRange m).filter fun i => decide (i ≠ u ∧ i ≠ v)
  have hpool {i} (hi : i ∈ pool) : i ≠ u ∧ i ≠ v :=
    of_decide_eq_true (List.mem_filter.mp hi).2
  have hlength : m ≤ pool.length + 2 := by
    have hsubset : List.finRange m ⊆ u :: v :: pool := by
      intro i hi
      by_cases hu : i = u
      · simp [hu]
      by_cases hv : i = v
      · simp [hv]
      · simp [pool, hu, hv, hi]
    simpa using (List.nodup_finRange m).length_le_of_subset hsubset
  have hnodup : pool.Nodup := List.Pairwise.filter _ (List.nodup_finRange m)
  let aux (i : Fin 4) := pool[i.val]'(by omega)
  have haux : Function.Injective aux := fun _ _ heq =>
    Fin.ext (hnodup.eq_of_getElem_eq _ _ heq)
  apply havoid
  exact G.containsC9_of_dense_seven_attachment side hside (outer u) (outer v) (G.symmetric huv)
    (outer ∘ aux) (fun _ _ h => haux (houter h))
    (fun i => by
      have h := hpool (List.getElem_mem (by omega : i.val < pool.length))
      exact ⟨fun h' => h.1 (houter h'), fun h' => h.2 (houter h')⟩)
    (fun j => ⟨hdisj u j, hdisj v j, fun i => hdisj (aux i) j⟩)
    (hsize u) (hsize v) (fun i => hsize (aux i))

/-- An edge between two vertices outside the dense cut precludes distinct
attachments into its exterior side. This gives the singleton rule in
`answer-33` when both attachment sets are nonempty. -/
theorem Graph.dense_seven_attachment_edge_same_neighbour {G : Graph n}
    (havoid : ¬ G.ContainsC9) (side : Fin 7 → Fin n) (outer : Fin m → Fin n)
    (hside : Function.Injective side) (houter : Function.Injective outer)
    (hdisj : ∀ i j, outer i ≠ side j) (hm : 4 ≤ m)
    (hsize : ∀ i, 5 ≤ G.neighbourCountOn side (outer i))
    (u v : Fin n) (hvu : G.Adj v u)
    (hu : (∀ i, outer i ≠ u) ∧ (∀ j, side j ≠ u))
    (hv : (∀ i, outer i ≠ v) ∧ (∀ j, side j ≠ v))
    (a b : Fin m) (hau : G.Adj u (outer a)) (hbv : G.Adj (outer b) v) : a = b := by
  by_cases heq : a = b
  · exact heq
  · exfalso
    let complete : Graph m :=
      { Adj := (· ≠ ·), symmetric := Ne.symm, loopless := fun _ h => h rfl }
    obtain ⟨ordered, _⟩ := complete.clique_paths id (fun _ _ h => h) (fun _ _ h => h)
      a b heq (show 0 < 3 by decide) (by omega)
    obtain ⟨path, hpath⟩ := G.dense_seven_alternating_path side (outer ∘ ordered.vertex)
      hside (fun _ _ h => ordered.injective (houter h))
      (fun i j => hdisj (ordered.vertex i) j) (fun i => hsize (ordered.vertex i))
    have hfirst : ordered.vertex 0 = a := ordered.first
    have hlast : ordered.vertex 3 = b := ordered.last
    apply havoid
    apply G.containsC9_of_six_path path
    · intro i
      rcases hpath i with ⟨j, hj⟩ | ⟨j, hj⟩
      · rw [hj]; exact hu.1 _
      · rw [hj]; exact hu.2 j
    · intro i
      rcases hpath i with ⟨j, hj⟩ | ⟨j, hj⟩
      · rw [hj]; exact hv.1 _
      · rw [hj]; exact hv.2 j
    · simpa only [Function.comp_apply, hfirst] using hau
    · simpa only [Function.comp_apply, hlast] using hbv
    · exact hvu

/-- A stable in one colour inherits a two-colouring. This reduces the
17-vertex case used in `answer-4` to the two-colour Ramsey theorem. -/
theorem no_independent_seventeen_of_two_colour_ramsey (colour : EdgeColouring n)
    (hsym : ∀ u v, colour u v = colour v u) (havoid : ¬ MonochromaticC9 colour)
    (red : Fin 3)
    (two_colour_ramsey : ∀ (paint : Fin 17 → Fin 17 → Bool),
      (∀ u v, paint u v = paint v u) →
        ∃ cycle : Fin 9 → Fin 17, Function.Injective cycle ∧
          ∃ c : Bool, ∀ i, paint (cycle i) (cycle (next i)) = c) :
    ¬ (colourGraph colour hsym red).HasIndependentSet 17 := by
  rintro ⟨stable, hinj, hstable⟩
  have others : ∀ r : Fin 3, ∃ b g : Fin 3, b ≠ r ∧ g ≠ r ∧ b ≠ g := by decide
  obtain ⟨blue, green, hb, hg, hd⟩ := others red
  let paint (u v : Fin 17) := decide (colour (stable u) (stable v) = blue)
  obtain ⟨cycle, hcycle, c, hpaint⟩ := two_colour_ramsey paint fun u v => by simp [paint, hsym]
  have distinct : ∀ i : Fin 9, i ≠ next i := by decide
  have hnotRed (i : Fin 9) : colour (stable (cycle i)) (stable (cycle (next i))) ≠ red :=
    fun hr => hstable _ _
      ⟨fun heq => distinct i (hcycle (hinj heq)), hr⟩
  have third_colour : ∀ r b g a : Fin 3, b ≠ r → g ≠ r → b ≠ g → a ≠ r → a ≠ b → a = g := by
    decide
  apply havoid
  refine ⟨stable ∘ cycle, fun _ _ heq => hcycle (hinj heq), if c then blue else green, ?_⟩
  intro i
  cases c
  · have h := hpaint i
    have hnotBlue : colour (stable (cycle i)) (stable (cycle (next i))) ≠ blue := by simpa [paint] using h
    exact third_colour red blue green _ hb hg hd (hnotRed i) hnotBlue
  · simpa [paint] using hpaint i

theorem Graph.hasIndependentSet_of_disjoint_lists {G : Graph n}
    (left right : List (Fin n)) (hl : left.Nodup) (hr : right.Nodup)
    (hsize : size ≤ left.length + right.length)
    (hleft : ∀ u ∈ left, ∀ v ∈ left, ¬ G.Adj u v)
    (hright : ∀ u ∈ right, ∀ v ∈ right, ¬ G.Adj u v)
    (hdisj : ∀ u ∈ left, ∀ v ∈ right, u ≠ v)
    (hcross : ∀ u ∈ left, ∀ v ∈ right, ¬ G.Adj u v) : G.HasIndependentSet size := by
  refine G.hasIndependentSet_of_list (left ++ right) (List.nodup_append.mpr ⟨hl, hr, hdisj⟩)
    (by simpa using hsize) ?_
  intro u hu v hv
  rcases List.mem_append.mp hu with hu | hu <;> rcases List.mem_append.mp hv with hv | hv
  · exact hleft u hu v hv
  · exact hcross u hu v hv
  · exact fun h => hcross v hv u hu (G.symmetric h)
  · exact hright u hu v hv

private noncomputable def Graph.touches (G : Graph n) (X : Fin m → Fin n) (x : Fin n) : Bool := by
  classical
  exact decide (∃ i, G.Adj x (X i))

private theorem Graph.touches_size_of_no_fourteen {G : Graph n}
    (hcap : ¬ G.HasIndependentSet 14)
    (X : Fin 12 → Fin n) (hX : Function.Injective X)
    (hXi : ∀ i j, ¬ G.Adj (X i) (X j))
    (side : Fin m → Fin n) (hside : Function.Injective side)
    (hsi : ∀ i j, ¬ G.Adj (side i) (side j)) (hdisj : ∀ i j, X i ≠ side j) :
    m - 1 ≤ profileSize (G.touches X ∘ side) := by
  classical
  let p := G.touches X ∘ side
  have hmiss (i j : Fin m) (hi : (!p i) = true) (hj : (!p j) = true) : i = j := by
    by_cases heq : i = j
    · exact heq
    · exfalso
      have hi' : ∀ k, ¬ G.Adj (side i) (X k) := by
        simpa [p, Graph.touches] using hi
      have hj' : ∀ k, ¬ G.Adj (side j) (X k) := by
        simpa [p, Graph.touches] using hj
      let left := (List.finRange 12).map X
      let right := [side i, side j]
      have hl : left.Nodup := (List.nodup_finRange 12).map _ (fun _ _ h he => h (hX he))
      have hne : side i ≠ side j := fun h => heq (hside h)
      have hr : right.Nodup := by simp [right, List.nodup_cons, hne]
      apply hcap (G.hasIndependentSet_of_disjoint_lists left right hl hr (by simp [left, right]) ?_ ?_ ?_ ?_)
      · intro u hu v hv
        obtain ⟨k, _, rfl⟩ := List.mem_map.mp hu
        obtain ⟨l, _, rfl⟩ := List.mem_map.mp hv
        exact hXi k l
      · intro u hu v hv
        simp [right] at hu hv
        rcases hu with rfl | rfl <;> rcases hv with rfl | rfl <;> exact hsi _ _
      · intro u hu v hv
        obtain ⟨k, _, rfl⟩ := List.mem_map.mp hu
        simp [right] at hv
        rcases hv with rfl | rfl <;> exact hdisj _ _
      · intro u hu v hv hadj
        obtain ⟨k, _, rfl⟩ := List.mem_map.mp hu
        simp [right] at hv
        rcases hv with rfl | rfl
        · exact hi' k (G.symmetric hadj)
        · exact hj' k (G.symmetric hadj)
  let missed := (List.finRange m).filter (fun i => !p i)
  have hn : missed.Nodup := List.Pairwise.filter _ (List.nodup_finRange m)
  have hlen : missed.length ≤ 1 := by
    by_cases he : ∃ i, (!p i) = true
    · obtain ⟨i, hi⟩ := he
      have hs : missed ⊆ [i] := by
        intro j hj
        exact List.mem_singleton.mpr (hmiss j i (List.mem_filter.mp hj).2 hi)
      simpa using hn.length_le_of_subset hs
    · have hs : missed ⊆ [] := fun i hi =>
        False.elim (he ⟨i, (List.mem_filter.mp hi).2⟩)
      exact Nat.le_trans (show missed.length ≤ 0 from hn.length_le_of_subset hs) (Nat.zero_le 1)
  have hs := profileSize_complement p
  have hm : profileSize (fun i => !p i) ≤ 1 := by
    simpa [profileSize, List.countP_eq_length_filter, missed] using hlen
  change m - 1 ≤ profileSize p
  omega

/-- A complete cut between two independent sides of sizes five and seven
is impossible outside the red 12-set in the first case of `answer-33`. -/
theorem Graph.excludes_stable_twelve_cut {G : Graph n}
    (havoid : ¬ G.ContainsC9) (hcap : ¬ G.HasIndependentSet 14)
    (B : Fin 7 → Fin n) (X : Fin 12 → Fin n)
    (hB : Function.Injective B) (hX : Function.Injective X)
    (hXB : ∀ i j, X i ≠ B j) (hdense : ∀ i, 5 ≤ G.neighbourCountOn B (X i))
    (P : Fin 5 → Fin n) (Q : Fin 7 → Fin n)
    (hP : Function.Injective P) (hQ : Function.Injective Q)
    (hXP : ∀ i j, X i ≠ P j) (hXQ : ∀ i j, X i ≠ Q j)
    (hBP : ∀ i j, B i ≠ P j) (hBQ : ∀ i j, B i ≠ Q j)
    (hPi : ∀ i j, ¬ G.Adj (P i) (P j)) (hQi : ∀ i j, ¬ G.Adj (Q i) (Q j))
    (hPQ : ∀ i j, G.Adj (P i) (Q j)) : False := by
  classical
  have hXi := G.independent_of_dense_seven_attachment havoid B X hB hX hXB (by decide) hdense
  let p := G.touches X ∘ P
  let q := G.touches X ∘ Q
  have hp : 4 ≤ profileSize p := G.touches_size_of_no_fourteen hcap X hX hXi P hP hPi hXP
  have hq : 6 ≤ profileSize q := G.touches_size_of_no_fourteen hcap X hX hXi Q hQ hQi hXQ
  obtain ⟨j, hj, _⟩ := exists_fresh_of_profileSize q [] (by simp; omega)
  obtain ⟨a, ha⟩ : ∃ a, G.Adj (Q j) (X a) := by simpa [q, Graph.touches] using hj
  have hsingle (i b) (hb : G.Adj (P i) (X b)) : a = b :=
    G.dense_seven_attachment_edge_same_neighbour havoid B X hB hX hXB (by decide) hdense
      (Q j) (P i) (hPQ i j) ⟨fun k => hXQ k j, fun k => hBQ k j⟩
      ⟨fun k => hXP k i, fun k => hBP k i⟩ a b ha (G.symmetric hb)
  let xs := (List.finRange 12).filter fun i => decide (i ≠ a)
  let ps := (List.finRange 5).filter p
  have hxs : 11 ≤ xs.length := by
    have hsub : List.finRange 12 ⊆ a :: xs := by
      intro i hi
      by_cases heq : i = a <;> simp [xs, heq]
    have h := (List.nodup_finRange 12).length_le_of_subset hsub
    simp only [List.length_finRange, List.length_cons] at h
    omega
  have hps : 4 ≤ ps.length := by simpa [profileSize, ps, List.countP_eq_length_filter] using hp
  have hxn : (xs.map X).Nodup := (List.Pairwise.filter _ (List.nodup_finRange 12)).map _
    (fun _ _ h he => h (hX he))
  have hpn : (ps.map P).Nodup := (List.Pairwise.filter _ (List.nodup_finRange 5)).map _
    (fun _ _ h he => h (hP he))
  apply hcap (G.hasIndependentSet_of_disjoint_lists (xs.map X) (ps.map P) hxn hpn ?_ ?_ ?_ ?_ ?_)
  · simp only [List.length_map]
    omega
  · intro u hu v hv
    obtain ⟨k, _, rfl⟩ := List.mem_map.mp hu
    obtain ⟨l, _, rfl⟩ := List.mem_map.mp hv
    exact hXi k l
  · intro u hu v hv
    obtain ⟨k, _, rfl⟩ := List.mem_map.mp hu
    obtain ⟨l, _, rfl⟩ := List.mem_map.mp hv
    exact hPi k l
  · intro u hu v hv
    obtain ⟨k, _, rfl⟩ := List.mem_map.mp hu
    obtain ⟨l, _, rfl⟩ := List.mem_map.mp hv
    exact hXP k l
  · intro u hu v hv hadj
    obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hu
    obtain ⟨l, _, rfl⟩ := List.mem_map.mp hv
    have hne := of_decide_eq_true (List.mem_filter.mp hk).2
    exact hne (hsingle l k (G.symmetric hadj)).symm

#print axioms Graph.excludes_stable_twelve_cut
#print axioms Graph.dense_seven_alternating_path
#print axioms Graph.containsC9_of_dense_seven_attachment
#print axioms Graph.independent_of_dense_seven_attachment
#print axioms Graph.dense_seven_attachment_edge_same_neighbour
#print axioms no_independent_seventeen_of_two_colour_ramsey

end RamseyC9
