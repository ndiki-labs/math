module
import all RamseyC9.Stable13Star

namespace RamseyC9

/-- The cyclic order of a 10-cycle, with offsets counted modulo ten. -/
def cycle10Step (i : Fin 10) (length : Nat) : Fin 10 :=
  ⟨(i.val + length) % 10, by omega⟩

def TwoColouring.MonochromaticC10 (paint : TwoColouring n) : Prop :=
  ∃ (vertices : Fin 10 → Fin n), Function.Injective vertices ∧
    ∃ colour : Bool, ∀ i, paint (vertices i) (vertices (cycle10Step i 1)) = colour

private def alongCycle (d : Nat) (u v : Fin 10) : Prop :=
  cycle10Step u d = v ∨ cycle10Step v d = u

instance (d : Nat) (u v : Fin 10) : Decidable (alongCycle d u v) :=
  inferInstanceAs (Decidable (_ ∨ _))

private def rotates (r i : Fin 10) : Fin 10 := cycle10Step r i.val

private theorem rotates_inj : ∀ r i j : Fin 10, rotates r i = rotates r j → i = j := by decide

private theorem rotates_step (d : Nat) (r u : Fin 10) (hd : d = 1 ∨ d = 2) :
    rotates r (cycle10Step u d) = cycle10Step (rotates r u) d := by
  rcases hd with h | h <;> subst d
  · exact (by decide : ∀ r u : Fin 10, rotates r (cycle10Step u 1) = cycle10Step (rotates r u) 1) r u
  · exact (by decide : ∀ r u : Fin 10, rotates r (cycle10Step u 2) = cycle10Step (rotates r u) 2) r u

private theorem same_parity_chords : ∀ u v : Fin 10, u ≠ v → u.val % 2 = v.val % 2 →
    alongCycle 2 u v ∨ alongCycle 4 u v := by decide

private def chord (a b u v : Fin 10) : Prop :=
  (u = a ∧ v = b) ∨ (u = b ∧ v = a)

instance (a b u v : Fin 10) : Decidable (chord a b u v) :=
  inferInstanceAs (Decidable (_ ∨ _))

private theorem chord_edge {G : Graph n} {f : Fin 10 → Fin n} {a b u v : Fin 10}
    (edge : G.Adj (f a) (f b)) (h : chord a b u v) : G.Adj (f u) (f v) := by
  rcases h with ⟨hu, hv⟩ | ⟨hu, hv⟩
  · simpa only [hu, hv] using edge
  · simpa only [hu, hv] using G.symmetric edge

private def shortChordOrder (i : Fin 9) : Fin 10 :=
  ([0,2,3,4,5,6,7,8,9] : List (Fin 10))[i.val]'i.isLt

private def firstForcingOrder (i : Fin 9) : Fin 10 :=
  ([0,4,3,2,5,6,7,8,9] : List (Fin 10))[i.val]'i.isLt

private def secondForcingOrder (i : Fin 9) : Fin 10 :=
  ([0,1,2,3,8,7,6,5,4] : List (Fin 10))[i.val]'i.isLt

private def blueParityOrder (i : Fin 9) : Fin 10 :=
  ([1,3,8,6,4,2,5,7,9] : List (Fin 10))[i.val]'i.isLt

private theorem shortChordCheck : ∀ i : Fin 9,
    alongCycle 1 (shortChordOrder i) (shortChordOrder (next i)) ∨
      chord 0 2 (shortChordOrder i) (shortChordOrder (next i)) := by decide

private theorem firstForcingCheck : ∀ i : Fin 9,
    alongCycle 1 (firstForcingOrder i) (firstForcingOrder (next i)) ∨
      chord 0 4 (firstForcingOrder i) (firstForcingOrder (next i)) ∨
      chord 2 5 (firstForcingOrder i) (firstForcingOrder (next i)) := by decide

private theorem secondForcingCheck : ∀ i : Fin 9,
    alongCycle 1 (secondForcingOrder i) (secondForcingOrder (next i)) ∨
      chord 0 4 (secondForcingOrder i) (secondForcingOrder (next i)) ∨
      chord 8 3 (secondForcingOrder i) (secondForcingOrder (next i)) := by decide

private theorem blueParityCheck : ∀ i : Fin 9,
    alongCycle 2 (blueParityOrder i) (blueParityOrder (next i)) ∨
      chord 2 5 (blueParityOrder i) (blueParityOrder (next i)) ∨
      chord 8 3 (blueParityOrder i) (blueParityOrder (next i)) := by decide

private theorem other_colour (a b : Bool) (h : a ≠ b) : a = !b := by
  cases a <;> cases b <;> simp_all

/-- The parity classes of any monochromatic 10-cycle are cliques in
the opposite colour when neither colour contains a 9-cycle. The proof
checks the four cyclic orders used to force the chords. -/
theorem cycle10_parity_cliques (paint : TwoColouring n)
    (hsym : ∀ u v, paint u v = paint v u) (havoid : ¬ paint.MonochromaticC9)
    (vertices : Fin 10 → Fin n) (hinj : Function.Injective vertices) (green : Bool)
    (hcycle : ∀ i, paint (vertices i) (vertices (cycle10Step i 1)) = green)
    (u v : Fin 10) (hne : u ≠ v) (hpar : u.val % 2 = v.val % 2) :
    paint (vertices u) (vertices v) = !green := by
  let G := paint.graph hsym green
  let B := paint.graph hsym (!green)
  have hG : ¬ G.ContainsC9 := fun h => havoid (paint.monochromatic_of_cycle hsym green h)
  have hB : ¬ B.ContainsC9 := fun h => havoid (paint.monochromatic_of_cycle hsym (!green) h)
  have blue {a b : Fin n} (hne : a ≠ b) (hnot : ¬ G.Adj a b) : B.Adj a b :=
    ⟨hne, other_colour _ green (fun eq => hnot ⟨hne, eq⟩)⟩
  have stepNE : ∀ i : Fin 10, i ≠ cycle10Step i 1 := by decide
  have stepG (i : Fin 10) : G.Adj (vertices i) (vertices (cycle10Step i 1)) :=
    ⟨fun e => stepNE i (hinj e), hcycle i⟩
  have cycleG (r x y : Fin 10) (h : alongCycle 1 x y) :
      G.Adj (vertices (rotates r x)) (vertices (rotates r y)) := by
    rcases h with h | h
    · rw [← h, rotates_step 1 r x (Or.inl rfl)]
      exact stepG _
    · rw [← h, rotates_step 1 r y (Or.inl rfl)]
      exact G.symmetric (stepG _)
  have rotated_cycle (H : Graph n) (r : Fin 10) (word : Fin 9 → Fin 10)
      (hw : Function.Injective word)
      (edges : ∀ i, H.Adj (vertices (rotates r (word i))) (vertices (rotates r (word (next i))))) :
      H.ContainsC9 :=
    ⟨vertices ∘ rotates r ∘ word, fun i j h => hw (rotates_inj r _ _ (hinj h)), edges⟩
  have blue2 (r : Fin 10) : B.Adj (vertices r) (vertices (cycle10Step r 2)) := by
    have hne2 : ∀ r : Fin 10, r ≠ cycle10Step r 2 := by decide
    apply blue (fun e => hne2 r (hinj e))
    intro h
    apply hG (rotated_cycle G r shortChordOrder _ _)
    · intro i j e
      exact (by decide : ∀ i j : Fin 9, shortChordOrder i = shortChordOrder j → i = j) i j e
    · intro i
      rcases shortChordCheck i with he | he
      · exact cycleG _ _ _ he
      · apply chord_edge (f := vertices ∘ rotates r) _ he
        have h0 : rotates r 0 = r := Fin.ext (Nat.mod_eq_of_lt r.isLt)
        change G.Adj (vertices (rotates r 0)) (vertices (cycle10Step r 2))
        rwa [h0]
  have blue4 (r : Fin 10) : B.Adj (vertices r) (vertices (cycle10Step r 4)) := by
    have hne4 : ∀ r : Fin 10, r ≠ cycle10Step r 4 := by decide
    apply blue (fun e => hne4 r (hinj e))
    intro chord4
    let f := vertices ∘ rotates r
    have hfi : Function.Injective f := fun i j h => rotates_inj r i j (hinj h)
    have h0 : rotates r 0 = r := Fin.ext (Nat.mod_eq_of_lt r.isLt)
    have e04 : G.Adj (f 0) (f 4) := by
      change G.Adj (vertices (rotates r 0)) (vertices (cycle10Step r 4))
      rwa [h0]
    have e25 : B.Adj (f 2) (f 5) := by
      apply blue (fun e => (by decide : (2 : Fin 10) ≠ 5) (hfi e))
      intro edge
      apply hG (rotated_cycle G r firstForcingOrder _ _)
      · intro i j e
        exact (by decide : ∀ i j : Fin 9, firstForcingOrder i = firstForcingOrder j → i = j) i j e
      · intro i
        rcases firstForcingCheck i with he | he | he
        · exact cycleG _ _ _ he
        · exact chord_edge (f := f) e04 he
        · exact chord_edge (f := f) edge he
    have e83 : B.Adj (f 8) (f 3) := by
      apply blue (fun e => (by decide : (8 : Fin 10) ≠ 3) (hfi e))
      intro edge
      apply hG (rotated_cycle G r secondForcingOrder _ _)
      · intro i j e
        exact (by decide : ∀ i j : Fin 9, secondForcingOrder i = secondForcingOrder j → i = j) i j e
      · intro i
        rcases secondForcingCheck i with he | he | he
        · exact cycleG _ _ _ he
        · exact chord_edge (f := f) e04 he
        · exact chord_edge (f := f) edge he
    apply hB (rotated_cycle B r blueParityOrder _ _)
    · intro i j e
      exact (by decide : ∀ i j : Fin 9, blueParityOrder i = blueParityOrder j → i = j) i j e
    · intro i
      rcases blueParityCheck i with he | he | he
      · rcases he with he | he
        · rw [← he, rotates_step 2 r _ (Or.inr rfl)]
          exact blue2 _
        · rw [← he, rotates_step 2 r _ (Or.inr rfl)]
          exact B.symmetric (blue2 _)
      · exact chord_edge (f := f) e25 he
      · exact chord_edge (f := f) e83 he
  rcases same_parity_chords u v hne hpar with (h | h) | (h | h)
  · rw [← h]; exact (blue2 u).2
  · rw [← h]; exact (B.symmetric (blue2 v)).2
  · rw [← h]; exact (blue4 u).2
  · rw [← h]; exact (B.symmetric (blue4 v)).2

private def evenLabel (i : Fin 5) : Fin 10 := ⟨2 * i.val, by omega⟩
private def oddLabel (i : Fin 5) : Fin 10 := ⟨2 * i.val + 1, by omega⟩

/-- The order-ten case of the cut lemma. The cycle gives two blue
five-cliques. All blue cross edges have a common endpoint, whose
removal leaves a complete green cut of sizes four and five. -/
theorem cycle10_gives_complete_cut (paint : TwoColouring n)
    (hsym : ∀ u v, paint u v = paint v u) (havoid : ¬ paint.MonochromaticC9)
    (hcycle : paint.MonochromaticC10) :
    ∃ S : TwoCliqueSplit paint 4 5, ∀ i, paint S.outside (S.left i) = S.colour := by
  obtain ⟨vertices, hv, green, hpath⟩ := hcycle
  let blue := !green
  let B := paint.graph hsym blue
  have hB : ¬ B.ContainsC9 := fun h => havoid (paint.monochromatic_of_cycle hsym blue h)
  let even := vertices ∘ evenLabel
  let odd := vertices ∘ oddLabel
  have heven : Function.Injective even := fun i j h => Fin.ext (by
    have he := congrArg Fin.val (hv h)
    change 2 * i.val = 2 * j.val at he
    omega)
  have hodd : Function.Injective odd := fun i j h => Fin.ext (by
    have he := congrArg Fin.val (hv h)
    change 2 * i.val + 1 = 2 * j.val + 1 at he
    omega)
  have disjoint (i j) : even i ≠ odd j := fun h => by
    have he := congrArg Fin.val (hv h)
    change 2 * i.val = 2 * j.val + 1 at he
    omega
  have evenBlue (i j) (h : i ≠ j) : paint (even i) (even j) = blue := by
    apply cycle10_parity_cliques paint hsym havoid vertices hv green hpath (evenLabel i) (evenLabel j)
    · exact fun he => h (heven (congrArg vertices he))
    · change 2 * i.val % 2 = 2 * j.val % 2
      omega
  have oddBlue (i j) (h : i ≠ j) : paint (odd i) (odd j) = blue := by
    apply cycle10_parity_cliques paint hsym havoid vertices hv green hpath (oddLabel i) (oddLabel j)
    · exact fun he => h (hodd (congrArg vertices he))
    · change (2 * i.val + 1) % 2 = (2 * j.val + 1) % 2
      omega
  have build (A D : Fin 5 → Fin n) (hA : Function.Injective A) (hD : Function.Injective D)
      (hdisj : ∀ i j, A i ≠ D j) (clA : ∀ i j, i ≠ j → paint (A i) (A j) = blue)
      (clD : ∀ i j, i ≠ j → paint (D i) (D j) = blue)
      (centre : Fin 5) (hstar : ∀ i j, B.Adj (A i) (D j) → i = centre) :
      ∃ S : TwoCliqueSplit paint 4 5, ∀ i, paint S.outside (S.left i) = S.colour := by
    obtain ⟨keep, hk, hr⟩ := choose_indices (s := 4) [centre] (by simp)
    have fresh (i : Fin 4) : keep i ≠ centre := fun he => hr i (List.mem_singleton.mpr he)
    refine ⟨⟨blue, A ∘ keep, D, fun i j he => hk (hA he), hD,
      fun i j => hdisj (keep i) j, A centre, fun i he => fresh i (hA he),
      fun j => (hdisj centre j).symm, ?_, clD, ?_⟩, ?_⟩
    · exact fun i j he => clA (keep i) (keep j) (fun h => he (hk h))
    · intro i j
      exact other_colour _ blue (fun h => fresh i (hstar _ _ ⟨hdisj _ _, h⟩))
    · exact fun i => clA centre (keep i) (fun h => fresh i h.symm)
  rcases star_of_incident (0 : Fin 5) (fun i j k l =>
    B.incident_cross_edges_of_cliques hB even odd (by decide) (by decide) heven hodd disjoint
      (fun i j h => ⟨fun e => h (heven e), evenBlue i j h⟩)
      (fun i j h => ⟨fun e => h (hodd e), oddBlue i j h⟩) i k j l) with ⟨centre, h⟩ | ⟨centre, h⟩
  · exact build even odd heven hodd disjoint evenBlue oddBlue centre h
  · exact build odd even hodd heven (fun i j => (disjoint j i).symm) oddBlue evenBlue centre
      (fun i j he => h j i (B.symmetric he))

/-- The finite mixed-cycle Ramsey input at order thirteen, sufficient
for the cut lemma in every larger two-colouring. -/
def Cycle10Ramsey13 : Prop :=
  ∀ (paint : TwoColouring 13), (∀ u v, paint u v = paint v u) →
    ¬ paint.MonochromaticC9 → paint.MonochromaticC10

theorem complete_cut_of_cycle10_ramsey13 (ramsey : Cycle10Ramsey13) (hn : 13 ≤ n)
    (paint : TwoColouring n) (hsym : ∀ u v, paint u v = paint v u)
    (havoid : ¬ paint.MonochromaticC9) :
    ∃ S : TwoCliqueSplit paint 4 5, ∀ i, paint S.outside (S.left i) = S.colour := by
  let embed (i : Fin 13) : Fin n := Fin.castLE hn i
  have hinj : Function.Injective embed :=
    fun i j he => Fin.ext (congrArg (fun v : Fin n => v.val) he)
  let small : TwoColouring 13 := fun u v => paint (embed u) (embed v)
  have hs : ¬ small.MonochromaticC9 := by
    rintro ⟨vertices, hv, c, hc⟩
    exact havoid ⟨embed ∘ vertices, fun i j he => hv (hinj he), c, hc⟩
  obtain ⟨vertices, hv, c, hc⟩ := ramsey small (fun _ _ => hsym _ _) hs
  exact cycle10_gives_complete_cut paint hsym havoid
    ⟨embed ∘ vertices, fun i j he => hv (hinj he), c, hc⟩

private def smallCutLeft (i : Fin 4) : Fin 9 := ⟨i.val, by omega⟩
private def smallCutRight (j : Fin 5) : Fin 9 := ⟨4 + j.val, by omega⟩
private def smallCutEdge (i j : Fin 9) : Bool := decide (i.val < 4) != decide (j.val < 4)

private theorem smallCutPaths : ∀ (i : Fin 4) (j : Fin 5),
    checksPath smallCutEdge (smallCutLeft i) (smallCutRight j) 7
      (finitePath smallCutEdge (smallCutLeft i) (smallCutRight j) 7) = true := by decide +kernel

/-- Every vertex outside the complete four-by-five cut can be assigned
to a side to which all its edges have the clique colour. -/
theorem TwoCliqueSplit.outside_blue_to_one_side {paint : TwoColouring n}
    (S : TwoCliqueSplit paint 4 5) (hsym : ∀ u v, paint u v = paint v u)
    (havoid : ¬ paint.MonochromaticC9) (v : Fin n)
    (hfL : ∀ i, S.left i ≠ v) (hfR : ∀ j, S.right j ≠ v) :
    (∀ i, paint v (S.left i) = S.colour) ∨ (∀ j, paint v (S.right j) = S.colour) := by
  classical
  let G := paint.graph hsym (!S.colour)
  let place (i : Fin 9) := if hl : i.val < 4 then S.left ⟨i.val, hl⟩
    else S.right ⟨i.val - 4, by omega⟩
  have hL (i : Fin 4) : place (smallCutLeft i) = S.left i := by
    simp [place, smallCutLeft, i.isLt]
  have hR (j : Fin 5) : place (smallCutRight j) = S.right j := by
    have h : ¬ 4 + j.val < 4 := by omega
    simp [place, smallCutRight, h]
  have sides (i : Fin 9) : (∃ j, i = smallCutLeft j) ∨ ∃ j, i = smallCutRight j := by
    by_cases hi : i.val < 4
    · exact Or.inl ⟨⟨i.val, hi⟩, rfl⟩
    · exact Or.inr ⟨⟨i.val - 4, by omega⟩, Fin.ext (by simp [smallCutRight]; omega)⟩
  have hinj : Function.Injective place := by
    intro a b he
    rcases sides a with ⟨x, rfl⟩ | ⟨x, rfl⟩ <;> rcases sides b with ⟨y, rfl⟩ | ⟨y, rfl⟩
    · rw [hL, hL] at he
      exact congrArg smallCutLeft (S.left_injective he)
    · rw [hL, hR] at he
      exact False.elim (S.disjoint x y he)
    · rw [hR, hL] at he
      exact False.elim (S.disjoint y x he.symm)
    · rw [hR, hR] at he
      exact congrArg smallCutRight (S.right_injective he)
  have red (a b : Fin 9) (he : smallCutEdge a b = true) : G.Adj (place a) (place b) := by
    rcases sides a with ⟨x, rfl⟩ | ⟨x, rfl⟩ <;> rcases sides b with ⟨y, rfl⟩ | ⟨y, rfl⟩
    · simp [smallCutEdge, smallCutLeft, x.isLt, y.isLt] at he
    · rw [hL, hR]
      exact ⟨S.disjoint x y, S.cross x y⟩
    · rw [hR, hL]
      exact G.symmetric ⟨S.disjoint y x, S.cross y x⟩
    · have hx : ¬ 4 + x.val < 4 := by omega
      have hy : ¬ 4 + y.val < 4 := by omega
      simp [smallCutEdge, smallCutRight, hx, hy] at he
  by_cases noL : ∀ i, paint v (S.left i) = S.colour
  · exact Or.inl noL
  obtain ⟨i, hi⟩ : ∃ i, paint v (S.left i) ≠ S.colour := by simpa only [Classical.not_forall] using noL
  right
  intro j
  apply Classical.byContradiction
  intro hj
  obtain ⟨path, hmem⟩ := lift_checked_path place hinj _ red _ _ _ _ (smallCutPaths i j)
  have fresh (k : Fin 8) : path.vertex k ≠ v := by
    obtain ⟨l, hl⟩ := hmem k
    rw [hl]
    rcases sides l with ⟨p, rfl⟩ | ⟨p, rfl⟩
    · rw [hL]; exact hfL p
    · rw [hR]; exact hfR p
  apply havoid (paint.monochromatic_of_cycle hsym (!S.colour) (G.containsC9_of_seven_path path v fresh ?_ ?_))
  · rw [hL]
    exact ⟨(hfL i).symm, other_colour _ _ hi⟩
  · rw [hR]
    exact G.symmetric ⟨(hfR j).symm, other_colour _ _ hj⟩

#print axioms cycle10_parity_cliques
#print axioms cycle10_gives_complete_cut
#print axioms complete_cut_of_cycle10_ramsey13
#print axioms TwoCliqueSplit.outside_blue_to_one_side

end RamseyC9
