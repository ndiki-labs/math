import RamseyC11.ColourStability.Part01

section
namespace RamseyC11

open RamseyC9

/-- The green cut is complete off one right-hand vertex, which has two
distinct green neighbours even if it is the centre of a missing star. -/
structure GreenStarCut {colour : EdgeColouring n} {red : Fin 3}
    (C : BlueCliquePair colour red a b) where
  centre : Fin b
  cross : ∀ i j, j ≠ centre → colour (C.left i) (C.right j) = C.green
  contact : Fin 2 → Fin a
  contact_injective : Function.Injective contact
  centre_edge : ∀ i, colour (C.left (contact i)) (C.right centre) = C.green

private theorem green_right_path_start {G : Graph n} (A : Fin a → Fin n) (B : Fin b → Fin n)
    (ha : 4 ≤ a) (hb : 6 ≤ b) (hA : Function.Injective A) (hB : Function.Injective B)
    (hdisj : ∀ i j, A i ≠ B j) (centre : Fin b) (contact : Fin a)
    (cut : ∀ i j, j ≠ centre → G.Adj (A i) (B j)) (hc : G.Adj (A contact) (B centre))
    (u v : Fin b) (hne : u ≠ v) (hv : v ≠ centre) :
    ∃ p : G.SimplePath 8 (B u) (B v),
      ∀ i, (∃ j, p.vertex i = A j) ∨ ∃ j, p.vertex i = B j := by
  let right := (List.finRange b).filter fun x => decide (x ≠ centre ∨ x = u)
  have nd : right.Nodup := List.Pairwise.filter _ (List.nodup_finRange b)
  have size : 5 ≤ right.length := by
    have cover : (List.finRange b) ⊆ centre :: right := by
      intro x _
      by_cases h : x = centre
      · exact List.mem_cons.mpr (Or.inl h)
      · exact List.mem_cons.mpr (Or.inr (by simp [right, h]))
    have h := (List.nodup_finRange b).length_le_of_subset cover
    simp only [List.length_finRange,List.length_cons] at h
    omega
  obtain ⟨i, hi⟩ := exists_inList_of_mem (xs := right) (a := u) (by simp [right])
  obtain ⟨j, hj⟩ := exists_inList_of_mem (xs := right) (a := v) (by simp [right, hv])
  let complete : Graph right.length := ⟨(· ≠ ·), Ne.symm, fun _ h => h rfl⟩
  obtain ⟨order, _⟩ := complete.clique_paths (length := 4) id (fun _ _ h => h) (fun _ _ h => h)
    i j (fun h => hne (hi.symm.trans (h ▸ hj))) (by decide) (by omega)
  let ix := inList right ∘ order.vertex
  have hx : Function.Injective ix := (inList_injective right nd).comp order.injective
  have xi : ix 0 = u := (congrArg (inList right) order.first).trans hi
  have xj : ix (Fin.last 4) = v := (congrArg (inList right) order.last).trans hj
  have away (t : Fin 5) (ht : t ≠ 0) : ix t ≠ centre := by
    have m : ix t ∈ right := inList_mem _ _
    have h : ix t ≠ centre ∨ ix t = u := by simpa [right] using m
    exact h.resolve_right (fun eq => ht (hx (eq.trans xi.symm)))
  obtain ⟨other, ho, hf⟩ := choose_indices (s := 3) [contact] (by simp; omega)
  let pick : Fin 4 → Fin a := Fin.cases contact other
  have hp : Function.Injective pick := by
    intro i j e
    induction i using Fin.cases with
    | zero =>
      induction j using Fin.cases with
      | zero => rfl
      | succ j => exact False.elim (hf j (List.mem_singleton.mpr e.symm))
    | succ i =>
      induction j using Fin.cases with
      | zero => exact False.elim (hf i (List.mem_singleton.mpr e))
      | succ j => exact congrArg Fin.succ (ho e)
  have chosen (t : Fin 4) :
      G.Adj (A (pick t)) (B (ix t.castSucc)) ∧ G.Adj (A (pick t)) (B (ix t.succ)) := by
    have succ : t.succ ≠ 0 := fun h => by have e := congrArg (fun x : Fin 5 => x.val) h; simp at e
    refine ⟨?_, cut _ _ (away _ succ)⟩
    by_cases h : t = 0
    · subst t
      change G.Adj (A contact) (B (ix 0))
      by_cases hcl : ix 0 = centre
      · simpa only [hcl] using hc
      · exact cut _ _ hcl
    · exact cut _ _ (away _ (fun q => h (Fin.ext (congrArg (fun x : Fin 5 => x.val) q))))
  obtain ⟨p, mem⟩ := G.alternatingPath_of_representatives A (B ∘ ix) hA (hB.comp hx)
    (fun i j => (hdisj j (ix i)).symm) pick hp (by
      intro t
      simpa [Graph.commonProfile, Graph.neighbourProfile] using
        ⟨G.symmetric (chosen t).1, G.symmetric (chosen t).2⟩)
  rw [← congrArg B xi, ← congrArg B xj]
  exact ⟨p, fun k => (mem k).symm.imp id (fun ⟨l, e⟩ => ⟨ix l,e⟩)⟩

theorem GreenStarCut.left_path {colour : EdgeColouring n} {red : Fin 3}
    {C : BlueCliquePair colour red a b} (K : GreenStarCut C)
    (hsym : ∀ u v, colour u v = colour v u) (ha : 5 ≤ a) (hb : 5 ≤ b)
    (i j : Fin a) (hne : i ≠ j) :
    ∃ p : (colourGraph colour hsym C.green).SimplePath 8 (C.left i) (C.left j),
      ∀ k, (∃ l, p.vertex k = C.right l) ∨ ∃ l, p.vertex k = C.left l := by
  obtain ⟨p, h⟩ := eight_path_avoiding_opposite (G := colourGraph colour hsym C.green) C.left C.right ha hb
    C.left_injective C.right_injective C.disjoint K.centre
    (fun i j e => ⟨C.disjoint i j, K.cross i j e⟩) i j hne
  exact ⟨p, fun k => (h k).symm⟩

theorem GreenStarCut.right_path {colour : EdgeColouring n} {red : Fin 3}
    {C : BlueCliquePair colour red a b} (K : GreenStarCut C)
    (hsym : ∀ u v, colour u v = colour v u) (ha : 4 ≤ a) (hb : 6 ≤ b)
    (i j : Fin b) (hne : i ≠ j) :
    ∃ p : (colourGraph colour hsym C.green).SimplePath 8 (C.right i) (C.right j),
      ∀ k, (∃ l, p.vertex k = C.left l) ∨ ∃ l, p.vertex k = C.right l := by
  have path (u v : Fin b) (huv : u ≠ v) (hv : v ≠ K.centre) :=
    green_right_path_start (G := colourGraph colour hsym C.green) C.left C.right ha hb
      C.left_injective C.right_injective C.disjoint K.centre (K.contact 0)
      (fun i j h => ⟨C.disjoint i j, K.cross i j h⟩)
      ⟨C.disjoint _ _, K.centre_edge 0⟩ u v huv hv
  by_cases hj : j = K.centre
  · obtain ⟨p, h⟩ := path j i (Ne.symm hne) (fun he => hne (he.trans hj.symm))
    exact ⟨p.reverse, fun k => h k.rev⟩
  · exact path i j hne hj

theorem GreenStarCut.not_both_attachments {colour : EdgeColouring n} {red : Fin 3}
    {C : BlueCliquePair colour red a b} (K : GreenStarCut C)
    (hsym : ∀ u v, colour u v = colour v u) (havoid : ¬ MonochromaticC11 colour)
    (ha : 5 ≤ a) (hb : 6 ≤ b) (v : Fin n)
    (hA : ∀ i, v ≠ C.left i) (hB : ∀ j, v ≠ C.right j) (i : Fin a) (j : Fin b) :
    ¬ ((colourGraph colour hsym C.green).Adj v (C.left i) ∧
       (colourGraph colour hsym C.green).Adj v (C.right j)) :=
  not_both_sides_of_cut
    (fun h => havoid ((monochromatic_iff_colour_graph colour hsym).mpr ⟨C.green,h⟩))
    C.left C.right ha hb C.left_injective C.right_injective C.disjoint K.centre
    (fun i j h => ⟨C.disjoint i j,K.cross i j h⟩)
    ⟨K.contact 0, K.contact 1, fun e => (by decide : (0 : Fin 2) ≠ 1) (K.contact_injective e),
      ⟨C.disjoint _ _, K.centre_edge 0⟩, ⟨C.disjoint _ _, K.centre_edge 1⟩⟩
    v (fun i => (hA i).symm) (fun j => (hB j).symm) i j

theorem GreenStarCut.exclude_large_sides {colour : EdgeColouring 41} {red : Fin 3}
    {C : BlueCliquePair colour red a b} (K : GreenStarCut C)
    (hsym : ∀ u v, colour u v = colour v u) (havoid : ¬ MonochromaticC11 colour)
    (ha : 8 ≤ a) (ha' : a ≤ 10) (hb : 8 ≤ b) (hb' : b ≤ 10) : False := by
  apply C.no_core_of_paths colour hsym havoid red ha ha' hb hb'
  · intro v hvA hvB
    classical
    let G := colourGraph colour hsym C.green
    by_cases h : ∀ i, ¬ G.Adj v (C.left i)
    · exact Or.inl h
    · obtain ⟨i, hi⟩ := Classical.not_forall.mp h
      exact Or.inr fun j he =>
        K.not_both_attachments hsym havoid (by omega) (by omega) v hvA hvB i j
          ⟨Classical.byContradiction hi, he⟩
  · exact K.left_path hsym (by omega) (by omega)
  · exact K.right_path hsym (by omega) (by omega)


def BlueCliquePair.swap {colour : EdgeColouring n} {red : Fin 3}
    (C : BlueCliquePair colour red a b) : BlueCliquePair colour red b a :=
  ⟨C.blue, C.green, C.red_ne_blue, C.red_ne_green, C.blue_ne_green,
   C.right, C.left, C.right_injective, C.left_injective, fun i j => (C.disjoint j i).symm,
   C.right_clique, C.left_clique⟩

def BlueCliquePair.insert_right {colour : EdgeColouring n} {red : Fin 3}
    (C : BlueCliquePair colour red a b) (hsym : ∀ u v, colour u v = colour v u)
    (q : Fin n) (hA : ∀ i, q ≠ C.left i) (hB : ∀ j, q ≠ C.right j)
    (hblue : ∀ j, colour q (C.right j) = C.blue) : BlueCliquePair colour red a (b+1) where
  blue := C.blue
  green := C.green
  red_ne_blue := C.red_ne_blue
  red_ne_green := C.red_ne_green
  blue_ne_green := C.blue_ne_green
  left := C.left
  right := Fin.lastCases q C.right
  left_injective := C.left_injective
  right_injective := injective_lastCases q C.right_injective (fun i => (hB i).symm)
  disjoint := by
    intro i j
    induction j using Fin.lastCases with
    | last => simpa only [Fin.lastCases_last] using (hA i).symm
    | cast j => simpa only [Fin.lastCases_castSucc] using C.disjoint i j
  left_clique := C.left_clique
  right_clique := by
    intro i j h
    induction i using Fin.lastCases <;> induction j using Fin.lastCases
    · exact False.elim (h rfl)
    · simpa only [Fin.lastCases_last, Fin.lastCases_castSucc] using hblue _
    · simp only [Fin.lastCases_last, Fin.lastCases_castSucc]
      exact (hsym _ _).trans (hblue _)
    · simpa only [Fin.lastCases_castSucc] using C.right_clique _ _ (fun he => h (congrArg Fin.castSucc he))

private def inserted_star {colour : EdgeColouring n} {red : Fin 3}
    (C : BlueCliquePair colour red a b) (hsym : ∀ u v, colour u v = colour v u)
    (q : Fin n) (hA : ∀ i, q ≠ C.left i) (hB : ∀ j, q ≠ C.right j)
    (hblue : ∀ j, colour q (C.right j) = C.blue)
    (complete : ∀ i j, colour (C.left i) (C.right j) = C.green)
    (i j : Fin a) (hne : i ≠ j) (ei : colour (C.left i) q = C.green)
    (ej : colour (C.left j) q = C.green) :
    GreenStarCut (C.insert_right hsym q hA hB hblue) where
  centre := Fin.last b
  cross := by
    intro x y hy
    induction y using Fin.lastCases with
    | last => exact False.elim (hy rfl)
    | cast y => simpa only [BlueCliquePair.insert_right, Fin.lastCases_castSucc] using complete x y
  contact := Fin.cases i (fun _ => j)
  contact_injective := by
    intro x y e
    have c : ∀ z : Fin 2, z = 0 ∨ z = 1 := by decide
    rcases c x with rfl | rfl <;> rcases c y with rfl | rfl
    · rfl
    · exact False.elim (hne e)
    · exact False.elim (hne e.symm)
    · rfl
  centre_edge := by
    intro k
    have c : ∀ z : Fin 2, z = 0 ∨ z = 1 := by decide
    rcases c k with rfl | rfl
    · simpa only [BlueCliquePair.insert_right, Fin.lastCases_last, Fin.cases_zero] using ei
    · have h : (1 : Fin 2) = (0 : Fin 1).succ := rfl
      rw [h]
      simpa only [BlueCliquePair.insert_right, Fin.lastCases_last, Fin.cases_succ] using ej

/-- In the special case the distinguished vertex stays out of both
cliques, but has dense blue neighbourhoods in both. -/
structure Special17Core {colour : EdgeColouring n} {red : Fin 3}
    (C : BlueCliquePair colour red 7 9) (hsym : ∀ u v, colour u v = colour v u) where
  cut : GreenStarCut C
  special : Fin n
  left_fresh : ∀ i, special ≠ C.left i
  right_fresh : ∀ j, special ≠ C.right j
  left_blue : 6 ≤ (colourGraph colour hsym C.blue).neighbourCountOn C.left special
  right_blue : 8 ≤ (colourGraph colour hsym C.blue).neighbourCountOn C.right special

private theorem absent_pair_degree_le_one (G : Graph n) (side : Fin a → Fin n) (q : Fin n)
    (h : ¬ ∃ i j, i ≠ j ∧ G.Adj q (side i) ∧ G.Adj q (side j)) :
    G.neighbourCountOn side q ≤ 1 :=
  G.neighbourCountOn_le_one side q fun i j hi hj => Classical.byContradiction fun ne =>
    h ⟨i,j,ne,hi,hj⟩

/-- Apply bicolour stability at order seventeen, exclude 8+8 by
`Stable18`, and preserve the distinguished vertex of the special cut. -/
theorem stable17_core (colour : EdgeColouring 41) (hsym : ∀ u v, colour u v = colour v u)
    (havoid : ¬ MonochromaticC11 colour) (red : Fin 3) (stable : Fin 17 → Fin 41)
    (hinj : Function.Injective stable)
    (hind : ∀ i j, ¬ (colourGraph colour hsym red).Adj (stable i) (stable j)) :
    (∃ C : BlueCliquePair colour red 7 10, Nonempty (GreenStarCut C)) ∨
      (∃ C : BlueCliquePair colour red 7 9, Nonempty (Special17Core C hsym)) := by
  classical
  obtain ⟨T, ht⟩ := stable_two_colouring_on colour hsym havoid red stable hinj hind
  obtain ⟨a, b, S, orders, joins⟩ :=
    two_colour_stability_seventeen_eighteen (by decide) (by decide) T.paint T.symmetric T.no_cycle
  obtain ⟨_, shapes⟩ := orders.resolve_right (fun h => (by decide : (17 : Nat) ≠ 18) h.1)
  let blue := T.colours S.colour
  let green := T.colours (!S.colour)
  have hrb : red ≠ blue := (T.not_red _).symm
  have hrg : red ≠ green := (T.not_red _).symm
  have dif : S.colour ≠ !S.colour := by cases S.colour <;> decide
  have hbg : blue ≠ green := fun h => dif (T.colours_injective h)
  have lift {i j : Fin 17} {c : Bool} (hne : i ≠ j) (he : T.paint i j = c) :
      colour (T.vertices i) (T.vertices j) = T.colours c :=
    (T.edge i j hne).trans (congrArg _ he)
  let A := T.vertices ∘ S.left
  let B := T.vertices ∘ S.right
  let q := T.vertices S.outside
  have hA : Function.Injective A := T.injective.comp S.left_injective
  have hB : Function.Injective B := T.injective.comp S.right_injective
  have disj (i j) : A i ≠ B j := fun e => S.disjoint i j (T.injective e)
  have qA (i) : q ≠ A i := fun e => S.left_fresh i (T.injective e.symm)
  have qB (j) : q ≠ B j := fun e => S.right_fresh j (T.injective e.symm)
  have cross (i j) : colour (A i) (B j) = green := lift (S.disjoint i j) (S.cross i j)
  have clA (i j) (hne : i ≠ j) : colour (A i) (A j) = blue :=
    lift (fun he => hne (S.left_injective he)) (S.left_clique i j hne)
  have clB (i j) (hne : i ≠ j) : colour (B i) (B j) = blue :=
    lift (fun he => hne (S.right_injective he)) (S.right_clique i j hne)
  let C : BlueCliquePair colour red a b := ⟨blue,green,hrb,hrg,hbg,A,B,hA,hB,disj,clA,clB⟩
  let G := colourGraph colour hsym green
  let K := colourGraph colour hsym blue
  let R := colourGraph colour hsym red
  have split (i : Fin 17) (hi : i ≠ S.outside) :
      colour q (T.vertices i) = blue ∨ colour q (T.vertices i) = green := by
    cases h : T.paint S.outside i
    · cases hc : S.colour
      · exact Or.inl (lift hi.symm (h.trans hc.symm))
      · exact Or.inr (lift hi.symm (h.trans (by simp [hc])))
    · cases hc : S.colour
      · exact Or.inr (lift hi.symm (h.trans (by simp [hc])))
      · exact Or.inl (lift hi.symm (h.trans hc.symm))
  have completeCut (ha : 2 ≤ a) (hb : 0 < b) : GreenStarCut C := by
    let centre : Fin b := ⟨0,hb⟩
    let contact (i : Fin 2) : Fin a := Fin.castLE ha i
    exact ⟨centre, fun i j _ => cross i j, contact,
      fun _ _ e => Fin.ext (congrArg (fun x : Fin a => x.val) e), fun i => cross (contact i) centre⟩
  have redA : R.neighbourCountOn A q = 0 := (R.neighbourCountOn_eq_zero A q).mpr fun i he => by
    rw [← ht] at hind
    exact hind S.outside (S.left i) he
  have redB : R.neighbourCountOn B q = 0 := (R.neighbourCountOn_eq_zero B q).mpr fun i he => by
    rw [← ht] at hind
    exact hind S.outside (S.right i) he
  have sumA := colour_neighbourCountOn_sum colour hsym A q qA red blue green hrb hrg hbg
  have sumB := colour_neighbourCountOn_sum colour hsym B q qB red blue green hrb hrg hbg
  change R.neighbourCountOn A q + K.neighbourCountOn A q + G.neighbourCountOn A q = a at sumA
  change R.neighbourCountOn B q + K.neighbourCountOn B q + G.neighbourCountOn B q = b at sumB
  rw [redA, Nat.zero_add] at sumA
  rw [redB, Nat.zero_add] at sumB
  have liftA (h : ∀ i, T.paint S.outside (S.left i) = S.colour) (i) :
      colour q (A i) = blue := lift (S.left_fresh i).symm (h i)
  have liftB (h : ∀ i, T.paint S.outside (S.right i) = S.colour) (i) :
      colour q (B i) = blue := lift (S.right_fresh i).symm (h i)
  rcases shapes with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · left
    have join := liftA (joins.resolve_right (by omega)).2
    have noBlue : ¬ ContainsC11 K :=
      fun he => havoid ((monochromatic_iff_colour_graph colour hsym).mpr ⟨blue,he⟩)
    have unique := clique10_attachment_unique noBlue B hB
      (fun i j h => ⟨fun e => h (hB e), clB i j h⟩) q qB
    obtain ⟨bad, only⟩ : ∃ bad : Fin 10, ∀ j, j ≠ bad → ¬ K.Adj q (B j) := by
      by_cases existsBlue : ∃ j, K.Adj q (B j)
      · obtain ⟨j, hj⟩ := existsBlue
        exact ⟨j, fun k hk he => hk (unique k j he hj)⟩
      · exact ⟨0, fun j _ he => existsBlue ⟨j, he⟩⟩
    let wider := (C.swap.insert_right hsym q qB qA join).swap
    refine ⟨wider, ⟨bad, ?_, (fun i : Fin 2 => Fin.castSucc (Fin.castLE (by decide : 2 ≤ 6) i)), ?_, ?_⟩⟩
    · intro i j hj
      change colour (Fin.lastCases q A i) (B j) = green
      induction i using Fin.lastCases with
      | last =>
        simp only [Fin.lastCases_last]
        exact (split (S.right j) (S.right_fresh j)).resolve_left (fun h => only j hj ⟨qB j,h⟩)
      | cast i => simpa only [Fin.lastCases_castSucc] using cross i j
    · intro i j e
      exact Fin.ext (congrArg (fun x : Fin 7 => x.val) e)
    · intro i
      change colour (Fin.lastCases q A (Fin.castSucc _)) (B bad) = green
      rw [Fin.lastCases_castSucc]
      exact cross _ _
  · let cut := completeCut (by decide) (by decide)
    rcases joins with ⟨_, h⟩ | ⟨_, h⟩
    · by_cases two : ∃ i j, i ≠ j ∧ G.Adj q (B i) ∧ G.Adj q (B j)
      · obtain ⟨i,j,ne,ei,ej⟩ := two
        have L := inserted_star C.swap hsym q qB qA (liftA h)
          (fun u v => (hsym _ _).trans (cross v u)) i j ne
          ((hsym _ _).trans ei.2) ((hsym _ _).trans ej.2)
        exact False.elim (L.exclude_large_sides hsym havoid (by decide) (by decide) (by decide) (by decide))
      · right
        have nl := absent_pair_degree_le_one G B q two
        have gl := (G.neighbourCountOn_eq_zero A q).mpr (fun i e => hbg ((liftA h i).symm.trans e.2))
        refine ⟨C, ⟨cut, q, qA, qB, ?_, ?_⟩⟩
        · change 6 ≤ K.neighbourCountOn A q
          omega
        · change 8 ≤ K.neighbourCountOn B q
          omega
    · by_cases two : ∃ i j, i ≠ j ∧ G.Adj q (A i) ∧ G.Adj q (A j)
      · obtain ⟨i,j,ne,ei,ej⟩ := two
        exact Or.inl ⟨C.insert_right hsym q qA qB (liftB h), ⟨inserted_star C hsym q qA qB
          (liftB h) cross i j ne ((hsym _ _).trans ei.2) ((hsym _ _).trans ej.2)⟩⟩
      · right
        have nl := absent_pair_degree_le_one G A q two
        have gl := (G.neighbourCountOn_eq_zero B q).mpr (fun i e => hbg ((liftB h i).symm.trans e.2))
        refine ⟨C, ⟨cut, q, qA, qB, ?_, ?_⟩⟩
        · change 6 ≤ K.neighbourCountOn A q
          omega
        · change 8 ≤ K.neighbourCountOn B q
          omega
  · exact False.elim ((completeCut (by decide) (by decide)).exclude_large_sides hsym havoid
      (by decide) (by decide) (by decide) (by decide))


/-- The 24 exterior vertices split by whether they have at least two
green neighbours in the larger clique. -/
structure Stable17Exterior {colour : EdgeColouring 41} {red : Fin 3}
    (C : BlueCliquePair colour red 7 b) (hsym : ∀ u v, colour u v = colour v u) where
  P : List (Fin 41)
  W : List (Fin 41)
  P_nodup : P.Nodup
  W_nodup : W.Nodup
  total : P.length + W.length = 24
  separate : ∀ p ∈ P, p ∉ W
  fresh_left : ∀ u ∈ P ++ W, ∀ i, u ≠ C.left i
  fresh_right : ∀ u ∈ P ++ W, ∀ j, u ≠ C.right j
  P_no_green_left : ∀ u ∈ P, ∀ i, ¬ (colourGraph colour hsym C.green).Adj u (C.left i)
  P_no_green : ∀ u ∈ P, ∀ v ∈ P, ¬ (colourGraph colour hsym C.green).Adj u v
  W_green_right : ∀ w ∈ W, (colourGraph colour hsym C.green).neighbourCountOn C.right w ≤ 1
  W_blue_right : ∀ w ∈ W, (colourGraph colour hsym C.blue).neighbourCountOn C.right w ≤ 1
  W_independent : 6 ≤ W.length → ∀ u ∈ W, ∀ v ∈ W, ¬ (colourGraph colour hsym red).Adj u v
  W_bound : W.length ≤ 17

theorem GreenStarCut.exterior {colour : EdgeColouring 41} {red : Fin 3}
    {C : BlueCliquePair colour red 7 b} (K : GreenStarCut C)
    (hsym : ∀ u v, colour u v = colour v u) (havoid : ¬ MonochromaticC11 colour)
    (hb : 9 ≤ b) (excluded : List (Fin 41)) (budget : b + excluded.length ≤ 10)
    (blueRight : ∀ u, u ∉ excluded → (∀ i, u ≠ C.left i) → (∀ j, u ≠ C.right j) →
      (colourGraph colour hsym C.blue).neighbourCountOn C.right u ≤ 1) :
    ∃ E : Stable17Exterior C hsym, ∀ u ∈ E.P ++ E.W, u ∉ excluded := by
  classical
  let G := colourGraph colour hsym C.green
  let E := (List.finRange 41).filter fun v =>
    decide (v ∉ excluded ∧ (∀ i, v ≠ C.left i) ∧ (∀ j, v ≠ C.right j))
  have enough : 24 ≤ E.length := by
    let cover := (List.finRange 7).map C.left ++ (List.finRange b).map C.right ++ excluded ++ E
    have subset : List.finRange 41 ⊆ cover := by
      intro v _
      by_cases hL : ∃ i, v = C.left i
      · obtain ⟨i, e⟩ := hL
        exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
          (List.mem_map.mpr ⟨i, List.mem_finRange i, e.symm⟩)))
      by_cases hR : ∃ j, v = C.right j
      · obtain ⟨j, e⟩ := hR
        exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _
          (List.mem_map.mpr ⟨j, List.mem_finRange j, e.symm⟩)))
      by_cases hm : v ∈ excluded
      · exact List.mem_append_left _ (List.mem_append_right _ hm)
      · have hL' (i) : v ≠ C.left i := fun e => hL ⟨i,e⟩
        have hR' (j) : v ≠ C.right j := fun e => hR ⟨j,e⟩
        exact List.mem_append_right _ (by simp [E, hm, hL', hR'])
    have h := (List.nodup_finRange 41).length_le_of_subset subset
    simp only [cover, List.length_append, List.length_map, List.length_finRange] at h
    omega
  let L := E.take 24
  let predicate (u : Fin 41) := decide (2 ≤ G.neighbourCountOn C.right u)
  let P := L.filter predicate
  let W := L.filter fun u => !predicate u
  have ndL : L.Nodup := (List.Pairwise.filter _ (List.nodup_finRange 41) : E.Nodup).take
  have exactL : L.length = 24 := by simp [L, Nat.min_eq_left enough]
  have separated (u) (hu : u ∈ P) : u ∉ W := by
    intro hw
    have hp := (List.mem_filter.mp hu).2
    have hw := (List.mem_filter.mp hw).2
    simp only [hp] at hw
    contradiction
  have allFresh (u) (hu : u ∈ P ++ W) :
      u ∉ excluded ∧ (∀ i, u ≠ C.left i) ∧ (∀ j, u ≠ C.right j) := by
    have hL := (List.mem_append.mp hu).elim (fun h => (List.mem_filter.mp h).1)
      (fun h => (List.mem_filter.mp h).1)
    simpa [E] using List.mem_of_mem_take hL
  have sumPW : P.length + W.length = 24 := by
    have h := List.length_eq_countP_add_countP predicate (l := L)
    simp only [List.countP_eq_length_filter, decide_not, Bool.decide_coe] at h
    exact h.symm.trans exactL
  have pLarge (u) (hu : u ∈ P) : 2 ≤ G.neighbourCountOn C.right u :=
    of_decide_eq_true (List.mem_filter.mp hu).2
  have wSmall (u) (hu : u ∈ W) : G.neighbourCountOn C.right u ≤ 1 := by
    have h : (!predicate u) = true := (List.mem_filter.mp hu).2
    simp [predicate] at h
    omega
  have whb (u) (hu : u ∈ W) :
      (colourGraph colour hsym C.blue).neighbourCountOn C.right u ≤ 1 := by
    obtain ⟨ex, frL, frR⟩ := allFresh u (List.mem_append_right _ hu)
    exact blueRight u ex frL frR
  have wInd (h : 6 ≤ W.length) (u) (hu : u ∈ W) (v) (hv : v ∈ W) :
      ¬ (colourGraph colour hsym red).Adj u v := by
    let f := inList W
    have hf := inList_injective W (List.Pairwise.filter _ ndL)
    obtain ⟨i, hi⟩ := exists_inList_of_mem hu
    obtain ⟨j, hj⟩ := exists_inList_of_mem hv
    rw [← hi, ← hj]
    exact exterior_independent_of_low_blue_green colour hsym havoid red C.blue C.green
      C.red_ne_blue C.red_ne_green C.blue_ne_green C.right f hb h C.right_injective hf
      (fun i j => (allFresh _ (List.mem_append_right _ (inList_mem W i))).2.2 j)
      (fun i => whb _ (inList_mem W i)) (fun i => wSmall _ (inList_mem W i)) i j
  have wBound : W.length ≤ 17 := by
    apply Classical.byContradiction
    intro hn
    have hlen : 18 ≤ W.length := by omega
    apply no_independent_eighteen colour hsym havoid red
    refine ⟨inList W ∘ Fin.castLE hlen, ?_, ?_⟩
    · exact (inList_injective W (List.Pairwise.filter _ ndL)).comp
        (fun _ _ e => Fin.ext (congrArg (fun i : Fin W.length => i.val) e))
    · intro i j
      exact wInd (by omega) _ (inList_mem _ _) _ (inList_mem _ _)
  refine ⟨⟨P, W, List.Pairwise.filter _ ndL, List.Pairwise.filter _ ndL, sumPW, separated,
    fun u hu => (allFresh u hu).2.1, fun u hu => (allFresh u hu).2.2,
    ?_, ?_, wSmall, whb, wInd, wBound⟩, fun u hu => (allFresh u hu).1⟩
  · intro u hu i he
    have hF := (allFresh u (List.mem_append_left _ hu)).2
    obtain ⟨j, hj, _⟩ := G.exists_neighbourOn_avoiding C.right u [] (by simp; have := pLarge u hu; omega)
    exact K.not_both_attachments hsym havoid (by decide) (by omega) u hF.1 hF.2 i j ⟨he,hj⟩
  · intro u hu v hv
    have hF₁ := (allFresh u (List.mem_append_left _ hu)).2
    have hF₂ := (allFresh v (List.mem_append_left _ hv)).2
    obtain ⟨i, hi, _⟩ := G.exists_neighbourOn_avoiding C.right u [] (by simp; have := pLarge u hu; omega)
    obtain ⟨j, hj, hne⟩ := G.exists_neighbourOn_avoiding C.right v [i] (by simp; have := pLarge v hv; omega)
    obtain ⟨p, hp⟩ := K.right_path hsym (by decide) (by omega) i j
      (fun e => hne (List.mem_singleton.mpr e.symm))
    refine no_edge_across_eight_path
      (fun he => havoid ((monochromatic_iff_colour_graph colour hsym).mpr ⟨C.green,he⟩))
      p (fun k e => ?_) (fun k e => ?_) (G.symmetric hi) (G.symmetric hj)
    · rcases hp k with ⟨l, h⟩ | ⟨l, h⟩
      · exact hF₁.1 l (e.symm.trans h)
      · exact hF₁.2 l (e.symm.trans h)
    · rcases hp k with ⟨l, h⟩ | ⟨l, h⟩
      · exact hF₂.1 l (e.symm.trans h)
      · exact hF₂.2 l (e.symm.trans h)

theorem regular17_exterior {colour : EdgeColouring 41} {red : Fin 3}
    {C : BlueCliquePair colour red 7 10} (K : GreenStarCut C)
    (hsym : ∀ u v, colour u v = colour v u) (havoid : ¬ MonochromaticC11 colour) :
    Nonempty (Stable17Exterior C hsym) := by
  let B := colourGraph colour hsym C.blue
  have hB : ¬ ContainsC11 B :=
    fun he => havoid ((monochromatic_iff_colour_graph colour hsym).mpr ⟨C.blue,he⟩)
  obtain ⟨E, _⟩ := K.exterior hsym havoid (by decide) [] (by decide) (fun u _ _ hu =>
    clique10_attachment_at_most_one hB C.right C.right_injective
      (fun i j h => ⟨fun e => h (C.right_injective e), C.right_clique i j h⟩) u hu)
  exact ⟨E⟩

theorem special17_exterior {colour : EdgeColouring 41} {red : Fin 3}
    {C : BlueCliquePair colour red 7 9} {hsym : ∀ u v, colour u v = colour v u}
    (S : Special17Core C hsym) (havoid : ¬ MonochromaticC11 colour) :
    ∃ E : Stable17Exterior C hsym, ∀ u ∈ E.P ++ E.W, u ≠ S.special := by
  let B := colourGraph colour hsym C.blue
  have hB : ¬ ContainsC11 B :=
    fun he => havoid ((monochromatic_iff_colour_graph colour hsym).mpr ⟨C.blue,he⟩)
  obtain ⟨E, fresh⟩ := S.cut.exterior hsym havoid (by decide) [S.special] (by simp) (fun u eq _ hu =>
    clique9_attachment_with_special_at_most_one hB C.right C.right_injective
      (fun i j h => ⟨fun e => h (C.right_injective e), C.right_clique i j h⟩)
      S.special u S.right_fresh hu (fun e => eq (List.mem_singleton.mpr e)) S.right_blue)
  exact ⟨E, fun u hu h => fresh u hu (List.mem_singleton.mpr h)⟩


theorem Stable17Exterior.W_red_common {colour : EdgeColouring 41} {red : Fin 3}
    {C : BlueCliquePair colour red 7 b} {hsym : ∀ u v, colour u v = colour v u}
    (E : Stable17Exterior C hsym) (hb : 9 ≤ b) (u) (hu : u ∈ E.W) (v) (hv : v ∈ E.W) :
    5 ≤ (colourGraph colour hsym red).commonNeighbourCountOn C.right u v := by
  let R := colourGraph colour hsym red
  have e := R.commonNeighbourCountOn_lower C.right u v
  have total (x) (hx : x ∈ E.W) := colour_neighbourCountOn_sum colour hsym C.right x
    (E.fresh_right x (List.mem_append_right _ hx)) red C.blue C.green
    C.red_ne_blue C.red_ne_green C.blue_ne_green
  have a := total u hu
  have b' := total v hv
  have c := E.W_blue_right u hu
  have d := E.W_blue_right v hv
  have e' := E.W_green_right u hu
  have f := E.W_green_right v hv
  change R.neighbourCountOn C.right u + _ + _ = b at a
  change R.neighbourCountOn C.right v + _ + _ = b at b'
  change 5 ≤ R.commonNeighbourCountOn C.right u v
  omega

/-- A red edge from P to W rules out the red neighbours in the
small clique of its P endpoint for every other vertex of W. -/
theorem Stable17Exterior.red_edge_blocks_left {colour : EdgeColouring 41} {red : Fin 3}
    {C : BlueCliquePair colour red 7 b} {hsym : ∀ u v, colour u v = colour v u}
    (E : Stable17Exterior C hsym) (havoid : ¬ MonochromaticC11 colour)
    (hb : 9 ≤ b) (hW : 5 ≤ E.W.length) (p : Fin 41) (hp : p ∈ E.P)
    (u v : Fin 41) (hu : u ∈ E.W) (hv : v ∈ E.W) (hne : u ≠ v)
    (hpu : (colourGraph colour hsym red).Adj p u) (i : Fin 7)
    (hpi : (colourGraph colour hsym red).Adj p (C.left i)) :
    ¬ (colourGraph colour hsym red).Adj v (C.left i) := by
  let R := colourGraph colour hsym red
  intro hvi
  obtain ⟨path, hpath⟩ := R.alternating_path_in_list C.right C.right_injective E.W E.W_nodup
    (fun v hv => E.fresh_right v (List.mem_append_right _ hv)) hW
    (fun u hu v hv _ => Nat.le_trans (by decide : 4 ≤ 5) (E.W_red_common hb u hu v hv))
    v u hv hu (Ne.symm hne) (show 0 < 4 by decide)
  obtain ⟨close,_⟩ := append_two_edges path (u := p) (v := C.left i)
    (fun j e => by
      rcases hpath j with h | ⟨k,h⟩
      · exact E.separate p hp (e ▸ h)
      · exact E.fresh_right p (List.mem_append_left _ hp) k (e.symm.trans h))
    (fun j e => by
      rcases hpath j with h | ⟨k,h⟩
      · exact E.fresh_left _ (List.mem_append_right _ h) i e
      · exact C.disjoint i k (e.symm.trans h))
    hpi (R.symmetric hpu)
  exact havoid ((monochromatic_iff_colour_graph colour hsym).mpr
    ⟨red,containsC11_of_ten_path close (R.symmetric hvi)⟩)

private theorem Stable17Exterior.green_left_degree_of_red_block {colour : EdgeColouring 41}
    {red : Fin 3} {C : BlueCliquePair colour red 7 b} {hsym : ∀ u v, colour u v = colour v u}
    (E : Stable17Exterior C hsym) (p : Fin 41) (v : Fin 41) (hv : v ∈ E.W) (d : Nat)
    (dp : d + 2 ≤ (colourGraph colour hsym red).neighbourCountOn C.left p)
    (dv : (colourGraph colour hsym C.blue).neighbourCountOn C.left v ≤ d)
    (block : ∀ i, (colourGraph colour hsym red).Adj p (C.left i) →
      ¬ (colourGraph colour hsym red).Adj v (C.left i)) :
    2 ≤ (colourGraph colour hsym C.green).neighbourCountOn C.left v := by
  classical
  let R := colourGraph colour hsym red
  let B := colourGraph colour hsym C.blue
  let G := colourGraph colour hsym C.green
  have commonZero : R.commonNeighbourCountOn C.left p v = 0 := by
    have profile : R.commonProfile C.left p v = fun _ => false := by
      funext i
      apply Bool.eq_false_iff.mpr
      intro h
      have edges := Bool.and_eq_true_iff.mp h
      exact block i (of_decide_eq_true edges.1) (of_decide_eq_true edges.2)
    change (List.finRange 7).countP (R.commonProfile C.left p v) = 0
    simp [profile]
  have bound := R.commonNeighbourCountOn_lower C.left p v
  rw [commonZero] at bound
  have sum := colour_neighbourCountOn_sum colour hsym C.left v
    (E.fresh_left v (List.mem_append_right _ hv)) red C.blue C.green
    C.red_ne_blue C.red_ne_green C.blue_ne_green
  change d + 2 ≤ R.neighbourCountOn C.left p at dp
  change B.neighbourCountOn C.left v ≤ d at dv
  change R.neighbourCountOn C.left v + B.neighbourCountOn C.left v +
    G.neighbourCountOn C.left v = 7 at sum
  change 2 ≤ G.neighbourCountOn C.left v
  omega

theorem Stable17Exterior.no_green_edge_with_left_contacts {colour : EdgeColouring 41}
    {red : Fin 3} {C : BlueCliquePair colour red 7 b} {hsym : ∀ u v, colour u v = colour v u}
    (E : Stable17Exterior C hsym) (K : GreenStarCut C)
    (havoid : ¬ MonochromaticC11 colour) (hb : 5 ≤ b) (u v : Fin 41) (hu : u ∈ E.W) (hv : v ∈ E.W)
    (du : 2 ≤ (colourGraph colour hsym C.green).neighbourCountOn C.left u)
    (dv : 2 ≤ (colourGraph colour hsym C.green).neighbourCountOn C.left v) :
    ¬ (colourGraph colour hsym C.green).Adj u v := by
  let G := colourGraph colour hsym C.green
  have d₁ : 2 ≤ G.neighbourCountOn C.left u := du
  have d₂ : 2 ≤ G.neighbourCountOn C.left v := dv
  obtain ⟨i, hui, _⟩ := G.exists_neighbourOn_avoiding C.left u [] (by simp; omega)
  obtain ⟨j, hvj, ne⟩ := G.exists_neighbourOn_avoiding C.left v [i] (by simp; omega)
  obtain ⟨path, inside⟩ := K.left_path hsym (by decide) hb i j
    (fun h => ne (List.mem_singleton.mpr h.symm))
  have fresh (x) (hx : x ∈ E.W) (k) : path.vertex k ≠ x := by
    intro h
    rcases inside k with ⟨l,e⟩ | ⟨l,e⟩
    · exact E.fresh_right x (List.mem_append_right _ hx) l (h.symm.trans e)
    · exact E.fresh_left x (List.mem_append_right _ hx) l (h.symm.trans e)
  exact no_edge_across_eight_path
    (fun e => havoid ((monochromatic_iff_colour_graph colour hsym).mpr ⟨C.green,e⟩))
    path (fresh u hu) (fresh v hv) (G.symmetric hui) (G.symmetric hvj)

/-- The twelve-vertex criterion for both stable-seventeen cores.
A red edge to W would leave eleven eligible vertices joined in blue. -/
theorem Stable17Exterior.no_red_edge_of_twelve {colour : EdgeColouring 41}
    {red : Fin 3} {C : BlueCliquePair colour red 7 b} {hsym : ∀ u v, colour u v = colour v u}
    (E : Stable17Exterior C hsym) (K : GreenStarCut C)
    (havoid : ¬ MonochromaticC11 colour) (hb : 9 ≤ b)
    (d : Nat) (eligible : List (Fin 41)) (hnd : eligible.Nodup) (hlen : 12 ≤ eligible.length)
    (sub : eligible ⊆ E.W)
    (degree : ∀ v ∈ eligible, (colourGraph colour hsym C.blue).neighbourCountOn C.left v ≤ d)
    (p : Fin 41) (hp : p ∈ E.P)
    (dp : d + 2 ≤ (colourGraph colour hsym red).neighbourCountOn C.left p)
    (w : Fin 41) (hw : w ∈ E.W) :
    ¬ (colourGraph colour hsym red).Adj p w := by
  classical
  intro redEdge
  let xs := eligible.erase w
  have Wsize : 12 ≤ E.W.length := Nat.le_trans hlen (hnd.length_le_of_subset sub)
  have hxs : 11 ≤ xs.length := by
    change 11 ≤ (eligible.erase w).length
    rw [List.length_erase]
    split <;> omega
  have leftGreen (v) (hv : v ∈ xs) :
      2 ≤ (colourGraph colour hsym C.green).neighbourCountOn C.left v := by
    have h := hnd.mem_erase_iff.mp hv
    exact E.green_left_degree_of_red_block p v (sub h.2) d dp (degree v h.2)
      (E.red_edge_blocks_left havoid hb (by omega) p hp w v hw (sub h.2) (Ne.symm h.1) redEdge)
  apply havoid ((monochromatic_iff_colour_graph colour hsym).mpr ⟨C.blue,
    containsC11_of_clique_list xs (hnd.erase _) hxs ?_⟩)
  intro u hu v hv hne
  have hU := sub (List.mem_of_mem_erase hu)
  have hV := sub (List.mem_of_mem_erase hv)
  exact adj_blue_of_no_red_green C.red_ne_blue C.red_ne_green C.blue_ne_green hne
    (E.W_independent (by omega) u hU v hV)
    (E.no_green_edge_with_left_contacts K havoid (by omega) u v hU hV (leftGreen u hu) (leftGreen v hv))

theorem Stable17Exterior.no_large_red_join {colour : EdgeColouring 41}
    {red : Fin 3} {C : BlueCliquePair colour red 7 b} {hsym : ∀ u v, colour u v = colour v u}
    (E : Stable17Exterior C hsym) (havoid : ¬ MonochromaticC11 colour)
    (L : List (Fin 41)) (nd : L.Nodup) (sub : L ⊆ E.P) (hW : 6 ≤ E.W.length)
    (size : 18 ≤ L.length + E.W.length)
    (redL : ∀ u ∈ L, ∀ v ∈ L, ¬ (colourGraph colour hsym red).Adj u v)
    (cross : ∀ u ∈ L, ∀ v ∈ E.W, ¬ (colourGraph colour hsym red).Adj u v) :
    False := by
  let R := colourGraph colour hsym red
  let xs := L ++ E.W
  have hn : xs.Nodup := List.nodup_append.mpr ⟨nd, E.W_nodup,
    fun u hu v hv he => E.separate u (sub hu) (he ▸ hv)⟩
  have hlen : 18 ≤ xs.length := by simpa [xs] using size
  let f := inList xs ∘ Fin.castLE hlen
  apply no_independent_eighteen colour hsym havoid red
  refine ⟨f, (inList_injective xs hn).comp (fun _ _ e => Fin.ext (congrArg
    (fun i : Fin xs.length => i.val) e)), ?_⟩
  intro i j
  have hm (i : Fin 18) : f i ∈ xs := inList_mem _ _
  rcases List.mem_append.mp (hm i) with hi | hi <;> rcases List.mem_append.mp (hm j) with hj | hj
  · exact redL _ hi _ hj
  · exact cross _ hi _ hj
  · exact fun h => cross _ hj _ hi (R.symmetric h)
  · exact E.W_independent hW _ hi _ hj

private theorem Stable17Exterior.blue_clique_at_most_ten {colour : EdgeColouring 41}
    {red : Fin 3} {C : BlueCliquePair colour red 7 b} {hsym : ∀ u v, colour u v = colour v u}
    (E : Stable17Exterior C hsym) (havoid : ¬ MonochromaticC11 colour)
    (blueP : ∀ u ∈ E.P, ∀ v ∈ E.P, u ≠ v → (colourGraph colour hsym C.blue).Adj u v) :
    E.P.length ≤ 10 := by
  apply Classical.byContradiction
  intro large
  exact havoid ((monochromatic_iff_colour_graph colour hsym).mpr
    ⟨C.blue, containsC11_of_clique_list E.P E.P_nodup (by omega) blueP⟩)

theorem Stable17Exterior.blue_attachment_unique_large {colour : EdgeColouring 41}
    {red : Fin 3} {C : BlueCliquePair colour red 7 b} {hsym : ∀ u v, colour u v = colour v u}
    (E : Stable17Exterior C hsym) (havoid : ¬ MonochromaticC11 colour)
    (xs : List (Fin 41)) (nd : xs.Nodup) (sub : xs ⊆ E.P) (enough : 5 ≤ xs.length)
    (blueP : ∀ u ∈ xs, ∀ v ∈ xs, u ≠ v → (colourGraph colour hsym C.blue).Adj u v)
    (u : Fin 41) (hu : u ∈ xs) (v : Fin 41) (hv : v ∈ xs) (ne : u ≠ v)
    (bu : 2 ≤ (colourGraph colour hsym C.blue).neighbourCountOn C.left u) :
    (colourGraph colour hsym C.blue).neighbourCountOn C.left v ≤ 1 := by
  let B := colourGraph colour hsym C.blue
  apply Classical.byContradiction
  intro h
  change ¬ B.neighbourCountOn C.left v ≤ 1 at h
  change 2 ≤ B.neighbourCountOn C.left u at bu
  obtain ⟨a, eua, _⟩ := B.exists_neighbourOn_avoiding C.left u [] (by simp; omega)
  obtain ⟨b, evb, nb⟩ := B.exists_neighbourOn_avoiding C.left v [a] (by simp; omega)
  obtain ⟨i, hi⟩ := exists_inList_of_mem hu
  obtain ⟨j, hj⟩ := exists_inList_of_mem hv
  have hinj := inList_injective xs nd
  obtain ⟨L,hL⟩ := B.clique_paths (length := 4) (inList xs) hinj
    (fun i j e => blueP _ (inList_mem xs i) _ (inList_mem xs j) (fun h => e (hinj h)))
    i j (fun h => ne (hi.symm.trans (h ▸ hj))) (by decide) (by omega)
  obtain ⟨R,hR⟩ := B.clique_paths (length := 5) C.left C.left_injective
    (fun i j e => ⟨fun h => e (C.left_injective h), C.left_clique i j e⟩)
    b a (fun h => nb (List.mem_singleton.mpr h)) (by decide) (by decide)
  have noMeet (i : Fin 5) (j : Fin 6) : L.vertex i ≠ R.vertex j := by
    intro he
    obtain ⟨k, eL⟩ := hL i
    obtain ⟨l, eR⟩ := hR j
    exact E.fresh_left _ (List.mem_append_left _ (sub (inList_mem xs k))) l (eL.symm.trans (he.trans eR))
  exact havoid ((monochromatic_iff_colour_graph colour hsym).mpr
    ⟨C.blue, containsC11_of_cross_paths L R noMeet (hi.symm ▸ eua) (hj.symm ▸ evb)⟩)

/-- Once the common-support argument yields a blue clique P and at
most four blue attachments per vertex of W, the star and the
twelve-vertex criterion finish the contradiction in either model. -/
theorem Stable17Exterior.exclude_blue_clique_group {colour : EdgeColouring 41}
    {red : Fin 3} {C : BlueCliquePair colour red 7 b} {hsym : ∀ u v, colour u v = colour v u}
    (E : Stable17Exterior C hsym) (K : GreenStarCut C)
    (havoid : ¬ MonochromaticC11 colour) (hb : 9 ≤ b)
    (blueP : ∀ u ∈ E.P, ∀ v ∈ E.P, u ≠ v → (colourGraph colour hsym C.blue).Adj u v)
    (fewW : ∀ v ∈ E.W, (colourGraph colour hsym C.blue).neighbourCountOn C.left v ≤ 4) :
    False := by
  classical
  let B := colourGraph colour hsym C.blue
  have sum := E.total
  have cap := E.blue_clique_at_most_ten havoid blueP
  have Wsize : 14 ≤ E.W.length := by omega
  obtain ⟨L, nd, sub, size, small⟩ : ∃ L : List (Fin 41), L.Nodup ∧ L ⊆ E.P ∧
      E.P.length ≤ L.length + 1 ∧ ∀ p ∈ L, B.neighbourCountOn C.left p ≤ 1 := by
    by_cases large : ∃ u ∈ E.P, 2 ≤ B.neighbourCountOn C.left u
    · obtain ⟨u, hu, du⟩ := large
      refine ⟨E.P.erase u, E.P_nodup.erase _, fun _ h => List.mem_of_mem_erase h, ?_, ?_⟩
      · rw [List.length_erase, ite_eq_left hu]
        omega
      · intro v hv
        have h := E.P_nodup.mem_erase_iff.mp hv
        exact E.blue_attachment_unique_large havoid E.P E.P_nodup (fun _ h => h)
          (by have := E.total; have := E.W_bound; omega) blueP u hu v h.2 (Ne.symm h.1) du
    · exact ⟨E.P, E.P_nodup, fun _ h => h, by omega,
        fun u hu => Classical.byContradiction (fun hd => large ⟨u, hu, by omega⟩)⟩
  have redFree (u : Fin 41) (hu : u ∈ L) (v : Fin 41) (hv : v ∈ L) :
      ¬ (colourGraph colour hsym red).Adj u v := by
    intro he
    have ne : u ≠ v := fun e => (colourGraph colour hsym red).loopless v (e ▸ he)
    exact C.red_ne_blue (he.2.symm.trans (blueP u (sub hu) v (sub hv) ne).2)
  have cross (u : Fin 41) (hu : u ∈ L) (v : Fin 41) (hv : v ∈ E.W) :
      ¬ (colourGraph colour hsym red).Adj u v := by
    have e := colour_neighbourCountOn_sum colour hsym C.left u
      (E.fresh_left u (List.mem_append_left _ (sub hu))) red C.blue C.green
      C.red_ne_blue C.red_ne_green C.blue_ne_green
    have zero := ((colourGraph colour hsym C.green).neighbourCountOn_eq_zero C.left u).mpr
      (E.P_no_green_left u (sub hu))
    rw [zero] at e
    change (colourGraph colour hsym red).neighbourCountOn C.left u + B.neighbourCountOn C.left u + 0 = 7 at e
    have h := small u hu
    exact E.no_red_edge_of_twelve K havoid hb 4 E.W E.W_nodup (by omega) (fun _ h => h)
      fewW u (sub hu) (by omega) v hv
  exact E.no_large_red_join havoid L nd sub (by omega) (by omega) redFree cross


/-- The sparse count closes once the low-blue subset of P is red
independent whenever it has at least six vertices. -/
theorem Stable17Exterior.exclude_at_most_two_high_of_independent {colour : EdgeColouring 41}
    {red : Fin 3} {C : BlueCliquePair colour red 7 b} {hsym : ∀ u v, colour u v = colour v u}
    (E : Stable17Exterior C hsym) (K : GreenStarCut C)
    (havoid : ¬ MonochromaticC11 colour) (hb : 9 ≤ b)
    (few : (E.P ++ E.W).countP (fun v => decide
      (3 ≤ (colourGraph colour hsym C.blue).neighbourCountOn C.left v)) ≤ 2)
    (redLow :
      let low := E.P.filter (fun v => decide
        ((colourGraph colour hsym C.blue).neighbourCountOn C.left v ≤ 2))
      6 ≤ low.length → ∀ u ∈ low, ∀ v ∈ low, ¬ (colourGraph colour hsym red).Adj u v) :
    False := by
  classical
  let B := colourGraph colour hsym C.blue
  let low (u : Fin 41) : Bool := decide (B.neighbourCountOn C.left u ≤ 2)
  let P₂ := E.P.filter low
  let W₂ := E.W.filter low
  have pSmall (u) (hu : u ∈ P₂) : u ∈ E.P ∧ B.neighbourCountOn C.left u ≤ 2 := by simpa [P₂,low] using hu
  have wSmall (u) (hu : u ∈ W₂) : u ∈ E.W ∧ B.neighbourCountOn C.left u ≤ 2 := by simpa [W₂,low] using hu
  have pNd : P₂.Nodup := List.Pairwise.filter _ E.P_nodup
  have wNd : W₂.Nodup := List.Pairwise.filter _ E.W_nodup
  have filterBound (xs : List (Fin 41)) :
      xs.length = (xs.filter low).length + xs.countP (fun v =>
        decide (3 ≤ B.neighbourCountOn C.left v)) := by
    have hh : (fun u => !low u) = (fun u => decide (3 ≤ B.neighbourCountOn C.left u)) := by
      funext u
      by_cases h : B.neighbourCountOn C.left u ≤ 2
      · simp [low,h,show ¬ 3 ≤ B.neighbourCountOn C.left u by omega]
      · simp [low,h,show 3 ≤ B.neighbourCountOn C.left u by omega]
    simpa only [List.countP_eq_length_filter, Bool.decide_coe, decide_not, hh] using
      List.length_eq_countP_add_countP low (l := xs)
  have pBudget := filterBound E.P
  have wBudget := filterBound E.W
  change E.P.length = P₂.length + _ at pBudget
  change E.W.length = W₂.length + _ at wBudget
  change (E.P ++ E.W).countP (fun v => decide (3 ≤ B.neighbourCountOn C.left v)) ≤ 2 at few
  rw [List.countP_append] at few
  have sum := E.total
  have wMax := E.W_bound
  have pw2 : P₂.length + W₂.length ≥ 22 := by omega
  have pMax : P₂.length ≤ 10 := by
    apply Classical.byContradiction
    intro large
    have hB : ¬ ContainsC11 B := fun h =>
      havoid ((monochromatic_iff_colour_graph colour hsym).mpr ⟨C.blue,h⟩)
    apply hB (containsC11_of_clique_list P₂ pNd (by omega) ?_)
    intro u hu v hv ne
    exact adj_blue_of_no_red_green C.red_ne_blue C.red_ne_green C.blue_ne_green ne
      (redLow (show 6 ≤ P₂.length by omega) u hu v hv)
      (E.P_no_green u (pSmall u hu).1 v (pSmall v hv).1)
  have wsize : 12 ≤ E.W.length := by omega
  have cut (u) (hu : u ∈ P₂) (v) (hv : v ∈ E.W) :
      ¬ (colourGraph colour hsym red).Adj u v := by
    have none := ((colourGraph colour hsym C.green).neighbourCountOn_eq_zero C.left u).mpr
      (E.P_no_green_left u (pSmall u hu).1)
    have hs := colour_neighbourCountOn_sum colour hsym C.left u
      (E.fresh_left u (List.mem_append_left _ (pSmall u hu).1)) red C.blue C.green
      C.red_ne_blue C.red_ne_green C.blue_ne_green
    have small := (pSmall u hu).2
    change B.neighbourCountOn C.left u ≤ 2 at small
    rw [none] at hs
    change (colourGraph colour hsym red).neighbourCountOn C.left u + B.neighbourCountOn C.left u + 0 = 7 at hs
    exact E.no_red_edge_of_twelve K havoid hb 2 W₂ wNd (by omega)
      (fun u h => (wSmall u h).1) (fun u h => (wSmall u h).2)
      u (pSmall u hu).1 (by omega) v hv
  by_cases many : 6 ≤ P₂.length
  · exact E.no_large_red_join havoid P₂ pNd (fun u h => (pSmall u h).1) (by omega) (by omega)
      (redLow many) cut
  · have len : W₂.length ≤ E.W.length := List.filter_sublist.length_le
    obtain ⟨u, hu⟩ : ∃ u, u ∈ P₂ := by
      cases h : P₂ with
      | nil => simp [h] at pw2; omega
      | cons u tail => exact ⟨u,by simp⟩
    exact E.no_large_red_join havoid [u] (by simp) (fun v hv => by
      rw [List.mem_singleton.mp hv]
      exact (pSmall u hu).1) (by omega) (by simp; omega)
      (fun v hv w hw e => by
        have h : v = w := (List.mem_singleton.mp hv).trans (List.mem_singleton.mp hw).symm
        exact (colourGraph colour hsym red).loopless w (h ▸ e))
      (fun v hv w hw => by rw [List.mem_singleton.mp hv]; exact cut u hu w hw)



/-- When every vertex of P has at most one blue attachment to the
small clique, the five common red connectors make P a blue clique.
The twelve-vertex criterion then closes the case if the blue degree
of every vertex of W into the small clique is at most four. -/
theorem Stable17Exterior.exclude_one_blue_on_P {colour : EdgeColouring 41}
    {red : Fin 3} {C : BlueCliquePair colour red 7 b} {hsym : ∀ u v, colour u v = colour v u}
    (E : Stable17Exterior C hsym) (K : GreenStarCut C)
    (havoid : ¬ MonochromaticC11 colour) (hb : 9 ≤ b)
    (lowP : ∀ p ∈ E.P, (colourGraph colour hsym C.blue).neighbourCountOn C.left p ≤ 1)
    (lowW : ∀ w ∈ E.W, (colourGraph colour hsym C.blue).neighbourCountOn C.left w ≤ 4) :
    False := by
  let R := colourGraph colour hsym red
  let f := inList E.P
  have total := E.total
  have cap := E.W_bound
  have vcount : 6 ≤ E.P.length := by omega
  have redFree := independent_of_five_common_neighbours (G := R)
    (fun h => havoid ((monochromatic_iff_colour_graph colour hsym).mpr ⟨red,h⟩))
    C.left f vcount C.left_injective (inList_injective E.P E.P_nodup)
    (fun i j => E.fresh_left _ (List.mem_append_left _ (inList_mem E.P i)) j) (by
      intro i j _
      have rdeg (v : Fin 41) (hv : v ∈ E.P) : 6 ≤ R.neighbourCountOn C.left v := by
        have s := colour_neighbourCountOn_sum colour hsym C.left v
          (E.fresh_left v (List.mem_append_left _ hv)) red C.blue C.green
          C.red_ne_blue C.red_ne_green C.blue_ne_green
        have zero := ((colourGraph colour hsym C.green).neighbourCountOn_eq_zero C.left v).mpr
          (E.P_no_green_left v hv)
        rw [zero] at s
        have lo := lowP v hv
        change R.neighbourCountOn C.left v + _ + 0 = 7 at s
        omega
      have a := rdeg (f i) (inList_mem E.P i)
      have b := rdeg (f j) (inList_mem E.P j)
      have e := R.commonNeighbourCountOn_lower C.left (f i) (f j)
      omega)
  apply E.exclude_blue_clique_group K havoid hb _ lowW
  intro u hu v hv ne
  apply adj_blue_of_no_red_green C.red_ne_blue C.red_ne_green C.blue_ne_green ne _ (E.P_no_green u hu v hv)
  obtain ⟨i, hi⟩ := exists_inList_of_mem hu
  obtain ⟨j, hj⟩ := exists_inList_of_mem hv
  rw [← hi, ← hj]
  exact redFree i j

end RamseyC11
end

section
namespace RamseyC11.RedAttachmentPaths

open RamseyC9

-- Rank the 21 possible two-element sets of missing red neighbours.
def pairMasks : List Nat :=
  (List.finRange 7).flatMap fun i =>
    ((List.finRange 7).filter (i < ·)).map fun j => 2 ^ i.val + 2 ^ j.val

def pairMask (i : Fin 21) : Nat := pairMasks[i.val]?.getD 0

def maskDegree (m : Nat) : Nat :=
  (List.finRange 7).countP (fun i => m.testBit i.val)

set_option maxRecDepth 4096 in
theorem mask_cover :
    ∀ m : Fin 128, maskDegree m.val ≤ 2 →
      ∃ p : Fin 21, ∀ i : Fin 7, m.val.testBit i.val = true → (pairMask p).testBit i.val = true :=
  by decide

theorem profile_cover (q : Fin 7 → Bool) (h : (List.finRange 7).countP q ≤ 2) :
    ∃ p : Fin 21, ∀ i : Fin 7, q i = true → (pairMask p).testBit i.val = true := by
  have hm : packMask q < 128 := packMask_bound q
  obtain ⟨p, hp⟩ := mask_cover ⟨packMask q, hm⟩ (by simpa [maskDegree, packMask_bits] using h)
  exact ⟨p, fun i e => hp i (by simpa [packMask_bits] using e)⟩

-- The intersection, the two differences and the complement determine
-- a canonical labelling for the two endpoints.
def canonicalSites (l r : Fin 21) : List (Fin 7) :=
  let indices := List.finRange 7
  let a (i : Fin 7) := (pairMask l).testBit i.val
  let b (i : Fin 7) := (pairMask r).testBit i.val
  indices.filter (fun i => a i && b i) ++ indices.filter (fun i => a i && !b i) ++
    indices.filter (fun i => !a i && b i) ++ indices.filter (fun i => !a i && !b i)

def relabel (l r : Fin 21) (i : Fin 7) : Fin 7 := (canonicalSites l r)[i.val]?.getD 0

def rightMask (l r : Fin 21) : Nat :=
  if l = r then 3 else if pairMask l &&& pairMask r = 0 then 12 else 5

theorem relabel_injective_check :
    ∀ (l r : Fin 21) (i j : Fin 7), relabel l r i = relabel l r j → i = j := by decide

theorem relabel_edge_check :
    ∀ (l r : Fin 21) (i : Fin 7),
      (pairMask l).testBit (relabel l r i).val = (3 : Nat).testBit i.val ∧
      (pairMask r).testBit (relabel l r i).val = (rightMask l r).testBit i.val := by decide

def localMask (first last : Nat) (middle : List Nat) (i : Fin 6) : Nat :=
  if i = 0 then first else if i = 5 then last else pairMask (Fin.ofNat 21 (middle[i.val-1]?.getD 0))

def choices (masks : Array Nat) (x y : Fin 6) : List (Fin 7) :=
  let missing := masks[x.val]?.getD 0 ||| masks[y.val]?.getD 0
  (List.finRange 7).filter fun i => !missing.testBit i.val

def selectRepresentatives : List (List (Fin 7)) → List (Fin 7) → Option (List (Fin 7))
  | [], _ => some []
  | options :: rest, used =>
    options.findSome? fun i =>
      if used.contains i then none else (selectRepresentatives rest (i :: used)).map (i :: ·)

def middleOrders : List (List (Fin 6)) :=
  let interior := (List.finRange 6).filter fun i => i != 0 && i != 5
  interior.flatMap fun a => (interior.erase a).flatMap fun b =>
    ((interior.erase a).erase b).map fun c =>
      [0,a,b,c,(((interior.erase a).erase b).erase c).headD 0,5]

def redWord (first last : Nat) (middle : List Nat) : List (Fin 13) :=
  let masks := (first :: middle.map (fun i => pairMask (Fin.ofNat 21 i)) ++ [last]).toArray
  let answer := middleOrders.findSome? fun order =>
    let groups := List.zipWith (choices masks) order (order.drop 1)
    (selectRepresentatives groups []).map fun chosen =>
      (List.zipWith (fun (u : Fin 6) (i : Fin 7) =>
        [Fin.ofNat 13 (7 + u.val), Fin.ofNat 13 i.val]) order chosen).flatten ++ [12]
  answer.getD []

def redEdge (first last : Nat) (middle : List Nat) (u v : Fin 13) : Bool :=
  if u.val < 7 ∧ 7 ≤ v.val then
    !(localMask first last middle (Fin.ofNat 6 (v.val - 7))).testBit u.val
  else if v.val < 7 ∧ 7 ≤ u.val then
    !(localMask first last middle (Fin.ofNat 6 (u.val - 7))).testBit v.val
  else false

def redPathCheck (first last : Nat) (middle : List Nat) : Bool :=
  let word := redWord first last middle
  decide (word.length = 11) && decide word.Nodup &&
    (word[0]?.getD 0 == 7) && (word[10]?.getD 0 == 12) &&
    (List.finRange 10).all fun i =>
      redEdge first last middle (word[i.val]?.getD 0) (word[i.val+1]?.getD 0)

/-- Fixing the first missing-pair index gives a batch whose three
remaining indices are sorted above it. Each endpoint type has 21
batches and 10,626 profiles altogether. -/
def redPathBatch (last first : Nat) : Bool :=
  (sortedMasks 21 3 first).all (fun rest => redPathCheck 3 last (first :: rest))

theorem firstMaskCases (i : Fin 21) :
    i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨
    i = 7 ∨ i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11 ∨ i = 12 ∨ i = 13 ∨
    i = 14 ∨ i = 15 ∨ i = 16 ∨ i = 17 ∨ i = 18 ∨ i = 19 ∨ i = 20 := by
  exact (by decide : ∀ i : Fin 21,
    i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨
    i = 7 ∨ i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11 ∨ i = 12 ∨ i = 13 ∨
    i = 14 ∨ i = 15 ∨ i = 16 ∨ i = 17 ∨ i = 18 ∨ i = 19 ∨ i = 20) i

end RamseyC11.RedAttachmentPaths
end

section
namespace RamseyC11.RedAttachmentPaths

set_option maxRecDepth 32000 in
set_option maxHeartbeats 200000000 in
theorem redPathBatches12 (i : Fin 21) : redPathBatch 12 i.val = true := by
  rcases firstMaskCases i with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals decide +kernel

end RamseyC11.RedAttachmentPaths
end

section
namespace RamseyC11.RedAttachmentPaths

set_option maxRecDepth 32000 in
set_option maxHeartbeats 200000000 in
theorem redPathBatches3 (i : Fin 21) : redPathBatch 3 i.val = true := by
  rcases firstMaskCases i with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals decide +kernel

end RamseyC11.RedAttachmentPaths
end

section
namespace RamseyC11.RedAttachmentPaths

set_option maxRecDepth 32000 in
set_option maxHeartbeats 200000000 in
theorem redPathBatches5 (i : Fin 21) : redPathBatch 5 i.val = true := by
  rcases firstMaskCases i with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals decide +kernel

end RamseyC11.RedAttachmentPaths
end

section
namespace RamseyC11

open RamseyC9

def supportSize (masks : List Nat) (i : Nat) : Nat :=
  masks.countP (fun m => m.testBit i)

def veryLargeCheck (cols : List Nat) : Bool :=
  if 6 ≤ supportSize cols 0 ∧ 6 ≤ supportSize cols 1 ∧
      3 ≤ supportSize cols 2 ∧ 3 ≤ supportSize cols 3 then
    attachmentCycle11Checked 7 cols
  else true

-- Sorted columns for four attachments of size at least three.
-- The batch proof below checks that this table covers every surviving profile.
def fourAdmitted : List (List Nat) :=
  [[0,0,0,0,15,15,15], [0,0,0,1,14,15,15], [0,0,0,1,15,15,15], [0,0,0,2,13,15,15],
   [0,0,0,2,15,15,15], [0,0,0,3,12,15,15], [0,0,0,3,13,14,15], [0,0,0,3,13,15,15],
   [0,0,0,3,14,15,15], [0,0,0,3,15,15,15], [0,0,0,4,11,15,15], [0,0,0,4,15,15,15],
   [0,0,0,5,10,15,15], [0,0,0,5,11,14,15], [0,0,0,5,11,15,15], [0,0,0,5,14,15,15],
   [0,0,0,5,15,15,15], [0,0,0,6,9,15,15], [0,0,0,6,11,13,15], [0,0,0,6,11,15,15],
   [0,0,0,6,13,15,15], [0,0,0,6,15,15,15], [0,0,0,7,8,15,15], [0,0,0,7,9,14,15],
   [0,0,0,7,9,15,15], [0,0,0,7,10,13,15], [0,0,0,7,10,15,15], [0,0,0,7,11,12,15],
   [0,0,0,7,11,13,14], [0,0,0,7,11,13,15], [0,0,0,7,11,14,15], [0,0,0,7,11,15,15],
   [0,0,0,7,12,15,15], [0,0,0,7,13,14,15], [0,0,0,7,13,15,15], [0,0,0,7,14,15,15],
   [0,0,0,7,15,15,15], [0,0,0,8,15,15,15], [0,0,0,9,14,15,15], [0,0,0,9,15,15,15],
   [0,0,0,10,13,15,15], [0,0,0,10,15,15,15], [0,0,0,11,12,15,15], [0,0,0,11,13,14,15],
   [0,0,0,11,13,15,15], [0,0,0,11,14,15,15], [0,0,0,11,15,15,15], [0,0,0,12,15,15,15],
   [0,0,0,13,14,15,15], [0,0,0,13,15,15,15], [0,0,0,14,15,15,15], [0,0,0,15,15,15,15],
   [0,0,1,1,14,14,15], [0,0,1,1,14,15,15], [0,0,1,1,15,15,15], [0,0,2,2,13,13,15],
   [0,0,2,2,13,15,15], [0,0,2,2,15,15,15], [0,0,4,4,11,11,15], [0,0,4,4,11,15,15],
   [0,0,4,4,15,15,15], [0,0,7,7,8,8,15], [0,0,7,8,8,15,15], [0,0,8,8,15,15,15],
   [0,1,1,1,14,14,14], [0,1,1,1,14,14,15], [0,1,1,1,14,15,15], [0,1,1,1,15,15,15],
   [0,2,2,2,13,13,13], [0,2,2,2,13,13,15], [0,2,2,2,13,15,15], [0,2,2,2,15,15,15],
   [0,4,4,4,11,11,11], [0,4,4,4,11,11,15], [0,4,4,4,11,15,15], [0,4,4,4,15,15,15],
   [0,7,7,7,8,8,8], [0,7,7,8,8,8,15], [0,7,8,8,8,15,15], [0,8,8,8,15,15,15],
   [1,1,1,1,14,14,14], [1,1,1,1,14,14,15], [1,1,1,1,14,15,15], [1,1,1,1,15,15,15],
   [2,2,2,2,13,13,13], [2,2,2,2,13,13,15], [2,2,2,2,13,15,15], [2,2,2,2,15,15,15],
   [4,4,4,4,11,11,11], [4,4,4,4,11,11,15], [4,4,4,4,11,15,15], [4,4,4,4,15,15,15],
   [7,7,7,8,8,8,8], [7,7,8,8,8,8,15], [7,8,8,8,8,15,15], [8,8,8,8,15,15,15]]

def fourHighCheck (cols : List Nat) : Bool :=
  if (List.finRange 4).all (fun i => decide (3 ≤ supportSize cols i.val)) then
    attachmentCycle11Checked 7 cols || fourAdmitted.contains cols
  else true

/-- Check a fixed prefix of the sorted seven-column census. -/
def attachmentPrefix (check : List Nat → Bool) (first second : Nat) : Bool :=
  (sortedMasks 16 5 second).all (fun tail => check (first :: second :: tail))

theorem complete_attachment_prefixes (check : List Nat → Bool) (first : Nat)
    (good : ∀ second : Fin 16, first ≤ second.val → attachmentPrefix check first second.val = true) :
    (sortedMasks 16 6 first).all (fun tail => check (first :: tail)) = true := by
  apply List.all_eq_true.mpr
  intro tail ht
  change tail ∈ ((List.range 16).filter fun x => decide (first ≤ x)).flatMap
    (fun second => (sortedMasks 16 5 second).map fun rest => second :: rest) at ht
  obtain ⟨second, hs, hm⟩ := List.mem_flatMap.mp ht
  obtain ⟨rest, hr, rfl⟩ := List.mem_map.mp hm
  obtain ⟨bound, lower⟩ := List.mem_filter.mp hs
  exact List.all_eq_true.mp (good ⟨second,List.mem_range.mp bound⟩ (of_decide_eq_true lower)) rest hr

end RamseyC11
end

section
namespace RamseyC11

set_option Elab.async false
set_option maxRecDepth 32000
set_option maxHeartbeats 0

private theorem veryLargePrefix0_0 : attachmentPrefix veryLargeCheck 0 0 = true := by decide +kernel
private theorem veryLargePrefix0_1 : attachmentPrefix veryLargeCheck 0 1 = true := by decide +kernel
private theorem veryLargePrefix0_2 : attachmentPrefix veryLargeCheck 0 2 = true := by decide +kernel
private theorem veryLargePrefix0_3 : attachmentPrefix veryLargeCheck 0 3 = true := by decide +kernel
private theorem veryLargePrefix0_4 : attachmentPrefix veryLargeCheck 0 4 = true := by decide +kernel
private theorem veryLargePrefix0_5 : attachmentPrefix veryLargeCheck 0 5 = true := by decide +kernel
private theorem veryLargePrefix0_6 : attachmentPrefix veryLargeCheck 0 6 = true := by decide +kernel
private theorem veryLargePrefix0_7 : attachmentPrefix veryLargeCheck 0 7 = true := by decide +kernel
private theorem veryLargePrefix0_8 : attachmentPrefix veryLargeCheck 0 8 = true := by decide +kernel
private theorem veryLargePrefix0_9 : attachmentPrefix veryLargeCheck 0 9 = true := by decide +kernel
private theorem veryLargePrefix0_10 : attachmentPrefix veryLargeCheck 0 10 = true := by decide +kernel
private theorem veryLargePrefix0_11 : attachmentPrefix veryLargeCheck 0 11 = true := by decide +kernel
private theorem veryLargePrefix0_12 : attachmentPrefix veryLargeCheck 0 12 = true := by decide +kernel
private theorem veryLargePrefix0_13 : attachmentPrefix veryLargeCheck 0 13 = true := by decide +kernel
private theorem veryLargePrefix0_14 : attachmentPrefix veryLargeCheck 0 14 = true := by decide +kernel
private theorem veryLargePrefix0_15 : attachmentPrefix veryLargeCheck 0 15 = true := by decide +kernel

theorem veryLargeReduced0 (second : Fin 16) (lo : 0 ≤ second.val) :
    attachmentPrefix veryLargeCheck 0 second.val = true := by
  have cases : second.val = 0 ∨ second.val = 1 ∨ second.val = 2 ∨ second.val = 3 ∨ second.val = 4 ∨ second.val = 5 ∨ second.val = 6 ∨ second.val = 7 ∨ second.val = 8 ∨ second.val = 9 ∨ second.val = 10 ∨ second.val = 11 ∨ second.val = 12 ∨ second.val = 13 ∨ second.val = 14 ∨ second.val = 15 := by omega
  rcases cases with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
  · rw [h]
    exact veryLargePrefix0_0
  · rw [h]
    exact veryLargePrefix0_1
  · rw [h]
    exact veryLargePrefix0_2
  · rw [h]
    exact veryLargePrefix0_3
  · rw [h]
    exact veryLargePrefix0_4
  · rw [h]
    exact veryLargePrefix0_5
  · rw [h]
    exact veryLargePrefix0_6
  · rw [h]
    exact veryLargePrefix0_7
  · rw [h]
    exact veryLargePrefix0_8
  · rw [h]
    exact veryLargePrefix0_9
  · rw [h]
    exact veryLargePrefix0_10
  · rw [h]
    exact veryLargePrefix0_11
  · rw [h]
    exact veryLargePrefix0_12
  · rw [h]
    exact veryLargePrefix0_13
  · rw [h]
    exact veryLargePrefix0_14
  · rw [h]
    exact veryLargePrefix0_15

private theorem fourHighPrefix0_0 : attachmentPrefix fourHighCheck 0 0 = true := by decide +kernel
private theorem fourHighPrefix0_1 : attachmentPrefix fourHighCheck 0 1 = true := by decide +kernel
private theorem fourHighPrefix0_2 : attachmentPrefix fourHighCheck 0 2 = true := by decide +kernel
private theorem fourHighPrefix0_3 : attachmentPrefix fourHighCheck 0 3 = true := by decide +kernel
private theorem fourHighPrefix0_4 : attachmentPrefix fourHighCheck 0 4 = true := by decide +kernel
private theorem fourHighPrefix0_5 : attachmentPrefix fourHighCheck 0 5 = true := by decide +kernel
private theorem fourHighPrefix0_6 : attachmentPrefix fourHighCheck 0 6 = true := by decide +kernel
private theorem fourHighPrefix0_7 : attachmentPrefix fourHighCheck 0 7 = true := by decide +kernel
private theorem fourHighPrefix0_8 : attachmentPrefix fourHighCheck 0 8 = true := by decide +kernel
private theorem fourHighPrefix0_9 : attachmentPrefix fourHighCheck 0 9 = true := by decide +kernel
private theorem fourHighPrefix0_10 : attachmentPrefix fourHighCheck 0 10 = true := by decide +kernel
private theorem fourHighPrefix0_11 : attachmentPrefix fourHighCheck 0 11 = true := by decide +kernel
private theorem fourHighPrefix0_12 : attachmentPrefix fourHighCheck 0 12 = true := by decide +kernel
private theorem fourHighPrefix0_13 : attachmentPrefix fourHighCheck 0 13 = true := by decide +kernel
private theorem fourHighPrefix0_14 : attachmentPrefix fourHighCheck 0 14 = true := by decide +kernel
private theorem fourHighPrefix0_15 : attachmentPrefix fourHighCheck 0 15 = true := by decide +kernel

theorem fourHighReduced0 (second : Fin 16) (lo : 0 ≤ second.val) :
    attachmentPrefix fourHighCheck 0 second.val = true := by
  have cases : second.val = 0 ∨ second.val = 1 ∨ second.val = 2 ∨ second.val = 3 ∨ second.val = 4 ∨ second.val = 5 ∨ second.val = 6 ∨ second.val = 7 ∨ second.val = 8 ∨ second.val = 9 ∨ second.val = 10 ∨ second.val = 11 ∨ second.val = 12 ∨ second.val = 13 ∨ second.val = 14 ∨ second.val = 15 := by omega
  rcases cases with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
  · rw [h]
    exact fourHighPrefix0_0
  · rw [h]
    exact fourHighPrefix0_1
  · rw [h]
    exact fourHighPrefix0_2
  · rw [h]
    exact fourHighPrefix0_3
  · rw [h]
    exact fourHighPrefix0_4
  · rw [h]
    exact fourHighPrefix0_5
  · rw [h]
    exact fourHighPrefix0_6
  · rw [h]
    exact fourHighPrefix0_7
  · rw [h]
    exact fourHighPrefix0_8
  · rw [h]
    exact fourHighPrefix0_9
  · rw [h]
    exact fourHighPrefix0_10
  · rw [h]
    exact fourHighPrefix0_11
  · rw [h]
    exact fourHighPrefix0_12
  · rw [h]
    exact fourHighPrefix0_13
  · rw [h]
    exact fourHighPrefix0_14
  · rw [h]
    exact fourHighPrefix0_15

end RamseyC11
end

section
namespace RamseyC11

set_option Elab.async false
set_option maxRecDepth 32000
set_option maxHeartbeats 0

private theorem veryLargePrefix1_1 : attachmentPrefix veryLargeCheck 1 1 = true := by decide +kernel
private theorem veryLargePrefix1_2 : attachmentPrefix veryLargeCheck 1 2 = true := by decide +kernel
private theorem veryLargePrefix1_3 : attachmentPrefix veryLargeCheck 1 3 = true := by decide +kernel
private theorem veryLargePrefix1_4 : attachmentPrefix veryLargeCheck 1 4 = true := by decide +kernel
private theorem veryLargePrefix1_5 : attachmentPrefix veryLargeCheck 1 5 = true := by decide +kernel
private theorem veryLargePrefix1_6 : attachmentPrefix veryLargeCheck 1 6 = true := by decide +kernel
private theorem veryLargePrefix1_7 : attachmentPrefix veryLargeCheck 1 7 = true := by decide +kernel
private theorem veryLargePrefix1_8 : attachmentPrefix veryLargeCheck 1 8 = true := by decide +kernel
private theorem veryLargePrefix1_9 : attachmentPrefix veryLargeCheck 1 9 = true := by decide +kernel
private theorem veryLargePrefix1_10 : attachmentPrefix veryLargeCheck 1 10 = true := by decide +kernel
private theorem veryLargePrefix1_11 : attachmentPrefix veryLargeCheck 1 11 = true := by decide +kernel
private theorem veryLargePrefix1_12 : attachmentPrefix veryLargeCheck 1 12 = true := by decide +kernel
private theorem veryLargePrefix1_13 : attachmentPrefix veryLargeCheck 1 13 = true := by decide +kernel
private theorem veryLargePrefix1_14 : attachmentPrefix veryLargeCheck 1 14 = true := by decide +kernel
private theorem veryLargePrefix1_15 : attachmentPrefix veryLargeCheck 1 15 = true := by decide +kernel

theorem veryLargeReduced1 (second : Fin 16) (lo : 1 ≤ second.val) :
    attachmentPrefix veryLargeCheck 1 second.val = true := by
  have cases : second.val = 1 ∨ second.val = 2 ∨ second.val = 3 ∨ second.val = 4 ∨ second.val = 5 ∨ second.val = 6 ∨ second.val = 7 ∨ second.val = 8 ∨ second.val = 9 ∨ second.val = 10 ∨ second.val = 11 ∨ second.val = 12 ∨ second.val = 13 ∨ second.val = 14 ∨ second.val = 15 := by omega
  rcases cases with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
  · rw [h]
    exact veryLargePrefix1_1
  · rw [h]
    exact veryLargePrefix1_2
  · rw [h]
    exact veryLargePrefix1_3
  · rw [h]
    exact veryLargePrefix1_4
  · rw [h]
    exact veryLargePrefix1_5
  · rw [h]
    exact veryLargePrefix1_6
  · rw [h]
    exact veryLargePrefix1_7
  · rw [h]
    exact veryLargePrefix1_8
  · rw [h]
    exact veryLargePrefix1_9
  · rw [h]
    exact veryLargePrefix1_10
  · rw [h]
    exact veryLargePrefix1_11
  · rw [h]
    exact veryLargePrefix1_12
  · rw [h]
    exact veryLargePrefix1_13
  · rw [h]
    exact veryLargePrefix1_14
  · rw [h]
    exact veryLargePrefix1_15

private theorem fourHighPrefix1_1 : attachmentPrefix fourHighCheck 1 1 = true := by decide +kernel
private theorem fourHighPrefix1_2 : attachmentPrefix fourHighCheck 1 2 = true := by decide +kernel
private theorem fourHighPrefix1_3 : attachmentPrefix fourHighCheck 1 3 = true := by decide +kernel
private theorem fourHighPrefix1_4 : attachmentPrefix fourHighCheck 1 4 = true := by decide +kernel
private theorem fourHighPrefix1_5 : attachmentPrefix fourHighCheck 1 5 = true := by decide +kernel
private theorem fourHighPrefix1_6 : attachmentPrefix fourHighCheck 1 6 = true := by decide +kernel
private theorem fourHighPrefix1_7 : attachmentPrefix fourHighCheck 1 7 = true := by decide +kernel
private theorem fourHighPrefix1_8 : attachmentPrefix fourHighCheck 1 8 = true := by decide +kernel
private theorem fourHighPrefix1_9 : attachmentPrefix fourHighCheck 1 9 = true := by decide +kernel
private theorem fourHighPrefix1_10 : attachmentPrefix fourHighCheck 1 10 = true := by decide +kernel
private theorem fourHighPrefix1_11 : attachmentPrefix fourHighCheck 1 11 = true := by decide +kernel
private theorem fourHighPrefix1_12 : attachmentPrefix fourHighCheck 1 12 = true := by decide +kernel
private theorem fourHighPrefix1_13 : attachmentPrefix fourHighCheck 1 13 = true := by decide +kernel
private theorem fourHighPrefix1_14 : attachmentPrefix fourHighCheck 1 14 = true := by decide +kernel
private theorem fourHighPrefix1_15 : attachmentPrefix fourHighCheck 1 15 = true := by decide +kernel

theorem fourHighReduced1 (second : Fin 16) (lo : 1 ≤ second.val) :
    attachmentPrefix fourHighCheck 1 second.val = true := by
  have cases : second.val = 1 ∨ second.val = 2 ∨ second.val = 3 ∨ second.val = 4 ∨ second.val = 5 ∨ second.val = 6 ∨ second.val = 7 ∨ second.val = 8 ∨ second.val = 9 ∨ second.val = 10 ∨ second.val = 11 ∨ second.val = 12 ∨ second.val = 13 ∨ second.val = 14 ∨ second.val = 15 := by omega
  rcases cases with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
  · rw [h]
    exact fourHighPrefix1_1
  · rw [h]
    exact fourHighPrefix1_2
  · rw [h]
    exact fourHighPrefix1_3
  · rw [h]
    exact fourHighPrefix1_4
  · rw [h]
    exact fourHighPrefix1_5
  · rw [h]
    exact fourHighPrefix1_6
  · rw [h]
    exact fourHighPrefix1_7
  · rw [h]
    exact fourHighPrefix1_8
  · rw [h]
    exact fourHighPrefix1_9
  · rw [h]
    exact fourHighPrefix1_10
  · rw [h]
    exact fourHighPrefix1_11
  · rw [h]
    exact fourHighPrefix1_12
  · rw [h]
    exact fourHighPrefix1_13
  · rw [h]
    exact fourHighPrefix1_14
  · rw [h]
    exact fourHighPrefix1_15

end RamseyC11
end

section
namespace RamseyC11

set_option Elab.async false
set_option maxRecDepth 32000
set_option maxHeartbeats 0

private theorem veryLargePrefix2_2 : attachmentPrefix veryLargeCheck 2 2 = true := by decide +kernel
private theorem veryLargePrefix2_3 : attachmentPrefix veryLargeCheck 2 3 = true := by decide +kernel
private theorem veryLargePrefix2_4 : attachmentPrefix veryLargeCheck 2 4 = true := by decide +kernel
private theorem veryLargePrefix2_5 : attachmentPrefix veryLargeCheck 2 5 = true := by decide +kernel
private theorem veryLargePrefix2_6 : attachmentPrefix veryLargeCheck 2 6 = true := by decide +kernel
private theorem veryLargePrefix2_7 : attachmentPrefix veryLargeCheck 2 7 = true := by decide +kernel
private theorem veryLargePrefix2_8 : attachmentPrefix veryLargeCheck 2 8 = true := by decide +kernel
private theorem veryLargePrefix2_9 : attachmentPrefix veryLargeCheck 2 9 = true := by decide +kernel
private theorem veryLargePrefix2_10 : attachmentPrefix veryLargeCheck 2 10 = true := by decide +kernel
private theorem veryLargePrefix2_11 : attachmentPrefix veryLargeCheck 2 11 = true := by decide +kernel
private theorem veryLargePrefix2_12 : attachmentPrefix veryLargeCheck 2 12 = true := by decide +kernel
private theorem veryLargePrefix2_13 : attachmentPrefix veryLargeCheck 2 13 = true := by decide +kernel
private theorem veryLargePrefix2_14 : attachmentPrefix veryLargeCheck 2 14 = true := by decide +kernel
private theorem veryLargePrefix2_15 : attachmentPrefix veryLargeCheck 2 15 = true := by decide +kernel

theorem veryLargeReduced2 (second : Fin 16) (lo : 2 ≤ second.val) :
    attachmentPrefix veryLargeCheck 2 second.val = true := by
  have cases : second.val = 2 ∨ second.val = 3 ∨ second.val = 4 ∨ second.val = 5 ∨ second.val = 6 ∨ second.val = 7 ∨ second.val = 8 ∨ second.val = 9 ∨ second.val = 10 ∨ second.val = 11 ∨ second.val = 12 ∨ second.val = 13 ∨ second.val = 14 ∨ second.val = 15 := by omega
  rcases cases with h | h | h | h | h | h | h | h | h | h | h | h | h | h
  · rw [h]
    exact veryLargePrefix2_2
  · rw [h]
    exact veryLargePrefix2_3
  · rw [h]
    exact veryLargePrefix2_4
  · rw [h]
    exact veryLargePrefix2_5
  · rw [h]
    exact veryLargePrefix2_6
  · rw [h]
    exact veryLargePrefix2_7
  · rw [h]
    exact veryLargePrefix2_8
  · rw [h]
    exact veryLargePrefix2_9
  · rw [h]
    exact veryLargePrefix2_10
  · rw [h]
    exact veryLargePrefix2_11
  · rw [h]
    exact veryLargePrefix2_12
  · rw [h]
    exact veryLargePrefix2_13
  · rw [h]
    exact veryLargePrefix2_14
  · rw [h]
    exact veryLargePrefix2_15

private theorem fourHighPrefix2_2 : attachmentPrefix fourHighCheck 2 2 = true := by decide +kernel
private theorem fourHighPrefix2_3 : attachmentPrefix fourHighCheck 2 3 = true := by decide +kernel
private theorem fourHighPrefix2_4 : attachmentPrefix fourHighCheck 2 4 = true := by decide +kernel
private theorem fourHighPrefix2_5 : attachmentPrefix fourHighCheck 2 5 = true := by decide +kernel
private theorem fourHighPrefix2_6 : attachmentPrefix fourHighCheck 2 6 = true := by decide +kernel
private theorem fourHighPrefix2_7 : attachmentPrefix fourHighCheck 2 7 = true := by decide +kernel
private theorem fourHighPrefix2_8 : attachmentPrefix fourHighCheck 2 8 = true := by decide +kernel
private theorem fourHighPrefix2_9 : attachmentPrefix fourHighCheck 2 9 = true := by decide +kernel
private theorem fourHighPrefix2_10 : attachmentPrefix fourHighCheck 2 10 = true := by decide +kernel
private theorem fourHighPrefix2_11 : attachmentPrefix fourHighCheck 2 11 = true := by decide +kernel
private theorem fourHighPrefix2_12 : attachmentPrefix fourHighCheck 2 12 = true := by decide +kernel
private theorem fourHighPrefix2_13 : attachmentPrefix fourHighCheck 2 13 = true := by decide +kernel
private theorem fourHighPrefix2_14 : attachmentPrefix fourHighCheck 2 14 = true := by decide +kernel
private theorem fourHighPrefix2_15 : attachmentPrefix fourHighCheck 2 15 = true := by decide +kernel

theorem fourHighReduced2 (second : Fin 16) (lo : 2 ≤ second.val) :
    attachmentPrefix fourHighCheck 2 second.val = true := by
  have cases : second.val = 2 ∨ second.val = 3 ∨ second.val = 4 ∨ second.val = 5 ∨ second.val = 6 ∨ second.val = 7 ∨ second.val = 8 ∨ second.val = 9 ∨ second.val = 10 ∨ second.val = 11 ∨ second.val = 12 ∨ second.val = 13 ∨ second.val = 14 ∨ second.val = 15 := by omega
  rcases cases with h | h | h | h | h | h | h | h | h | h | h | h | h | h
  · rw [h]
    exact fourHighPrefix2_2
  · rw [h]
    exact fourHighPrefix2_3
  · rw [h]
    exact fourHighPrefix2_4
  · rw [h]
    exact fourHighPrefix2_5
  · rw [h]
    exact fourHighPrefix2_6
  · rw [h]
    exact fourHighPrefix2_7
  · rw [h]
    exact fourHighPrefix2_8
  · rw [h]
    exact fourHighPrefix2_9
  · rw [h]
    exact fourHighPrefix2_10
  · rw [h]
    exact fourHighPrefix2_11
  · rw [h]
    exact fourHighPrefix2_12
  · rw [h]
    exact fourHighPrefix2_13
  · rw [h]
    exact fourHighPrefix2_14
  · rw [h]
    exact fourHighPrefix2_15

private theorem veryLargePrefix3_3 : attachmentPrefix veryLargeCheck 3 3 = true := by decide +kernel
private theorem veryLargePrefix3_4 : attachmentPrefix veryLargeCheck 3 4 = true := by decide +kernel
private theorem veryLargePrefix3_5 : attachmentPrefix veryLargeCheck 3 5 = true := by decide +kernel
private theorem veryLargePrefix3_6 : attachmentPrefix veryLargeCheck 3 6 = true := by decide +kernel
private theorem veryLargePrefix3_7 : attachmentPrefix veryLargeCheck 3 7 = true := by decide +kernel
private theorem veryLargePrefix3_8 : attachmentPrefix veryLargeCheck 3 8 = true := by decide +kernel
private theorem veryLargePrefix3_9 : attachmentPrefix veryLargeCheck 3 9 = true := by decide +kernel
private theorem veryLargePrefix3_10 : attachmentPrefix veryLargeCheck 3 10 = true := by decide +kernel
private theorem veryLargePrefix3_11 : attachmentPrefix veryLargeCheck 3 11 = true := by decide +kernel
private theorem veryLargePrefix3_12 : attachmentPrefix veryLargeCheck 3 12 = true := by decide +kernel
private theorem veryLargePrefix3_13 : attachmentPrefix veryLargeCheck 3 13 = true := by decide +kernel
private theorem veryLargePrefix3_14 : attachmentPrefix veryLargeCheck 3 14 = true := by decide +kernel
private theorem veryLargePrefix3_15 : attachmentPrefix veryLargeCheck 3 15 = true := by decide +kernel

theorem veryLargeReduced3 (second : Fin 16) (lo : 3 ≤ second.val) :
    attachmentPrefix veryLargeCheck 3 second.val = true := by
  have cases : second.val = 3 ∨ second.val = 4 ∨ second.val = 5 ∨ second.val = 6 ∨ second.val = 7 ∨ second.val = 8 ∨ second.val = 9 ∨ second.val = 10 ∨ second.val = 11 ∨ second.val = 12 ∨ second.val = 13 ∨ second.val = 14 ∨ second.val = 15 := by omega
  rcases cases with h | h | h | h | h | h | h | h | h | h | h | h | h
  · rw [h]
    exact veryLargePrefix3_3
  · rw [h]
    exact veryLargePrefix3_4
  · rw [h]
    exact veryLargePrefix3_5
  · rw [h]
    exact veryLargePrefix3_6
  · rw [h]
    exact veryLargePrefix3_7
  · rw [h]
    exact veryLargePrefix3_8
  · rw [h]
    exact veryLargePrefix3_9
  · rw [h]
    exact veryLargePrefix3_10
  · rw [h]
    exact veryLargePrefix3_11
  · rw [h]
    exact veryLargePrefix3_12
  · rw [h]
    exact veryLargePrefix3_13
  · rw [h]
    exact veryLargePrefix3_14
  · rw [h]
    exact veryLargePrefix3_15

private theorem fourHighPrefix3_3 : attachmentPrefix fourHighCheck 3 3 = true := by decide +kernel
private theorem fourHighPrefix3_4 : attachmentPrefix fourHighCheck 3 4 = true := by decide +kernel
private theorem fourHighPrefix3_5 : attachmentPrefix fourHighCheck 3 5 = true := by decide +kernel
private theorem fourHighPrefix3_6 : attachmentPrefix fourHighCheck 3 6 = true := by decide +kernel
private theorem fourHighPrefix3_7 : attachmentPrefix fourHighCheck 3 7 = true := by decide +kernel
private theorem fourHighPrefix3_8 : attachmentPrefix fourHighCheck 3 8 = true := by decide +kernel
private theorem fourHighPrefix3_9 : attachmentPrefix fourHighCheck 3 9 = true := by decide +kernel
private theorem fourHighPrefix3_10 : attachmentPrefix fourHighCheck 3 10 = true := by decide +kernel
private theorem fourHighPrefix3_11 : attachmentPrefix fourHighCheck 3 11 = true := by decide +kernel
private theorem fourHighPrefix3_12 : attachmentPrefix fourHighCheck 3 12 = true := by decide +kernel
private theorem fourHighPrefix3_13 : attachmentPrefix fourHighCheck 3 13 = true := by decide +kernel
private theorem fourHighPrefix3_14 : attachmentPrefix fourHighCheck 3 14 = true := by decide +kernel
private theorem fourHighPrefix3_15 : attachmentPrefix fourHighCheck 3 15 = true := by decide +kernel

theorem fourHighReduced3 (second : Fin 16) (lo : 3 ≤ second.val) :
    attachmentPrefix fourHighCheck 3 second.val = true := by
  have cases : second.val = 3 ∨ second.val = 4 ∨ second.val = 5 ∨ second.val = 6 ∨ second.val = 7 ∨ second.val = 8 ∨ second.val = 9 ∨ second.val = 10 ∨ second.val = 11 ∨ second.val = 12 ∨ second.val = 13 ∨ second.val = 14 ∨ second.val = 15 := by omega
  rcases cases with h | h | h | h | h | h | h | h | h | h | h | h | h
  · rw [h]
    exact fourHighPrefix3_3
  · rw [h]
    exact fourHighPrefix3_4
  · rw [h]
    exact fourHighPrefix3_5
  · rw [h]
    exact fourHighPrefix3_6
  · rw [h]
    exact fourHighPrefix3_7
  · rw [h]
    exact fourHighPrefix3_8
  · rw [h]
    exact fourHighPrefix3_9
  · rw [h]
    exact fourHighPrefix3_10
  · rw [h]
    exact fourHighPrefix3_11
  · rw [h]
    exact fourHighPrefix3_12
  · rw [h]
    exact fourHighPrefix3_13
  · rw [h]
    exact fourHighPrefix3_14
  · rw [h]
    exact fourHighPrefix3_15

end RamseyC11
end

section
namespace RamseyC11

set_option Elab.async false
set_option maxRecDepth 32000
set_option maxHeartbeats 0

private theorem veryLargePrefix4_4 : attachmentPrefix veryLargeCheck 4 4 = true := by decide +kernel
private theorem veryLargePrefix4_5 : attachmentPrefix veryLargeCheck 4 5 = true := by decide +kernel
private theorem veryLargePrefix4_6 : attachmentPrefix veryLargeCheck 4 6 = true := by decide +kernel
private theorem veryLargePrefix4_7 : attachmentPrefix veryLargeCheck 4 7 = true := by decide +kernel
private theorem veryLargePrefix4_8 : attachmentPrefix veryLargeCheck 4 8 = true := by decide +kernel
private theorem veryLargePrefix4_9 : attachmentPrefix veryLargeCheck 4 9 = true := by decide +kernel
private theorem veryLargePrefix4_10 : attachmentPrefix veryLargeCheck 4 10 = true := by decide +kernel
private theorem veryLargePrefix4_11 : attachmentPrefix veryLargeCheck 4 11 = true := by decide +kernel
private theorem veryLargePrefix4_12 : attachmentPrefix veryLargeCheck 4 12 = true := by decide +kernel
private theorem veryLargePrefix4_13 : attachmentPrefix veryLargeCheck 4 13 = true := by decide +kernel
private theorem veryLargePrefix4_14 : attachmentPrefix veryLargeCheck 4 14 = true := by decide +kernel
private theorem veryLargePrefix4_15 : attachmentPrefix veryLargeCheck 4 15 = true := by decide +kernel

theorem veryLargeReduced4 (second : Fin 16) (lo : 4 ≤ second.val) :
    attachmentPrefix veryLargeCheck 4 second.val = true := by
  have cases : second.val = 4 ∨ second.val = 5 ∨ second.val = 6 ∨ second.val = 7 ∨ second.val = 8 ∨ second.val = 9 ∨ second.val = 10 ∨ second.val = 11 ∨ second.val = 12 ∨ second.val = 13 ∨ second.val = 14 ∨ second.val = 15 := by omega
  rcases cases with h | h | h | h | h | h | h | h | h | h | h | h
  · rw [h]
    exact veryLargePrefix4_4
  · rw [h]
    exact veryLargePrefix4_5
  · rw [h]
    exact veryLargePrefix4_6
  · rw [h]
    exact veryLargePrefix4_7
  · rw [h]
    exact veryLargePrefix4_8
  · rw [h]
    exact veryLargePrefix4_9
  · rw [h]
    exact veryLargePrefix4_10
  · rw [h]
    exact veryLargePrefix4_11
  · rw [h]
    exact veryLargePrefix4_12
  · rw [h]
    exact veryLargePrefix4_13
  · rw [h]
    exact veryLargePrefix4_14
  · rw [h]
    exact veryLargePrefix4_15

private theorem fourHighPrefix4_4 : attachmentPrefix fourHighCheck 4 4 = true := by decide +kernel
private theorem fourHighPrefix4_5 : attachmentPrefix fourHighCheck 4 5 = true := by decide +kernel
private theorem fourHighPrefix4_6 : attachmentPrefix fourHighCheck 4 6 = true := by decide +kernel
private theorem fourHighPrefix4_7 : attachmentPrefix fourHighCheck 4 7 = true := by decide +kernel
private theorem fourHighPrefix4_8 : attachmentPrefix fourHighCheck 4 8 = true := by decide +kernel
private theorem fourHighPrefix4_9 : attachmentPrefix fourHighCheck 4 9 = true := by decide +kernel
private theorem fourHighPrefix4_10 : attachmentPrefix fourHighCheck 4 10 = true := by decide +kernel
private theorem fourHighPrefix4_11 : attachmentPrefix fourHighCheck 4 11 = true := by decide +kernel
private theorem fourHighPrefix4_12 : attachmentPrefix fourHighCheck 4 12 = true := by decide +kernel
private theorem fourHighPrefix4_13 : attachmentPrefix fourHighCheck 4 13 = true := by decide +kernel
private theorem fourHighPrefix4_14 : attachmentPrefix fourHighCheck 4 14 = true := by decide +kernel
private theorem fourHighPrefix4_15 : attachmentPrefix fourHighCheck 4 15 = true := by decide +kernel

theorem fourHighReduced4 (second : Fin 16) (lo : 4 ≤ second.val) :
    attachmentPrefix fourHighCheck 4 second.val = true := by
  have cases : second.val = 4 ∨ second.val = 5 ∨ second.val = 6 ∨ second.val = 7 ∨ second.val = 8 ∨ second.val = 9 ∨ second.val = 10 ∨ second.val = 11 ∨ second.val = 12 ∨ second.val = 13 ∨ second.val = 14 ∨ second.val = 15 := by omega
  rcases cases with h | h | h | h | h | h | h | h | h | h | h | h
  · rw [h]
    exact fourHighPrefix4_4
  · rw [h]
    exact fourHighPrefix4_5
  · rw [h]
    exact fourHighPrefix4_6
  · rw [h]
    exact fourHighPrefix4_7
  · rw [h]
    exact fourHighPrefix4_8
  · rw [h]
    exact fourHighPrefix4_9
  · rw [h]
    exact fourHighPrefix4_10
  · rw [h]
    exact fourHighPrefix4_11
  · rw [h]
    exact fourHighPrefix4_12
  · rw [h]
    exact fourHighPrefix4_13
  · rw [h]
    exact fourHighPrefix4_14
  · rw [h]
    exact fourHighPrefix4_15

private theorem veryLargePrefix5_5 : attachmentPrefix veryLargeCheck 5 5 = true := by decide +kernel
private theorem veryLargePrefix5_6 : attachmentPrefix veryLargeCheck 5 6 = true := by decide +kernel
private theorem veryLargePrefix5_7 : attachmentPrefix veryLargeCheck 5 7 = true := by decide +kernel
private theorem veryLargePrefix5_8 : attachmentPrefix veryLargeCheck 5 8 = true := by decide +kernel
private theorem veryLargePrefix5_9 : attachmentPrefix veryLargeCheck 5 9 = true := by decide +kernel
private theorem veryLargePrefix5_10 : attachmentPrefix veryLargeCheck 5 10 = true := by decide +kernel
private theorem veryLargePrefix5_11 : attachmentPrefix veryLargeCheck 5 11 = true := by decide +kernel
private theorem veryLargePrefix5_12 : attachmentPrefix veryLargeCheck 5 12 = true := by decide +kernel
private theorem veryLargePrefix5_13 : attachmentPrefix veryLargeCheck 5 13 = true := by decide +kernel
private theorem veryLargePrefix5_14 : attachmentPrefix veryLargeCheck 5 14 = true := by decide +kernel
private theorem veryLargePrefix5_15 : attachmentPrefix veryLargeCheck 5 15 = true := by decide +kernel

theorem veryLargeReduced5 (second : Fin 16) (lo : 5 ≤ second.val) :
    attachmentPrefix veryLargeCheck 5 second.val = true := by
  have cases : second.val = 5 ∨ second.val = 6 ∨ second.val = 7 ∨ second.val = 8 ∨ second.val = 9 ∨ second.val = 10 ∨ second.val = 11 ∨ second.val = 12 ∨ second.val = 13 ∨ second.val = 14 ∨ second.val = 15 := by omega
  rcases cases with h | h | h | h | h | h | h | h | h | h | h
  · rw [h]
    exact veryLargePrefix5_5
  · rw [h]
    exact veryLargePrefix5_6
  · rw [h]
    exact veryLargePrefix5_7
  · rw [h]
    exact veryLargePrefix5_8
  · rw [h]
    exact veryLargePrefix5_9
  · rw [h]
    exact veryLargePrefix5_10
  · rw [h]
    exact veryLargePrefix5_11
  · rw [h]
    exact veryLargePrefix5_12
  · rw [h]
    exact veryLargePrefix5_13
  · rw [h]
    exact veryLargePrefix5_14
  · rw [h]
    exact veryLargePrefix5_15

private theorem fourHighPrefix5_5 : attachmentPrefix fourHighCheck 5 5 = true := by decide +kernel
private theorem fourHighPrefix5_6 : attachmentPrefix fourHighCheck 5 6 = true := by decide +kernel
private theorem fourHighPrefix5_7 : attachmentPrefix fourHighCheck 5 7 = true := by decide +kernel
private theorem fourHighPrefix5_8 : attachmentPrefix fourHighCheck 5 8 = true := by decide +kernel
private theorem fourHighPrefix5_9 : attachmentPrefix fourHighCheck 5 9 = true := by decide +kernel
private theorem fourHighPrefix5_10 : attachmentPrefix fourHighCheck 5 10 = true := by decide +kernel
private theorem fourHighPrefix5_11 : attachmentPrefix fourHighCheck 5 11 = true := by decide +kernel
private theorem fourHighPrefix5_12 : attachmentPrefix fourHighCheck 5 12 = true := by decide +kernel
private theorem fourHighPrefix5_13 : attachmentPrefix fourHighCheck 5 13 = true := by decide +kernel
private theorem fourHighPrefix5_14 : attachmentPrefix fourHighCheck 5 14 = true := by decide +kernel
private theorem fourHighPrefix5_15 : attachmentPrefix fourHighCheck 5 15 = true := by decide +kernel

theorem fourHighReduced5 (second : Fin 16) (lo : 5 ≤ second.val) :
    attachmentPrefix fourHighCheck 5 second.val = true := by
  have cases : second.val = 5 ∨ second.val = 6 ∨ second.val = 7 ∨ second.val = 8 ∨ second.val = 9 ∨ second.val = 10 ∨ second.val = 11 ∨ second.val = 12 ∨ second.val = 13 ∨ second.val = 14 ∨ second.val = 15 := by omega
  rcases cases with h | h | h | h | h | h | h | h | h | h | h
  · rw [h]
    exact fourHighPrefix5_5
  · rw [h]
    exact fourHighPrefix5_6
  · rw [h]
    exact fourHighPrefix5_7
  · rw [h]
    exact fourHighPrefix5_8
  · rw [h]
    exact fourHighPrefix5_9
  · rw [h]
    exact fourHighPrefix5_10
  · rw [h]
    exact fourHighPrefix5_11
  · rw [h]
    exact fourHighPrefix5_12
  · rw [h]
    exact fourHighPrefix5_13
  · rw [h]
    exact fourHighPrefix5_14
  · rw [h]
    exact fourHighPrefix5_15

private theorem veryLargePrefix6_6 : attachmentPrefix veryLargeCheck 6 6 = true := by decide +kernel
private theorem veryLargePrefix6_7 : attachmentPrefix veryLargeCheck 6 7 = true := by decide +kernel
private theorem veryLargePrefix6_8 : attachmentPrefix veryLargeCheck 6 8 = true := by decide +kernel
private theorem veryLargePrefix6_9 : attachmentPrefix veryLargeCheck 6 9 = true := by decide +kernel
private theorem veryLargePrefix6_10 : attachmentPrefix veryLargeCheck 6 10 = true := by decide +kernel
private theorem veryLargePrefix6_11 : attachmentPrefix veryLargeCheck 6 11 = true := by decide +kernel
private theorem veryLargePrefix6_12 : attachmentPrefix veryLargeCheck 6 12 = true := by decide +kernel
private theorem veryLargePrefix6_13 : attachmentPrefix veryLargeCheck 6 13 = true := by decide +kernel
private theorem veryLargePrefix6_14 : attachmentPrefix veryLargeCheck 6 14 = true := by decide +kernel
private theorem veryLargePrefix6_15 : attachmentPrefix veryLargeCheck 6 15 = true := by decide +kernel

theorem veryLargeReduced6 (second : Fin 16) (lo : 6 ≤ second.val) :
    attachmentPrefix veryLargeCheck 6 second.val = true := by
  have cases : second.val = 6 ∨ second.val = 7 ∨ second.val = 8 ∨ second.val = 9 ∨ second.val = 10 ∨ second.val = 11 ∨ second.val = 12 ∨ second.val = 13 ∨ second.val = 14 ∨ second.val = 15 := by omega
  rcases cases with h | h | h | h | h | h | h | h | h | h
  · rw [h]
    exact veryLargePrefix6_6
  · rw [h]
    exact veryLargePrefix6_7
  · rw [h]
    exact veryLargePrefix6_8
  · rw [h]
    exact veryLargePrefix6_9
  · rw [h]
    exact veryLargePrefix6_10
  · rw [h]
    exact veryLargePrefix6_11
  · rw [h]
    exact veryLargePrefix6_12
  · rw [h]
    exact veryLargePrefix6_13
  · rw [h]
    exact veryLargePrefix6_14
  · rw [h]
    exact veryLargePrefix6_15

private theorem fourHighPrefix6_6 : attachmentPrefix fourHighCheck 6 6 = true := by decide +kernel
private theorem fourHighPrefix6_7 : attachmentPrefix fourHighCheck 6 7 = true := by decide +kernel
private theorem fourHighPrefix6_8 : attachmentPrefix fourHighCheck 6 8 = true := by decide +kernel
private theorem fourHighPrefix6_9 : attachmentPrefix fourHighCheck 6 9 = true := by decide +kernel
private theorem fourHighPrefix6_10 : attachmentPrefix fourHighCheck 6 10 = true := by decide +kernel
private theorem fourHighPrefix6_11 : attachmentPrefix fourHighCheck 6 11 = true := by decide +kernel
private theorem fourHighPrefix6_12 : attachmentPrefix fourHighCheck 6 12 = true := by decide +kernel
private theorem fourHighPrefix6_13 : attachmentPrefix fourHighCheck 6 13 = true := by decide +kernel
private theorem fourHighPrefix6_14 : attachmentPrefix fourHighCheck 6 14 = true := by decide +kernel
private theorem fourHighPrefix6_15 : attachmentPrefix fourHighCheck 6 15 = true := by decide +kernel

theorem fourHighReduced6 (second : Fin 16) (lo : 6 ≤ second.val) :
    attachmentPrefix fourHighCheck 6 second.val = true := by
  have cases : second.val = 6 ∨ second.val = 7 ∨ second.val = 8 ∨ second.val = 9 ∨ second.val = 10 ∨ second.val = 11 ∨ second.val = 12 ∨ second.val = 13 ∨ second.val = 14 ∨ second.val = 15 := by omega
  rcases cases with h | h | h | h | h | h | h | h | h | h
  · rw [h]
    exact fourHighPrefix6_6
  · rw [h]
    exact fourHighPrefix6_7
  · rw [h]
    exact fourHighPrefix6_8
  · rw [h]
    exact fourHighPrefix6_9
  · rw [h]
    exact fourHighPrefix6_10
  · rw [h]
    exact fourHighPrefix6_11
  · rw [h]
    exact fourHighPrefix6_12
  · rw [h]
    exact fourHighPrefix6_13
  · rw [h]
    exact fourHighPrefix6_14
  · rw [h]
    exact fourHighPrefix6_15

private theorem veryLargePrefix7_7 : attachmentPrefix veryLargeCheck 7 7 = true := by decide +kernel
private theorem veryLargePrefix7_8 : attachmentPrefix veryLargeCheck 7 8 = true := by decide +kernel
private theorem veryLargePrefix7_9 : attachmentPrefix veryLargeCheck 7 9 = true := by decide +kernel
private theorem veryLargePrefix7_10 : attachmentPrefix veryLargeCheck 7 10 = true := by decide +kernel
private theorem veryLargePrefix7_11 : attachmentPrefix veryLargeCheck 7 11 = true := by decide +kernel
private theorem veryLargePrefix7_12 : attachmentPrefix veryLargeCheck 7 12 = true := by decide +kernel
private theorem veryLargePrefix7_13 : attachmentPrefix veryLargeCheck 7 13 = true := by decide +kernel
private theorem veryLargePrefix7_14 : attachmentPrefix veryLargeCheck 7 14 = true := by decide +kernel
private theorem veryLargePrefix7_15 : attachmentPrefix veryLargeCheck 7 15 = true := by decide +kernel

theorem veryLargeReduced7 (second : Fin 16) (lo : 7 ≤ second.val) :
    attachmentPrefix veryLargeCheck 7 second.val = true := by
  have cases : second.val = 7 ∨ second.val = 8 ∨ second.val = 9 ∨ second.val = 10 ∨ second.val = 11 ∨ second.val = 12 ∨ second.val = 13 ∨ second.val = 14 ∨ second.val = 15 := by omega
  rcases cases with h | h | h | h | h | h | h | h | h
  · rw [h]
    exact veryLargePrefix7_7
  · rw [h]
    exact veryLargePrefix7_8
  · rw [h]
    exact veryLargePrefix7_9
  · rw [h]
    exact veryLargePrefix7_10
  · rw [h]
    exact veryLargePrefix7_11
  · rw [h]
    exact veryLargePrefix7_12
  · rw [h]
    exact veryLargePrefix7_13
  · rw [h]
    exact veryLargePrefix7_14
  · rw [h]
    exact veryLargePrefix7_15

private theorem fourHighPrefix7_7 : attachmentPrefix fourHighCheck 7 7 = true := by decide +kernel
private theorem fourHighPrefix7_8 : attachmentPrefix fourHighCheck 7 8 = true := by decide +kernel
private theorem fourHighPrefix7_9 : attachmentPrefix fourHighCheck 7 9 = true := by decide +kernel
private theorem fourHighPrefix7_10 : attachmentPrefix fourHighCheck 7 10 = true := by decide +kernel
private theorem fourHighPrefix7_11 : attachmentPrefix fourHighCheck 7 11 = true := by decide +kernel
private theorem fourHighPrefix7_12 : attachmentPrefix fourHighCheck 7 12 = true := by decide +kernel
private theorem fourHighPrefix7_13 : attachmentPrefix fourHighCheck 7 13 = true := by decide +kernel
private theorem fourHighPrefix7_14 : attachmentPrefix fourHighCheck 7 14 = true := by decide +kernel
private theorem fourHighPrefix7_15 : attachmentPrefix fourHighCheck 7 15 = true := by decide +kernel

theorem fourHighReduced7 (second : Fin 16) (lo : 7 ≤ second.val) :
    attachmentPrefix fourHighCheck 7 second.val = true := by
  have cases : second.val = 7 ∨ second.val = 8 ∨ second.val = 9 ∨ second.val = 10 ∨ second.val = 11 ∨ second.val = 12 ∨ second.val = 13 ∨ second.val = 14 ∨ second.val = 15 := by omega
  rcases cases with h | h | h | h | h | h | h | h | h
  · rw [h]
    exact fourHighPrefix7_7
  · rw [h]
    exact fourHighPrefix7_8
  · rw [h]
    exact fourHighPrefix7_9
  · rw [h]
    exact fourHighPrefix7_10
  · rw [h]
    exact fourHighPrefix7_11
  · rw [h]
    exact fourHighPrefix7_12
  · rw [h]
    exact fourHighPrefix7_13
  · rw [h]
    exact fourHighPrefix7_14
  · rw [h]
    exact fourHighPrefix7_15

end RamseyC11
end

section
namespace RamseyC11

set_option Elab.async false
set_option maxRecDepth 32000
set_option maxHeartbeats 0

private theorem veryLargePrefix8_8 : attachmentPrefix veryLargeCheck 8 8 = true := by decide +kernel
private theorem veryLargePrefix8_9 : attachmentPrefix veryLargeCheck 8 9 = true := by decide +kernel
private theorem veryLargePrefix8_10 : attachmentPrefix veryLargeCheck 8 10 = true := by decide +kernel
private theorem veryLargePrefix8_11 : attachmentPrefix veryLargeCheck 8 11 = true := by decide +kernel
private theorem veryLargePrefix8_12 : attachmentPrefix veryLargeCheck 8 12 = true := by decide +kernel
private theorem veryLargePrefix8_13 : attachmentPrefix veryLargeCheck 8 13 = true := by decide +kernel
private theorem veryLargePrefix8_14 : attachmentPrefix veryLargeCheck 8 14 = true := by decide +kernel
private theorem veryLargePrefix8_15 : attachmentPrefix veryLargeCheck 8 15 = true := by decide +kernel

theorem veryLargeReduced8 (second : Fin 16) (lo : 8 ≤ second.val) :
    attachmentPrefix veryLargeCheck 8 second.val = true := by
  have cases : second.val = 8 ∨ second.val = 9 ∨ second.val = 10 ∨ second.val = 11 ∨ second.val = 12 ∨ second.val = 13 ∨ second.val = 14 ∨ second.val = 15 := by omega
  rcases cases with h | h | h | h | h | h | h | h
  · rw [h]
    exact veryLargePrefix8_8
  · rw [h]
    exact veryLargePrefix8_9
  · rw [h]
    exact veryLargePrefix8_10
  · rw [h]
    exact veryLargePrefix8_11
  · rw [h]
    exact veryLargePrefix8_12
  · rw [h]
    exact veryLargePrefix8_13
  · rw [h]
    exact veryLargePrefix8_14
  · rw [h]
    exact veryLargePrefix8_15

private theorem fourHighPrefix8_8 : attachmentPrefix fourHighCheck 8 8 = true := by decide +kernel
private theorem fourHighPrefix8_9 : attachmentPrefix fourHighCheck 8 9 = true := by decide +kernel
private theorem fourHighPrefix8_10 : attachmentPrefix fourHighCheck 8 10 = true := by decide +kernel
private theorem fourHighPrefix8_11 : attachmentPrefix fourHighCheck 8 11 = true := by decide +kernel
private theorem fourHighPrefix8_12 : attachmentPrefix fourHighCheck 8 12 = true := by decide +kernel
private theorem fourHighPrefix8_13 : attachmentPrefix fourHighCheck 8 13 = true := by decide +kernel
private theorem fourHighPrefix8_14 : attachmentPrefix fourHighCheck 8 14 = true := by decide +kernel
private theorem fourHighPrefix8_15 : attachmentPrefix fourHighCheck 8 15 = true := by decide +kernel

theorem fourHighReduced8 (second : Fin 16) (lo : 8 ≤ second.val) :
    attachmentPrefix fourHighCheck 8 second.val = true := by
  have cases : second.val = 8 ∨ second.val = 9 ∨ second.val = 10 ∨ second.val = 11 ∨ second.val = 12 ∨ second.val = 13 ∨ second.val = 14 ∨ second.val = 15 := by omega
  rcases cases with h | h | h | h | h | h | h | h
  · rw [h]
    exact fourHighPrefix8_8
  · rw [h]
    exact fourHighPrefix8_9
  · rw [h]
    exact fourHighPrefix8_10
  · rw [h]
    exact fourHighPrefix8_11
  · rw [h]
    exact fourHighPrefix8_12
  · rw [h]
    exact fourHighPrefix8_13
  · rw [h]
    exact fourHighPrefix8_14
  · rw [h]
    exact fourHighPrefix8_15

private theorem veryLargePrefix9_9 : attachmentPrefix veryLargeCheck 9 9 = true := by decide +kernel
private theorem veryLargePrefix9_10 : attachmentPrefix veryLargeCheck 9 10 = true := by decide +kernel
private theorem veryLargePrefix9_11 : attachmentPrefix veryLargeCheck 9 11 = true := by decide +kernel
private theorem veryLargePrefix9_12 : attachmentPrefix veryLargeCheck 9 12 = true := by decide +kernel
private theorem veryLargePrefix9_13 : attachmentPrefix veryLargeCheck 9 13 = true := by decide +kernel
private theorem veryLargePrefix9_14 : attachmentPrefix veryLargeCheck 9 14 = true := by decide +kernel
private theorem veryLargePrefix9_15 : attachmentPrefix veryLargeCheck 9 15 = true := by decide +kernel

theorem veryLargeReduced9 (second : Fin 16) (lo : 9 ≤ second.val) :
    attachmentPrefix veryLargeCheck 9 second.val = true := by
  have cases : second.val = 9 ∨ second.val = 10 ∨ second.val = 11 ∨ second.val = 12 ∨ second.val = 13 ∨ second.val = 14 ∨ second.val = 15 := by omega
  rcases cases with h | h | h | h | h | h | h
  · rw [h]
    exact veryLargePrefix9_9
  · rw [h]
    exact veryLargePrefix9_10
  · rw [h]
    exact veryLargePrefix9_11
  · rw [h]
    exact veryLargePrefix9_12
  · rw [h]
    exact veryLargePrefix9_13
  · rw [h]
    exact veryLargePrefix9_14
  · rw [h]
    exact veryLargePrefix9_15

private theorem fourHighPrefix9_9 : attachmentPrefix fourHighCheck 9 9 = true := by decide +kernel
private theorem fourHighPrefix9_10 : attachmentPrefix fourHighCheck 9 10 = true := by decide +kernel
private theorem fourHighPrefix9_11 : attachmentPrefix fourHighCheck 9 11 = true := by decide +kernel
private theorem fourHighPrefix9_12 : attachmentPrefix fourHighCheck 9 12 = true := by decide +kernel
private theorem fourHighPrefix9_13 : attachmentPrefix fourHighCheck 9 13 = true := by decide +kernel
private theorem fourHighPrefix9_14 : attachmentPrefix fourHighCheck 9 14 = true := by decide +kernel
private theorem fourHighPrefix9_15 : attachmentPrefix fourHighCheck 9 15 = true := by decide +kernel

theorem fourHighReduced9 (second : Fin 16) (lo : 9 ≤ second.val) :
    attachmentPrefix fourHighCheck 9 second.val = true := by
  have cases : second.val = 9 ∨ second.val = 10 ∨ second.val = 11 ∨ second.val = 12 ∨ second.val = 13 ∨ second.val = 14 ∨ second.val = 15 := by omega
  rcases cases with h | h | h | h | h | h | h
  · rw [h]
    exact fourHighPrefix9_9
  · rw [h]
    exact fourHighPrefix9_10
  · rw [h]
    exact fourHighPrefix9_11
  · rw [h]
    exact fourHighPrefix9_12
  · rw [h]
    exact fourHighPrefix9_13
  · rw [h]
    exact fourHighPrefix9_14
  · rw [h]
    exact fourHighPrefix9_15

private theorem veryLargePrefix10_10 : attachmentPrefix veryLargeCheck 10 10 = true := by decide +kernel
private theorem veryLargePrefix10_11 : attachmentPrefix veryLargeCheck 10 11 = true := by decide +kernel
private theorem veryLargePrefix10_12 : attachmentPrefix veryLargeCheck 10 12 = true := by decide +kernel
private theorem veryLargePrefix10_13 : attachmentPrefix veryLargeCheck 10 13 = true := by decide +kernel
private theorem veryLargePrefix10_14 : attachmentPrefix veryLargeCheck 10 14 = true := by decide +kernel
private theorem veryLargePrefix10_15 : attachmentPrefix veryLargeCheck 10 15 = true := by decide +kernel

theorem veryLargeReduced10 (second : Fin 16) (lo : 10 ≤ second.val) :
    attachmentPrefix veryLargeCheck 10 second.val = true := by
  have cases : second.val = 10 ∨ second.val = 11 ∨ second.val = 12 ∨ second.val = 13 ∨ second.val = 14 ∨ second.val = 15 := by omega
  rcases cases with h | h | h | h | h | h
  · rw [h]
    exact veryLargePrefix10_10
  · rw [h]
    exact veryLargePrefix10_11
  · rw [h]
    exact veryLargePrefix10_12
  · rw [h]
    exact veryLargePrefix10_13
  · rw [h]
    exact veryLargePrefix10_14
  · rw [h]
    exact veryLargePrefix10_15

private theorem fourHighPrefix10_10 : attachmentPrefix fourHighCheck 10 10 = true := by decide +kernel
private theorem fourHighPrefix10_11 : attachmentPrefix fourHighCheck 10 11 = true := by decide +kernel
private theorem fourHighPrefix10_12 : attachmentPrefix fourHighCheck 10 12 = true := by decide +kernel
private theorem fourHighPrefix10_13 : attachmentPrefix fourHighCheck 10 13 = true := by decide +kernel
private theorem fourHighPrefix10_14 : attachmentPrefix fourHighCheck 10 14 = true := by decide +kernel
private theorem fourHighPrefix10_15 : attachmentPrefix fourHighCheck 10 15 = true := by decide +kernel

theorem fourHighReduced10 (second : Fin 16) (lo : 10 ≤ second.val) :
    attachmentPrefix fourHighCheck 10 second.val = true := by
  have cases : second.val = 10 ∨ second.val = 11 ∨ second.val = 12 ∨ second.val = 13 ∨ second.val = 14 ∨ second.val = 15 := by omega
  rcases cases with h | h | h | h | h | h
  · rw [h]
    exact fourHighPrefix10_10
  · rw [h]
    exact fourHighPrefix10_11
  · rw [h]
    exact fourHighPrefix10_12
  · rw [h]
    exact fourHighPrefix10_13
  · rw [h]
    exact fourHighPrefix10_14
  · rw [h]
    exact fourHighPrefix10_15

private theorem veryLargePrefix11_11 : attachmentPrefix veryLargeCheck 11 11 = true := by decide +kernel
private theorem veryLargePrefix11_12 : attachmentPrefix veryLargeCheck 11 12 = true := by decide +kernel
private theorem veryLargePrefix11_13 : attachmentPrefix veryLargeCheck 11 13 = true := by decide +kernel
private theorem veryLargePrefix11_14 : attachmentPrefix veryLargeCheck 11 14 = true := by decide +kernel
private theorem veryLargePrefix11_15 : attachmentPrefix veryLargeCheck 11 15 = true := by decide +kernel

theorem veryLargeReduced11 (second : Fin 16) (lo : 11 ≤ second.val) :
    attachmentPrefix veryLargeCheck 11 second.val = true := by
  have cases : second.val = 11 ∨ second.val = 12 ∨ second.val = 13 ∨ second.val = 14 ∨ second.val = 15 := by omega
  rcases cases with h | h | h | h | h
  · rw [h]
    exact veryLargePrefix11_11
  · rw [h]
    exact veryLargePrefix11_12
  · rw [h]
    exact veryLargePrefix11_13
  · rw [h]
    exact veryLargePrefix11_14
  · rw [h]
    exact veryLargePrefix11_15

private theorem fourHighPrefix11_11 : attachmentPrefix fourHighCheck 11 11 = true := by decide +kernel
private theorem fourHighPrefix11_12 : attachmentPrefix fourHighCheck 11 12 = true := by decide +kernel
private theorem fourHighPrefix11_13 : attachmentPrefix fourHighCheck 11 13 = true := by decide +kernel
private theorem fourHighPrefix11_14 : attachmentPrefix fourHighCheck 11 14 = true := by decide +kernel
private theorem fourHighPrefix11_15 : attachmentPrefix fourHighCheck 11 15 = true := by decide +kernel

theorem fourHighReduced11 (second : Fin 16) (lo : 11 ≤ second.val) :
    attachmentPrefix fourHighCheck 11 second.val = true := by
  have cases : second.val = 11 ∨ second.val = 12 ∨ second.val = 13 ∨ second.val = 14 ∨ second.val = 15 := by omega
  rcases cases with h | h | h | h | h
  · rw [h]
    exact fourHighPrefix11_11
  · rw [h]
    exact fourHighPrefix11_12
  · rw [h]
    exact fourHighPrefix11_13
  · rw [h]
    exact fourHighPrefix11_14
  · rw [h]
    exact fourHighPrefix11_15

private theorem veryLargePrefix12_12 : attachmentPrefix veryLargeCheck 12 12 = true := by decide +kernel
private theorem veryLargePrefix12_13 : attachmentPrefix veryLargeCheck 12 13 = true := by decide +kernel
private theorem veryLargePrefix12_14 : attachmentPrefix veryLargeCheck 12 14 = true := by decide +kernel
private theorem veryLargePrefix12_15 : attachmentPrefix veryLargeCheck 12 15 = true := by decide +kernel

theorem veryLargeReduced12 (second : Fin 16) (lo : 12 ≤ second.val) :
    attachmentPrefix veryLargeCheck 12 second.val = true := by
  have cases : second.val = 12 ∨ second.val = 13 ∨ second.val = 14 ∨ second.val = 15 := by omega
  rcases cases with h | h | h | h
  · rw [h]
    exact veryLargePrefix12_12
  · rw [h]
    exact veryLargePrefix12_13
  · rw [h]
    exact veryLargePrefix12_14
  · rw [h]
    exact veryLargePrefix12_15

private theorem fourHighPrefix12_12 : attachmentPrefix fourHighCheck 12 12 = true := by decide +kernel
private theorem fourHighPrefix12_13 : attachmentPrefix fourHighCheck 12 13 = true := by decide +kernel
private theorem fourHighPrefix12_14 : attachmentPrefix fourHighCheck 12 14 = true := by decide +kernel
private theorem fourHighPrefix12_15 : attachmentPrefix fourHighCheck 12 15 = true := by decide +kernel

theorem fourHighReduced12 (second : Fin 16) (lo : 12 ≤ second.val) :
    attachmentPrefix fourHighCheck 12 second.val = true := by
  have cases : second.val = 12 ∨ second.val = 13 ∨ second.val = 14 ∨ second.val = 15 := by omega
  rcases cases with h | h | h | h
  · rw [h]
    exact fourHighPrefix12_12
  · rw [h]
    exact fourHighPrefix12_13
  · rw [h]
    exact fourHighPrefix12_14
  · rw [h]
    exact fourHighPrefix12_15

private theorem veryLargePrefix13_13 : attachmentPrefix veryLargeCheck 13 13 = true := by decide +kernel
private theorem veryLargePrefix13_14 : attachmentPrefix veryLargeCheck 13 14 = true := by decide +kernel
private theorem veryLargePrefix13_15 : attachmentPrefix veryLargeCheck 13 15 = true := by decide +kernel

theorem veryLargeReduced13 (second : Fin 16) (lo : 13 ≤ second.val) :
    attachmentPrefix veryLargeCheck 13 second.val = true := by
  have cases : second.val = 13 ∨ second.val = 14 ∨ second.val = 15 := by omega
  rcases cases with h | h | h
  · rw [h]
    exact veryLargePrefix13_13
  · rw [h]
    exact veryLargePrefix13_14
  · rw [h]
    exact veryLargePrefix13_15

private theorem fourHighPrefix13_13 : attachmentPrefix fourHighCheck 13 13 = true := by decide +kernel
private theorem fourHighPrefix13_14 : attachmentPrefix fourHighCheck 13 14 = true := by decide +kernel
private theorem fourHighPrefix13_15 : attachmentPrefix fourHighCheck 13 15 = true := by decide +kernel

theorem fourHighReduced13 (second : Fin 16) (lo : 13 ≤ second.val) :
    attachmentPrefix fourHighCheck 13 second.val = true := by
  have cases : second.val = 13 ∨ second.val = 14 ∨ second.val = 15 := by omega
  rcases cases with h | h | h
  · rw [h]
    exact fourHighPrefix13_13
  · rw [h]
    exact fourHighPrefix13_14
  · rw [h]
    exact fourHighPrefix13_15

private theorem veryLargePrefix14_14 : attachmentPrefix veryLargeCheck 14 14 = true := by decide +kernel
private theorem veryLargePrefix14_15 : attachmentPrefix veryLargeCheck 14 15 = true := by decide +kernel

theorem veryLargeReduced14 (second : Fin 16) (lo : 14 ≤ second.val) :
    attachmentPrefix veryLargeCheck 14 second.val = true := by
  have cases : second.val = 14 ∨ second.val = 15 := by omega
  rcases cases with h | h
  · rw [h]
    exact veryLargePrefix14_14
  · rw [h]
    exact veryLargePrefix14_15

private theorem fourHighPrefix14_14 : attachmentPrefix fourHighCheck 14 14 = true := by decide +kernel
private theorem fourHighPrefix14_15 : attachmentPrefix fourHighCheck 14 15 = true := by decide +kernel

theorem fourHighReduced14 (second : Fin 16) (lo : 14 ≤ second.val) :
    attachmentPrefix fourHighCheck 14 second.val = true := by
  have cases : second.val = 14 ∨ second.val = 15 := by omega
  rcases cases with h | h
  · rw [h]
    exact fourHighPrefix14_14
  · rw [h]
    exact fourHighPrefix14_15

private theorem veryLargePrefix15_15 : attachmentPrefix veryLargeCheck 15 15 = true := by decide +kernel

theorem veryLargeReduced15 (second : Fin 16) (lo : 15 ≤ second.val) :
    attachmentPrefix veryLargeCheck 15 second.val = true := by
  have cases : second.val = 15 := by omega
  · rw [cases]
    exact veryLargePrefix15_15

private theorem fourHighPrefix15_15 : attachmentPrefix fourHighCheck 15 15 = true := by decide +kernel

theorem fourHighReduced15 (second : Fin 16) (lo : 15 ≤ second.val) :
    attachmentPrefix fourHighCheck 15 second.val = true := by
  have cases : second.val = 15 := by omega
  · rw [cases]
    exact fourHighPrefix15_15

end RamseyC11
end

section
namespace RamseyC11

open RamseyC9

private def veryLargeBatch (first : Nat) : Bool :=
  (sortedMasks 16 6 first).all (fun tail => veryLargeCheck (first :: tail))

set_option maxRecDepth 32000 in
set_option maxHeartbeats 250000000 in
private theorem veryLargeBatches (first : Fin 16) : veryLargeBatch first.val = true := by
  have cases : ∀ i : Fin 16, i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨
    i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11 ∨ i = 12 ∨ i = 13 ∨ i = 14 ∨ i = 15 := by decide
  rcases cases first with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact complete_attachment_prefixes veryLargeCheck 0 veryLargeReduced0
  · exact complete_attachment_prefixes veryLargeCheck 1 veryLargeReduced1
  · exact complete_attachment_prefixes veryLargeCheck 2 veryLargeReduced2
  · exact complete_attachment_prefixes veryLargeCheck 3 veryLargeReduced3
  · exact complete_attachment_prefixes veryLargeCheck 4 veryLargeReduced4
  · exact complete_attachment_prefixes veryLargeCheck 5 veryLargeReduced5
  · exact complete_attachment_prefixes veryLargeCheck 6 veryLargeReduced6
  · exact complete_attachment_prefixes veryLargeCheck 7 veryLargeReduced7
  · exact complete_attachment_prefixes veryLargeCheck 8 veryLargeReduced8
  · exact complete_attachment_prefixes veryLargeCheck 9 veryLargeReduced9
  · exact complete_attachment_prefixes veryLargeCheck 10 veryLargeReduced10
  · exact complete_attachment_prefixes veryLargeCheck 11 veryLargeReduced11
  · exact complete_attachment_prefixes veryLargeCheck 12 veryLargeReduced12
  · exact complete_attachment_prefixes veryLargeCheck 13 veryLargeReduced13
  · exact complete_attachment_prefixes veryLargeCheck 14 veryLargeReduced14
  · exact complete_attachment_prefixes veryLargeCheck 15 veryLargeReduced15

private def fourHighBatch (first : Nat) : Bool :=
  (sortedMasks 16 6 first).all (fun tail => fourHighCheck (first :: tail))

set_option maxRecDepth 32000 in
set_option maxHeartbeats 300000000 in
private theorem fourHighBatches (first : Fin 16) : fourHighBatch first.val = true := by
  have cases : ∀ i : Fin 16, i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨
    i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11 ∨ i = 12 ∨ i = 13 ∨ i = 14 ∨ i = 15 := by decide
  rcases cases first with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact complete_attachment_prefixes fourHighCheck 0 fourHighReduced0
  · exact complete_attachment_prefixes fourHighCheck 1 fourHighReduced1
  · exact complete_attachment_prefixes fourHighCheck 2 fourHighReduced2
  · exact complete_attachment_prefixes fourHighCheck 3 fourHighReduced3
  · exact complete_attachment_prefixes fourHighCheck 4 fourHighReduced4
  · exact complete_attachment_prefixes fourHighCheck 5 fourHighReduced5
  · exact complete_attachment_prefixes fourHighCheck 6 fourHighReduced6
  · exact complete_attachment_prefixes fourHighCheck 7 fourHighReduced7
  · exact complete_attachment_prefixes fourHighCheck 8 fourHighReduced8
  · exact complete_attachment_prefixes fourHighCheck 9 fourHighReduced9
  · exact complete_attachment_prefixes fourHighCheck 10 fourHighReduced10
  · exact complete_attachment_prefixes fourHighCheck 11 fourHighReduced11
  · exact complete_attachment_prefixes fourHighCheck 12 fourHighReduced12
  · exact complete_attachment_prefixes fourHighCheck 13 fourHighReduced13
  · exact complete_attachment_prefixes fourHighCheck 14 fourHighReduced14
  · exact complete_attachment_prefixes fourHighCheck 15 fourHighReduced15

private theorem veryLargeCheck_of_sorted {cols : List Nat} (len : cols.length = 7)
    (sorted : cols.Pairwise (· ≤ ·)) (bounded : ∀ x ∈ cols, x < 16) :
    veryLargeCheck cols = true := by
  cases cols with
  | nil => simp at len
  | cons first tail =>
    have h := List.pairwise_cons.mp sorted
    have bound (x) (hx : x ∈ tail) := And.intro (h.1 x hx) (bounded x (List.mem_cons_of_mem _ hx))
    have htail := mem_sortedMasks tail first 16 h.2 bound
    have n : tail.length = 6 := by simpa using Nat.succ.inj len
    rw [n] at htail
    exact List.all_eq_true.mp (veryLargeBatches ⟨first,bounded first (by simp)⟩) tail htail

/-- The two six-neighbour attachments and two three-neighbour
attachments can always be inserted into the seven-clique. -/
theorem c11_of_two_six_two_three {G : Graph n} (A : Fin 7 → Fin n) (f : Fin 4 → Fin n)
    (hA : Function.Injective A) (hf : Function.Injective f)
    (fresh : ∀ i j, f i ≠ A j)
    (clique : ∀ i j, i ≠ j → G.Adj (A i) (A j))
    (d₀ : 6 ≤ G.neighbourCountOn A (f 0)) (d₁ : 6 ≤ G.neighbourCountOn A (f 1))
    (d₂ : 3 ≤ G.neighbourCountOn A (f 2)) (d₃ : 3 ≤ G.neighbourCountOn A (f 3)) :
    ContainsC11 G := by
  classical
  apply Classical.byContradiction
  intro no
  let flags (j : Fin 7) (i : Fin 4) := G.neighbourProfile A (f i) j
  obtain ⟨cols,len,sorted,bounded,count,_,nocycle⟩ :=
    sorted_attachment_profiles no A f (by decide) hA hf (fun i j => Ne.symm (fresh j i))
      clique flags (fun i j e => by simpa [flags,Graph.neighbourProfile] using e)
  have sz (i : Fin 4) : supportSize cols i.val = G.neighbourCountOn A (f i) :=
    count (fun x => x i)
  have hd : 6 ≤ supportSize cols 0 ∧ 6 ≤ supportSize cols 1 ∧
      3 ≤ supportSize cols 2 ∧ 3 ≤ supportSize cols 3 :=
    ⟨(sz 0).symm ▸ d₀,(sz 1).symm ▸ d₁,(sz 2).symm ▸ d₂,(sz 3).symm ▸ d₃⟩
  have check := veryLargeCheck_of_sorted len sorted bounded
  rw [veryLargeCheck,ite_eq_left hd] at check
  exact nocycle check

theorem four_admitted_of_no_cycle {cols : List Nat} (len : cols.length = 7)
    (sorted : cols.Pairwise (· ≤ ·)) (bounded : ∀ x ∈ cols, x < 16)
    (large : ∀ i : Fin 4, 3 ≤ supportSize cols i.val)
    (no : attachmentCycle11Checked 7 cols ≠ true) : cols ∈ fourAdmitted := by
  have check : fourHighCheck cols = true := by
    cases cols with
    | nil => simp at len
    | cons first tail =>
      have h := List.pairwise_cons.mp sorted
      have bound (x) (hx : x ∈ tail) := And.intro (h.1 x hx) (bounded x (List.mem_cons_of_mem _ hx))
      have htail := mem_sortedMasks tail first 16 h.2 bound
      have n : tail.length = 6 := by simpa using Nat.succ.inj len
      rw [n] at htail
      exact List.all_eq_true.mp (fourHighBatches ⟨first,bounded first (by simp)⟩) tail htail
  have guard : (List.finRange 4).all (fun i => decide (3 ≤ supportSize cols i.val)) = true :=
    List.all_eq_true.mpr (fun i _ => decide_eq_true (large i))
  simp only [fourHighCheck,guard,ite_true,Bool.or_eq_true_iff] at check
  simpa using check.resolve_left no

end RamseyC11
end

section
namespace RamseyC11

open RamseyC9

private def hasSite (f : Fin 4 → Bool) : Bool :=
  (List.finRange 4).any f

private def fourShape (cols : List Nat) : Prop :=
  cols.countP (fun c => hasSite (fun i => c.testBit i.val)) ≤ 4 ∨
    ∃ r e : Fin 4, supportSize cols r.val = 3 ∧ ∀ i : Fin 4, i ≠ e →
      cols.all (fun c => c.testBit r.val == c.testBit i.val) = true

private instance (cols : List Nat) : Decidable (fourShape cols) :=
  inferInstanceAs (Decidable
    (cols.countP (fun c => hasSite (fun i => c.testBit i.val)) ≤ 4 ∨
      ∃ r e : Fin 4, supportSize cols r.val = 3 ∧ ∀ i : Fin 4, i ≠ e →
        cols.all (fun c => c.testBit r.val == c.testBit i.val) = true))

set_option maxRecDepth 12000 in
private theorem four_shape_table : fourAdmitted.all (fun cols => decide (fourShape cols)) = true :=
  by decide +kernel

/-- Four distinct strong attachments either use at most four sites
or have three identical triplets. -/
theorem four_high_attachment_profiles {G : Graph n} (no : ¬ ContainsC11 G)
    (A : Fin 7 → Fin n) (f : Fin 4 → Fin n) (aInj : Function.Injective A)
    (fi : Function.Injective f) (fresh : ∀ i j, f i ≠ A j)
    (clique : ∀ i j, i ≠ j → G.Adj (A i) (A j))
    (degree : ∀ i, 3 ≤ G.neighbourCountOn A (f i)) :
    (List.finRange 7).countP (fun j =>
      (List.finRange 4).any (fun i => G.neighbourProfile A (f i) j)) ≤ 4 ∨
      ∃ r e : Fin 4, G.neighbourCountOn A (f r) = 3 ∧
        ∀ i : Fin 4, i ≠ e → ∀ j : Fin 7,
          G.neighbourProfile A (f r) j = G.neighbourProfile A (f i) j := by
  classical
  let flags (j : Fin 7) (i : Fin 4) := G.neighbourProfile A (f i) j
  obtain ⟨cols,len,sorted,bounded,count,facts,nocycle⟩ :=
    sorted_attachment_profiles no A f (by decide) aInj fi (fun i j => Ne.symm (fresh j i))
      clique flags (fun i j h => by simpa [flags,Graph.neighbourProfile] using h)
  have large (i : Fin 4) : 3 ≤ supportSize cols i.val := by
    rw [supportSize,count (fun f => f i)]
    exact degree i
  have admissible := four_admitted_of_no_cycle len sorted bounded large nocycle
  have shape : fourShape cols := of_decide_eq_true (List.all_eq_true.mp four_shape_table cols admissible)
  rcases shape with small | ⟨r,e,sz,eq⟩
  · exact Or.inl ((count hasSite) ▸ small)
  · have d : supportSize cols r.val = G.neighbourCountOn A (f r) := count (fun f => f r)
    refine Or.inr ⟨r,e,d.symm ▸ sz,fun i ne j => ?_⟩
    exact facts (fun x => x r = x i)
      (fun c hc => beq_iff_eq.mp (List.all_eq_true.mp (eq i ne) c hc)) j

private theorem choose_cover {α : Type} {s : Nat} [DecidableEq α] (L : List α) (nd : L.Nodup)
    (len : s ≤ L.length) (samples : List α) (samplesLen : samples.length ≤ s) (members : samples ⊆ L) :
    ∃ f : Fin s → α, Function.Injective f ∧ (∀ i, f i ∈ L) ∧ ∀ x ∈ samples, ∃ j, f j = x := by
  let S := L.filter (fun x => decide (x ∈ samples))
  let T := L.filter (fun x => decide (x ∉ samples))
  have hS (x) (hx : x ∈ samples) : x ∈ S := by simp [S,hx,members hx]
  have cap : S.length ≤ s :=
    Nat.le_trans (List.Nodup.length_le_of_subset (List.Pairwise.filter _ nd : S.Nodup)
      (show S ⊆ samples from fun _ h => by simpa only [decide_eq_true_eq] using (List.mem_filter.mp h).2))
      samplesLen
  let joined := S ++ T
  have jNd : joined.Nodup :=
    List.nodup_append.mpr ⟨List.Pairwise.filter _ nd,List.Pairwise.filter _ nd,fun x hx y hy e => by
      have h : x ∈ samples := by simpa only [decide_eq_true_eq] using (List.mem_filter.mp hx).2
      have g : y ∉ samples := by simpa only [decide_eq_true_eq] using (List.mem_filter.mp hy).2
      exact g (e ▸ h)⟩
  have sub : L ⊆ joined := by
    intro x hx
    by_cases h : x ∈ samples <;> simp [joined,S,T,hx,h]
  have length : s ≤ joined.length := Nat.le_trans len (nd.length_le_of_subset sub)
  let f := inList joined ∘ Fin.castLE length
  refine ⟨f,(inList_injective joined jNd).comp
    (fun _ _ h => Fin.ext (congrArg (fun i : Fin joined.length => i.val) h)),?_,?_⟩
  · intro i
    have h : f i ∈ joined := inList_mem _ _
    exact (List.mem_append.mp h).elim (fun e => (List.mem_filter.mp e).1)
      (fun e => (List.mem_filter.mp e).1)
  · intro x hx
    obtain ⟨j,h⟩ := exists_inList_of_mem (hS x hx)
    refine ⟨Fin.castLE cap j,?_⟩
    change (S ++ T)[j.val]'(by have := j.isLt; simp; omega) = x
    rw [List.getElem_append_left j.isLt]
    exact h

/-- The blue sites in the union of the supports of a list of exterior vertices. -/
noncomputable def blueSupportUnion (G : Graph n) (A : Fin 7 → Fin n) (L : List (Fin n)) : Nat :=
  (List.finRange 7).countP fun j => L.any (fun x => G.neighbourProfile A x j)

private theorem four_cover_union {G : Graph n} (A : Fin 7 → Fin n) (L : List (Fin n))
    (nd : L.Nodup) (size : 4 ≤ L.length) (spread : 4 < blueSupportUnion G A L)
    (degree : ∀ x ∈ L, 3 ≤ G.neighbourCountOn A x) :
    ∃ f : Fin 4 → Fin n, Function.Injective f ∧ (∀ i, f i ∈ L) ∧
      4 < (List.finRange 7).countP (fun j =>
        (List.finRange 4).any (fun i => G.neighbourProfile A (f i) j)) := by
  classical
  obtain ⟨u,hu,_⟩ := find_outside (used := []) nd (by simp; omega)
  let p := G.neighbourProfile A u
  let S := (List.finRange 7).filter p
  let outside (j : Fin 7) := !p j && L.any (fun x => G.neighbourProfile A x j)
  let T := (List.finRange 7).filter outside
  have good : 3 ≤ S.length := by
    have d := degree u hu
    change 3 ≤ (List.finRange 7).countP p at d
    simpa only [List.countP_eq_length_filter] using d
  have budget : 5 ≤ S.length + T.length := by
    have decom (j : Fin 7) :
        (L.any fun x => G.neighbourProfile A x j) = (p j || outside j) := by
      by_cases b : p j = true
      · have ht : (L.any fun x => G.neighbourProfile A x j) = true :=
          List.any_eq_true.mpr ⟨u,hu,b⟩
        simp [ht,b]
      · simp [outside,b]
    have le := List.Nodup.length_le_of_subset (List.Pairwise.filter _ (List.nodup_finRange 7))
      (show (List.finRange 7).filter (fun j => L.any (fun x => G.neighbourProfile A x j)) ⊆ S ++ T from by
        intro j hj
        have h := (List.mem_filter.mp hj).2
        rw [decom] at h
        rcases Bool.or_eq_true_iff.mp h with h | h
        · exact List.mem_append_left _ (List.mem_filter.mpr ⟨List.mem_finRange _,h⟩)
        · exact List.mem_append_right _ (List.mem_filter.mpr ⟨List.mem_finRange _,h⟩))
    rw [List.length_append,← List.countP_eq_length_filter] at le
    change blueSupportUnion G A L ≤ S.length + T.length at le
    omega
  let k := 5 - S.length
  have enough : k ≤ T.length := by omega
  have kcap : k ≤ 2 := by omega
  let extra (i : Fin k) := inList T (Fin.castLE enough i)
  have exInj : Function.Injective extra :=
    (inList_injective T (List.Pairwise.filter _ (List.nodup_finRange 7))).comp
      (fun _ _ e => Fin.ext (congrArg (fun i : Fin T.length => i.val) e))
  have tex (i) : outside (extra i) = true := (List.mem_filter.mp (inList_mem T (Fin.castLE enough i))).2
  have hit (i) : ∃ x ∈ L, G.neighbourProfile A x (extra i) = true :=
    List.any_eq_true.mp (Bool.and_eq_true_iff.mp (tex i)).2
  let q (i : Fin k) := Classical.choose (hit i)
  have qspec (i) : q i ∈ L ∧ G.neighbourProfile A (q i) (extra i) = true :=
    Classical.choose_spec (hit i)
  let samples := u :: (List.finRange k).map q
  have len : samples.length ≤ 4 := by simp [samples]; omega
  have ms : samples ⊆ L := by
    intro x hx
    rcases List.mem_cons.mp hx with rfl | h
    · exact hu
    · obtain ⟨i,_,rfl⟩ := List.mem_map.mp h
      exact (qspec i).1
  obtain ⟨f,fi,fm,cover⟩ := choose_cover L nd size samples len ms
  refine ⟨f,fi,fm,?_⟩
  let active := (List.finRange 7).filter fun j =>
    (List.finRange 4).any (fun i => G.neighbourProfile A (f i) j)
  let drawn := S ++ (List.finRange k).map extra
  have dn : drawn.Nodup := List.nodup_append.mpr ⟨List.Pairwise.filter _ (List.nodup_finRange 7),
    List.pairwise_map.mpr ((List.nodup_finRange k).imp (fun h e => h (exInj e))),by
      intro x hx y hy e
      obtain ⟨i,_,rfl⟩ := List.mem_map.mp hy
      have h : p (extra i) = true := (List.mem_filter.mp (e ▸ hx)).2
      have he := (Bool.and_eq_true_iff.mp (tex i)).1
      simp [h] at he⟩
  have covered : drawn ⊆ active := by
    intro j hj
    have ha : (List.finRange 4).any (fun i => G.neighbourProfile A (f i) j) = true := by
      rcases List.mem_append.mp hj with inS | inExtra
      · obtain ⟨i,hi⟩ := cover u (by simp [samples])
        exact List.any_eq_true.mpr ⟨i,List.mem_finRange _,hi.symm ▸ (List.mem_filter.mp inS).2⟩
      · obtain ⟨i,_,rfl⟩ := List.mem_map.mp inExtra
        obtain ⟨r,hr⟩ := cover (q i) (by simp [samples])
        exact List.any_eq_true.mpr ⟨r,List.mem_finRange _,hr.symm ▸ (qspec i).2⟩
    exact List.mem_filter.mpr ⟨List.mem_finRange _,ha⟩
  have le := dn.length_le_of_subset covered
  change 4 < (List.finRange 7).countP _
  rw [List.countP_eq_length_filter]
  change 4 < active.length
  simp only [drawn,List.length_append,List.length_map,List.length_finRange] at le
  omega
/-- The two forms of the strong supports isolated by the insertion check. -/
def StrongSupportDichotomy (G : Graph n) (A : Fin 7 → Fin n) (L : List (Fin n)) : Prop :=
  blueSupportUnion G A L ≤ 4 ∨ ∃ rep exception : Fin n,
    rep ∈ L ∧ exception ∈ L ∧ G.neighbourCountOn A rep = 3 ∧
    (∀ x ∈ L, x ≠ exception → ∀ j : Fin 7,
      G.neighbourProfile A rep j = G.neighbourProfile A x j) ∧
    (∃ j : Fin 7, G.Adj exception (A j) ∧ ¬ G.Adj rep (A j))

/-- If the union of strong supports exceeds four sites, then all
strong supports except one agree with a common triplet. -/
theorem high_attachment_profile_dichotomy {G : Graph n} (no : ¬ ContainsC11 G)
    (A : Fin 7 → Fin n) (L : List (Fin n))
    (aInj : Function.Injective A) (nd : L.Nodup) (len : 4 ≤ L.length)
    (fresh : ∀ x ∈ L, ∀ j, x ≠ A j)
    (clique : ∀ i j, i ≠ j → G.Adj (A i) (A j))
    (degree : ∀ x ∈ L, 3 ≤ G.neighbourCountOn A x) :
    StrongSupportDichotomy G A L := by
  classical
  by_cases cap : blueSupportUnion G A L ≤ 4
  · exact Or.inl cap
  obtain ⟨f,fi,fm,hu⟩ := four_cover_union A L nd len (show 4 < blueSupportUnion G A L by omega) degree
  have four (g : Fin 4 → Fin n) (gi : Function.Injective g) (gm : ∀ i, g i ∈ L)
      (sp : 4 < (List.finRange 7).countP (fun j =>
        (List.finRange 4).any (fun i => G.neighbourProfile A (g i) j))) :
      ∃ rep exc : Fin 4, G.neighbourCountOn A (g rep) = 3 ∧
        ∀ i : Fin 4, i ≠ exc → ∀ j, G.neighbourProfile A (g rep) j = G.neighbourProfile A (g i) j := by
    exact (four_high_attachment_profiles no A g aInj gi (fun i => fresh _ (gm i))
      clique (fun i => degree _ (gm i))).resolve_left (by omega)
  obtain ⟨r,e,sz,eq⟩ := four f fi fm hu
  have spill : ∃ j : Fin 7, G.Adj (f e) (A j) ∧ ¬ G.Adj (f r) (A j) := by
    apply Classical.byContradiction
    intro h
    have sub (j) (he : G.neighbourProfile A (f e) j = true) : G.neighbourProfile A (f r) j = true := by
      have adj : G.Adj (f e) (A j) := by simpa [Graph.neighbourProfile] using he
      have hr : G.Adj (f r) (A j) := Classical.byContradiction fun n => h ⟨j,adj,n⟩
      simpa [Graph.neighbourProfile] using hr
    have le : (List.finRange 7).countP (fun j =>
        (List.finRange 4).any (fun i => G.neighbourProfile A (f i) j)) ≤ G.neighbourCountOn A (f r) := by
      apply List.countP_mono_left
      intro j _ hj
      obtain ⟨i,_,hi⟩ := List.any_eq_true.mp hj
      by_cases he : i = e
      · exact sub j (he ▸ hi)
      · exact (eq i he j).trans hi
    omega
  refine Or.inr ⟨f r,f e,fm r,fm e,sz,?_,spill⟩
  intro x hx ne
  by_cases hit : ∃ i, f i = x
  · obtain ⟨i,hi⟩ := hit
    exact fun j => hi ▸ eq i (fun h => ne (hi.symm.trans (congrArg f h))) j
  obtain ⟨pick,pInj,pFresh⟩ := choose_indices (n := 4) (s := 2) [e] (by simp)
  let g : Fin 4 → Fin n := Fin.lastCases x (Fin.lastCases (f e) (f ∘ pick))
  have g0 (i : Fin 2) : g i.castSucc.castSucc = f (pick i) := by
    simp only [g,Fin.lastCases_castSucc,Function.comp_apply]
  have g2 : g 2 = f e := rfl
  have g3 : g 3 = x := rfl
  have covered : ∀ i : Fin 4, (∃ j : Fin 2, i = j.castSucc.castSucc) ∨ i = 2 ∨ i = 3 := by decide
  have gi : Function.Injective g := by
    apply injective_lastCases
    · exact injective_lastCases (f e) (fi.comp pInj)
        (fun i h => pFresh i (List.mem_singleton.mpr (fi h)))
    · intro i
      induction i using Fin.lastCases with
      | last => exact fun h => hit ⟨e,h⟩
      | cast i =>
        intro h
        simp only [Fin.lastCases_castSucc,Function.comp_apply] at h
        exact hit ⟨pick i,h⟩
  have gm (i) : g i ∈ L := by
    rcases covered i with ⟨j,rfl⟩ | rfl | rfl
    · rw [g0]; exact fm _
    · exact fm _
    · exact hx
  have copy (i : Fin 2) (j : Fin 7) : G.neighbourProfile A (f r) j =
      G.neighbourProfile A (g i.castSucc.castSucc) j := by
    rw [g0]
    exact eq _ (fun h => pFresh _ (List.mem_singleton.mpr h)) _
  have hle : (List.finRange 7).countP (fun j =>
    (List.finRange 4).any (fun i => G.neighbourProfile A (f i) j)) ≤
      (List.finRange 7).countP (fun j =>
        (List.finRange 4).any (fun i => G.neighbourProfile A (g i) j)) := by
    apply List.countP_mono_left
    intro j _ h
    obtain ⟨i,_,hi⟩ := List.any_eq_true.mp h
    apply List.any_eq_true.mpr
    by_cases e' : i = e
    · exact ⟨2,List.mem_finRange _,g2.symm ▸ (e' ▸ hi)⟩
    · refine ⟨(0 : Fin 2).castSucc.castSucc,List.mem_finRange _,?_⟩
      exact (copy 0 j).symm.trans ((eq i e' j).trans hi)
  obtain ⟨s,u,_,agree⟩ := four g gi gm (by omega)
  have forbidden : u = 2 := by
    apply Classical.byContradiction
    intro hn
    obtain ⟨i,hi⟩ : ∃ i : Fin 2, i.castSucc.castSucc ≠ u := by
      exact (by decide : ∀ u : Fin 4, ∃ i : Fin 2, i.castSucc.castSucc ≠ u) u
    obtain ⟨j,hj,nj⟩ := spill
    have h := (copy i j).trans ((agree _ hi j).symm.trans (agree 2 (Ne.symm hn) j))
    rw [g2] at h
    have a : G.neighbourProfile A (f e) j = true := by simpa [Graph.neighbourProfile] using hj
    have b : G.neighbourProfile A (f r) j = false := by simpa [Graph.neighbourProfile] using nj
    rw [a,b] at h
    contradiction
  subst u
  intro j
  exact (copy 0 j).trans ((agree _ (by decide) j).symm.trans (agree 3 (by decide) j))

/-- The dichotomy applies to all strong vertices of a regular core. -/
theorem Stable17Exterior.strong_support_dichotomy {colour : EdgeColouring 41} {red : Fin 3}
    {C : BlueCliquePair colour red 7 10} {hsym : ∀ u v, colour u v = colour v u}
    (E : Stable17Exterior C hsym) (havoid : ¬ MonochromaticC11 colour)
    (many : 5 ≤ (E.P ++ E.W).countP (fun v => decide
      (3 ≤ (colourGraph colour hsym C.blue).neighbourCountOn C.left v))) :
    let B := colourGraph colour hsym C.blue
    StrongSupportDichotomy B C.left
      ((E.P ++ E.W).filter fun v => decide (3 ≤ B.neighbourCountOn C.left v)) := by
  let B := colourGraph colour hsym C.blue
  let L := (E.P ++ E.W).filter fun v => decide (3 ≤ B.neighbourCountOn C.left v)
  have hL (v : Fin 41) (h : v ∈ L) : v ∈ E.P ++ E.W ∧ 3 ≤ B.neighbourCountOn C.left v :=
    by simpa only [L,List.mem_filter,decide_eq_true_eq] using h
  have nd : (E.P ++ E.W).Nodup := List.nodup_append.mpr ⟨E.P_nodup,E.W_nodup,
    fun u hu v hv e => E.separate u hu (e ▸ hv)⟩
  exact high_attachment_profile_dichotomy
    (fun h => havoid ((monochromatic_iff_colour_graph colour hsym).mpr ⟨C.blue,h⟩))
    C.left L C.left_injective (List.Pairwise.filter _ nd) (by
      exact Nat.le_trans (by decide : 4 ≤ 5)
        (by simpa only [L,← List.countP_eq_length_filter] using many))
    (fun v h => E.fresh_left v (hL v h).1)
    (fun i j ne => ⟨fun e => ne (C.left_injective e),C.left_clique i j ne⟩)
    (fun v h => (hL v h).2)

private def activeFirstThree (p : Fin 4 → Bool) : Bool :=
  (List.finRange 3).any (fun i => p i.castSucc)

private def spillFlag (p : Fin 4 → Bool) : Bool := !activeFirstThree p && p 3

private def spillCheck (cols : List Nat) : Bool :=
  if cols.countP (fun m => activeFirstThree (fun j => m.testBit j.val)) = 4 ∧
    3 ≤ supportSize cols 0 ∧ 3 ≤ supportSize cols 1 ∧ 3 ≤ supportSize cols 2 ∧
    supportSize cols 3 = 2 ∧ 0 < cols.countP (fun m => spillFlag (fun j => m.testBit j.val))
  then attachmentCycle11Checked 7 cols else true

private def spillBatch (first : Nat) : Bool :=
  (sortedMasks 16 6 first).all (fun tail => spillCheck (first :: tail))

section
set_option Elab.async false
set_option maxRecDepth 32000
set_option maxHeartbeats 0

private theorem spillPrefix0_0 :
    attachmentPrefix spillCheck 0 0 = true := by decide +kernel
private theorem spillPrefix0_1 :
    attachmentPrefix spillCheck 0 1 = true := by decide +kernel
private theorem spillPrefix0_2 :
    attachmentPrefix spillCheck 0 2 = true := by decide +kernel
private theorem spillPrefix0_3 :
    attachmentPrefix spillCheck 0 3 = true := by decide +kernel
private theorem spillPrefix0_4 :
    attachmentPrefix spillCheck 0 4 = true := by decide +kernel
private theorem spillPrefix0_5 :
    attachmentPrefix spillCheck 0 5 = true := by decide +kernel
private theorem spillPrefix0_6 :
    attachmentPrefix spillCheck 0 6 = true := by decide +kernel
private theorem spillPrefix0_7 :
    attachmentPrefix spillCheck 0 7 = true := by decide +kernel
private theorem spillPrefix0_8 :
    attachmentPrefix spillCheck 0 8 = true := by decide +kernel
private theorem spillPrefix0_9 :
    attachmentPrefix spillCheck 0 9 = true := by decide +kernel
private theorem spillPrefix0_10 :
    attachmentPrefix spillCheck 0 10 = true := by decide +kernel
private theorem spillPrefix0_11 :
    attachmentPrefix spillCheck 0 11 = true := by decide +kernel
private theorem spillPrefix0_12 :
    attachmentPrefix spillCheck 0 12 = true := by decide +kernel
private theorem spillPrefix0_13 :
    attachmentPrefix spillCheck 0 13 = true := by decide +kernel
private theorem spillPrefix0_14 :
    attachmentPrefix spillCheck 0 14 = true := by decide +kernel
private theorem spillPrefix0_15 :
    attachmentPrefix spillCheck 0 15 = true := by decide +kernel

private theorem spillFirst0 : spillBatch 0 = true := by
  apply complete_attachment_prefixes spillCheck 0
  intro second lo
  have cases : second.val = 0 ∨ second.val = 1 ∨ second.val = 2 ∨ second.val = 3 ∨ second.val = 4 ∨ second.val = 5 ∨ second.val = 6 ∨ second.val = 7 ∨ second.val = 8 ∨ second.val = 9 ∨ second.val = 10 ∨ second.val = 11 ∨ second.val = 12 ∨ second.val = 13 ∨ second.val = 14 ∨ second.val = 15 := by omega
  rcases cases with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
  · rw [h]
    exact spillPrefix0_0
  · rw [h]
    exact spillPrefix0_1
  · rw [h]
    exact spillPrefix0_2
  · rw [h]
    exact spillPrefix0_3
  · rw [h]
    exact spillPrefix0_4
  · rw [h]
    exact spillPrefix0_5
  · rw [h]
    exact spillPrefix0_6
  · rw [h]
    exact spillPrefix0_7
  · rw [h]
    exact spillPrefix0_8
  · rw [h]
    exact spillPrefix0_9
  · rw [h]
    exact spillPrefix0_10
  · rw [h]
    exact spillPrefix0_11
  · rw [h]
    exact spillPrefix0_12
  · rw [h]
    exact spillPrefix0_13
  · rw [h]
    exact spillPrefix0_14
  · rw [h]
    exact spillPrefix0_15

private theorem spillPrefix1_1 :
    attachmentPrefix spillCheck 1 1 = true := by decide +kernel
private theorem spillPrefix1_2 :
    attachmentPrefix spillCheck 1 2 = true := by decide +kernel
private theorem spillPrefix1_3 :
    attachmentPrefix spillCheck 1 3 = true := by decide +kernel
private theorem spillPrefix1_4 :
    attachmentPrefix spillCheck 1 4 = true := by decide +kernel
private theorem spillPrefix1_5 :
    attachmentPrefix spillCheck 1 5 = true := by decide +kernel
private theorem spillPrefix1_6 :
    attachmentPrefix spillCheck 1 6 = true := by decide +kernel
private theorem spillPrefix1_7 :
    attachmentPrefix spillCheck 1 7 = true := by decide +kernel
private theorem spillPrefix1_8 :
    attachmentPrefix spillCheck 1 8 = true := by decide +kernel
private theorem spillPrefix1_9 :
    attachmentPrefix spillCheck 1 9 = true := by decide +kernel
private theorem spillPrefix1_10 :
    attachmentPrefix spillCheck 1 10 = true := by decide +kernel
private theorem spillPrefix1_11 :
    attachmentPrefix spillCheck 1 11 = true := by decide +kernel
private theorem spillPrefix1_12 :
    attachmentPrefix spillCheck 1 12 = true := by decide +kernel
private theorem spillPrefix1_13 :
    attachmentPrefix spillCheck 1 13 = true := by decide +kernel
private theorem spillPrefix1_14 :
    attachmentPrefix spillCheck 1 14 = true := by decide +kernel
private theorem spillPrefix1_15 :
    attachmentPrefix spillCheck 1 15 = true := by decide +kernel

private theorem spillFirst1 : spillBatch 1 = true := by
  apply complete_attachment_prefixes spillCheck 1
  intro second lo
  have cases : second.val = 1 ∨ second.val = 2 ∨ second.val = 3 ∨ second.val = 4 ∨ second.val = 5 ∨ second.val = 6 ∨ second.val = 7 ∨ second.val = 8 ∨ second.val = 9 ∨ second.val = 10 ∨ second.val = 11 ∨ second.val = 12 ∨ second.val = 13 ∨ second.val = 14 ∨ second.val = 15 := by omega
  rcases cases with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
  · rw [h]
    exact spillPrefix1_1
  · rw [h]
    exact spillPrefix1_2
  · rw [h]
    exact spillPrefix1_3
  · rw [h]
    exact spillPrefix1_4
  · rw [h]
    exact spillPrefix1_5
  · rw [h]
    exact spillPrefix1_6
  · rw [h]
    exact spillPrefix1_7
  · rw [h]
    exact spillPrefix1_8
  · rw [h]
    exact spillPrefix1_9
  · rw [h]
    exact spillPrefix1_10
  · rw [h]
    exact spillPrefix1_11
  · rw [h]
    exact spillPrefix1_12
  · rw [h]
    exact spillPrefix1_13
  · rw [h]
    exact spillPrefix1_14
  · rw [h]
    exact spillPrefix1_15

private theorem spillPrefix2_2 :
    attachmentPrefix spillCheck 2 2 = true := by decide +kernel
private theorem spillPrefix2_3 :
    attachmentPrefix spillCheck 2 3 = true := by decide +kernel
private theorem spillPrefix2_4 :
    attachmentPrefix spillCheck 2 4 = true := by decide +kernel
private theorem spillPrefix2_5 :
    attachmentPrefix spillCheck 2 5 = true := by decide +kernel
private theorem spillPrefix2_6 :
    attachmentPrefix spillCheck 2 6 = true := by decide +kernel
private theorem spillPrefix2_7 :
    attachmentPrefix spillCheck 2 7 = true := by decide +kernel
private theorem spillPrefix2_8 :
    attachmentPrefix spillCheck 2 8 = true := by decide +kernel
private theorem spillPrefix2_9 :
    attachmentPrefix spillCheck 2 9 = true := by decide +kernel
private theorem spillPrefix2_10 :
    attachmentPrefix spillCheck 2 10 = true := by decide +kernel
private theorem spillPrefix2_11 :
    attachmentPrefix spillCheck 2 11 = true := by decide +kernel
private theorem spillPrefix2_12 :
    attachmentPrefix spillCheck 2 12 = true := by decide +kernel
private theorem spillPrefix2_13 :
    attachmentPrefix spillCheck 2 13 = true := by decide +kernel
private theorem spillPrefix2_14 :
    attachmentPrefix spillCheck 2 14 = true := by decide +kernel
private theorem spillPrefix2_15 :
    attachmentPrefix spillCheck 2 15 = true := by decide +kernel

private theorem spillFirst2 : spillBatch 2 = true := by
  apply complete_attachment_prefixes spillCheck 2
  intro second lo
  have cases : second.val = 2 ∨ second.val = 3 ∨ second.val = 4 ∨ second.val = 5 ∨ second.val = 6 ∨ second.val = 7 ∨ second.val = 8 ∨ second.val = 9 ∨ second.val = 10 ∨ second.val = 11 ∨ second.val = 12 ∨ second.val = 13 ∨ second.val = 14 ∨ second.val = 15 := by omega
  rcases cases with h | h | h | h | h | h | h | h | h | h | h | h | h | h
  · rw [h]
    exact spillPrefix2_2
  · rw [h]
    exact spillPrefix2_3
  · rw [h]
    exact spillPrefix2_4
  · rw [h]
    exact spillPrefix2_5
  · rw [h]
    exact spillPrefix2_6
  · rw [h]
    exact spillPrefix2_7
  · rw [h]
    exact spillPrefix2_8
  · rw [h]
    exact spillPrefix2_9
  · rw [h]
    exact spillPrefix2_10
  · rw [h]
    exact spillPrefix2_11
  · rw [h]
    exact spillPrefix2_12
  · rw [h]
    exact spillPrefix2_13
  · rw [h]
    exact spillPrefix2_14
  · rw [h]
    exact spillPrefix2_15

private theorem spillPrefix3_3 :
    attachmentPrefix spillCheck 3 3 = true := by decide +kernel
private theorem spillPrefix3_4 :
    attachmentPrefix spillCheck 3 4 = true := by decide +kernel
private theorem spillPrefix3_5 :
    attachmentPrefix spillCheck 3 5 = true := by decide +kernel
private theorem spillPrefix3_6 :
    attachmentPrefix spillCheck 3 6 = true := by decide +kernel
private theorem spillPrefix3_7 :
    attachmentPrefix spillCheck 3 7 = true := by decide +kernel
private theorem spillPrefix3_8 :
    attachmentPrefix spillCheck 3 8 = true := by decide +kernel
private theorem spillPrefix3_9 :
    attachmentPrefix spillCheck 3 9 = true := by decide +kernel
private theorem spillPrefix3_10 :
    attachmentPrefix spillCheck 3 10 = true := by decide +kernel
private theorem spillPrefix3_11 :
    attachmentPrefix spillCheck 3 11 = true := by decide +kernel
private theorem spillPrefix3_12 :
    attachmentPrefix spillCheck 3 12 = true := by decide +kernel
private theorem spillPrefix3_13 :
    attachmentPrefix spillCheck 3 13 = true := by decide +kernel
private theorem spillPrefix3_14 :
    attachmentPrefix spillCheck 3 14 = true := by decide +kernel
private theorem spillPrefix3_15 :
    attachmentPrefix spillCheck 3 15 = true := by decide +kernel

private theorem spillFirst3 : spillBatch 3 = true := by
  apply complete_attachment_prefixes spillCheck 3
  intro second lo
  have cases : second.val = 3 ∨ second.val = 4 ∨ second.val = 5 ∨ second.val = 6 ∨ second.val = 7 ∨ second.val = 8 ∨ second.val = 9 ∨ second.val = 10 ∨ second.val = 11 ∨ second.val = 12 ∨ second.val = 13 ∨ second.val = 14 ∨ second.val = 15 := by omega
  rcases cases with h | h | h | h | h | h | h | h | h | h | h | h | h
  · rw [h]
    exact spillPrefix3_3
  · rw [h]
    exact spillPrefix3_4
  · rw [h]
    exact spillPrefix3_5
  · rw [h]
    exact spillPrefix3_6
  · rw [h]
    exact spillPrefix3_7
  · rw [h]
    exact spillPrefix3_8
  · rw [h]
    exact spillPrefix3_9
  · rw [h]
    exact spillPrefix3_10
  · rw [h]
    exact spillPrefix3_11
  · rw [h]
    exact spillPrefix3_12
  · rw [h]
    exact spillPrefix3_13
  · rw [h]
    exact spillPrefix3_14
  · rw [h]
    exact spillPrefix3_15

private theorem spillPrefix4_4 :
    attachmentPrefix spillCheck 4 4 = true := by decide +kernel
private theorem spillPrefix4_5 :
    attachmentPrefix spillCheck 4 5 = true := by decide +kernel
private theorem spillPrefix4_6 :
    attachmentPrefix spillCheck 4 6 = true := by decide +kernel
private theorem spillPrefix4_7 :
    attachmentPrefix spillCheck 4 7 = true := by decide +kernel
private theorem spillPrefix4_8 :
    attachmentPrefix spillCheck 4 8 = true := by decide +kernel
private theorem spillPrefix4_9 :
    attachmentPrefix spillCheck 4 9 = true := by decide +kernel
private theorem spillPrefix4_10 :
    attachmentPrefix spillCheck 4 10 = true := by decide +kernel
private theorem spillPrefix4_11 :
    attachmentPrefix spillCheck 4 11 = true := by decide +kernel
private theorem spillPrefix4_12 :
    attachmentPrefix spillCheck 4 12 = true := by decide +kernel
private theorem spillPrefix4_13 :
    attachmentPrefix spillCheck 4 13 = true := by decide +kernel
private theorem spillPrefix4_14 :
    attachmentPrefix spillCheck 4 14 = true := by decide +kernel
private theorem spillPrefix4_15 :
    attachmentPrefix spillCheck 4 15 = true := by decide +kernel

private theorem spillFirst4 : spillBatch 4 = true := by
  apply complete_attachment_prefixes spillCheck 4
  intro second lo
  have cases : second.val = 4 ∨ second.val = 5 ∨ second.val = 6 ∨ second.val = 7 ∨ second.val = 8 ∨ second.val = 9 ∨ second.val = 10 ∨ second.val = 11 ∨ second.val = 12 ∨ second.val = 13 ∨ second.val = 14 ∨ second.val = 15 := by omega
  rcases cases with h | h | h | h | h | h | h | h | h | h | h | h
  · rw [h]
    exact spillPrefix4_4
  · rw [h]
    exact spillPrefix4_5
  · rw [h]
    exact spillPrefix4_6
  · rw [h]
    exact spillPrefix4_7
  · rw [h]
    exact spillPrefix4_8
  · rw [h]
    exact spillPrefix4_9
  · rw [h]
    exact spillPrefix4_10
  · rw [h]
    exact spillPrefix4_11
  · rw [h]
    exact spillPrefix4_12
  · rw [h]
    exact spillPrefix4_13
  · rw [h]
    exact spillPrefix4_14
  · rw [h]
    exact spillPrefix4_15

private theorem spillPrefix5_5 :
    attachmentPrefix spillCheck 5 5 = true := by decide +kernel
private theorem spillPrefix5_6 :
    attachmentPrefix spillCheck 5 6 = true := by decide +kernel
private theorem spillPrefix5_7 :
    attachmentPrefix spillCheck 5 7 = true := by decide +kernel
private theorem spillPrefix5_8 :
    attachmentPrefix spillCheck 5 8 = true := by decide +kernel
private theorem spillPrefix5_9 :
    attachmentPrefix spillCheck 5 9 = true := by decide +kernel
private theorem spillPrefix5_10 :
    attachmentPrefix spillCheck 5 10 = true := by decide +kernel
private theorem spillPrefix5_11 :
    attachmentPrefix spillCheck 5 11 = true := by decide +kernel
private theorem spillPrefix5_12 :
    attachmentPrefix spillCheck 5 12 = true := by decide +kernel
private theorem spillPrefix5_13 :
    attachmentPrefix spillCheck 5 13 = true := by decide +kernel
private theorem spillPrefix5_14 :
    attachmentPrefix spillCheck 5 14 = true := by decide +kernel
private theorem spillPrefix5_15 :
    attachmentPrefix spillCheck 5 15 = true := by decide +kernel

private theorem spillFirst5 : spillBatch 5 = true := by
  apply complete_attachment_prefixes spillCheck 5
  intro second lo
  have cases : second.val = 5 ∨ second.val = 6 ∨ second.val = 7 ∨ second.val = 8 ∨ second.val = 9 ∨ second.val = 10 ∨ second.val = 11 ∨ second.val = 12 ∨ second.val = 13 ∨ second.val = 14 ∨ second.val = 15 := by omega
  rcases cases with h | h | h | h | h | h | h | h | h | h | h
  · rw [h]
    exact spillPrefix5_5
  · rw [h]
    exact spillPrefix5_6
  · rw [h]
    exact spillPrefix5_7
  · rw [h]
    exact spillPrefix5_8
  · rw [h]
    exact spillPrefix5_9
  · rw [h]
    exact spillPrefix5_10
  · rw [h]
    exact spillPrefix5_11
  · rw [h]
    exact spillPrefix5_12
  · rw [h]
    exact spillPrefix5_13
  · rw [h]
    exact spillPrefix5_14
  · rw [h]
    exact spillPrefix5_15

private theorem spillPrefix6_6 :
    attachmentPrefix spillCheck 6 6 = true := by decide +kernel
private theorem spillPrefix6_7 :
    attachmentPrefix spillCheck 6 7 = true := by decide +kernel
private theorem spillPrefix6_8 :
    attachmentPrefix spillCheck 6 8 = true := by decide +kernel
private theorem spillPrefix6_9 :
    attachmentPrefix spillCheck 6 9 = true := by decide +kernel
private theorem spillPrefix6_10 :
    attachmentPrefix spillCheck 6 10 = true := by decide +kernel
private theorem spillPrefix6_11 :
    attachmentPrefix spillCheck 6 11 = true := by decide +kernel
private theorem spillPrefix6_12 :
    attachmentPrefix spillCheck 6 12 = true := by decide +kernel
private theorem spillPrefix6_13 :
    attachmentPrefix spillCheck 6 13 = true := by decide +kernel
private theorem spillPrefix6_14 :
    attachmentPrefix spillCheck 6 14 = true := by decide +kernel
private theorem spillPrefix6_15 :
    attachmentPrefix spillCheck 6 15 = true := by decide +kernel

private theorem spillFirst6 : spillBatch 6 = true := by
  apply complete_attachment_prefixes spillCheck 6
  intro second lo
  have cases : second.val = 6 ∨ second.val = 7 ∨ second.val = 8 ∨ second.val = 9 ∨ second.val = 10 ∨ second.val = 11 ∨ second.val = 12 ∨ second.val = 13 ∨ second.val = 14 ∨ second.val = 15 := by omega
  rcases cases with h | h | h | h | h | h | h | h | h | h
  · rw [h]
    exact spillPrefix6_6
  · rw [h]
    exact spillPrefix6_7
  · rw [h]
    exact spillPrefix6_8
  · rw [h]
    exact spillPrefix6_9
  · rw [h]
    exact spillPrefix6_10
  · rw [h]
    exact spillPrefix6_11
  · rw [h]
    exact spillPrefix6_12
  · rw [h]
    exact spillPrefix6_13
  · rw [h]
    exact spillPrefix6_14
  · rw [h]
    exact spillPrefix6_15

private theorem spillPrefix7_7 :
    attachmentPrefix spillCheck 7 7 = true := by decide +kernel
private theorem spillPrefix7_8 :
    attachmentPrefix spillCheck 7 8 = true := by decide +kernel
private theorem spillPrefix7_9 :
    attachmentPrefix spillCheck 7 9 = true := by decide +kernel
private theorem spillPrefix7_10 :
    attachmentPrefix spillCheck 7 10 = true := by decide +kernel
private theorem spillPrefix7_11 :
    attachmentPrefix spillCheck 7 11 = true := by decide +kernel
private theorem spillPrefix7_12 :
    attachmentPrefix spillCheck 7 12 = true := by decide +kernel
private theorem spillPrefix7_13 :
    attachmentPrefix spillCheck 7 13 = true := by decide +kernel
private theorem spillPrefix7_14 :
    attachmentPrefix spillCheck 7 14 = true := by decide +kernel
private theorem spillPrefix7_15 :
    attachmentPrefix spillCheck 7 15 = true := by decide +kernel

private theorem spillFirst7 : spillBatch 7 = true := by
  apply complete_attachment_prefixes spillCheck 7
  intro second lo
  have cases : second.val = 7 ∨ second.val = 8 ∨ second.val = 9 ∨ second.val = 10 ∨ second.val = 11 ∨ second.val = 12 ∨ second.val = 13 ∨ second.val = 14 ∨ second.val = 15 := by omega
  rcases cases with h | h | h | h | h | h | h | h | h
  · rw [h]
    exact spillPrefix7_7
  · rw [h]
    exact spillPrefix7_8
  · rw [h]
    exact spillPrefix7_9
  · rw [h]
    exact spillPrefix7_10
  · rw [h]
    exact spillPrefix7_11
  · rw [h]
    exact spillPrefix7_12
  · rw [h]
    exact spillPrefix7_13
  · rw [h]
    exact spillPrefix7_14
  · rw [h]
    exact spillPrefix7_15

private theorem spillPrefix8_8 :
    attachmentPrefix spillCheck 8 8 = true := by decide +kernel
private theorem spillPrefix8_9 :
    attachmentPrefix spillCheck 8 9 = true := by decide +kernel
private theorem spillPrefix8_10 :
    attachmentPrefix spillCheck 8 10 = true := by decide +kernel
private theorem spillPrefix8_11 :
    attachmentPrefix spillCheck 8 11 = true := by decide +kernel
private theorem spillPrefix8_12 :
    attachmentPrefix spillCheck 8 12 = true := by decide +kernel
private theorem spillPrefix8_13 :
    attachmentPrefix spillCheck 8 13 = true := by decide +kernel
private theorem spillPrefix8_14 :
    attachmentPrefix spillCheck 8 14 = true := by decide +kernel
private theorem spillPrefix8_15 :
    attachmentPrefix spillCheck 8 15 = true := by decide +kernel

private theorem spillFirst8 : spillBatch 8 = true := by
  apply complete_attachment_prefixes spillCheck 8
  intro second lo
  have cases : second.val = 8 ∨ second.val = 9 ∨ second.val = 10 ∨ second.val = 11 ∨ second.val = 12 ∨ second.val = 13 ∨ second.val = 14 ∨ second.val = 15 := by omega
  rcases cases with h | h | h | h | h | h | h | h
  · rw [h]
    exact spillPrefix8_8
  · rw [h]
    exact spillPrefix8_9
  · rw [h]
    exact spillPrefix8_10
  · rw [h]
    exact spillPrefix8_11
  · rw [h]
    exact spillPrefix8_12
  · rw [h]
    exact spillPrefix8_13
  · rw [h]
    exact spillPrefix8_14
  · rw [h]
    exact spillPrefix8_15

private theorem spillPrefix9_9 :
    attachmentPrefix spillCheck 9 9 = true := by decide +kernel
private theorem spillPrefix9_10 :
    attachmentPrefix spillCheck 9 10 = true := by decide +kernel
private theorem spillPrefix9_11 :
    attachmentPrefix spillCheck 9 11 = true := by decide +kernel
private theorem spillPrefix9_12 :
    attachmentPrefix spillCheck 9 12 = true := by decide +kernel
private theorem spillPrefix9_13 :
    attachmentPrefix spillCheck 9 13 = true := by decide +kernel
private theorem spillPrefix9_14 :
    attachmentPrefix spillCheck 9 14 = true := by decide +kernel
private theorem spillPrefix9_15 :
    attachmentPrefix spillCheck 9 15 = true := by decide +kernel

private theorem spillFirst9 : spillBatch 9 = true := by
  apply complete_attachment_prefixes spillCheck 9
  intro second lo
  have cases : second.val = 9 ∨ second.val = 10 ∨ second.val = 11 ∨ second.val = 12 ∨ second.val = 13 ∨ second.val = 14 ∨ second.val = 15 := by omega
  rcases cases with h | h | h | h | h | h | h
  · rw [h]
    exact spillPrefix9_9
  · rw [h]
    exact spillPrefix9_10
  · rw [h]
    exact spillPrefix9_11
  · rw [h]
    exact spillPrefix9_12
  · rw [h]
    exact spillPrefix9_13
  · rw [h]
    exact spillPrefix9_14
  · rw [h]
    exact spillPrefix9_15

private theorem spillPrefix10_10 :
    attachmentPrefix spillCheck 10 10 = true := by decide +kernel
private theorem spillPrefix10_11 :
    attachmentPrefix spillCheck 10 11 = true := by decide +kernel
private theorem spillPrefix10_12 :
    attachmentPrefix spillCheck 10 12 = true := by decide +kernel
private theorem spillPrefix10_13 :
    attachmentPrefix spillCheck 10 13 = true := by decide +kernel
private theorem spillPrefix10_14 :
    attachmentPrefix spillCheck 10 14 = true := by decide +kernel
private theorem spillPrefix10_15 :
    attachmentPrefix spillCheck 10 15 = true := by decide +kernel

private theorem spillFirst10 : spillBatch 10 = true := by
  apply complete_attachment_prefixes spillCheck 10
  intro second lo
  have cases : second.val = 10 ∨ second.val = 11 ∨ second.val = 12 ∨ second.val = 13 ∨ second.val = 14 ∨ second.val = 15 := by omega
  rcases cases with h | h | h | h | h | h
  · rw [h]
    exact spillPrefix10_10
  · rw [h]
    exact spillPrefix10_11
  · rw [h]
    exact spillPrefix10_12
  · rw [h]
    exact spillPrefix10_13
  · rw [h]
    exact spillPrefix10_14
  · rw [h]
    exact spillPrefix10_15

private theorem spillPrefix11_11 :
    attachmentPrefix spillCheck 11 11 = true := by decide +kernel
private theorem spillPrefix11_12 :
    attachmentPrefix spillCheck 11 12 = true := by decide +kernel
private theorem spillPrefix11_13 :
    attachmentPrefix spillCheck 11 13 = true := by decide +kernel
private theorem spillPrefix11_14 :
    attachmentPrefix spillCheck 11 14 = true := by decide +kernel
private theorem spillPrefix11_15 :
    attachmentPrefix spillCheck 11 15 = true := by decide +kernel

private theorem spillFirst11 : spillBatch 11 = true := by
  apply complete_attachment_prefixes spillCheck 11
  intro second lo
  have cases : second.val = 11 ∨ second.val = 12 ∨ second.val = 13 ∨ second.val = 14 ∨ second.val = 15 := by omega
  rcases cases with h | h | h | h | h
  · rw [h]
    exact spillPrefix11_11
  · rw [h]
    exact spillPrefix11_12
  · rw [h]
    exact spillPrefix11_13
  · rw [h]
    exact spillPrefix11_14
  · rw [h]
    exact spillPrefix11_15

private theorem spillPrefix12_12 :
    attachmentPrefix spillCheck 12 12 = true := by decide +kernel
private theorem spillPrefix12_13 :
    attachmentPrefix spillCheck 12 13 = true := by decide +kernel
private theorem spillPrefix12_14 :
    attachmentPrefix spillCheck 12 14 = true := by decide +kernel
private theorem spillPrefix12_15 :
    attachmentPrefix spillCheck 12 15 = true := by decide +kernel

private theorem spillFirst12 : spillBatch 12 = true := by
  apply complete_attachment_prefixes spillCheck 12
  intro second lo
  have cases : second.val = 12 ∨ second.val = 13 ∨ second.val = 14 ∨ second.val = 15 := by omega
  rcases cases with h | h | h | h
  · rw [h]
    exact spillPrefix12_12
  · rw [h]
    exact spillPrefix12_13
  · rw [h]
    exact spillPrefix12_14
  · rw [h]
    exact spillPrefix12_15

private theorem spillPrefix13_13 :
    attachmentPrefix spillCheck 13 13 = true := by decide +kernel
private theorem spillPrefix13_14 :
    attachmentPrefix spillCheck 13 14 = true := by decide +kernel
private theorem spillPrefix13_15 :
    attachmentPrefix spillCheck 13 15 = true := by decide +kernel

private theorem spillFirst13 : spillBatch 13 = true := by
  apply complete_attachment_prefixes spillCheck 13
  intro second lo
  have cases : second.val = 13 ∨ second.val = 14 ∨ second.val = 15 := by omega
  rcases cases with h | h | h
  · rw [h]
    exact spillPrefix13_13
  · rw [h]
    exact spillPrefix13_14
  · rw [h]
    exact spillPrefix13_15

private theorem spillPrefix14_14 :
    attachmentPrefix spillCheck 14 14 = true := by decide +kernel
private theorem spillPrefix14_15 :
    attachmentPrefix spillCheck 14 15 = true := by decide +kernel

private theorem spillFirst14 : spillBatch 14 = true := by
  apply complete_attachment_prefixes spillCheck 14
  intro second lo
  have cases : second.val = 14 ∨ second.val = 15 := by omega
  rcases cases with h | h
  · rw [h]
    exact spillPrefix14_14
  · rw [h]
    exact spillPrefix14_15

private theorem spillPrefix15_15 :
    attachmentPrefix spillCheck 15 15 = true := by decide +kernel

private theorem spillFirst15 : spillBatch 15 = true := by
  apply complete_attachment_prefixes spillCheck 15
  intro second lo
  have cases : second.val = 15 := by omega
  · rw [cases]
    exact spillPrefix15_15

private theorem spillBatches (first : Fin 16) : spillBatch first.val = true := by
  have cases : ∀ i : Fin 16, i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨
    i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11 ∨ i = 12 ∨ i = 13 ∨ i = 14 ∨ i = 15 := by decide
  rcases cases first with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact spillFirst0
  · exact spillFirst1
  · exact spillFirst2
  · exact spillFirst3
  · exact spillFirst4
  · exact spillFirst5
  · exact spillFirst6
  · exact spillFirst7
  · exact spillFirst8
  · exact spillFirst9
  · exact spillFirst10
  · exact spillFirst11
  · exact spillFirst12
  · exact spillFirst13
  · exact spillFirst14
  · exact spillFirst15

end

private theorem spill_check_of_sorted {cols : List Nat} (len : cols.length = 7)
    (sorted : cols.Pairwise (· ≤ ·)) (bounded : ∀ x ∈ cols, x < 16) : spillCheck cols = true := by
  cases cols with
  | nil => simp at len
  | cons first tail =>
    have h := List.pairwise_cons.mp sorted
    have ht (x) (hx : x ∈ tail) := And.intro (h.1 x hx) (bounded x (List.mem_cons_of_mem _ hx))
    have tailLen : tail.length = 6 := Nat.succ.inj len
    have mem := mem_sortedMasks tail first 16 h.2 ht
    rw [tailLen] at mem
    exact List.all_eq_true.mp (spillBatches ⟨first,bounded first (by simp)⟩) tail mem

/-- Three strong attachments spanning four sites forbid a two-site
attachment that leaves those four sites. -/
private theorem no_pair_spill {G : Graph n} (no : ¬ ContainsC11 G)
    (A : Fin 7 → Fin n) (f : Fin 3 → Fin n) (z : Fin n)
    (ai : Function.Injective A) (fi : Function.Injective f)
    (fresh : ∀ i j, f i ≠ A j) (zFresh : ∀ j, z ≠ A j)
    (zDistinct : ∀ i, f i ≠ z) (clique : ∀ i j, i ≠ j → G.Adj (A i) (A j))
    (high : ∀ i, 3 ≤ G.neighbourCountOn A (f i))
    (four : (List.finRange 7).countP (fun j =>
      (List.finRange 3).any (fun i => G.neighbourProfile A (f i) j)) = 4)
    (two : G.neighbourCountOn A z = 2)
    (spill : ∃ j : Fin 7, G.Adj z (A j) ∧ ∀ i, ¬ G.Adj (f i) (A j)) :
    False := by
  let outer : Fin 4 → Fin n := Fin.lastCases z f
  have oi : Function.Injective outer := injective_lastCases _ fi zDistinct
  have ofresh (i : Fin 4) (j : Fin 7) : A j ≠ outer i := by
    induction i using Fin.lastCases with
    | last => simpa only [outer,Fin.lastCases_last] using Ne.symm (zFresh j)
    | cast i => simpa only [outer,Fin.lastCases_castSucc] using Ne.symm (fresh i j)
  let flags (j : Fin 7) (i : Fin 4) := G.neighbourProfile A (outer i) j
  obtain ⟨cols,len,sorted,bounded,count,_,nocycle⟩ :=
    sorted_attachment_profiles no A outer (by decide) ai oi (fun j i => ofresh i j) clique flags
      (fun i j h => by simpa [flags,Graph.neighbourProfile] using h)
  have sz (i : Fin 4) : supportSize cols i.val = G.neighbourCountOn A (outer i) :=
    count (fun p => p i)
  have size (i : Fin 3) : 3 ≤ supportSize cols i.val := by
    rw [show i.val = i.castSucc.val from rfl, sz i.castSucc]
    simpa only [outer,Fin.lastCases_castSucc] using high i
  have h3 : supportSize cols 3 = 2 := by
    rw [show (3 : Nat) = (3 : Fin 4).val from rfl, sz 3]
    simpa only [outer,show (3 : Fin 4) = Fin.last 3 from rfl,Fin.lastCases_last] using two
  have h4 : cols.countP (fun m => activeFirstThree (fun j => m.testBit j.val)) = 4 := by
    rw [count activeFirstThree]
    simpa only [activeFirstThree,flags,outer,Fin.lastCases_castSucc] using four
  obtain ⟨j,jz,jn⟩ := spill
  have js : spillFlag (flags j) = true := by
    have ha : activeFirstThree (flags j) = false := by
      rw [activeFirstThree,List.any_eq_false]
      intro i _
      simpa only [flags,outer,Fin.lastCases_castSucc,Graph.neighbourProfile,decide_eq_true_eq] using jn i
    have hz : flags j 3 = true := by
      simpa only [flags,outer,show (3 : Fin 4) = Fin.last 3 from rfl,
        Fin.lastCases_last,Graph.neighbourProfile,decide_eq_true_eq] using jz
    simp [spillFlag,ha,hz]
  have pos : 0 < cols.countP (fun m => spillFlag (fun j => m.testBit j.val)) := by
    rw [count spillFlag, List.countP_pos_iff]
    exact ⟨j,List.mem_finRange _,js⟩
  have check := spill_check_of_sorted len sorted bounded
  rw [spillCheck,ite_eq_left ⟨h4,size 0,size 1,size 2,h3,pos⟩] at check
  exact nocycle check

private theorem three_cover_four_sites {G : Graph n} (A : Fin 7 → Fin n) (L : List (Fin n))
    (nd : L.Nodup) (size : 3 ≤ L.length) (four : blueSupportUnion G A L = 4)
    (degree : ∀ x ∈ L, 3 ≤ G.neighbourCountOn A x) :
    ∃ f : Fin 3 → Fin n, Function.Injective f ∧ (∀ i, f i ∈ L) ∧
      ∀ j : Fin 7, L.any (fun x => G.neighbourProfile A x j) =
        (List.finRange 3).any (fun i => G.neighbourProfile A (f i) j) := by
  classical
  obtain ⟨u,hu,_⟩ := find_outside (used := []) nd (by simp; omega)
  let active (j : Fin 7) := L.any (fun x => G.neighbourProfile A x j)
  let p := G.neighbourProfile A u
  let outside (j : Fin 7) := !p j && active j
  have base : 3 ≤ (List.finRange 7).countP p := degree u hu
  have contain (j : Fin 7) (hj : p j = true) : active j = true :=
    List.any_eq_true.mpr ⟨u,hu,hj⟩
  have split (j : Fin 7) : active j = (p j || outside j) := by
    by_cases h : p j = true
    · simp [contain j h,h]
    · simp [outside,h]
  let D := (List.finRange 7).filter outside
  have bound : D.length ≤ 1 := by
    let S := (List.finRange 7).filter p
    have jn : (S ++ D).Nodup := List.nodup_append.mpr
      ⟨List.Pairwise.filter _ (List.nodup_finRange 7), List.Pairwise.filter _ (List.nodup_finRange 7),
        fun x hx y hy e => by
          subst y
          have a := (List.mem_filter.mp hx).2
          have b := (List.mem_filter.mp hy).2
          simp [p] at a
          simp [outside,p,a] at b⟩
    have sub : S ++ D ⊆ (List.finRange 7).filter active := by
      intro j hj
      refine List.mem_filter.mpr ⟨List.mem_finRange _,?_⟩
      rw [split]
      rcases List.mem_append.mp hj with h | h
      · exact Bool.or_eq_true_iff.mpr (Or.inl (List.mem_filter.mp h).2)
      · exact Bool.or_eq_true_iff.mpr (Or.inr (List.mem_filter.mp h).2)
    have le := jn.length_le_of_subset sub
    have hs : 3 ≤ S.length := by simpa only [S,← List.countP_eq_length_filter] using base
    simp only [List.length_append,← List.countP_eq_length_filter] at le
    change _ + _ ≤ blueSupportUnion G A L at le
    rw [four] at le
    omega
  have hit (j : Fin 7) (h : j ∈ D) : ∃ x ∈ L, G.neighbourProfile A x j = true :=
    List.any_eq_true.mp (Bool.and_eq_true_iff.mp (List.mem_filter.mp h).2).2
  let q (j : Fin D.length) := Classical.choose (hit (inList D j) (inList_mem _ _))
  have qSpec (j : Fin D.length) : q j ∈ L ∧ G.neighbourProfile A (q j) (inList D j) = true :=
    Classical.choose_spec (hit (inList D j) (inList_mem _ _))
  let samples := u :: (List.finRange D.length).map q
  have sampleSize : samples.length ≤ 3 := by simp [samples]; omega
  have sampleMem : samples ⊆ L := by
    intro x hx
    rcases List.mem_cons.mp hx with rfl | h
    · exact hu
    · obtain ⟨i,_,rfl⟩ := List.mem_map.mp h
      exact (qSpec i).1
  obtain ⟨f,fi,fm,cover⟩ := choose_cover L nd size samples sampleSize sampleMem
  refine ⟨f,fi,fm,fun j => Bool.eq_iff_iff.mpr ⟨fun hj => ?_,fun hj => ?_⟩⟩
  · change active j = true at hj
    rw [split] at hj
    rcases Bool.or_eq_true_iff.mp hj with h | h
    · obtain ⟨i,hi⟩ := cover u (by simp [samples])
      exact List.any_eq_true.mpr ⟨i,List.mem_finRange _,hi.symm ▸ h⟩
    · obtain ⟨k,hk⟩ := exists_inList_of_mem (List.mem_filter.mpr ⟨List.mem_finRange _,h⟩ : j ∈ D)
      obtain ⟨i,hi⟩ := cover (q k) (by simp [samples])
      exact List.any_eq_true.mpr ⟨i,List.mem_finRange _,by rw [hi,← hk]; exact (qSpec k).2⟩
  · obtain ⟨i,_,hi⟩ := List.any_eq_true.mp hj
    exact List.any_eq_true.mpr ⟨f i,fm i,hi⟩

/-- If the strong supports span exactly four sites, every multiple
attachment is contained in those sites. -/
theorem Stable17Exterior.multiple_support_confined_of_union_four
    {colour : EdgeColouring 41} {red : Fin 3}
    {C : BlueCliquePair colour red 7 10} {hsym : ∀ u v, colour u v = colour v u}
    (E : Stable17Exterior C hsym) (havoid : ¬ MonochromaticC11 colour)
    (many : 3 ≤ (E.P ++ E.W).countP (fun v => decide
      (3 ≤ (colourGraph colour hsym C.blue).neighbourCountOn C.left v)))
    (four : blueSupportUnion (colourGraph colour hsym C.blue) C.left
      ((E.P ++ E.W).filter (fun v => decide
      (3 ≤ (colourGraph colour hsym C.blue).neighbourCountOn C.left v))) = 4) :
    blueSupportUnion (colourGraph colour hsym C.blue) C.left
      ((E.P ++ E.W).filter (fun v => decide
      (2 ≤ (colourGraph colour hsym C.blue).neighbourCountOn C.left v))) ≤ 4 := by
  classical
  let G := colourGraph colour hsym C.blue
  let L := (E.P ++ E.W).filter (fun v => decide (3 ≤ G.neighbourCountOn C.left v))
  let M := (E.P ++ E.W).filter (fun v => decide (2 ≤ G.neighbourCountOn C.left v))
  have hL (v : Fin 41) (hv : v ∈ L) : v ∈ E.P ++ E.W ∧ 3 ≤ G.neighbourCountOn C.left v := by
    simpa only [L,List.mem_filter,decide_eq_true_eq] using hv
  have hM (v : Fin 41) (hv : v ∈ M) : v ∈ E.P ++ E.W ∧ 2 ≤ G.neighbourCountOn C.left v := by
    simpa only [M,List.mem_filter,decide_eq_true_eq] using hv
  have nd : (E.P ++ E.W).Nodup := List.nodup_append.mpr ⟨E.P_nodup,E.W_nodup,
    fun u hu v hv e => E.separate u hu (e ▸ hv)⟩
  obtain ⟨f,fi,fm,covered⟩ := three_cover_four_sites C.left L (List.Pairwise.filter _ nd)
    (by simpa only [L,← List.countP_eq_length_filter] using many) four
    (fun v h => (hL v h).2)
  have no : ¬ ContainsC11 G :=
    fun h => havoid ((monochromatic_iff_colour_graph colour hsym).mpr ⟨C.blue,h⟩)
  change blueSupportUnion G C.left M ≤ 4
  change blueSupportUnion G C.left L = 4 at four
  rw [← four,blueSupportUnion,blueSupportUnion]
  apply List.countP_mono_left
  intro j _ hj
  obtain ⟨z,zm,zj⟩ := List.any_eq_true.mp hj
  by_cases zl : z ∈ L
  · exact List.any_eq_true.mpr ⟨z,zl,zj⟩
  apply Classical.byContradiction
  intro miss
  have hz := hM z zm
  have d : G.neighbourCountOn C.left z = 2 := by
    have nh : ¬ 3 ≤ G.neighbourCountOn C.left z :=
      fun h => zl (List.mem_filter.mpr ⟨hz.1,decide_eq_true h⟩)
    omega
  have hcover : (List.finRange 7).countP (fun j =>
      (List.finRange 3).any (fun i => G.neighbourProfile C.left (f i) j)) = 4 := by
    rw [← four,blueSupportUnion]
    congr
    funext j
    exact (covered j).symm
  exact no_pair_spill no C.left f z C.left_injective fi
    (fun i => E.fresh_left _ (hL _ (fm i)).1) (E.fresh_left _ hz.1)
    (fun i h => zl (h ▸ fm i))
    (fun i k ne => ⟨fun h => ne (C.left_injective h),C.left_clique i k ne⟩)
    (fun i => (hL _ (fm i)).2) hcover d
    ⟨j,by simpa [Graph.neighbourProfile] using zj,fun i he =>
      miss (List.any_eq_true.mpr ⟨f i,fm i,by simpa [Graph.neighbourProfile] using he⟩)⟩


/-- All multiple attachments fit within four sites, or the strong
attachments other than a possible exception share one triplet. In the
second case a multiple attachment uses a site outside that triplet. -/
def MultipleSupportDichotomy (G : Graph n) (A : Fin 7 → Fin n) (L : List (Fin n)) : Prop :=
  blueSupportUnion G A (L.filter fun x => decide (2 ≤ G.neighbourCountOn A x)) ≤ 4 ∨
    ∃ rep exception : Fin n, rep ∈ L ∧ exception ∈ L ∧ G.neighbourCountOn A rep = 3 ∧
      2 ≤ G.neighbourCountOn A exception ∧
      (∀ x ∈ L, 3 ≤ G.neighbourCountOn A x → x ≠ exception → ∀ j : Fin 7,
        G.neighbourProfile A rep j = G.neighbourProfile A x j) ∧
      (∃ j : Fin 7, G.Adj exception (A j) ∧ ¬ G.Adj rep (A j))

theorem Stable17Exterior.multiple_support_dichotomy
    {colour : EdgeColouring 41} {red : Fin 3}
    {C : BlueCliquePair colour red 7 10} {hsym : ∀ u v, colour u v = colour v u}
    (E : Stable17Exterior C hsym) (no : ¬ MonochromaticC11 colour)
    (many : 5 ≤ (E.P ++ E.W).countP (fun v => decide
      (3 ≤ (colourGraph colour hsym C.blue).neighbourCountOn C.left v))) :
    MultipleSupportDichotomy (colourGraph colour hsym C.blue) C.left (E.P ++ E.W) := by
  classical
  let G := colourGraph colour hsym C.blue
  let O := E.P ++ E.W
  let d := G.neighbourCountOn C.left
  let L := O.filter fun v => decide (3 ≤ d v)
  let M := O.filter fun v => decide (2 ≤ d v)
  let active (j : Fin 7) := L.any (fun x => G.neighbourProfile C.left x j)
  have hL (v) (h : v ∈ L) : v ∈ O ∧ 3 ≤ d v :=
    by simpa only [L,List.mem_filter,decide_eq_true_eq] using h
  have hM (v) (h : v ∈ M) : v ∈ O ∧ 2 ≤ d v :=
    by simpa only [M,List.mem_filter,decide_eq_true_eq] using h
  change blueSupportUnion G C.left M ≤ 4 ∨ _
  by_cases m : blueSupportUnion G C.left M ≤ 4
  · exact Or.inl m
  right
  have shape := E.strong_support_dichotomy no many
  change StrongSupportDichotomy G C.left L at shape
  rcases shape with small | ⟨r,z,hr,hz,rd,eq,spill⟩
  · have lt : blueSupportUnion G C.left L < 4 := by
      apply Classical.byContradiction
      intro notLt
      have same : blueSupportUnion G C.left L = 4 := by omega
      exact m (E.multiple_support_confined_of_union_four no (by omega) same)
    have uniform (x) (hx : x ∈ L) (j : Fin 7) : G.neighbourProfile C.left x j = active j := by
      apply Bool.eq_iff_iff.mpr
      refine ⟨fun h => List.any_eq_true.mpr ⟨x,hx,h⟩,?_⟩
      intro yes
      apply Classical.byContradiction
      intro no
      let S := (List.finRange 7).filter (G.neighbourProfile C.left x)
      have nd : (j :: S).Nodup := List.nodup_cons.mpr
        ⟨fun h => no (List.mem_filter.mp h).2,List.Pairwise.filter _ (List.nodup_finRange 7)⟩
      have sub : j :: S ⊆ (List.finRange 7).filter active := by
        intro k hk
        refine List.mem_filter.mpr ⟨List.mem_finRange _,?_⟩
        rcases List.mem_cons.mp hk with rfl | hk
        · exact yes
        · exact List.any_eq_true.mpr ⟨x,hx,(List.mem_filter.mp hk).2⟩
      have b := nd.length_le_of_subset sub
      simp only [List.length_cons,← List.countP_eq_length_filter,S] at b
      change d x + 1 ≤ blueSupportUnion G C.left L at b
      have := (hL x hx).2
      omega
    have lpos : 0 < L.length := by
      have : 5 ≤ L.length := by simpa only [L,← List.countP_eq_length_filter] using many
      omega
    obtain ⟨r,hr⟩ := List.length_pos_iff_exists_mem.mp lpos
    have rd : d r = 3 := by
      have b : d r = blueSupportUnion G C.left L := by
        change (List.finRange 7).countP _ = (List.finRange 7).countP active
        exact congrArg (fun f => (List.finRange 7).countP f) (funext (uniform r hr))
      have := (hL r hr).2
      omega
    obtain ⟨j,jm,jn⟩ : ∃ j : Fin 7, (M.any (fun x => G.neighbourProfile C.left x j)) = true ∧ active j ≠ true := by
      apply Classical.byContradiction
      intro no
      apply m
      have sub : blueSupportUnion G C.left M ≤ blueSupportUnion G C.left L := by
        apply List.countP_mono_left
        intro j _ h
        exact Classical.byContradiction fun h' => no ⟨j,h,h'⟩
      omega
    obtain ⟨z,hz,zh⟩ := List.any_eq_true.mp jm
    exact ⟨r,z,(hL r hr).1,(hM z hz).1,rd,(hM z hz).2,
      fun x hx dx _ j => (uniform r hr j).trans (uniform x (List.mem_filter.mpr ⟨hx,decide_eq_true dx⟩) j).symm,
      j,by simpa [Graph.neighbourProfile] using zh,fun h => jn ((uniform r hr j).symm ▸ (by simpa [Graph.neighbourProfile] using h))⟩
  · exact ⟨r,z,(hL r hr).1,(hL z hz).1,rd,Nat.le_trans (by decide : 2 ≤ 3) (hL z hz).2,
      fun x hx dx ne => eq x (List.mem_filter.mpr ⟨hx,decide_eq_true dx⟩) ne,spill⟩

end RamseyC11
end

section
namespace RamseyC11

open RamseyC9 RedAttachmentPaths

private theorem redPathCertificate (last : Nat) (h : last = 3 ∨ last = 5 ∨ last = 12)
    {middle : List Nat} (hm : middle ∈ sortedMasks 21 4 0) :
    redPathCheck 3 last middle = true := by
  change middle ∈ ((List.range 21).filter (fun m => decide (0 ≤ m))).flatMap
    (fun first => (sortedMasks 21 3 first).map (fun tail => first :: tail)) at hm
  obtain ⟨first, hfirst, hmaps⟩ := List.mem_flatMap.mp hm
  obtain ⟨rest, hrest, rfl⟩ := List.mem_map.mp hmaps
  have hlt : first < 21 := List.mem_range.mp (List.mem_filter.mp hfirst).1
  let i : Fin 21 := ⟨first, hlt⟩
  have checked : redPathBatch last first = true := by
    rcases h with rfl | rfl | rfl
    · exact redPathBatches3 i
    · exact redPathBatches5 i
    · exact redPathBatches12 i
  exact List.all_eq_true.mp checked rest hrest

private theorem redPath_sound {R : Graph n} (first last : Nat) (middle : List Nat) (f : Fin 13 → Fin n)
    (hf : Function.Injective f)
    (edges : ∀ a b, redEdge first last middle a b = true → R.Adj (f a) (f b))
    (check : redPathCheck first last middle = true) : Nonempty (R.SimplePath 10 (f 7) (f 12)) := by
  simp only [redPathCheck, Bool.and_eq_true_iff, decide_eq_true_eq, beq_iff_eq] at check
  obtain ⟨⟨⟨⟨size, nd⟩, begin⟩, finish⟩, he⟩ := check
  let word := redWord first last middle
  change word.length = 11 at size
  let order (i : Fin 11) := word[i.val]'(by omega)
  refine ⟨⟨f ∘ order, fun _ _ e => Fin.ext (nd.eq_of_getElem_eq _ _ (hf e)), ?_, ?_, ?_⟩⟩
  · apply congrArg f
    have h : 0 < word.length := by omega
    change word[0]?.getD 0 = 7 at begin
    simpa only [order, List.getElem?_eq_getElem h, Option.getD_some] using begin
  · apply congrArg f
    have h : 10 < word.length := by omega
    change word[10]?.getD 0 = 12 at finish
    simpa only [order, Fin.val_last, List.getElem?_eq_getElem h, Option.getD_some] using finish
  · intro i
    apply edges
    have h := List.all_eq_true.mp he i (List.mem_finRange i)
    change redEdge first last middle (word[i.val]?.getD 0) (word[i.val + 1]?.getD 0) = true at h
    have ha : i.val < word.length := by omega
    have hb : i.val + 1 < word.length := by omega
    simpa only [order, Fin.val_castSucc, Fin.val_succ,
      List.getElem?_eq_getElem ha, List.getElem?_eq_getElem hb, Option.getD_some] using h


private theorem relabel_surjective_check :
    ∀ (l r : Fin 21) (i : Fin 7), ∃ j : Fin 7, relabel l r j = i := by decide

/-- Lift the sparse attachment certificate to a red path. Each of the
six exterior vertices misses at most two of the seven clique vertices. -/
theorem ten_path_of_sparse_attachments {R : Graph n} (A : Fin 7 → Fin n) (outside : Fin 6 → Fin n)
    (hA : Function.Injective A) (ho : Function.Injective outside)
    (hdisj : ∀ i j, A i ≠ outside j) (missing : Fin 6 → Fin 7 → Bool)
    (small : ∀ u, (List.finRange 7).countP (missing u) ≤ 2)
    (edges : ∀ u i, missing u i = false → R.Adj (outside u) (A i)) :
    Nonempty (R.SimplePath 10 (outside 0) (outside 5)) := by
  classical
  obtain ⟨l, hl⟩ := profile_cover (missing 0) (small 0)
  obtain ⟨r, hr⟩ := profile_cover (missing 5) (small 5)
  let σ := relabel l r
  have σinj : Function.Injective σ := relabel_injective_check l r
  have σsurj : Function.Surjective σ := relabel_surjective_check l r
  have perm : ((List.finRange 7).map σ).Perm (List.finRange 7) :=
    (List.perm_ext_iff_of_nodup (List.pairwise_map.mpr ((List.nodup_finRange 7).imp
      (fun h e => h (σinj e)))) (List.nodup_finRange 7)).mpr (fun i => ⟨
      fun _ => List.mem_finRange i, fun _ => by
        obtain ⟨j, hj⟩ := σsurj i
        exact List.mem_map.mpr ⟨j,List.mem_finRange _,hj⟩⟩)
  have ren_small (u : Fin 6) : (List.finRange 7).countP (missing u ∘ σ) ≤ 2 := by
    rw [← List.countP_map, perm.countP_eq]
    exact small u
  let inner (i : Fin 4) : Fin 6 := i.castSucc.succ
  let rank (i : Fin 4) : Fin 21 :=
    Classical.choose (profile_cover (missing (inner i) ∘ σ) (ren_small (inner i)))
  have cover (i : Fin 4) (j : Fin 7) :
      missing (inner i) (σ j) = true → (pairMask (rank i)).testBit j.val = true :=
    Classical.choose_spec (profile_cover (missing (inner i) ∘ σ) (ren_small (inner i))) j
  let cmp (i j : Fin 4) := decide ((rank i).val ≤ (rank j).val)
  let order := (List.finRange 4).mergeSort cmp
  let middle := order.map (fun i => (rank i).val)
  have hp := List.mergeSort_perm (List.finRange 4) cmp
  have len : order.length = 4 := hp.length_eq.trans List.length_finRange
  have nm : middle.length = 4 := by simp [middle, len]
  have nd : order.Nodup := hp.nodup_iff.mpr (List.nodup_finRange 4)
  let sortedIndex (i : Fin 4) := order[i.val]'(by rw [len]; exact i.isLt)
  have siInj : Function.Injective sortedIndex := fun _ _ e => Fin.ext (nd.eq_of_getElem_eq _ _ e)
  have sorted : middle.Pairwise (· ≤ ·) :=
    (List.pairwise_mergeSort (le := cmp) (fun i j k a b =>
      decide_eq_true (Nat.le_trans (of_decide_eq_true a) (of_decide_eq_true b)))
      (fun i j => by simpa [cmp] using Nat.le_total (rank i).val (rank j).val)
      (List.finRange 4)).map _ (fun _ _ h => of_decide_eq_true h)
  have mem := mem_sortedMasks middle 0 21 sorted (by
    intro m hm
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp hm
    exact ⟨Nat.zero_le _, (rank i).isLt⟩)
  rw [nm] at mem
  have hmask : rightMask l r = 3 ∨ rightMask l r = 5 ∨ rightMask l r = 12 := by
    unfold rightMask
    split
    · exact Or.inl rfl
    · split
      · exact Or.inr (Or.inr rfl)
      · exact Or.inr (Or.inl rfl)
  have check := redPathCertificate _ hmask mem
  let midIdx (j : Fin 6) (h : j ≠ 5) : Fin 4 := ⟨j.val - 1, by
    have h₁ := j.isLt
    have h₂ : j.val ≠ 5 := fun e => h (Fin.ext e)
    omega⟩
  let outerId (j : Fin 6) : Fin 6 :=
    if j = 0 then 0 else if h : j = 5 then 5 else inner (sortedIndex (midIdx j h))
  have out0 : outerId 0 = 0 := by simp [outerId]
  have out5 : outerId 5 = 5 := by simp [outerId]
  have fresh (j : Fin 6) (j0 : j ≠ 0) (j5 : j ≠ 5) :
      outerId j = inner (sortedIndex (midIdx j j5)) := by
    simp only [outerId, ite_eq_right j0, dite_eq_right j5]
  have oi (u : Fin 6) : (u = 0 ↔ outerId u = 0) ∧ (u = 5 ↔ outerId u = 5) := by
    by_cases h : u = 0
    · simp [h, out0]
    by_cases k : u = 5
    · simp [k, out5]
    have e := congrArg (fun i : Fin 6 => i.val) (fresh u h k)
    change (outerId u).val = (sortedIndex _).val + 1 at e
    have bound := (sortedIndex (midIdx u k)).isLt
    have h0 : outerId u ≠ 0 := fun he => by
      rw [he] at e
      change 0 = _ at e
      omega
    have h5 : outerId u ≠ 5 := fun he => by
      rw [he] at e
      change 5 = _ at e
      omega
    simp [h,k,h0,h5]
  have outInj : Function.Injective outerId := by
    intro u v e
    by_cases h : u = 0
    · exact h.trans (((oi v).1.mpr (e.symm.trans ((oi u).1.mp h))).symm)
    by_cases k : u = 5
    · exact k.trans (((oi v).2.mpr (e.symm.trans ((oi u).2.mp k))).symm)
    have h' : v ≠ 0 := fun v0 => h ((oi u).1.mpr (e.trans ((oi v).1.mp v0)))
    have k' : v ≠ 5 := fun v5 => k ((oi u).2.mpr (e.trans ((oi v).2.mp v5)))
    rw [fresh u h k, fresh v h' k'] at e
    have hsi := congrArg (fun i : Fin 6 => i.val) e
    change (sortedIndex _).val + 1 = (sortedIndex _).val + 1 at hsi
    have heq : sortedIndex (midIdx u k) = sortedIndex (midIdx v k') :=
      Fin.ext (Nat.add_right_cancel hsi)
    have hv := congrArg (fun i : Fin 4 => i.val) (siInj heq)
    have hu0 : u.val ≠ 0 := fun e => h (Fin.ext e)
    have hv0 : v.val ≠ 0 := fun e => h' (Fin.ext e)
    change u.val - 1 = v.val - 1 at hv
    exact Fin.ext (by omega)
  have localCover (i : Fin 6) (j : Fin 7) :
      missing (outerId i) (σ j) = true →
        (localMask 3 (rightMask l r) middle i).testBit j.val = true := by
    by_cases h : i = 0
    · subst i
      intro he
      have h' := hl (σ j) (by simpa only [out0] using he)
      change (pairMask l).testBit (relabel l r j).val = true at h'
      rw [(relabel_edge_check l r j).1] at h'
      simpa only [localMask, ite_true] using h'
    by_cases k : i = 5
    · subst i
      intro he
      have h' := hr (σ j) (by simpa only [out5] using he)
      change (pairMask r).testBit (relabel l r j).val = true at h'
      rw [(relabel_edge_check l r j).2] at h'
      simpa [localMask] using h'
    rw [fresh i h k]
    have hi : i.val-1 < middle.length := by
      have h1 := i.isLt
      have h2 : i.val ≠ 5 := fun e => k (Fin.ext e)
      omega
    let t : Fin 4 := ⟨i.val-1, by omega⟩
    have get : middle[i.val-1]?.getD 0 = (rank (sortedIndex t)).val := by
      rw [List.getElem?_eq_getElem hi, Option.getD_some]
      exact List.getElem_map _
    have hval : Fin.ofNat 21 (rank (sortedIndex t)).val = rank (sortedIndex t) :=
      Fin.ext (Nat.mod_eq_of_lt (rank (sortedIndex t)).isLt)
    simp only [localMask, ite_eq_right h, ite_eq_right k, get, hval]
    exact cover (sortedIndex t) j
  let leftId (i : Fin 13) (h : i.val < 7) : Fin 7 := ⟨i.val,h⟩
  let rightId (i : Fin 13) : Fin 6 := Fin.ofNat 6 (i.val-7)
  have rv (i : Fin 13) (h : ¬ i.val < 7) : (rightId i).val = i.val-7 :=
    Nat.mod_eq_of_lt (by have := i.isLt; omega)
  let f (i : Fin 13) := if h : i.val < 7 then A (σ (leftId i h)) else outside (outerId (rightId i))
  have inj : Function.Injective f := by
    intro i j e
    by_cases h : i.val < 7 <;> by_cases k : j.val < 7
    · simp only [f, dite_eq_left h, dite_eq_left k] at e
      exact Fin.ext (congrArg (fun i : Fin 7 => i.val) (σinj (hA e)))
    · simp only [f, dite_eq_left h, dite_eq_right k] at e
      exact False.elim (hdisj _ _ e)
    · simp only [f, dite_eq_right h, dite_eq_left k] at e
      exact False.elim (hdisj _ _ e.symm)
    · simp only [f, dite_eq_right h, dite_eq_right k] at e
      have h' := congrArg (fun i : Fin 6 => i.val) (outInj (ho e))
      rw [rv i h, rv j k] at h'
      exact Fin.ext (by omega)
  have edge (i j : Fin 13) (he : redEdge 3 (rightMask l r) middle i j = true) : R.Adj (f i) (f j) := by
    by_cases h : i.val < 7 <;> by_cases k : j.val < 7
    · simp [redEdge,h,k,show ¬ 7 ≤ j.val by omega,show ¬ 7 ≤ i.val by omega] at he
    · simp only [f, dite_eq_left h, dite_eq_right k]
      apply R.symmetric (edges _ _ ?_)
      apply Bool.eq_false_iff.mpr
      intro redMissing
      have no := localCover (rightId j) (leftId i h) redMissing
      simp [redEdge,h,show 7 ≤ j.val by omega,rightId,leftId,no] at he
    · simp only [f, dite_eq_right h, dite_eq_left k]
      apply edges
      apply Bool.eq_false_iff.mpr
      intro redMissing
      have no := localCover (rightId i) (leftId j k) redMissing
      simp [redEdge,h,k,show 7 ≤ i.val by omega,rightId,leftId,no] at he
    · simp [redEdge,h,k] at he
  have f0 : f 7 = outside 0 := by
    rw [show f 7 = outside (outerId (rightId 7)) from rfl, show rightId 7 = 0 from rfl, out0]
  have f5 : f 12 = outside 5 := by
    rw [show f 12 = outside (outerId (rightId 12)) from rfl, show rightId 12 = 5 from rfl, out5]
  simpa only [f0,f5] using redPath_sound _ _ _ f inj edge check


private theorem Stable17Exterior.group14_no_red_low_blue_group {colour : EdgeColouring 41}
    {red : Fin 3} {C : BlueCliquePair colour red 7 b} {hsym : ∀ u v, colour u v = colour v u}
    (E : Stable17Exterior C hsym) (havoid : ¬ MonochromaticC11 colour)
    (L : List (Fin 41)) (nd : L.Nodup) (sub : L ⊆ E.P) (size : 6 ≤ L.length)
    (small : ∀ u ∈ L, (colourGraph colour hsym C.blue).neighbourCountOn C.left u ≤ 2)
    (u : Fin 41) (hu : u ∈ L) (v : Fin 41) (hv : v ∈ L) :
    ¬ (colourGraph colour hsym red).Adj u v := by
  classical
  let R := colourGraph colour hsym red
  let B := colourGraph colour hsym C.blue
  intro edge
  have ne : u ≠ v := fun e => R.loopless v (e ▸ edge)
  obtain ⟨i, hi⟩ := exists_inList_of_mem hu
  obtain ⟨j, hj⟩ := exists_inList_of_mem hv
  let complete : Graph L.length := ⟨(· ≠ ·), Ne.symm, fun _ e => e rfl⟩
  obtain ⟨order, _⟩ := complete.clique_paths (length := 5) id (fun _ _ e => e) (fun _ _ e => e)
    i j (fun e => ne (hi.symm.trans (e ▸ hj))) (by decide) (by omega)
  let f : Fin 6 → Fin 41 := inList L ∘ order.vertex
  have mem (i : Fin 6) : f i ∈ L := inList_mem L _
  obtain ⟨path⟩ := ten_path_of_sparse_attachments (R := R) C.left f C.left_injective
    ((inList_injective L nd).comp order.injective)
    (fun i j => (E.fresh_left _ (List.mem_append_left _ (sub (mem j))) i).symm)
    (fun u => B.neighbourProfile C.left (f u)) (fun i => small _ (mem i)) (by
      intro i j e
      have blue : ¬ B.Adj (f i) (C.left j) := by simpa [Graph.neighbourProfile] using e
      exact adj_blue_of_no_red_green C.red_ne_blue.symm C.blue_ne_green C.red_ne_green
        (E.fresh_left _ (List.mem_append_left _ (sub (mem i))) j) blue
        (E.P_no_green_left _ (sub (mem i)) j))
  have f0 : f 0 = u := (congrArg (inList L) order.first).trans hi
  have f5 : f 5 = v := (congrArg (inList L) order.last).trans hj
  exact havoid ((monochromatic_iff_colour_graph colour hsym).mpr
    ⟨red,containsC11_of_ten_path path (by rw [f0, f5]; exact R.symmetric edge)⟩)

/-- Discharge the low-blue independence premise with the kernel-checked
alternating red paths, closing the case with at most two high attachments. -/
theorem Stable17Exterior.exclude_at_most_two_high {colour : EdgeColouring 41}
    {red : Fin 3} {C : BlueCliquePair colour red 7 b} {hsym : ∀ u v, colour u v = colour v u}
    (E : Stable17Exterior C hsym) (K : GreenStarCut C)
    (havoid : ¬ MonochromaticC11 colour) (hb : 9 ≤ b)
    (few : (E.P ++ E.W).countP (fun v => decide
      (3 ≤ (colourGraph colour hsym C.blue).neighbourCountOn C.left v)) ≤ 2) : False := by
  classical
  apply E.exclude_at_most_two_high_of_independent K havoid hb few
  let B := colourGraph colour hsym C.blue
  let low := E.P.filter fun v => decide (B.neighbourCountOn C.left v ≤ 2)
  change 6 ≤ low.length → ∀ u ∈ low, ∀ v ∈ low, ¬ (colourGraph colour hsym red).Adj u v
  have props (v : Fin 41) (h : v ∈ low) : v ∈ E.P ∧ B.neighbourCountOn C.left v ≤ 2 := by
    simpa [low] using h
  intro size
  exact E.group14_no_red_low_blue_group havoid low (List.Pairwise.filter _ E.P_nodup)
    (fun v h => (props v h).1) size (fun v h => (props v h).2)

end RamseyC11
end

section
namespace RamseyC11

open RamseyC9

theorem all_but_one_neighbours {G : Graph n} (A : Fin 7 → Fin n) (q : Fin n)
    (hq : 6 ≤ G.neighbourCountOn A q) :
    ∃ bad : Fin 7, ∀ i, i ≠ bad → G.Adj q (A i) := by
  classical
  let p := G.neighbourProfile A q
  let missing := (List.finRange 7).filter fun i => !p i
  have h := List.length_eq_countP_add_countP p (l := List.finRange 7)
  simp only [List.length_finRange, List.countP_eq_length_filter, Bool.decide_coe, decide_not] at h
  have he : G.neighbourCountOn A q = ((List.finRange 7).filter p).length :=
    (G.neighbourCountOn_eq_countP A q).trans List.countP_eq_length_filter
  change 7 = ((List.finRange 7).filter p).length + missing.length at h
  have short : missing.length ≤ 1 := by omega
  by_cases ex : ∃ i, ¬ G.Adj q (A i)
  · obtain ⟨bad, hb⟩ := ex
    refine ⟨bad, fun i hi => Classical.byContradiction fun he => ?_⟩
    have sub : [i,bad] ⊆ missing := by
      intro j hj
      rcases (show j = i ∨ j = bad by simpa using hj) with rfl | rfl
      · simp [missing,p,Graph.neighbourProfile,he]
      · simp [missing,p,Graph.neighbourProfile,hb]
    have htwo := (show [i,bad].Nodup by simp [hi]).length_le_of_subset sub
    simp only [List.length_cons,List.length_nil] at htwo
    omega
  · exact ⟨0, fun i _ => Classical.byContradiction fun h => ex ⟨i,h⟩⟩

private def group15_degree (masks : List Nat) (j : Nat) : Nat :=
  masks.countP (fun m => m.testBit j)

private def group15_agrees (masks : List Nat) (j k : Nat) : Bool :=
  masks.all (fun m => m.testBit j == m.testBit k)

private def group15_contained (masks : List Nat) (j k : Nat) : Bool :=
  masks.all (fun m => !m.testBit j || m.testBit k)

private def tripleCheck (m : List Nat) : Bool :=
  if 3 ≤ group15_degree m 0 ∧ 3 ≤ group15_degree m 1 ∧ 2 ≤ group15_degree m 2 then
    (group15_degree m 0 == 3 && group15_agrees m 0 1 && group15_contained m 2 0) || attachmentCycle11Checked 7 m
  else true

private def tripleBatch (first : Nat) : Bool :=
  (sortedMasks 16 6 8).all (fun tail => tripleCheck (first :: tail))

-- The first column is the omitted attachment of the special vertex.
-- All six other columns carry its fourth bit.
set_option maxRecDepth 32000 in
set_option maxHeartbeats 120000000 in
private theorem tripleBatches (first : Fin 8) : tripleBatch first.val = true := by
  have cases : ∀ i : Fin 8, i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 := by decide
  rcases cases first with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals decide +kernel

private theorem colsOfSpecial {m : List Nat} (len : m.length = 7) (sorted : m.Pairwise (· ≤ ·))
    (bounded : ∀ x ∈ m, x < 16) (oneMissing : m.countP (fun x => !x.testBit 3) = 1) :
    tripleCheck m = true := by
  have bit (x : Nat) (h : x < 16) : (!x.testBit 3) = decide (x < 8) :=
    (by decide : ∀ i : Fin 16, (!i.val.testBit 3) = decide (i.val < 8)) ⟨x,h⟩
  have cnt : m.countP (fun x => decide (x < 8)) = 1 := by
    rw [← oneMissing]
    apply List.countP_congr
    intro x hx
    rw [bit x (bounded x hx)]
  cases m with
  | nil => simp at len
  | cons first tail =>
    have hh := List.pairwise_cons.mp sorted
    have below : first < 8 := by
      apply Classical.byContradiction
      intro he
      have hzero : (first :: tail).countP (fun x => decide (x < 8)) = 0 := by
        apply List.countP_eq_zero.mpr
        intro x hx
        have le : first ≤ x := (List.mem_cons.mp hx).elim (fun e => e ▸ Nat.le_refl _) (hh.1 x)
        simp [show ¬ x < 8 by omega]
      omega
    have tailZero : tail.countP (fun x => decide (x < 8)) = 0 := by
      rw [List.countP_cons] at cnt
      simpa [below] using cnt
    have bound (x : Nat) (hx : x ∈ tail) : 8 ≤ x ∧ x < 16 := by
      have hn := List.countP_eq_zero.mp tailZero x hx
      simpa using And.intro (show 8 ≤ x by simpa using hn) (bounded x (List.mem_cons_of_mem _ hx))
    have htail := mem_sortedMasks tail 8 16 hh.2 bound
    have n : tail.length = 6 := by simpa using Nat.succ.inj len
    rw [n] at htail
    exact List.all_eq_true.mp (tripleBatches ⟨first,below⟩) tail htail

/-- Two large blue supports and any third multiple support around a
7-clique must fit in one triple when a distinct vertex supplies the
fourth insertion. -/
theorem special_seven_attachments {G : Graph n} (hG : ¬ ContainsC11 G)
    (A : Fin 7 → Fin n) (hA : Function.Injective A)
    (clique : ∀ i j, i ≠ j → G.Adj (A i) (A j))
    (q u v w : Fin n)
    (huv : u ≠ v) (huw : u ≠ w) (hvw : v ≠ w)
    (hqu : q ≠ u) (hqv : q ≠ v) (hqw : q ≠ w)
    (hq : ∀ i, q ≠ A i) (hu : ∀ i, u ≠ A i) (hv : ∀ i, v ≠ A i) (hw : ∀ i, w ≠ A i)
    (dense : 6 ≤ G.neighbourCountOn A q)
    (du : 3 ≤ G.neighbourCountOn A u) (dv : 3 ≤ G.neighbourCountOn A v)
    (dw : 2 ≤ G.neighbourCountOn A w) :
    G.neighbourCountOn A u = 3 ∧
      (∀ i, G.Adj u (A i) ↔ G.Adj v (A i)) ∧
      (∀ i, G.Adj w (A i) → G.Adj u (A i)) := by
  classical
  obtain ⟨bad, qEdge⟩ := all_but_one_neighbours A q dense
  let xs := [u,v,w,q]
  let f : Fin 4 → Fin n := inList xs
  have nd : xs.Nodup := by simp [xs,huv,huw,hvw,Ne.symm hqu,Ne.symm hqv,Ne.symm hqw]
  let flags (i : Fin 7) : Fin 4 → Bool := Fin.lastCases (decide (i ≠ bad))
    (fun j => G.neighbourProfile A (f j.castSucc) i)
  obtain ⟨m, len, sorted, bounded, count, prop, no⟩ :=
    sorted_attachment_profiles hG A f (by decide) hA (inList_injective xs nd) (fun i j he => by
      have hj := inList_mem xs j
      change f j ∈ xs at hj
      rw [← he] at hj
      rcases (show A i = u ∨ A i = v ∨ A i = w ∨ A i = q by simpa [xs] using hj) with h | h | h | h
      · exact hu i h.symm
      · exact hv i h.symm
      · exact hw i h.symm
      · exact hq i h.symm) clique flags (by
      intro i j he
      induction j using Fin.lastCases with
      | last =>
        apply qEdge i
        change decide (i ≠ bad) = true at he
        exact of_decide_eq_true he
      | cast j => simpa [flags,Graph.neighbourProfile] using he)
  have c₀ : group15_degree m 0 = G.neighbourCountOn A u := by
    rw [Graph.neighbourCountOn_eq_countP]
    exact count (fun x => x 0)
  have c₁ : group15_degree m 1 = G.neighbourCountOn A v := by
    rw [Graph.neighbourCountOn_eq_countP]
    exact count (fun x => x 1)
  have c₂ : group15_degree m 2 = G.neighbourCountOn A w := by
    rw [Graph.neighbourCountOn_eq_countP]
    exact count (fun x => x 2)
  have oneMissing : m.countP (fun x => !x.testBit 3) = 1 := by
    have hc := count (fun x => !x (Fin.last 3))
    change m.countP (fun x => !x.testBit 3) =
      (List.finRange 7).countP (fun i => !flags i (Fin.last 3)) at hc
    rw [hc]
    have eq : (fun i => !flags i (Fin.last 3)) = fun i => decide (i = bad) := by
      funext i
      change (!decide (i ≠ bad)) = decide (i = bad)
      by_cases h : i = bad <;> simp [h]
    rw [eq, List.countP_eq_length_filter]
    let bads := (List.finRange 7).filter (fun i => decide (i = bad))
    change bads.length = 1
    have present : bad ∈ bads := by simp [bads]
    have ndBad : bads.Nodup := List.Pairwise.filter _ (List.nodup_finRange 7)
    have upper := ndBad.length_le_of_subset
      (show bads ⊆ [bad] from fun _ hx => by simpa [bads] using hx)
    have lower := (show [bad].Nodup by simp).length_le_of_subset
      (show [bad] ⊆ bads from fun _ hx => (List.mem_singleton.mp hx).symm ▸ present)
    simp only [List.length_singleton] at upper lower
    omega
  have h := colsOfSpecial len sorted bounded oneMissing
  have hdeg : 3 ≤ group15_degree m 0 ∧ 3 ≤ group15_degree m 1 ∧ 2 ≤ group15_degree m 2 := by omega
  simp only [tripleCheck, ite_eq_left hdeg, Bool.or_eq_true_iff] at h
  have both := Bool.and_eq_true_iff.mp (h.resolve_right no)
  have same := (Bool.and_eq_true_iff.mp both.1).2
  refine ⟨c₀.symm.trans (beq_iff_eq.mp (Bool.and_eq_true_iff.mp both.1).1), ?_, ?_⟩
  · intro i
    have e := prop (fun k => k 0 = k 1) (fun m hm => beq_iff_eq.mp (List.all_eq_true.mp same m hm)) i
    change G.neighbourProfile A u i = G.neighbourProfile A v i at e
    simpa [Graph.neighbourProfile] using Iff.of_eq (congrArg (· = true) e)
  · intro i he
    have e := prop (fun k => (!k 2 || k 0) = true)
      (fun m hm => List.all_eq_true.mp both.2 m hm) i
    change (!G.neighbourProfile A w i || G.neighbourProfile A u i) = true at e
    simpa [Graph.neighbourProfile, he] using e


/-- The anchors have exactly the same three-element support. Every
multiple attachment among the 24 exterior vertices lies in it. -/
structure SpecialCommonTriple {colour : EdgeColouring 41} {red : Fin 3}
    {C : BlueCliquePair colour red 7 9} {hsym : ∀ u v, colour u v = colour v u}
    (E : Stable17Exterior C hsym) where
  anchor : Fin 3 → Fin 41
  inj : Function.Injective anchor
  mem : ∀ j, anchor j ∈ E.P ++ E.W
  size : (colourGraph colour hsym C.blue).neighbourCountOn C.left (anchor 0) = 3
  agrees : ∀ j i, (colourGraph colour hsym C.blue).Adj (anchor j) (C.left i) ↔
    (colourGraph colour hsym C.blue).Adj (anchor 0) (C.left i)
  support : ∀ v ∈ E.P ++ E.W,
    2 ≤ (colourGraph colour hsym C.blue).neighbourCountOn C.left v →
    ∀ i, (colourGraph colour hsym C.blue).Adj v (C.left i) →
      (colourGraph colour hsym C.blue).Adj (anchor 0) (C.left i)

theorem special_common_triple {colour : EdgeColouring 41} {red : Fin 3}
    {C : BlueCliquePair colour red 7 9} {hsym : ∀ u v, colour u v = colour v u}
    (S : Special17Core C hsym) (E : Stable17Exterior C hsym)
    (hq : ∀ u ∈ E.P ++ E.W, u ≠ S.special) (havoid : ¬ MonochromaticC11 colour)
    (many : 3 ≤ (E.P ++ E.W).countP (fun v => decide
      (3 ≤ (colourGraph colour hsym C.blue).neighbourCountOn C.left v))) :
    Nonempty (SpecialCommonTriple E) := by
  classical
  let G := colourGraph colour hsym C.blue
  have no : ¬ ContainsC11 G :=
    fun h => havoid ((monochromatic_iff_colour_graph colour hsym).mpr ⟨C.blue,h⟩)
  let high (v : Fin 41) := decide (3 ≤ G.neighbourCountOn C.left v)
  let L := (E.P ++ E.W).filter high
  have len : 3 ≤ L.length := by simpa only [L, ← List.countP_eq_length_filter] using many
  have nd : (E.P ++ E.W).Nodup :=
    List.nodup_append.mpr ⟨E.P_nodup,E.W_nodup,fun x hx y hy e => E.separate x hx (e ▸ hy)⟩
  let f : Fin 3 → Fin 41 := inList L ∘ Fin.castLE len
  have fi : Function.Injective f := (inList_injective L (List.Pairwise.filter _ nd)).comp
    (fun _ _ h => Fin.ext (congrArg (fun i : Fin L.length => i.val) h))
  have highF (j : Fin 3) : f j ∈ E.P ++ E.W ∧ 3 ≤ G.neighbourCountOn C.left (f j) := by
    have h := inList_mem L (Fin.castLE len j)
    change f j ∈ L at h
    simpa only [L, List.mem_filter, high, decide_eq_true_eq] using h
  have fm (j : Fin 3) := (highF j).1
  have diff (i j : Fin 3) (ne : i ≠ j) : f i ≠ f j := fun e => ne (fi e)
  have classify (i j : Fin 3) (hij : i ≠ j) (v : Fin 41) (hv : v ∈ E.P ++ E.W)
      (hiv : f i ≠ v) (hjv : f j ≠ v) (dv : 2 ≤ G.neighbourCountOn C.left v) :=
    special_seven_attachments no C.left C.left_injective
      (fun i j ne => ⟨fun h => ne (C.left_injective h), C.left_clique i j ne⟩)
      S.special (f i) (f j) v (diff i j hij) hiv hjv
      (Ne.symm (hq _ (fm i))) (Ne.symm (hq _ (fm j))) (Ne.symm (hq _ hv))
      S.left_fresh (E.fresh_left _ (fm i)) (E.fresh_left _ (fm j)) (E.fresh_left v hv)
      S.left_blue (highF i).2 (highF j).2 dv
  have bit : (0 : Fin 3) ≠ 1 := by decide
  have c01 := classify 0 1 bit (f 2) (fm 2) (diff 0 2 (by decide)) (diff 1 2 (by decide))
    (Nat.le_trans (by decide) (highF 2).2)
  have c02 := classify 0 2 (by decide) (f 1) (fm 1) (diff 0 1 bit) (diff 2 1 (by decide))
    (Nat.le_trans (by decide) (highF 1).2)
  refine ⟨⟨f,fi,fm,c01.1,?_,?_⟩⟩
  · intro j i
    rcases (show ∀ j : Fin 3, j = 0 ∨ j = 1 ∨ j = 2 by decide) j with rfl | rfl | rfl
    · exact Iff.rfl
    · exact (c01.2.1 i).symm
    · exact (c02.2.1 i).symm
  · intro v hv dv i he
    by_cases h₀ : f 0 = v
    · exact h₀.symm ▸ he
    by_cases h₁ : f 1 = v
    · exact (c01.2.1 i).mpr (h₁.symm ▸ he)
    · exact (classify 0 1 bit v hv h₀ h₁ dv).2.2 i he

theorem order_support {n s : Nat} (profile : Fin n → Bool)
    (size : (List.finRange n).countP profile = s) :
    ∃ order : Fin n → Fin n, Function.Injective order ∧ Function.Surjective order ∧
      ∀ i, profile (order i) = decide (i.val < s) := by
  let T := (List.finRange n).filter profile
  let U := (List.finRange n).filter fun i => !profile i
  let all := T ++ U
  have tLen : T.length = s := by simpa only [T, ← List.countP_eq_length_filter] using size
  have aLen : all.length = n := by
    have h := List.length_eq_countP_add_countP profile (l := List.finRange n)
    simpa only [List.length_finRange, List.countP_eq_length_filter, Bool.decide_coe,
      decide_not, all, T, U, List.length_append] using h.symm
  have nd : all.Nodup := by
    apply List.nodup_append.mpr
    exact ⟨List.Pairwise.filter _ (List.nodup_finRange n), List.Pairwise.filter _ (List.nodup_finRange n),
      fun u hu v hv e => by
        have h := (List.mem_filter.mp hu).2
        have k := (List.mem_filter.mp hv).2
        rw [← e, h] at k
        contradiction⟩
  let order : Fin n → Fin n := inList all ∘ Fin.cast aLen.symm
  refine ⟨order,(inList_injective all nd).comp (fun _ _ h => Fin.ext
    (congrArg (fun i : Fin all.length => i.val) h)),?_,?_⟩
  · intro v
    have h : v ∈ all := by
      cases e : profile v <;> simp [all,T,U,e]
    obtain ⟨j, hj⟩ := exists_inList_of_mem h
    exact ⟨Fin.cast aLen j, by simpa [order] using hj⟩
  · intro i
    by_cases hi : i.val < s
    · have h : i.val < T.length := by omega
      have e : order i = T[i.val]'h := List.getElem_append_left h
      rw [e, decide_eq_true hi]
      exact (List.mem_filter.mp (List.getElem_mem h)).2
    · have h : T.length ≤ i.val := by omega
      have h' : i.val - T.length < U.length := by
        have ht : T.length + U.length = n := by simpa only [all,List.length_append] using aLen
        have := i.isLt
        omega
      have e : order i = U[i.val - T.length]'h' := List.getElem_append_right h
      rw [e, decide_eq_false hi]
      have k := (List.mem_filter.mp (List.getElem_mem h')).2
      cases hbit : profile (U[i.val - T.length]'h') <;> simp_all

private def detourEdge (bad : Fin 7) (u v : Fin 9) : Bool :=
  if u.val < 7 then
    if v.val < 7 then u != v
    else if v.val = 7 then decide (u.val < 3)
    else u.val != bad.val
  else if v.val < 7 then
    if u.val = 7 then decide (v.val < 3)
    else v.val != bad.val
  else false

-- Seven clique vertices, a common-triplet anchor and the special site.
set_option maxRecDepth 8192 in
set_option maxHeartbeats 30000000 in
private theorem detour_checks : ∀ (bad i j : Fin 7), i ≠ j →
    checksPath (detourEdge bad) i.castSucc.castSucc j.castSucc.castSucc 8
      (finitePath (detourEdge bad) i.castSucc.castSucc j.castSucc.castSucc 8) = true :=
  by decide +kernel

private theorem blue_detour {G : Graph n} (A : Fin 7 → Fin n) (hA : Function.Injective A)
    (clique : ∀ i j, i ≠ j → G.Adj (A i) (A j)) (q t : Fin n)
    (hq : ∀ i, q ≠ A i) (ht : ∀ i, t ≠ A i) (ne : t ≠ q)
    (qDegree : 6 ≤ G.neighbourCountOn A q) (tDegree : G.neighbourCountOn A t = 3)
    (i j : Fin 7) (hij : i ≠ j) :
    ∃ path : G.SimplePath 8 (A i) (A j),
      ∀ k, path.vertex k = q ∨ path.vertex k = t ∨ ∃ l, path.vertex k = A l := by
  classical
  obtain ⟨order, inj, surj, firstThree⟩ := order_support (G.neighbourProfile A t) tDegree
  obtain ⟨bad, qb⟩ := all_but_one_neighbours A q qDegree
  obtain ⟨b, hb⟩ := surj bad
  obtain ⟨a, ha⟩ := surj i
  obtain ⟨a', ha'⟩ := surj j
  let withAnchor : Fin 8 → Fin n := Fin.lastCases t (A ∘ order)
  let f : Fin 9 → Fin n := Fin.lastCases q withAnchor
  have fA (i : Fin 7) : f i.castSucc.castSucc = A (order i) := by
    simp only [f,withAnchor,Fin.lastCases_castSucc,Function.comp_apply]
  have ft : f 7 = t := rfl
  have fq : f 8 = q := rfl
  have prefInj : Function.Injective withAnchor :=
    injective_lastCases t (hA.comp inj) (fun i => (ht (order i)).symm)
  have fInj : Function.Injective f := injective_lastCases q prefInj (by
    intro i
    induction i using Fin.lastCases with
    | last => exact ne
    | cast i => simpa only [withAnchor,Fin.lastCases_castSucc,Function.comp_apply] using (hq (order i)).symm)
  have sort : ∀ i : Fin 9, (∃ j : Fin 7, i = j.castSucc.castSucc) ∨ i = 7 ∨ i = 8 := by decide
  have expose (i : Fin 7) (h : i.val < 3) : G.Adj t (A (order i)) :=
    by simpa [Graph.neighbourProfile,h] using firstThree i
  have val7 : (7 : Fin 9).val = 7 := rfl
  have val8 : (8 : Fin 9).val = 8 := rfl
  have hedge (i j) (h : detourEdge b i j = true) : G.Adj (f i) (f j) := by
    rcases sort i with ⟨i,rfl⟩ | rfl | rfl <;> rcases sort j with ⟨j,rfl⟩ | rfl | rfl
    · rw [fA,fA]
      have hne : i ≠ j := by intro e; subst j; simp [detourEdge,i.isLt] at h
      exact clique _ _ (fun e => hne (inj e))
    · rw [fA, ft]
      apply G.symmetric (expose i _)
      simpa [detourEdge,val7,val8,i.isLt] using h
    · rw [fA, fq]
      apply G.symmetric (qb _ _)
      intro e
      have hf : i = b := inj (e.trans hb.symm)
      subst i
      simp [detourEdge,val8,b.isLt] at h
    · rw [ft,fA]
      apply expose j
      simpa [detourEdge,val7,val8,j.isLt] using h
    · simp [detourEdge,val7] at h
    · simp [detourEdge,val7,val8] at h
    · rw [fq,fA]
      apply qb
      intro e
      have hf : j = b := inj (e.trans hb.symm)
      subst j
      simp [detourEdge,val8,b.isLt] at h
    · simp [detourEdge,val7,val8] at h
    · simp [detourEdge,val8] at h
  have haNe : a ≠ a' := fun e => hij (ha.symm.trans (e ▸ ha'))
  obtain ⟨path, inside⟩ := lift_checked_path f fInj _ hedge _ _ _ _
    (detour_checks b a a' haNe)
  have start : f a.castSucc.castSucc = A i := (fA a).trans (congrArg A ha)
  have finish : f a'.castSucc.castSucc = A j := (fA a').trans (congrArg A ha')
  rw [← start, ← finish]
  refine ⟨path, fun k => ?_⟩
  obtain ⟨l, hit⟩ := inside k
  rcases sort l with ⟨j,rfl⟩ | rfl | rfl
  · exact Or.inr (Or.inr ⟨order j, hit.trans (fA j)⟩)
  · exact Or.inr (Or.inl (hit.trans ft))
  · exact Or.inl (hit.trans fq)


private theorem SpecialCommonTriple.no_blue_between_multiple {colour : EdgeColouring 41} {red : Fin 3}
    {C : BlueCliquePair colour red 7 9} {hsym : ∀ u v, colour u v = colour v u}
    {E : Stable17Exterior C hsym} (T : SpecialCommonTriple E) (S : Special17Core C hsym)
    (hq : ∀ u ∈ E.P ++ E.W, u ≠ S.special) (havoid : ¬ MonochromaticC11 colour)
    (x y : Fin 41) (hx : x ∈ E.P ++ E.W) (hy : y ∈ E.P ++ E.W)
    (dx : 2 ≤ (colourGraph colour hsym C.blue).neighbourCountOn C.left x)
    (dy : 2 ≤ (colourGraph colour hsym C.blue).neighbourCountOn C.left y) :
    ¬ (colourGraph colour hsym C.blue).Adj x y := by
  classical
  let G := colourGraph colour hsym C.blue
  have no : ¬ ContainsC11 G :=
    fun h => havoid ((monochromatic_iff_colour_graph colour hsym).mpr ⟨C.blue,h⟩)
  let anchors := (List.finRange 3).map T.anchor
  have len : anchors.length = 3 := by simp [anchors]
  have nd : anchors.Nodup := List.pairwise_map.mpr
    ((List.nodup_finRange 3).imp (fun h eq => h (T.inj eq)))
  obtain ⟨t, ht, fresh⟩ := find_outside (used := [x,y]) nd (by simp [len])
  obtain ⟨l, _, rfl⟩ := List.mem_map.mp ht
  have freshx : T.anchor l ≠ x := fun h => fresh (by simp [h])
  have freshy : T.anchor l ≠ y := fun h => fresh (by simp [h])
  have d : G.neighbourCountOn C.left (T.anchor l) = 3 := by
    have he : G.neighbourProfile C.left (T.anchor l) = G.neighbourProfile C.left (T.anchor 0) := by
      funext i
      simp only [Graph.neighbourProfile]
      rw [propext (T.agrees l i)]
    rw [Graph.neighbourCountOn_eq_countP,he]
    exact T.size
  have dx' : 2 ≤ G.neighbourCountOn C.left x := dx
  have dy' : 2 ≤ G.neighbourCountOn C.left y := dy
  obtain ⟨i, hi, _⟩ := G.exists_neighbourOn_avoiding C.left x [] (by simp; omega)
  obtain ⟨j, hj, different⟩ := G.exists_neighbourOn_avoiding C.left y [i] (by simp; omega)
  obtain ⟨p, pm⟩ := blue_detour (G := G) C.left C.left_injective
    (fun i j ne => ⟨fun h => ne (C.left_injective h), C.left_clique i j ne⟩)
    S.special (T.anchor l) S.left_fresh (E.fresh_left _ (T.mem l)) (hq _ (T.mem l))
    S.left_blue d i j (fun h => different (List.mem_singleton.mpr h.symm))
  have freshP (z) (hz : z ∈ E.P ++ E.W) (ht : T.anchor l ≠ z) (k) :
      p.vertex k ≠ z := by
    intro eq
    rcases pm k with h | h | ⟨a,h⟩
    · exact hq z hz (eq.symm.trans h)
    · exact ht (h.symm.trans eq)
    · exact E.fresh_left z hz a (eq.symm.trans h)
  exact no_edge_across_eight_path no p (freshP x hx freshx) (freshP y hy freshy)
    (G.symmetric hi) (G.symmetric hj)

private theorem SpecialCommonTriple.degree_bound {colour : EdgeColouring 41} {red : Fin 3}
    {C : BlueCliquePair colour red 7 9} {hsym : ∀ u v, colour u v = colour v u}
    {E : Stable17Exterior C hsym} (T : SpecialCommonTriple E)
    (v : Fin 41) (hv : v ∈ E.P ++ E.W) :
    (colourGraph colour hsym C.blue).neighbourCountOn C.left v ≤ 3 := by
  classical
  let B := colourGraph colour hsym C.blue
  change B.neighbourCountOn C.left v ≤ 3
  by_cases h : 2 ≤ B.neighbourCountOn C.left v
  · rw [← T.size,Graph.neighbourCountOn_eq_countP,Graph.neighbourCountOn_eq_countP]
    apply List.countP_mono_left
    intro i _ he
    simpa [Graph.neighbourProfile] using T.support v hv h i (by simpa [Graph.neighbourProfile] using he)
  · omega

private theorem count_union_le {α : Type} (l : List α) (p q : α → Bool) :
    l.countP (fun i => p i || q i) ≤ l.countP p + l.countP q := by
  induction l with
  | nil => simp
  | cons i l ih => cases hp : p i <;> cases hq : q i <;> simp_all <;> omega

private theorem SpecialCommonTriple.red_common {colour : EdgeColouring 41} {red : Fin 3}
    {C : BlueCliquePair colour red 7 9} {hsym : ∀ u v, colour u v = colour v u}
    {E : Stable17Exterior C hsym} (T : SpecialCommonTriple E)
    (x y : Fin 41) (hx : x ∈ E.P) (hy : y ∈ E.P) :
    let B := colourGraph colour hsym C.blue
    let R := colourGraph colour hsym red
    3 ≤ R.commonNeighbourCountOn C.left x y ∧
    ((2 ≤ B.neighbourCountOn C.left x ∧ 2 ≤ B.neighbourCountOn C.left y) →
      4 ≤ R.commonNeighbourCountOn C.left x y) ∧
    ((B.neighbourCountOn C.left x ≤ 1 ∧ B.neighbourCountOn C.left y ≤ 1) →
      5 ≤ R.commonNeighbourCountOn C.left x y) := by
  classical
  let B := colourGraph colour hsym C.blue
  let R := colourGraph colour hsym red
  let G := colourGraph colour hsym C.green
  let bx := B.neighbourProfile C.left x
  let by' := B.neighbourProfile C.left y
  let missing := fun i => bx i || by' i
  have redIff (v : Fin 41) (hv : v ∈ E.P) (i : Fin 7) :
      R.Adj v (C.left i) ↔ ¬ B.Adj v (C.left i) := by
    constructor
    · intro h he
      exact C.red_ne_blue (h.2.symm.trans he.2)
    · intro h
      exact adj_blue_of_no_red_green C.red_ne_blue.symm C.blue_ne_green C.red_ne_green
        (E.fresh_left v (List.mem_append_left _ hv) i) h (E.P_no_green_left v hv i)
  have profiles : R.commonProfile C.left x y = fun i => !missing i := by
    funext i
    have h (p q : Bool) : ((!p) && (!q)) = !(p || q) := by cases p <;> cases q <;> decide
    have redBool (v : Fin 41) (hv : v ∈ E.P) :
        R.neighbourProfile C.left v i = !B.neighbourProfile C.left v i := by
      change decide (R.Adj v (C.left i)) = !decide (B.Adj v (C.left i))
      by_cases he : B.Adj v (C.left i)
      · have hn : ¬ R.Adj v (C.left i) := fun hr => (redIff v hv i).mp hr he
        simp [he,hn]
      · have hr := (redIff v hv i).mpr he
        simp [hr,he]
    change (R.neighbourProfile C.left x i && R.neighbourProfile C.left y i) = !missing i
    rw [redBool x hx, redBool y hy]
    exact h _ _
  have htotal := List.length_eq_countP_add_countP missing (l := List.finRange 7)
  simp only [List.length_finRange,Bool.decide_coe,decide_not] at htotal
  rw [← profiles] at htotal
  change 7 = (List.finRange 7).countP missing + R.commonNeighbourCountOn C.left x y at htotal
  have joined := count_union_le (List.finRange 7) bx by'
  change (List.finRange 7).countP missing ≤
    B.neighbourCountOn C.left x + B.neighbourCountOn C.left y at joined
  have strong (both : 2 ≤ B.neighbourCountOn C.left x ∧ 2 ≤ B.neighbourCountOn C.left y) :
      4 ≤ R.commonNeighbourCountOn C.left x y := by
    have h : (List.finRange 7).countP missing ≤ B.neighbourCountOn C.left (T.anchor 0) := by
      rw [Graph.neighbourCountOn_eq_countP]
      apply List.countP_mono_left
      intro i _ hi
      have p : B.Adj x (C.left i) ∨ B.Adj y (C.left i) := by
        simpa [missing,bx,by',Graph.neighbourProfile,Bool.or_eq_true_iff] using hi
      have e := p.elim (T.support x (List.mem_append_left _ hx) both.1 i)
        (T.support y (List.mem_append_left _ hy) both.2 i)
      simpa [Graph.neighbourProfile] using e
    have sz : B.neighbourCountOn C.left (T.anchor 0) = 3 := T.size
    omega
  change 3 ≤ R.commonNeighbourCountOn C.left x y ∧
    ((2 ≤ B.neighbourCountOn C.left x ∧ 2 ≤ B.neighbourCountOn C.left y) →
      4 ≤ R.commonNeighbourCountOn C.left x y) ∧
    ((B.neighbourCountOn C.left x ≤ 1 ∧ B.neighbourCountOn C.left y ≤ 1) →
      5 ≤ R.commonNeighbourCountOn C.left x y)
  refine ⟨?_,strong,?_⟩
  · by_cases both : 2 ≤ B.neighbourCountOn C.left x ∧ 2 ≤ B.neighbourCountOn C.left y
    · exact Nat.le_trans (by decide) (strong both)
    · have xCap : B.neighbourCountOn C.left x ≤ 3 := T.degree_bound x (List.mem_append_left _ hx)
      have yCap : B.neighbourCountOn C.left y ≤ 3 := T.degree_bound y (List.mem_append_left _ hy)
      omega
  · rintro ⟨h₁,h₂⟩
    omega

private def orderFive (mask : Fin 32) (i : Fin 5) : Fin 5 :=
  let low := (List.finRange 5).filter fun j => !mask.val.testBit j.val
  let high := (List.finRange 5).filter fun j => mask.val.testBit j.val
  (if 2 ≤ low.length then low ++ high else high ++ low)[i.val]?.getD 0

private theorem orderFive_checked :
    ∀ mask : Fin 32,
      (∀ i j, orderFive mask i = orderFive mask j → i = j) ∧
      let bit (i : Fin 5) := mask.val.testBit (orderFive mask i).val
      (bit 0 = false ∧ bit 1 = false ∧ bit 2 = false) ∨
      (bit 0 = false ∧ bit 1 = false ∧ bit 2 = true ∧ bit 3 = true) ∨
      (bit 0 = true ∧ bit 1 = true ∧ bit 2 = true ∧ bit 3 = true) := by decide

private def shortOrder (i : Fin 6) : Fin 7 :=
  ([5,0,1,2,3,6] : List (Fin 7))[i.val]'i.isLt

private def gapOrder (middleHigh : Bool) (i : Fin 5) : Fin 5 :=
  if middleHigh then ([0,2,4,3,1] : List (Fin 5))[i.val]'i.isLt
  else ([0,3,4,2,1] : List (Fin 5))[i.val]'i.isLt

private def gapInverse (middleHigh : Bool) (i : Fin 5) : Fin 5 :=
  if middleHigh then ([0,4,1,3,2] : List (Fin 5))[i.val]'i.isLt
  else ([0,4,3,1,2] : List (Fin 5))[i.val]'i.isLt

/-- In the two cases with small blue attachments, choose the two gaps
with the largest red neighbourhoods last. -/
private theorem red_cycle_with_small_attachments {R : Graph n} {A : Fin 7 → Fin n}
    (hA : Function.Injective A) (f : Fin 6 → Fin n) (hf : Function.Injective f)
    (fresh : ∀ i j, f i ≠ A j) (edge : R.Adj (f (Fin.last 5)) (f 0))
    (common : ∀ i : Fin 5, 3 ≤ R.commonNeighbourCountOn A (f i.castSucc) (f i.succ))
    (five : 5 ≤ R.commonNeighbourCountOn A (f 1) (f 2))
    (middleHigh : Bool)
    (four : 4 ≤ R.commonNeighbourCountOn A (f (gapOrder middleHigh 3).castSucc)
      (f (gapOrder middleHigh 3).succ)) : ContainsC11 R := by
  let a (i : Fin 5) := f (gapOrder middleHigh i).castSucc
  let b (i : Fin 5) := f (gapOrder middleHigh i).succ
  have last : ∀ flag : Bool, gapOrder flag 4 = 1 := by decide
  obtain ⟨chosen, inj, edges⟩ := R.commonNeighbour_representatives A a b (by
    intro i
    by_cases small : i.val < 3
    · exact Nat.lt_of_lt_of_le small (common (gapOrder middleHigh i))
    by_cases three : i = 3
    · subst i
      exact Nat.lt_of_lt_of_le (by decide) four
    have eq : i = 4 := by
      apply Fin.ext
      have ne : i.val ≠ 3 := fun h => three (Fin.ext h)
      have cap := i.isLt
      omega
    subst i
    change 4 < R.commonNeighbourCountOn A (f (gapOrder middleHigh 4).castSucc)
      (f (gapOrder middleHigh 4).succ)
    rw [last]
    exact Nat.lt_of_lt_of_le (by decide : 4 < 5) five)
  have inv : ∀ flag : Bool, ∀ i, gapOrder flag (gapInverse flag i) = i := by decide
  let pick := chosen ∘ gapInverse middleHigh
  have pickInj : Function.Injective pick := by
    intro i j h
    exact (inv _ i).symm.trans ((congrArg (gapOrder middleHigh) (inj h)).trans (inv _ j))
  obtain ⟨path, _⟩ := R.alternatingPath_of_representatives A f hA hf fresh pick pickInj (by
    intro i
    simpa [pick, a,b, inv, Graph.commonProfile, Graph.neighbourProfile] using
      edges (gapInverse middleHigh i))
  exact containsC11_of_ten_path path edge

private def multiGapStart (i : Fin 4) : Fin 7 :=
  ([6,3,4,2] : List (Fin 7))[i.val]'i.isLt

private def multiGapEnd (i : Fin 4) : Fin 7 :=
  ([0,4,5,3] : List (Fin 7))[i.val]'i.isLt

private def multiGapSite (i : Fin 4) : Fin 11 := ⟨7 + i.val, by omega⟩

private def multiCycleOrder (i : Fin 11) : Fin 11 :=
  ([5,6,7,0,1,2,10,3,8,4,9] : List (Fin 11))[i.val]'i.isLt

private theorem multiCycle_steps : ∀ i,
    let u := multiCycleOrder i
    let v := multiCycleOrder (next i)
    (u = 5 ∧ v = 6) ∨ (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 2) ∨
      (∃ j, u.val = (multiGapStart j).val ∧ v = multiGapSite j) ∨
      (∃ j, u = multiGapSite j ∧ v.val = (multiGapEnd j).val) := by decide

/-- Four multiply attached vertices supply a red two-edge path and
a gap with at least four red representatives. -/
private theorem red_cycle_with_multiple_attachments {R : Graph n} {A : Fin 7 → Fin n}
    (hA : Function.Injective A) (f : Fin 7 → Fin n) (hf : Function.Injective f)
    (fresh : ∀ i j, f i ≠ A j) (edge : R.Adj (f 5) (f 6))
    (edge01 : R.Adj (f 0) (f 1)) (edge12 : R.Adj (f 1) (f 2))
    (common : ∀ i : Fin 4, 3 ≤ R.commonNeighbourCountOn A (f (multiGapStart i)) (f (multiGapEnd i)))
    (four : 4 ≤ R.commonNeighbourCountOn A (f 2) (f 3)) : ContainsC11 R := by
  obtain ⟨pick, pickInj, edges⟩ := R.commonNeighbour_representatives A
    (f ∘ multiGapStart) (f ∘ multiGapEnd) (by
      intro i
      by_cases small : i.val < 3
      · exact Nat.lt_of_lt_of_le small (common i)
      have eq : i = 3 := Fin.ext (by have := i.isLt; omega)
      subst i
      exact Nat.lt_of_lt_of_le (by decide : 3 < 4) four)
  let lift (i : Fin 11) := if lo : i.val < 7 then f ⟨i.val,lo⟩
    else A (pick ⟨i.val - 7, by have := i.isLt; omega⟩)
  have expand (i) : lift i = (if lo : i.val < 7 then f ⟨i.val,lo⟩
    else A (pick ⟨i.val - 7, by have := i.isLt; omega⟩)) := rfl
  have onF (i : Fin 11) (j : Fin 7) (e : i.val = j.val) : lift i = f j := by
    have lt : i.val < 7 := e ▸ j.isLt
    rw [expand,dite_eq_left lt]
    exact congrArg f (Fin.ext e)
  have onA (j : Fin 4) : lift (multiGapSite j) = A (pick j) := by
    have h : ¬ (multiGapSite j).val < 7 := by simp [multiGapSite]
    rw [expand,dite_eq_right h]
    exact congrArg (A ∘ pick) (Fin.ext (by simp [multiGapSite]))
  have liftInj : Function.Injective lift := by
    intro i j e
    by_cases hi : i.val < 7 <;> by_cases hj : j.val < 7
    · rw [expand i,dite_eq_left hi,expand j,dite_eq_left hj] at e
      exact Fin.ext (congrArg (fun k : Fin 7 => k.val) (hf e))
    · rw [expand i,dite_eq_left hi,expand j,dite_eq_right hj] at e
      exact False.elim (fresh _ _ e)
    · rw [expand i,dite_eq_right hi,expand j,dite_eq_left hj] at e
      exact False.elim (fresh _ _ e.symm)
    · rw [expand i,dite_eq_right hi,expand j,dite_eq_right hj] at e
      have eq := congrArg (fun k : Fin 4 => k.val) (pickInj (hA e))
      change i.val - 7 = j.val - 7 at eq
      exact Fin.ext (by omega)
  have orderInj : ∀ i j, multiCycleOrder i = multiCycleOrder j → i = j := by decide
  refine ⟨lift ∘ multiCycleOrder, liftInj.comp orderInj, fun i => ?_⟩
  change R.Adj (lift (multiCycleOrder i)) (lift (multiCycleOrder (next i)))
  rcases multiCycle_steps i with ⟨hu,hv⟩ | ⟨hu,hv⟩ | ⟨hu,hv⟩ | ⟨j,hu,hv⟩ | ⟨j,hu,hv⟩
  · rw [hu,hv,onF 5 5 rfl,onF 6 6 rfl]
    exact edge
  · rw [hu,hv,onF 0 0 rfl,onF 1 1 rfl]
    exact edge01
  · rw [hu,hv,onF 1 1 rfl,onF 2 2 rfl]
    exact edge12
  · rw [onF _ _ hu,hv,onA]
    exact (edges j).1
  · rw [hu,onA,onF _ _ hv]
    exact R.symmetric (edges j).2

private theorem SpecialCommonTriple.no_red_in_P {colour : EdgeColouring 41} {red : Fin 3}
    {C : BlueCliquePair colour red 7 9} {hsym : ∀ u v, colour u v = colour v u}
    {E : Stable17Exterior C hsym} (T : SpecialCommonTriple E) (S : Special17Core C hsym)
    (hq : ∀ u ∈ E.P ++ E.W, u ≠ S.special) (havoid : ¬ MonochromaticC11 colour)
    (u v : Fin 41) (hu : u ∈ E.P) (hv : v ∈ E.P) :
    ¬ (colourGraph colour hsym red).Adj u v := by
  classical
  let B := colourGraph colour hsym C.blue
  let R := colourGraph colour hsym red
  intro edge
  have bad (cycle : ContainsC11 R) : False :=
    havoid ((monochromatic_iff_colour_graph colour hsym).mpr ⟨red,cycle⟩)
  obtain ⟨iu, eu⟩ := exists_inList_of_mem hu
  obtain ⟨iv, ev⟩ := exists_inList_of_mem hv
  have ne : iu ≠ iv := fun e => edge.1 (eu.symm.trans ((congrArg (inList E.P) e).trans ev))
  have size : 7 ≤ E.P.length := by have := E.total; have := E.W_bound; omega
  obtain ⟨others, otherInj, otherFresh⟩ := choose_indices (s := 5) [iu,iv] (by simp; omega)
  let bit (i : Fin 5) := decide (2 ≤ B.neighbourCountOn C.left (inList E.P (others i)))
  let mask : Fin 32 := ⟨packMask bit, packMask_bound bit⟩
  obtain ⟨ordInj, split⟩ := orderFive_checked mask
  let ordered := others ∘ orderFive mask
  let labels : Fin 7 → Fin E.P.length := Fin.lastCases iv (Fin.lastCases iu ordered)
  let f := inList E.P ∘ labels
  have labelInj : Function.Injective labels := by
    apply injective_lastCases
    · apply injective_lastCases _ (otherInj.comp ordInj)
      intro i h
      change others (orderFive mask i) = iu at h
      exact otherFresh (orderFive mask i) (by simp [h])
    · intro i
      induction i using Fin.lastCases with
      | last => simpa only [Fin.lastCases_last] using ne
      | cast i =>
        simp only [Fin.lastCases_castSucc]
        intro h
        change others (orderFive mask i) = iv at h
        exact otherFresh (orderFive mask i) (by simp [h])
  have fInj : Function.Injective f := (inList_injective E.P E.P_nodup).comp labelInj
  have fm (i) : f i ∈ E.P := inList_mem E.P (labels i)
  have ff (i) (j) : f i ≠ C.left j := E.fresh_left _ (List.mem_append_left _ (fm i)) j
  have f5 : f 5 = u := eu
  have f6 : f 6 = v := ev
  have edge' : R.Adj (f 5) (f 6) := by rw [f5,f6]; exact edge
  let d (i : Fin 7) := B.neighbourCountOn C.left (f i)
  have bind (i : Fin 5) : mask.val.testBit (orderFive mask i).val = decide (2 ≤ d i.castSucc.castSucc) :=
    by simpa only [d,f,labels,Fin.lastCases_castSucc,ordered,Function.comp_apply,bit] using
      packMask_bits bit (orderFive mask i)
  have low (i : Fin 5) (h : mask.val.testBit (orderFive mask i).val = false) :
      d i.castSucc.castSucc ≤ 1 := by
    have he := (bind i).symm.trans h
    have hn : ¬ 2 ≤ d i.castSucc.castSucc := of_decide_eq_false he
    omega
  have multi (i : Fin 5) (h : mask.val.testBit (orderFive mask i).val = true) :
      2 ≤ d i.castSucc.castSucc := of_decide_eq_true ((bind i).symm.trans h)
  have common (i j) := T.red_common (f i) (f j) (fm i) (fm j)
  have smallCycle (flag : Bool)
      (h5 : 5 ≤ R.commonNeighbourCountOn C.left (f 0) (f 1))
      (h4 : 4 ≤ R.commonNeighbourCountOn C.left (f (shortOrder (gapOrder flag 3).castSucc))
        (f (shortOrder (gapOrder flag 3).succ))) : False := by
    apply bad
    have orderInj : ∀ i j, shortOrder i = shortOrder j → i = j := by decide
    exact red_cycle_with_small_attachments C.left_injective (f ∘ shortOrder)
      (fInj.comp orderInj) (fun i j => ff (shortOrder i) j) (R.symmetric edge')
      (fun i => (common _ _).1) h5 flag h4
  rcases split with ⟨h0,h1,h2⟩ | ⟨h0,h1,h2,h3⟩ | ⟨h0,h1,h2,h3⟩
  · exact smallCycle false ((common 0 1).2.2 ⟨low 0 h0, low 1 h1⟩)
      (Nat.le_trans (by decide) ((common 1 2).2.2 ⟨low 1 h1,low 2 h2⟩))
  · exact smallCycle true ((common 0 1).2.2 ⟨low 0 h0, low 1 h1⟩)
      ((common 2 3).2.1 ⟨multi 2 h2,multi 3 h3⟩)
  · have redPair (i j) (ne : i ≠ j) (di : 2 ≤ d i) (dj : 2 ≤ d j) :
        R.Adj (f i) (f j) :=
      adj_blue_of_no_red_green C.red_ne_blue.symm C.blue_ne_green C.red_ne_green
        (fun e => ne (fInj e))
        (T.no_blue_between_multiple S hq havoid _ _ (List.mem_append_left _ (fm i))
          (List.mem_append_left _ (fm j)) di dj) (E.P_no_green _ (fm i) _ (fm j))
    exact bad (red_cycle_with_multiple_attachments C.left_injective f fInj ff edge'
      (redPair 0 1 (by decide) (multi 0 h0) (multi 1 h1))
      (redPair 1 2 (by decide) (multi 1 h1) (multi 2 h2))
      (fun i => (common _ _).1) ((common 2 3).2.1 ⟨multi 2 h2,multi 3 h3⟩))

/-- A stable seventeen-set cannot have the special 7+9 form.
The distinguished vertex is used in the blue insertion and detour arguments. -/
theorem exclude_special17_core {colour : EdgeColouring 41} {red : Fin 3}
    {C : BlueCliquePair colour red 7 9} {hsym : ∀ u v, colour u v = colour v u}
    (S : Special17Core C hsym) (havoid : ¬ MonochromaticC11 colour) : False := by
  obtain ⟨E,hq⟩ := special17_exterior S havoid
  let B := colourGraph colour hsym C.blue
  by_cases few : (E.P ++ E.W).countP (fun v => decide (3 ≤ B.neighbourCountOn C.left v)) ≤ 2
  · exact E.exclude_at_most_two_high S.cut havoid (by decide) few
  obtain ⟨T⟩ := special_common_triple S E hq havoid (by
    change 3 ≤ (E.P ++ E.W).countP (fun v => decide (3 ≤ B.neighbourCountOn C.left v))
    omega)
  apply E.exclude_blue_clique_group S.cut havoid (by decide)
  · intro u hu v hv ne
    exact adj_blue_of_no_red_green C.red_ne_blue C.red_ne_green C.blue_ne_green ne
      (T.no_red_in_P S hq havoid u v hu hv) (E.P_no_green u hu v hv)
  · intro v hv
    exact Nat.le_trans (T.degree_bound v (List.mem_append_right _ hv)) (by decide)

/-- With the special form excluded, only the regular 7+10 core remains. -/
theorem stable17_regular_core (colour : EdgeColouring 41) (hsym : ∀ u v, colour u v = colour v u)
    (havoid : ¬ MonochromaticC11 colour) (red : Fin 3) (stable : Fin 17 → Fin 41)
    (hinj : Function.Injective stable)
    (hind : ∀ i j, ¬ (colourGraph colour hsym red).Adj (stable i) (stable j)) :
    ∃ C : BlueCliquePair colour red 7 10, Nonempty (GreenStarCut C) := by
  rcases stable17_core colour hsym havoid red stable hinj hind with h | ⟨_, ⟨S⟩⟩
  · exact h
  · exact False.elim (exclude_special17_core S havoid)

end RamseyC11
end

section
namespace RamseyC11

open RamseyC9

private def group16_degree (masks : List Nat) (j : Nat) : Nat :=
  masks.countP (fun m => m.testBit j)

private def group16_agrees (masks : List Nat) (j k : Nat) : Bool :=
  masks.all (fun m => m.testBit j == m.testBit k)

private def group16_contained (masks : List Nat) (j k : Nat) : Bool :=
  masks.all (fun m => !m.testBit j || m.testBit k)

private def quadCheck (m : List Nat) : Bool :=
  if 4 ≤ group16_degree m 0 ∧ 4 ≤ group16_degree m 1 ∧ 4 ≤ group16_degree m 2 ∧ 2 ≤ group16_degree m 3 then
    (group16_degree m 0 == 4 && group16_agrees m 0 1 && group16_agrees m 0 2 && group16_contained m 3 0) ||
      attachmentCycle11Checked 7 m
  else true

-- The minimum column fixes one of the sixteen batches.
private def quadBatch (first : Nat) : Bool :=
  (sortedMasks 16 6 first).all (fun tail => quadCheck (first :: tail))

section
set_option Elab.async false
set_option maxRecDepth 32000
set_option maxHeartbeats 0

private theorem quadPrefix0_0 :
    attachmentPrefix quadCheck 0 0 = true := by decide +kernel
private theorem quadPrefix0_1 :
    attachmentPrefix quadCheck 0 1 = true := by decide +kernel
private theorem quadPrefix0_2 :
    attachmentPrefix quadCheck 0 2 = true := by decide +kernel
private theorem quadPrefix0_3 :
    attachmentPrefix quadCheck 0 3 = true := by decide +kernel
private theorem quadPrefix0_4 :
    attachmentPrefix quadCheck 0 4 = true := by decide +kernel
private theorem quadPrefix0_5 :
    attachmentPrefix quadCheck 0 5 = true := by decide +kernel
private theorem quadPrefix0_6 :
    attachmentPrefix quadCheck 0 6 = true := by decide +kernel
private theorem quadPrefix0_7 :
    attachmentPrefix quadCheck 0 7 = true := by decide +kernel
private theorem quadPrefix0_8 :
    attachmentPrefix quadCheck 0 8 = true := by decide +kernel
private theorem quadPrefix0_9 :
    attachmentPrefix quadCheck 0 9 = true := by decide +kernel
private theorem quadPrefix0_10 :
    attachmentPrefix quadCheck 0 10 = true := by decide +kernel
private theorem quadPrefix0_11 :
    attachmentPrefix quadCheck 0 11 = true := by decide +kernel
private theorem quadPrefix0_12 :
    attachmentPrefix quadCheck 0 12 = true := by decide +kernel
private theorem quadPrefix0_13 :
    attachmentPrefix quadCheck 0 13 = true := by decide +kernel
private theorem quadPrefix0_14 :
    attachmentPrefix quadCheck 0 14 = true := by decide +kernel
private theorem quadPrefix0_15 :
    attachmentPrefix quadCheck 0 15 = true := by decide +kernel

private theorem quadFirst0 : quadBatch 0 = true := by
  apply complete_attachment_prefixes quadCheck 0
  intro second lo
  have cases : second.val = 0 ∨ second.val = 1 ∨ second.val = 2 ∨ second.val = 3 ∨ second.val = 4 ∨ second.val = 5 ∨ second.val = 6 ∨ second.val = 7 ∨ second.val = 8 ∨ second.val = 9 ∨ second.val = 10 ∨ second.val = 11 ∨ second.val = 12 ∨ second.val = 13 ∨ second.val = 14 ∨ second.val = 15 := by omega
  rcases cases with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
  · rw [h]
    exact quadPrefix0_0
  · rw [h]
    exact quadPrefix0_1
  · rw [h]
    exact quadPrefix0_2
  · rw [h]
    exact quadPrefix0_3
  · rw [h]
    exact quadPrefix0_4
  · rw [h]
    exact quadPrefix0_5
  · rw [h]
    exact quadPrefix0_6
  · rw [h]
    exact quadPrefix0_7
  · rw [h]
    exact quadPrefix0_8
  · rw [h]
    exact quadPrefix0_9
  · rw [h]
    exact quadPrefix0_10
  · rw [h]
    exact quadPrefix0_11
  · rw [h]
    exact quadPrefix0_12
  · rw [h]
    exact quadPrefix0_13
  · rw [h]
    exact quadPrefix0_14
  · rw [h]
    exact quadPrefix0_15

private theorem quadPrefix1_1 :
    attachmentPrefix quadCheck 1 1 = true := by decide +kernel
private theorem quadPrefix1_2 :
    attachmentPrefix quadCheck 1 2 = true := by decide +kernel
private theorem quadPrefix1_3 :
    attachmentPrefix quadCheck 1 3 = true := by decide +kernel
private theorem quadPrefix1_4 :
    attachmentPrefix quadCheck 1 4 = true := by decide +kernel
private theorem quadPrefix1_5 :
    attachmentPrefix quadCheck 1 5 = true := by decide +kernel
private theorem quadPrefix1_6 :
    attachmentPrefix quadCheck 1 6 = true := by decide +kernel
private theorem quadPrefix1_7 :
    attachmentPrefix quadCheck 1 7 = true := by decide +kernel
private theorem quadPrefix1_8 :
    attachmentPrefix quadCheck 1 8 = true := by decide +kernel
private theorem quadPrefix1_9 :
    attachmentPrefix quadCheck 1 9 = true := by decide +kernel
private theorem quadPrefix1_10 :
    attachmentPrefix quadCheck 1 10 = true := by decide +kernel
private theorem quadPrefix1_11 :
    attachmentPrefix quadCheck 1 11 = true := by decide +kernel
private theorem quadPrefix1_12 :
    attachmentPrefix quadCheck 1 12 = true := by decide +kernel
private theorem quadPrefix1_13 :
    attachmentPrefix quadCheck 1 13 = true := by decide +kernel
private theorem quadPrefix1_14 :
    attachmentPrefix quadCheck 1 14 = true := by decide +kernel
private theorem quadPrefix1_15 :
    attachmentPrefix quadCheck 1 15 = true := by decide +kernel

private theorem quadFirst1 : quadBatch 1 = true := by
  apply complete_attachment_prefixes quadCheck 1
  intro second lo
  have cases : second.val = 1 ∨ second.val = 2 ∨ second.val = 3 ∨ second.val = 4 ∨ second.val = 5 ∨ second.val = 6 ∨ second.val = 7 ∨ second.val = 8 ∨ second.val = 9 ∨ second.val = 10 ∨ second.val = 11 ∨ second.val = 12 ∨ second.val = 13 ∨ second.val = 14 ∨ second.val = 15 := by omega
  rcases cases with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
  · rw [h]
    exact quadPrefix1_1
  · rw [h]
    exact quadPrefix1_2
  · rw [h]
    exact quadPrefix1_3
  · rw [h]
    exact quadPrefix1_4
  · rw [h]
    exact quadPrefix1_5
  · rw [h]
    exact quadPrefix1_6
  · rw [h]
    exact quadPrefix1_7
  · rw [h]
    exact quadPrefix1_8
  · rw [h]
    exact quadPrefix1_9
  · rw [h]
    exact quadPrefix1_10
  · rw [h]
    exact quadPrefix1_11
  · rw [h]
    exact quadPrefix1_12
  · rw [h]
    exact quadPrefix1_13
  · rw [h]
    exact quadPrefix1_14
  · rw [h]
    exact quadPrefix1_15

private theorem quadPrefix2_2 :
    attachmentPrefix quadCheck 2 2 = true := by decide +kernel
private theorem quadPrefix2_3 :
    attachmentPrefix quadCheck 2 3 = true := by decide +kernel
private theorem quadPrefix2_4 :
    attachmentPrefix quadCheck 2 4 = true := by decide +kernel
private theorem quadPrefix2_5 :
    attachmentPrefix quadCheck 2 5 = true := by decide +kernel
private theorem quadPrefix2_6 :
    attachmentPrefix quadCheck 2 6 = true := by decide +kernel
private theorem quadPrefix2_7 :
    attachmentPrefix quadCheck 2 7 = true := by decide +kernel
private theorem quadPrefix2_8 :
    attachmentPrefix quadCheck 2 8 = true := by decide +kernel
private theorem quadPrefix2_9 :
    attachmentPrefix quadCheck 2 9 = true := by decide +kernel
private theorem quadPrefix2_10 :
    attachmentPrefix quadCheck 2 10 = true := by decide +kernel
private theorem quadPrefix2_11 :
    attachmentPrefix quadCheck 2 11 = true := by decide +kernel
private theorem quadPrefix2_12 :
    attachmentPrefix quadCheck 2 12 = true := by decide +kernel
private theorem quadPrefix2_13 :
    attachmentPrefix quadCheck 2 13 = true := by decide +kernel
private theorem quadPrefix2_14 :
    attachmentPrefix quadCheck 2 14 = true := by decide +kernel
private theorem quadPrefix2_15 :
    attachmentPrefix quadCheck 2 15 = true := by decide +kernel

private theorem quadFirst2 : quadBatch 2 = true := by
  apply complete_attachment_prefixes quadCheck 2
  intro second lo
  have cases : second.val = 2 ∨ second.val = 3 ∨ second.val = 4 ∨ second.val = 5 ∨ second.val = 6 ∨ second.val = 7 ∨ second.val = 8 ∨ second.val = 9 ∨ second.val = 10 ∨ second.val = 11 ∨ second.val = 12 ∨ second.val = 13 ∨ second.val = 14 ∨ second.val = 15 := by omega
  rcases cases with h | h | h | h | h | h | h | h | h | h | h | h | h | h
  · rw [h]
    exact quadPrefix2_2
  · rw [h]
    exact quadPrefix2_3
  · rw [h]
    exact quadPrefix2_4
  · rw [h]
    exact quadPrefix2_5
  · rw [h]
    exact quadPrefix2_6
  · rw [h]
    exact quadPrefix2_7
  · rw [h]
    exact quadPrefix2_8
  · rw [h]
    exact quadPrefix2_9
  · rw [h]
    exact quadPrefix2_10
  · rw [h]
    exact quadPrefix2_11
  · rw [h]
    exact quadPrefix2_12
  · rw [h]
    exact quadPrefix2_13
  · rw [h]
    exact quadPrefix2_14
  · rw [h]
    exact quadPrefix2_15

private theorem quadPrefix3_3 :
    attachmentPrefix quadCheck 3 3 = true := by decide +kernel
private theorem quadPrefix3_4 :
    attachmentPrefix quadCheck 3 4 = true := by decide +kernel
private theorem quadPrefix3_5 :
    attachmentPrefix quadCheck 3 5 = true := by decide +kernel
private theorem quadPrefix3_6 :
    attachmentPrefix quadCheck 3 6 = true := by decide +kernel
private theorem quadPrefix3_7 :
    attachmentPrefix quadCheck 3 7 = true := by decide +kernel
private theorem quadPrefix3_8 :
    attachmentPrefix quadCheck 3 8 = true := by decide +kernel
private theorem quadPrefix3_9 :
    attachmentPrefix quadCheck 3 9 = true := by decide +kernel
private theorem quadPrefix3_10 :
    attachmentPrefix quadCheck 3 10 = true := by decide +kernel
private theorem quadPrefix3_11 :
    attachmentPrefix quadCheck 3 11 = true := by decide +kernel
private theorem quadPrefix3_12 :
    attachmentPrefix quadCheck 3 12 = true := by decide +kernel
private theorem quadPrefix3_13 :
    attachmentPrefix quadCheck 3 13 = true := by decide +kernel
private theorem quadPrefix3_14 :
    attachmentPrefix quadCheck 3 14 = true := by decide +kernel
private theorem quadPrefix3_15 :
    attachmentPrefix quadCheck 3 15 = true := by decide +kernel

private theorem quadFirst3 : quadBatch 3 = true := by
  apply complete_attachment_prefixes quadCheck 3
  intro second lo
  have cases : second.val = 3 ∨ second.val = 4 ∨ second.val = 5 ∨ second.val = 6 ∨ second.val = 7 ∨ second.val = 8 ∨ second.val = 9 ∨ second.val = 10 ∨ second.val = 11 ∨ second.val = 12 ∨ second.val = 13 ∨ second.val = 14 ∨ second.val = 15 := by omega
  rcases cases with h | h | h | h | h | h | h | h | h | h | h | h | h
  · rw [h]
    exact quadPrefix3_3
  · rw [h]
    exact quadPrefix3_4
  · rw [h]
    exact quadPrefix3_5
  · rw [h]
    exact quadPrefix3_6
  · rw [h]
    exact quadPrefix3_7
  · rw [h]
    exact quadPrefix3_8
  · rw [h]
    exact quadPrefix3_9
  · rw [h]
    exact quadPrefix3_10
  · rw [h]
    exact quadPrefix3_11
  · rw [h]
    exact quadPrefix3_12
  · rw [h]
    exact quadPrefix3_13
  · rw [h]
    exact quadPrefix3_14
  · rw [h]
    exact quadPrefix3_15

private theorem quadPrefix4_4 :
    attachmentPrefix quadCheck 4 4 = true := by decide +kernel
private theorem quadPrefix4_5 :
    attachmentPrefix quadCheck 4 5 = true := by decide +kernel
private theorem quadPrefix4_6 :
    attachmentPrefix quadCheck 4 6 = true := by decide +kernel
private theorem quadPrefix4_7 :
    attachmentPrefix quadCheck 4 7 = true := by decide +kernel
private theorem quadPrefix4_8 :
    attachmentPrefix quadCheck 4 8 = true := by decide +kernel
private theorem quadPrefix4_9 :
    attachmentPrefix quadCheck 4 9 = true := by decide +kernel
private theorem quadPrefix4_10 :
    attachmentPrefix quadCheck 4 10 = true := by decide +kernel
private theorem quadPrefix4_11 :
    attachmentPrefix quadCheck 4 11 = true := by decide +kernel
private theorem quadPrefix4_12 :
    attachmentPrefix quadCheck 4 12 = true := by decide +kernel
private theorem quadPrefix4_13 :
    attachmentPrefix quadCheck 4 13 = true := by decide +kernel
private theorem quadPrefix4_14 :
    attachmentPrefix quadCheck 4 14 = true := by decide +kernel
private theorem quadPrefix4_15 :
    attachmentPrefix quadCheck 4 15 = true := by decide +kernel

private theorem quadFirst4 : quadBatch 4 = true := by
  apply complete_attachment_prefixes quadCheck 4
  intro second lo
  have cases : second.val = 4 ∨ second.val = 5 ∨ second.val = 6 ∨ second.val = 7 ∨ second.val = 8 ∨ second.val = 9 ∨ second.val = 10 ∨ second.val = 11 ∨ second.val = 12 ∨ second.val = 13 ∨ second.val = 14 ∨ second.val = 15 := by omega
  rcases cases with h | h | h | h | h | h | h | h | h | h | h | h
  · rw [h]
    exact quadPrefix4_4
  · rw [h]
    exact quadPrefix4_5
  · rw [h]
    exact quadPrefix4_6
  · rw [h]
    exact quadPrefix4_7
  · rw [h]
    exact quadPrefix4_8
  · rw [h]
    exact quadPrefix4_9
  · rw [h]
    exact quadPrefix4_10
  · rw [h]
    exact quadPrefix4_11
  · rw [h]
    exact quadPrefix4_12
  · rw [h]
    exact quadPrefix4_13
  · rw [h]
    exact quadPrefix4_14
  · rw [h]
    exact quadPrefix4_15

private theorem quadPrefix5_5 :
    attachmentPrefix quadCheck 5 5 = true := by decide +kernel
private theorem quadPrefix5_6 :
    attachmentPrefix quadCheck 5 6 = true := by decide +kernel
private theorem quadPrefix5_7 :
    attachmentPrefix quadCheck 5 7 = true := by decide +kernel
private theorem quadPrefix5_8 :
    attachmentPrefix quadCheck 5 8 = true := by decide +kernel
private theorem quadPrefix5_9 :
    attachmentPrefix quadCheck 5 9 = true := by decide +kernel
private theorem quadPrefix5_10 :
    attachmentPrefix quadCheck 5 10 = true := by decide +kernel
private theorem quadPrefix5_11 :
    attachmentPrefix quadCheck 5 11 = true := by decide +kernel
private theorem quadPrefix5_12 :
    attachmentPrefix quadCheck 5 12 = true := by decide +kernel
private theorem quadPrefix5_13 :
    attachmentPrefix quadCheck 5 13 = true := by decide +kernel
private theorem quadPrefix5_14 :
    attachmentPrefix quadCheck 5 14 = true := by decide +kernel
private theorem quadPrefix5_15 :
    attachmentPrefix quadCheck 5 15 = true := by decide +kernel

private theorem quadFirst5 : quadBatch 5 = true := by
  apply complete_attachment_prefixes quadCheck 5
  intro second lo
  have cases : second.val = 5 ∨ second.val = 6 ∨ second.val = 7 ∨ second.val = 8 ∨ second.val = 9 ∨ second.val = 10 ∨ second.val = 11 ∨ second.val = 12 ∨ second.val = 13 ∨ second.val = 14 ∨ second.val = 15 := by omega
  rcases cases with h | h | h | h | h | h | h | h | h | h | h
  · rw [h]
    exact quadPrefix5_5
  · rw [h]
    exact quadPrefix5_6
  · rw [h]
    exact quadPrefix5_7
  · rw [h]
    exact quadPrefix5_8
  · rw [h]
    exact quadPrefix5_9
  · rw [h]
    exact quadPrefix5_10
  · rw [h]
    exact quadPrefix5_11
  · rw [h]
    exact quadPrefix5_12
  · rw [h]
    exact quadPrefix5_13
  · rw [h]
    exact quadPrefix5_14
  · rw [h]
    exact quadPrefix5_15

private theorem quadPrefix6_6 :
    attachmentPrefix quadCheck 6 6 = true := by decide +kernel
private theorem quadPrefix6_7 :
    attachmentPrefix quadCheck 6 7 = true := by decide +kernel
private theorem quadPrefix6_8 :
    attachmentPrefix quadCheck 6 8 = true := by decide +kernel
private theorem quadPrefix6_9 :
    attachmentPrefix quadCheck 6 9 = true := by decide +kernel
private theorem quadPrefix6_10 :
    attachmentPrefix quadCheck 6 10 = true := by decide +kernel
private theorem quadPrefix6_11 :
    attachmentPrefix quadCheck 6 11 = true := by decide +kernel
private theorem quadPrefix6_12 :
    attachmentPrefix quadCheck 6 12 = true := by decide +kernel
private theorem quadPrefix6_13 :
    attachmentPrefix quadCheck 6 13 = true := by decide +kernel
private theorem quadPrefix6_14 :
    attachmentPrefix quadCheck 6 14 = true := by decide +kernel
private theorem quadPrefix6_15 :
    attachmentPrefix quadCheck 6 15 = true := by decide +kernel

private theorem quadFirst6 : quadBatch 6 = true := by
  apply complete_attachment_prefixes quadCheck 6
  intro second lo
  have cases : second.val = 6 ∨ second.val = 7 ∨ second.val = 8 ∨ second.val = 9 ∨ second.val = 10 ∨ second.val = 11 ∨ second.val = 12 ∨ second.val = 13 ∨ second.val = 14 ∨ second.val = 15 := by omega
  rcases cases with h | h | h | h | h | h | h | h | h | h
  · rw [h]
    exact quadPrefix6_6
  · rw [h]
    exact quadPrefix6_7
  · rw [h]
    exact quadPrefix6_8
  · rw [h]
    exact quadPrefix6_9
  · rw [h]
    exact quadPrefix6_10
  · rw [h]
    exact quadPrefix6_11
  · rw [h]
    exact quadPrefix6_12
  · rw [h]
    exact quadPrefix6_13
  · rw [h]
    exact quadPrefix6_14
  · rw [h]
    exact quadPrefix6_15

private theorem quadPrefix7_7 :
    attachmentPrefix quadCheck 7 7 = true := by decide +kernel
private theorem quadPrefix7_8 :
    attachmentPrefix quadCheck 7 8 = true := by decide +kernel
private theorem quadPrefix7_9 :
    attachmentPrefix quadCheck 7 9 = true := by decide +kernel
private theorem quadPrefix7_10 :
    attachmentPrefix quadCheck 7 10 = true := by decide +kernel
private theorem quadPrefix7_11 :
    attachmentPrefix quadCheck 7 11 = true := by decide +kernel
private theorem quadPrefix7_12 :
    attachmentPrefix quadCheck 7 12 = true := by decide +kernel
private theorem quadPrefix7_13 :
    attachmentPrefix quadCheck 7 13 = true := by decide +kernel
private theorem quadPrefix7_14 :
    attachmentPrefix quadCheck 7 14 = true := by decide +kernel
private theorem quadPrefix7_15 :
    attachmentPrefix quadCheck 7 15 = true := by decide +kernel

private theorem quadFirst7 : quadBatch 7 = true := by
  apply complete_attachment_prefixes quadCheck 7
  intro second lo
  have cases : second.val = 7 ∨ second.val = 8 ∨ second.val = 9 ∨ second.val = 10 ∨ second.val = 11 ∨ second.val = 12 ∨ second.val = 13 ∨ second.val = 14 ∨ second.val = 15 := by omega
  rcases cases with h | h | h | h | h | h | h | h | h
  · rw [h]
    exact quadPrefix7_7
  · rw [h]
    exact quadPrefix7_8
  · rw [h]
    exact quadPrefix7_9
  · rw [h]
    exact quadPrefix7_10
  · rw [h]
    exact quadPrefix7_11
  · rw [h]
    exact quadPrefix7_12
  · rw [h]
    exact quadPrefix7_13
  · rw [h]
    exact quadPrefix7_14
  · rw [h]
    exact quadPrefix7_15

private theorem quadPrefix8_8 :
    attachmentPrefix quadCheck 8 8 = true := by decide +kernel
private theorem quadPrefix8_9 :
    attachmentPrefix quadCheck 8 9 = true := by decide +kernel
private theorem quadPrefix8_10 :
    attachmentPrefix quadCheck 8 10 = true := by decide +kernel
private theorem quadPrefix8_11 :
    attachmentPrefix quadCheck 8 11 = true := by decide +kernel
private theorem quadPrefix8_12 :
    attachmentPrefix quadCheck 8 12 = true := by decide +kernel
private theorem quadPrefix8_13 :
    attachmentPrefix quadCheck 8 13 = true := by decide +kernel
private theorem quadPrefix8_14 :
    attachmentPrefix quadCheck 8 14 = true := by decide +kernel
private theorem quadPrefix8_15 :
    attachmentPrefix quadCheck 8 15 = true := by decide +kernel

private theorem quadFirst8 : quadBatch 8 = true := by
  apply complete_attachment_prefixes quadCheck 8
  intro second lo
  have cases : second.val = 8 ∨ second.val = 9 ∨ second.val = 10 ∨ second.val = 11 ∨ second.val = 12 ∨ second.val = 13 ∨ second.val = 14 ∨ second.val = 15 := by omega
  rcases cases with h | h | h | h | h | h | h | h
  · rw [h]
    exact quadPrefix8_8
  · rw [h]
    exact quadPrefix8_9
  · rw [h]
    exact quadPrefix8_10
  · rw [h]
    exact quadPrefix8_11
  · rw [h]
    exact quadPrefix8_12
  · rw [h]
    exact quadPrefix8_13
  · rw [h]
    exact quadPrefix8_14
  · rw [h]
    exact quadPrefix8_15

private theorem quadPrefix9_9 :
    attachmentPrefix quadCheck 9 9 = true := by decide +kernel
private theorem quadPrefix9_10 :
    attachmentPrefix quadCheck 9 10 = true := by decide +kernel
private theorem quadPrefix9_11 :
    attachmentPrefix quadCheck 9 11 = true := by decide +kernel
private theorem quadPrefix9_12 :
    attachmentPrefix quadCheck 9 12 = true := by decide +kernel
private theorem quadPrefix9_13 :
    attachmentPrefix quadCheck 9 13 = true := by decide +kernel
private theorem quadPrefix9_14 :
    attachmentPrefix quadCheck 9 14 = true := by decide +kernel
private theorem quadPrefix9_15 :
    attachmentPrefix quadCheck 9 15 = true := by decide +kernel

private theorem quadFirst9 : quadBatch 9 = true := by
  apply complete_attachment_prefixes quadCheck 9
  intro second lo
  have cases : second.val = 9 ∨ second.val = 10 ∨ second.val = 11 ∨ second.val = 12 ∨ second.val = 13 ∨ second.val = 14 ∨ second.val = 15 := by omega
  rcases cases with h | h | h | h | h | h | h
  · rw [h]
    exact quadPrefix9_9
  · rw [h]
    exact quadPrefix9_10
  · rw [h]
    exact quadPrefix9_11
  · rw [h]
    exact quadPrefix9_12
  · rw [h]
    exact quadPrefix9_13
  · rw [h]
    exact quadPrefix9_14
  · rw [h]
    exact quadPrefix9_15

private theorem quadPrefix10_10 :
    attachmentPrefix quadCheck 10 10 = true := by decide +kernel
private theorem quadPrefix10_11 :
    attachmentPrefix quadCheck 10 11 = true := by decide +kernel
private theorem quadPrefix10_12 :
    attachmentPrefix quadCheck 10 12 = true := by decide +kernel
private theorem quadPrefix10_13 :
    attachmentPrefix quadCheck 10 13 = true := by decide +kernel
private theorem quadPrefix10_14 :
    attachmentPrefix quadCheck 10 14 = true := by decide +kernel
private theorem quadPrefix10_15 :
    attachmentPrefix quadCheck 10 15 = true := by decide +kernel

private theorem quadFirst10 : quadBatch 10 = true := by
  apply complete_attachment_prefixes quadCheck 10
  intro second lo
  have cases : second.val = 10 ∨ second.val = 11 ∨ second.val = 12 ∨ second.val = 13 ∨ second.val = 14 ∨ second.val = 15 := by omega
  rcases cases with h | h | h | h | h | h
  · rw [h]
    exact quadPrefix10_10
  · rw [h]
    exact quadPrefix10_11
  · rw [h]
    exact quadPrefix10_12
  · rw [h]
    exact quadPrefix10_13
  · rw [h]
    exact quadPrefix10_14
  · rw [h]
    exact quadPrefix10_15

private theorem quadPrefix11_11 :
    attachmentPrefix quadCheck 11 11 = true := by decide +kernel
private theorem quadPrefix11_12 :
    attachmentPrefix quadCheck 11 12 = true := by decide +kernel
private theorem quadPrefix11_13 :
    attachmentPrefix quadCheck 11 13 = true := by decide +kernel
private theorem quadPrefix11_14 :
    attachmentPrefix quadCheck 11 14 = true := by decide +kernel
private theorem quadPrefix11_15 :
    attachmentPrefix quadCheck 11 15 = true := by decide +kernel

private theorem quadFirst11 : quadBatch 11 = true := by
  apply complete_attachment_prefixes quadCheck 11
  intro second lo
  have cases : second.val = 11 ∨ second.val = 12 ∨ second.val = 13 ∨ second.val = 14 ∨ second.val = 15 := by omega
  rcases cases with h | h | h | h | h
  · rw [h]
    exact quadPrefix11_11
  · rw [h]
    exact quadPrefix11_12
  · rw [h]
    exact quadPrefix11_13
  · rw [h]
    exact quadPrefix11_14
  · rw [h]
    exact quadPrefix11_15

private theorem quadPrefix12_12 :
    attachmentPrefix quadCheck 12 12 = true := by decide +kernel
private theorem quadPrefix12_13 :
    attachmentPrefix quadCheck 12 13 = true := by decide +kernel
private theorem quadPrefix12_14 :
    attachmentPrefix quadCheck 12 14 = true := by decide +kernel
private theorem quadPrefix12_15 :
    attachmentPrefix quadCheck 12 15 = true := by decide +kernel

private theorem quadFirst12 : quadBatch 12 = true := by
  apply complete_attachment_prefixes quadCheck 12
  intro second lo
  have cases : second.val = 12 ∨ second.val = 13 ∨ second.val = 14 ∨ second.val = 15 := by omega
  rcases cases with h | h | h | h
  · rw [h]
    exact quadPrefix12_12
  · rw [h]
    exact quadPrefix12_13
  · rw [h]
    exact quadPrefix12_14
  · rw [h]
    exact quadPrefix12_15

private theorem quadPrefix13_13 :
    attachmentPrefix quadCheck 13 13 = true := by decide +kernel
private theorem quadPrefix13_14 :
    attachmentPrefix quadCheck 13 14 = true := by decide +kernel
private theorem quadPrefix13_15 :
    attachmentPrefix quadCheck 13 15 = true := by decide +kernel

private theorem quadFirst13 : quadBatch 13 = true := by
  apply complete_attachment_prefixes quadCheck 13
  intro second lo
  have cases : second.val = 13 ∨ second.val = 14 ∨ second.val = 15 := by omega
  rcases cases with h | h | h
  · rw [h]
    exact quadPrefix13_13
  · rw [h]
    exact quadPrefix13_14
  · rw [h]
    exact quadPrefix13_15

private theorem quadPrefix14_14 :
    attachmentPrefix quadCheck 14 14 = true := by decide +kernel
private theorem quadPrefix14_15 :
    attachmentPrefix quadCheck 14 15 = true := by decide +kernel

private theorem quadFirst14 : quadBatch 14 = true := by
  apply complete_attachment_prefixes quadCheck 14
  intro second lo
  have cases : second.val = 14 ∨ second.val = 15 := by omega
  rcases cases with h | h
  · rw [h]
    exact quadPrefix14_14
  · rw [h]
    exact quadPrefix14_15

private theorem quadPrefix15_15 :
    attachmentPrefix quadCheck 15 15 = true := by decide +kernel

private theorem quadFirst15 : quadBatch 15 = true := by
  apply complete_attachment_prefixes quadCheck 15
  intro second lo
  have cases : second.val = 15 := by omega
  · rw [cases]
    exact quadPrefix15_15

private theorem quadBatches (first : Fin 16) : quadBatch first.val = true := by
  have cases : ∀ i : Fin 16, i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨
    i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11 ∨ i = 12 ∨ i = 13 ∨ i = 14 ∨ i = 15 := by decide
  rcases cases first with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact quadFirst0
  · exact quadFirst1
  · exact quadFirst2
  · exact quadFirst3
  · exact quadFirst4
  · exact quadFirst5
  · exact quadFirst6
  · exact quadFirst7
  · exact quadFirst8
  · exact quadFirst9
  · exact quadFirst10
  · exact quadFirst11
  · exact quadFirst12
  · exact quadFirst13
  · exact quadFirst14
  · exact quadFirst15

end

private theorem quadCheck_of_sorted {m : List Nat} (len : m.length = 7)
    (sorted : m.Pairwise (· ≤ ·)) (bounded : ∀ x ∈ m, x < 16) : quadCheck m = true := by
  cases m with
  | nil => simp at len
  | cons first tail =>
    have h := List.pairwise_cons.mp sorted
    have bound (x) (hx : x ∈ tail) := And.intro (h.1 x hx) (bounded x (List.mem_cons_of_mem _ hx))
    have htail := mem_sortedMasks tail first 16 h.2 bound
    have n : tail.length = 6 := by simpa using Nat.succ.inj len
    rw [n] at htail
    exact List.all_eq_true.mp (quadBatches ⟨first,bounded first (by simp)⟩) tail htail

/-- Three attachments of size at least four and a fourth multiple
attachment either give four blue insertions or share a four-site set. -/
theorem regular_four_attachments {G : Graph n} (hG : ¬ ContainsC11 G)
    (A : Fin 7 → Fin n) (hA : Function.Injective A)
    (clique : ∀ i j, i ≠ j → G.Adj (A i) (A j))
    (q u v w : Fin n)
    (huv : u ≠ v) (huw : u ≠ w) (hvw : v ≠ w)
    (hqu : q ≠ u) (hqv : q ≠ v) (hqw : q ≠ w)
    (hq : ∀ i, q ≠ A i) (hu : ∀ i, u ≠ A i) (hv : ∀ i, v ≠ A i) (hw : ∀ i, w ≠ A i)
    (du : 4 ≤ G.neighbourCountOn A u) (dv : 4 ≤ G.neighbourCountOn A v)
    (dw : 4 ≤ G.neighbourCountOn A w) (dq : 2 ≤ G.neighbourCountOn A q) :
    G.neighbourCountOn A u = 4 ∧
      (∀ i, G.Adj u (A i) ↔ G.Adj v (A i)) ∧
      (∀ i, G.Adj u (A i) ↔ G.Adj w (A i)) ∧
      (∀ i, G.Adj q (A i) → G.Adj u (A i)) := by
  classical
  let xs := [u,v,w,q]
  let f : Fin 4 → Fin n := inList xs
  have nd : xs.Nodup := by simp [xs,huv,huw,hvw,Ne.symm hqu,Ne.symm hqv,Ne.symm hqw]
  let flags (i : Fin 7) (j : Fin 4) := G.neighbourProfile A (f j) i
  obtain ⟨m, len, sorted, bounded, count, prop, no⟩ :=
    sorted_attachment_profiles hG A f (by decide) hA (inList_injective xs nd) (fun i j he => by
      have hj := inList_mem xs j
      change f j ∈ xs at hj
      rw [← he] at hj
      rcases (show A i = u ∨ A i = v ∨ A i = w ∨ A i = q by simpa [xs] using hj) with h | h | h | h
      · exact hu i h.symm
      · exact hv i h.symm
      · exact hw i h.symm
      · exact hq i h.symm) clique flags (fun i j he => by simpa [flags, Graph.neighbourProfile] using he)
  have c₀ : group16_degree m 0 = G.neighbourCountOn A u := by
    rw [Graph.neighbourCountOn_eq_countP]
    exact count (fun x => x 0)
  have c₁ : group16_degree m 1 = G.neighbourCountOn A v := by
    rw [Graph.neighbourCountOn_eq_countP]
    exact count (fun x => x 1)
  have c₂ : group16_degree m 2 = G.neighbourCountOn A w := by
    rw [Graph.neighbourCountOn_eq_countP]
    exact count (fun x => x 2)
  have c₃ : group16_degree m 3 = G.neighbourCountOn A q := by
    rw [Graph.neighbourCountOn_eq_countP]
    exact count (fun x => x 3)
  have h := quadCheck_of_sorted len sorted bounded
  have hdeg : 4 ≤ group16_degree m 0 ∧ 4 ≤ group16_degree m 1 ∧ 4 ≤ group16_degree m 2 ∧ 2 ≤ group16_degree m 3 := by omega
  simp only [quadCheck, ite_eq_left hdeg, Bool.or_eq_true_iff, Bool.and_eq_true_iff] at h
  obtain ⟨⟨⟨sz,e₁⟩, e₂⟩, e₃⟩ := h.resolve_right no
  have same (j : Fin 4) (e : group16_agrees m 0 j.val = true) (i : Fin 7) :
      G.Adj u (A i) ↔ G.Adj (f j) (A i) := by
    have z := prop (fun k => k 0 = k j)
      (fun a ha => beq_iff_eq.mp (List.all_eq_true.mp e a ha)) i
    change G.neighbourProfile A u i = G.neighbourProfile A (f j) i at z
    simpa [Graph.neighbourProfile] using Iff.of_eq (congrArg (· = true) z)
  refine ⟨c₀.symm.trans (beq_iff_eq.mp sz), same 1 e₁, same 2 e₂, fun i hi => ?_⟩
  have e := prop (fun k => (!k 3 || k 0) = true) (fun a ha => List.all_eq_true.mp e₃ a ha) i
  change (!G.neighbourProfile A q i || G.neighbourProfile A u i) = true at e
  simpa [Graph.neighbourProfile,hi] using e

/-- The first three anchors have the same four-element support.
The fourth has at least two neighbours there. Every multiple attachment
among the 24 exterior vertices lies in that support. -/
structure RegularCommonFour {colour : EdgeColouring 41} {red : Fin 3}
    {C : BlueCliquePair colour red 7 10} {hsym : ∀ u v, colour u v = colour v u}
    (E : Stable17Exterior C hsym) where
  anchor : Fin 4 → Fin 41
  inj : Function.Injective anchor
  mem : ∀ j, anchor j ∈ E.P ++ E.W
  size : (colourGraph colour hsym C.blue).neighbourCountOn C.left (anchor 0) = 4
  agrees : ∀ (j : Fin 3) i, (colourGraph colour hsym C.blue).Adj (anchor j.castSucc) (C.left i) ↔
    (colourGraph colour hsym C.blue).Adj (anchor 0) (C.left i)
  fourth : 2 ≤ (colourGraph colour hsym C.blue).neighbourCountOn C.left (anchor 3)
  support : ∀ v ∈ E.P ++ E.W,
    2 ≤ (colourGraph colour hsym C.blue).neighbourCountOn C.left v →
    ∀ i, (colourGraph colour hsym C.blue).Adj v (C.left i) →
      (colourGraph colour hsym C.blue).Adj (anchor 0) (C.left i)

theorem regular_common_four_from_three {colour : EdgeColouring 41} {red : Fin 3}
    {C : BlueCliquePair colour red 7 10} {hsym : ∀ u v, colour u v = colour v u}
    (E : Stable17Exterior C hsym) (havoid : ¬ MonochromaticC11 colour)
    (three : 3 ≤ (E.P ++ E.W).countP (fun v => decide
      (4 ≤ (colourGraph colour hsym C.blue).neighbourCountOn C.left v)))
    (four : 4 ≤ (E.P ++ E.W).countP (fun v => decide
      (3 ≤ (colourGraph colour hsym C.blue).neighbourCountOn C.left v))) :
    Nonempty (RegularCommonFour E) := by
  classical
  let G := colourGraph colour hsym C.blue
  have no : ¬ ContainsC11 G :=
    fun h => havoid ((monochromatic_iff_colour_graph colour hsym).mpr ⟨C.blue,h⟩)
  let L := (E.P ++ E.W).filter fun v => decide (4 ≤ G.neighbourCountOn C.left v)
  let M := (E.P ++ E.W).filter fun v => decide (3 ≤ G.neighbourCountOn C.left v)
  have lenL : 3 ≤ L.length := by simpa only [L, ← List.countP_eq_length_filter] using three
  have lenM : 4 ≤ M.length := by simpa only [M, ← List.countP_eq_length_filter] using four
  have nd : (E.P ++ E.W).Nodup :=
    List.nodup_append.mpr ⟨E.P_nodup,E.W_nodup,fun x hx y hy e => E.separate x hx (e ▸ hy)⟩
  let f : Fin 3 → Fin 41 := inList L ∘ Fin.castLE lenL
  have fi : Function.Injective f := (inList_injective L (List.Pairwise.filter _ nd)).comp
    (fun _ _ h => Fin.ext (congrArg (fun i : Fin L.length => i.val) h))
  have highF (j : Fin 3) : f j ∈ E.P ++ E.W ∧ 4 ≤ G.neighbourCountOn C.left (f j) := by
    have h := inList_mem L (Fin.castLE lenL j)
    change f j ∈ L at h
    simpa only [L,List.mem_filter,decide_eq_true_eq] using h
  obtain ⟨q,hq,qFresh⟩ := find_outside (used := [f 0,f 1,f 2])
    (List.Pairwise.filter _ nd : M.Nodup) (by change 3 < M.length; omega)
  have qProps : q ∈ E.P ++ E.W ∧ 3 ≤ G.neighbourCountOn C.left q := by simpa only [M,List.mem_filter,decide_eq_true_eq] using hq
  have fresh (i : Fin 3) : q ≠ f i := by
    intro e
    rcases (show ∀ i : Fin 3, i = 0 ∨ i = 1 ∨ i = 2 by decide) i with rfl | rfl | rfl <;>
      exact qFresh (by simp [e])
  let anchor : Fin 4 → Fin 41 := Fin.lastCases q f
  have anchorsInj := injective_lastCases q fi (fun i => (fresh i).symm)
  have anchorMem (j : Fin 4) : anchor j ∈ E.P ++ E.W := by
    induction j using Fin.lastCases with
    | last => exact qProps.1
    | cast j => simpa only [anchor,Fin.lastCases_castSucc] using (highF j).1
  have classify (v : Fin 41) (hv : v ∈ E.P ++ E.W) (h0 : f 0 ≠ v) (h1 : f 1 ≠ v)
      (h2 : f 2 ≠ v) (dv : 2 ≤ G.neighbourCountOn C.left v) :=
    regular_four_attachments no C.left C.left_injective
      (fun i j ne => ⟨fun h => ne (C.left_injective h), C.left_clique i j ne⟩)
      v (f 0) (f 1) (f 2) (fun e => (by decide : (0 : Fin 3) ≠ 1) (fi e))
      (fun e => (by decide : (0 : Fin 3) ≠ 2) (fi e))
      (fun e => (by decide : (1 : Fin 3) ≠ 2) (fi e))
      (Ne.symm h0) (Ne.symm h1) (Ne.symm h2) (E.fresh_left v hv)
      (E.fresh_left _ (highF 0).1) (E.fresh_left _ (highF 1).1) (E.fresh_left _ (highF 2).1)
      (highF 0).2 (highF 1).2 (highF 2).2 dv
  have dQ : 2 ≤ G.neighbourCountOn C.left q := Nat.le_trans (by decide) qProps.2
  have qc := classify q qProps.1 (Ne.symm (fresh 0)) (Ne.symm (fresh 1)) (Ne.symm (fresh 2)) dQ
  have agree (j : Fin 3) (i : Fin 7) : G.Adj (f j) (C.left i) ↔ G.Adj (f 0) (C.left i) := by
    rcases (show ∀ j : Fin 3, j = 0 ∨ j = 1 ∨ j = 2 by decide) j with rfl | rfl | rfl
    · exact Iff.rfl
    · exact (qc.2.1 i).symm
    · exact (qc.2.2.1 i).symm
  have first : anchor 0 = f 0 := rfl
  refine ⟨⟨anchor,anchorsInj,anchorMem,qc.1,?_,dQ,?_⟩⟩
  · intro j i
    rw [first]
    simpa only [anchor,Fin.lastCases_castSucc] using agree j i
  · intro v hv dv i he
    rw [first]
    by_cases h₀ : f 0 = v
    · exact h₀.symm ▸ he
    by_cases h₁ : f 1 = v
    · exact (agree 1 i).mp (h₁.symm ▸ he)
    by_cases h₂ : f 2 = v
    · exact (agree 2 i).mp (h₂.symm ▸ he)
    exact (classify v hv h₀ h₁ h₂ dv).2.2.2 i he

theorem regular_common_four {colour : EdgeColouring 41} {red : Fin 3}
    {C : BlueCliquePair colour red 7 10} {hsym : ∀ u v, colour u v = colour v u}
    (E : Stable17Exterior C hsym) (havoid : ¬ MonochromaticC11 colour)
    (many : 4 ≤ (E.P ++ E.W).countP (fun v => decide
      (4 ≤ (colourGraph colour hsym C.blue).neighbourCountOn C.left v))) :
    Nonempty (RegularCommonFour E) := by
  apply regular_common_four_from_three E havoid (Nat.le_trans (by decide) many)
  apply Nat.le_trans many
  apply List.countP_mono_left
  intro v _ h
  exact decide_eq_true (Nat.le_trans (by decide : 3 ≤ 4) (of_decide_eq_true h))

private def attachmentDetourEdge (qSites tSites : Fin 7 → Bool) (u v : Fin 9) : Bool :=
  if hu : u.val < 7 then
    if v.val < 7 then u != v else if v.val = 7 then tSites ⟨u.val,hu⟩ else qSites ⟨u.val,hu⟩
  else if hv : v.val < 7 then
    if u.val = 7 then tSites ⟨v.val,hv⟩ else qSites ⟨v.val,hv⟩
  else false

private def attachmentDetourChecked (qSites tSites : Fin 7 → Bool) (i j : Fin 7) : Bool :=
  checksPath (attachmentDetourEdge qSites tSites) i.castSucc.castSucc j.castSucc.castSucc 8
    (finitePath (attachmentDetourEdge qSites tSites) i.castSucc.castSucc j.castSucc.castSucc 8)

private def fourDetourChecked (qSites : Fin 7 → Bool) (i j : Fin 7) : Bool :=
  attachmentDetourChecked qSites (fun a => decide (a.val < 4)) i j

private theorem four_detour_checks : ∀ (i j : Fin 7), i ≠ j →
    fourDetourChecked (fun a => decide (a.val < 4)) i j = true := by decide

private def pairSites (i j : Fin 7) (k : Fin 7) : Bool := (k == i) || (k == j)

private theorem pair_detour_checks : ∀ (i j : Fin 7), i ≠ j → i.val < 4 → j.val < 4 →
    ∃ k : Fin 7, k.val < 4 ∧ fourDetourChecked (pairSites i j) i k = true := by decide

private theorem blue_attachment_detour {G : Graph n} (A : Fin 7 → Fin n) (hA : Function.Injective A)
    (clique : ∀ i j, i ≠ j → G.Adj (A i) (A j))
    (q t : Fin n) (hq : ∀ i, q ≠ A i) (ht : ∀ i, t ≠ A i) (ne : t ≠ q)
    (qSites : Fin 7 → Bool) (qBlue : ∀ i, qSites i = true → G.Adj q (A i))
    (tSites : Fin 7 → Bool) (tBlue : ∀ i, tSites i = true → G.Adj t (A i))
    (i j : Fin 7) (checked : attachmentDetourChecked qSites tSites i j = true) :
    ∃ path : G.SimplePath 8 (A i) (A j),
      ∀ k, path.vertex k = q ∨ path.vertex k = t ∨ ∃ l, path.vertex k = A l := by
  let withAnchor : Fin 8 → Fin n := Fin.lastCases t A
  let f : Fin 9 → Fin n := Fin.lastCases q withAnchor
  have fA (a : Fin 7) : f a.castSucc.castSucc = A a := by
    simp only [f,withAnchor,Fin.lastCases_castSucc]
  have ft : f 7 = t := rfl
  have fq : f 8 = q := rfl
  have prefInj : Function.Injective withAnchor := injective_lastCases t hA (fun a => (ht a).symm)
  have fInj : Function.Injective f := injective_lastCases q prefInj (by
    intro a
    induction a using Fin.lastCases with
    | last => exact ne
    | cast a => simpa only [withAnchor,Fin.lastCases_castSucc] using (hq a).symm)
  have sort : ∀ a : Fin 9, (∃ b : Fin 7, a = b.castSucc.castSucc) ∨ a = 7 ∨ a = 8 := by decide
  have val7 : (7 : Fin 9).val = 7 := rfl
  have val8 : (8 : Fin 9).val = 8 := rfl
  have edge (a b) (h : attachmentDetourEdge qSites tSites a b = true) : G.Adj (f a) (f b) := by
    rcases sort a with ⟨a,rfl⟩ | rfl | rfl <;> rcases sort b with ⟨b,rfl⟩ | rfl | rfl
    · rw [fA,fA]
      apply clique
      intro e
      subst b
      simp [attachmentDetourEdge,a.isLt] at h
    · rw [fA,ft]
      exact G.symmetric (tBlue a (by simpa [attachmentDetourEdge,val7,a.isLt] using h))
    · rw [fA,fq]
      exact G.symmetric (qBlue a (by simpa [attachmentDetourEdge,val8,a.isLt] using h))
    · rw [ft,fA]
      exact tBlue b (by simpa [attachmentDetourEdge,val7,b.isLt] using h)
    · simp [attachmentDetourEdge,val7] at h
    · simp [attachmentDetourEdge,val7,val8] at h
    · rw [fq,fA]
      exact qBlue b (by simpa [attachmentDetourEdge,val8,b.isLt] using h)
    · simp [attachmentDetourEdge,val8,val7] at h
    · simp [attachmentDetourEdge,val8] at h
  obtain ⟨path, inside⟩ := lift_checked_path f fInj _ edge _ _ _ _ checked
  let adjusted : G.SimplePath 8 (A i) (A j) :=
    ⟨path.vertex, path.injective, path.first.trans (fA i), path.last.trans (fA j), path.consecutive⟩
  refine ⟨adjusted, fun k => ?_⟩
  obtain ⟨l, hit⟩ := inside k
  rcases sort l with ⟨l,rfl⟩ | rfl | rfl
  · exact Or.inr (Or.inr ⟨l,hit.trans (fA l)⟩)
  · exact Or.inr (Or.inl (hit.trans ft))
  · exact Or.inl (hit.trans fq)

private def firstFourTriple (missing : Fin 4) (i : Fin 7) : Bool :=
  decide (i.val < 4 ∧ i.val ≠ missing.val)

private theorem first_four_triple_check : ∀ mask : Fin 128,
    3 ≤ (List.finRange 7).countP (fun i => mask.val.testBit i.val) →
    (∀ i : Fin 7, 4 ≤ i.val → mask.val.testBit i.val = false) →
    ∃ missing : Fin 4, ∀ i : Fin 7,
      firstFourTriple missing i = true → mask.val.testBit i.val = true := by decide

private theorem exists_first_four_triple {G : Graph n} (A : Fin 7 → Fin n) (x : Fin n)
    (group16_degree : 3 ≤ G.neighbourCountOn A x)
    (confined : ∀ i : Fin 7, G.Adj x (A i) → i.val < 4) :
    ∃ missing : Fin 4, ∀ i, firstFourTriple missing i = true → G.Adj x (A i) := by
  classical
  let profile := G.neighbourProfile A x
  let mask : Fin 128 := ⟨packMask profile,packMask_bound profile⟩
  have bit (i : Fin 7) : mask.val.testBit i.val = profile i := packMask_bits _ _
  have ds : 3 ≤ (List.finRange 7).countP (fun i => mask.val.testBit i.val) := by
    simpa only [bit,Graph.neighbourCountOn_eq_countP] using group16_degree
  have first (i : Fin 7) (hi : 4 ≤ i.val) : mask.val.testBit i.val = false := by
    rw [bit]
    apply Bool.eq_false_iff.mpr
    intro h
    have e := confined i (of_decide_eq_true h)
    omega
  obtain ⟨missing,ok⟩ := first_four_triple_check mask ds first
  refine ⟨missing,fun i h => ?_⟩
  have b := ok i h
  rw [bit i] at b
  exact of_decide_eq_true b

set_option maxRecDepth 10000 in
set_option maxHeartbeats 20000000 in
private theorem first_four_detour_check : ∀ (a b : Fin 4) (i j : Fin 7),
    4 ≤ i.val → j.val < 4 →
    attachmentDetourChecked (firstFourTriple a) (firstFourTriple b) i j = true := by
  decide +kernel

/-- Two strong profiles confined to the first four clique sites give
a blue detour from each of the other three sites to any of the first four. -/
theorem no_blue_edge_across_four_sites {G : Graph n} (no : ¬ ContainsC11 G)
    (A : Fin 7 → Fin n) (ai : Function.Injective A)
    (clique : ∀ i j, i ≠ j → G.Adj (A i) (A j))
    (q t x y : Fin n)
    (qA : ∀ i, q ≠ A i) (tA : ∀ i, t ≠ A i)
    (xA : ∀ i, x ≠ A i) (yA : ∀ i, y ≠ A i)
    (qt : t ≠ q) (qx : q ≠ x) (qy : q ≠ y) (tx : t ≠ x) (ty : t ≠ y)
    (dq : 3 ≤ G.neighbourCountOn A q) (dt : 3 ≤ G.neighbourCountOn A t)
    (cq : ∀ i : Fin 7, G.Adj q (A i) → i.val < 4)
    (ct : ∀ i : Fin 7, G.Adj t (A i) → i.val < 4)
    (i j : Fin 7) (oi : 4 ≤ i.val) (ij : j.val < 4)
    (xi : G.Adj x (A i)) (yj : G.Adj y (A j)) : ¬ G.Adj x y := by
  obtain ⟨a,qa⟩ := exists_first_four_triple A q dq cq
  obtain ⟨b,tb⟩ := exists_first_four_triple A t dt ct
  obtain ⟨path,inside⟩ := blue_attachment_detour A ai clique q t qA tA qt
    (firstFourTriple a) qa (firstFourTriple b) tb i j (first_four_detour_check a b i j oi ij)
  have fresh (v : Fin n) (qv : q ≠ v) (tv : t ≠ v) (av : ∀ j, v ≠ A j) (k) :
      path.vertex k ≠ v := by
    intro e
    rcases inside k with h | h | ⟨j,h⟩
    · exact qv (h.symm.trans e)
    · exact tv (h.symm.trans e)
    · exact av j (e.symm.trans h)
  exact no_edge_across_eight_path no path (fresh x qx tx xA) (fresh y qy ty yA)
    (G.symmetric xi) (G.symmetric yj)

private theorem regular_blue_detour {G : Graph n} (A : Fin 7 → Fin n) (hA : Function.Injective A)
    (clique : ∀ i j, i ≠ j → G.Adj (A i) (A j))
    (q t : Fin n) (hq : ∀ i, q ≠ A i) (ht : ∀ i, t ≠ A i) (ne : t ≠ q)
    (qSites : Fin 7 → Bool) (qBlue : ∀ i, qSites i = true → G.Adj q (A i))
    (tBlue : ∀ i, i.val < 4 → G.Adj t (A i))
    (i j : Fin 7) (checked : fourDetourChecked qSites i j = true) :
    ∃ path : G.SimplePath 8 (A i) (A j),
      ∀ k, path.vertex k = q ∨ path.vertex k = t ∨ ∃ l, path.vertex k = A l :=
  blue_attachment_detour A hA clique q t hq ht ne qSites qBlue
    (fun a => decide (a.val < 4)) (fun a h => tBlue a (of_decide_eq_true h)) i j checked

set_option maxRecDepth 8192 in
set_option maxHeartbeats 30000000 in
private theorem spill_detour_check : ∀ a b j : Fin 7, a ≠ b → 3 ≤ a.val →
    ∃ i : Fin 7, i.val < 3 ∧
      attachmentDetourChecked (pairSites a b) (fun k => decide (k.val < 3)) i j = true :=
  by decide +kernel

/-- A spill pair and a triplet anchor supply a blue detour from
one of the triplet sites to any specified clique site. -/
private theorem blue_spill_detour {G : Graph n} (A : Fin 7 → Fin n) (hA : Function.Injective A)
    (clique : ∀ i j, i ≠ j → G.Adj (A i) (A j)) (q t : Fin n)
    (hq : ∀ i, q ≠ A i) (ht : ∀ i, t ≠ A i) (ne : t ≠ q)
    (triplet : G.neighbourCountOn A t = 3)
    (a b j : Fin 7) (ab : a ≠ b) (aq : G.Adj q (A a)) (bq : G.Adj q (A b))
    (atOut : ¬ G.Adj t (A a)) :
    ∃ i : Fin 7, G.Adj t (A i) ∧ ∃ path : G.SimplePath 8 (A i) (A j),
      ∀ k, path.vertex k = q ∨ path.vertex k = t ∨ ∃ l, path.vertex k = A l := by
  classical
  obtain ⟨order,oi,os,trip⟩ := order_support (G.neighbourProfile A t) triplet
  obtain ⟨a',ha⟩ := os a
  obtain ⟨b',hb⟩ := os b
  obtain ⟨j',hj⟩ := os j
  have bound : 3 ≤ a'.val := by
    apply Classical.byContradiction
    intro h
    apply atOut
    have src := trip a'
    simpa [Graph.neighbourProfile,ha, show a'.val < 3 by omega] using src
  obtain ⟨i,hi,check⟩ := spill_detour_check a' b' j'
    (fun h => ab (ha.symm.trans (h ▸ hb))) bound
  have okq (k : Fin 7) (h : pairSites a' b' k = true) : G.Adj q (A (order k)) := by
    have alt : k = a' ∨ k = b' := by simpa [pairSites,Bool.or_eq_true_iff] using h
    rcases alt with rfl | rfl
    · simpa [ha] using aq
    · simpa [hb] using bq
  have okt (k : Fin 7) (h : decide (k.val < 3) = true) : G.Adj t (A (order k)) := by
    simpa [Graph.neighbourProfile,h] using trip k
  obtain ⟨path,inside⟩ := blue_attachment_detour (A ∘ order) (hA.comp oi)
    (fun i k h => clique _ _ (fun e => h (oi e))) q t (fun i => hq (order i))
    (fun i => ht (order i)) ne (pairSites a' b') okq (fun k => decide (k.val < 3)) okt i j' check
  let adjusted : G.SimplePath 8 (A (order i)) (A j) :=
    ⟨path.vertex,path.injective,path.first,path.last.trans (congrArg A hj),path.consecutive⟩
  refine ⟨order i,okt i (decide_eq_true hi),adjusted,fun k => ?_⟩
  rcases inside k with h | h | ⟨l,h⟩
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr ⟨order l,h⟩)

/-- A vertex with the anchor's triplet cannot send a blue edge to a
vertex with a nonempty support if both are outside the detour. -/
theorem no_blue_edge_with_spill {G : Graph n} (no : ¬ ContainsC11 G)
    (A : Fin 7 → Fin n) (aInj : Function.Injective A)
    (clique : ∀ i j, i ≠ j → G.Adj (A i) (A j))
    (q t x y : Fin n)
    (qFresh : ∀ i, q ≠ A i) (tFresh : ∀ i, t ≠ A i)
    (xFresh : ∀ i, x ≠ A i) (yFresh : ∀ i, y ≠ A i)
    (tq : t ≠ q) (qx : q ≠ x) (qy : q ≠ y) (tx : t ≠ x) (ty : t ≠ y)
    (triplet : G.neighbourCountOn A t = 3)
    (copy : ∀ i, G.Adj t (A i) → G.Adj x (A i))
    (a b j : Fin 7) (ab : a ≠ b) (qa : G.Adj q (A a)) (qb : G.Adj q (A b))
    (ta : ¬ G.Adj t (A a)) (yj : G.Adj y (A j)) : ¬ G.Adj x y := by
  obtain ⟨i,hi,path,inside⟩ := blue_spill_detour A aInj clique q t qFresh tFresh tq
    triplet a b j ab qa qb ta
  have fresh (v : Fin n) (qv : q ≠ v) (tv : t ≠ v) (af : ∀ i, v ≠ A i) (k) :
      path.vertex k ≠ v := by
    intro eq
    rcases inside k with h | h | ⟨l,h⟩
    · exact qv (h.symm.trans eq)
    · exact tv (h.symm.trans eq)
    · exact af l (eq.symm.trans h)
  exact no_edge_across_eight_path no path (fresh x qx tx xFresh) (fresh y qy ty yFresh)
    (G.symmetric (copy i hi)) (G.symmetric yj)

private theorem RegularCommonFour.degree_bound {colour : EdgeColouring 41} {red : Fin 3}
    {C : BlueCliquePair colour red 7 10} {hsym : ∀ u v, colour u v = colour v u}
    {E : Stable17Exterior C hsym} (T : RegularCommonFour E)
    (v : Fin 41) (hv : v ∈ E.P ++ E.W) :
    (colourGraph colour hsym C.blue).neighbourCountOn C.left v ≤ 4 := by
  classical
  let B := colourGraph colour hsym C.blue
  change B.neighbourCountOn C.left v ≤ 4
  by_cases h : 2 ≤ B.neighbourCountOn C.left v
  · rw [← T.size,Graph.neighbourCountOn_eq_countP,Graph.neighbourCountOn_eq_countP]
    apply List.countP_mono_left
    intro i _ he
    simpa [Graph.neighbourProfile] using T.support v hv h i (by simpa [Graph.neighbourProfile] using he)
  · omega

private theorem RegularCommonFour.no_blue_between_multiple {colour : EdgeColouring 41} {red : Fin 3}
    {C : BlueCliquePair colour red 7 10} {hsym : ∀ u v, colour u v = colour v u}
    {E : Stable17Exterior C hsym} (T : RegularCommonFour E)
    (havoid : ¬ MonochromaticC11 colour)
    (x y : Fin 41) (hx : x ∈ E.P ++ E.W) (hy : y ∈ E.P ++ E.W)
    (dx : 2 ≤ (colourGraph colour hsym C.blue).neighbourCountOn C.left x)
    (dy : 2 ≤ (colourGraph colour hsym C.blue).neighbourCountOn C.left y) :
    ¬ (colourGraph colour hsym C.blue).Adj x y := by
  classical
  let G := colourGraph colour hsym C.blue
  have no : ¬ ContainsC11 G :=
    fun h => havoid ((monochromatic_iff_colour_graph colour hsym).mpr ⟨C.blue,h⟩)
  obtain ⟨order, hinj, surj, expose⟩ := order_support (G.neighbourProfile C.left (T.anchor 0)) T.size
  let A := C.left ∘ order
  let strong (i : Fin 3) := T.anchor i.castSucc
  have si : Function.Injective strong := T.inj.comp (fun _ _ h => Fin.ext
    (congrArg (fun i : Fin 4 => i.val) h))
  let anchors := (List.finRange 3).map strong
  have len : anchors.length = 3 := by simp [anchors]
  have nd : anchors.Nodup := List.pairwise_map.mpr
    ((List.nodup_finRange 3).imp (fun h eq => h (si eq)))
  have ready (k : Fin 3) (i : Fin 7) (hi : i.val < 4) : G.Adj (strong k) (A i) :=
    (T.agrees k _).mpr (by simpa [Graph.neighbourProfile,hi] using expose i)
  have close (q t : Fin 4)
      (qx : T.anchor q ≠ x) (qy : T.anchor q ≠ y) (tx : T.anchor t ≠ x) (ty : T.anchor t ≠ y)
      (tq : T.anchor t ≠ T.anchor q)
      (sites : Fin 7 → Bool) (qBlue : ∀ i, sites i = true → G.Adj (T.anchor q) (A i))
      (tBlue : ∀ i, i.val < 4 → G.Adj (T.anchor t) (A i))
      (i j : Fin 7) (xi : G.Adj x (A i)) (yj : G.Adj y (A j))
      (check : fourDetourChecked sites i j = true) : ¬ G.Adj x y := by
    obtain ⟨p, pm⟩ := regular_blue_detour (G := G) A (C.left_injective.comp hinj)
      (fun i j ne => ⟨fun h => ne (hinj (C.left_injective h)), C.left_clique _ _ (fun h => ne (hinj h))⟩)
      (T.anchor q) (T.anchor t) (fun i => E.fresh_left _ (T.mem q) (order i))
      (fun i => E.fresh_left _ (T.mem t) (order i)) tq sites qBlue tBlue i j check
    have freshP (z) (hz : z ∈ E.P ++ E.W) (qz : T.anchor q ≠ z) (tz : T.anchor t ≠ z) (k) :
        p.vertex k ≠ z := by
      intro eq
      rcases pm k with h | h | ⟨a,h⟩
      · exact qz (h.symm.trans eq)
      · exact tz (h.symm.trans eq)
      · exact E.fresh_left z hz (order a) (eq.symm.trans h)
    exact no_edge_across_eight_path no p (freshP x hx qx tx) (freshP y hy qy ty)
      (G.symmetric xi) (G.symmetric yj)
  obtain ⟨site, hsite, tFree⟩ := find_outside (used := [x,y]) nd (by simp [len])
  obtain ⟨k, _, rfl⟩ := List.mem_map.mp hsite
  have tx : strong k ≠ x := fun h => tFree (by simp [h])
  have ty : strong k ≠ y := fun h => tFree (by simp [h])
  by_cases enough : ∃ q ∈ anchors, q ∉ [strong k,x,y]
  · obtain ⟨q,hq,freeQ⟩ := enough
    obtain ⟨l, _, rfl⟩ := List.mem_map.mp hq
    have dx' : 2 ≤ G.neighbourCountOn C.left x := dx
    have dy' : 2 ≤ G.neighbourCountOn C.left y := dy
    obtain ⟨i,hi,_⟩ := G.exists_neighbourOn_avoiding C.left x [] (by simp; omega)
    obtain ⟨j,hj,different⟩ := G.exists_neighbourOn_avoiding C.left y [i] (by simp; omega)
    obtain ⟨a,ha⟩ := surj i
    obtain ⟨b,hb⟩ := surj j
    exact close l.castSucc k.castSucc
      (fun h => freeQ (by change strong l = x at h; simp [h]))
      (fun h => freeQ (by change strong l = y at h; simp [h])) tx ty
      (fun h => freeQ (by change strong k = strong l at h; simp [h]))
      (fun i => decide (i.val < 4)) (fun i h => ready l i (of_decide_eq_true h)) (ready k) a b
      (by simpa [A,ha] using hi) (by simpa [A,hb] using hj)
      (four_detour_checks a b (fun e => different (List.mem_singleton.mpr (hb.symm.trans (e ▸ ha)))))
  have cover : anchors ⊆ [strong k,x,y] := fun u hu => Classical.byContradiction fun h => enough ⟨u,hu,h⟩
  have both (u v : Fin 41) (cover : anchors ⊆ [strong k,u,v]) : u ∈ anchors := by
    apply Classical.byContradiction
    intro hu
    have sub : anchors ⊆ [strong k,v] := by
      intro z hz
      rcases (show z = strong k ∨ z = u ∨ z = v by simpa using cover hz) with h | h | h
      · simp [h]
      · exact False.elim (hu (h ▸ hz))
      · simp [h]
    have bound := nd.length_le_of_subset sub
    simp [len] at bound
  have xm := both x y cover
  have ym := both y x (fun z hz => by simpa [or_left_comm,or_comm,or_assoc] using cover hz)
  obtain ⟨a, _, ax⟩ := List.mem_map.mp xm
  obtain ⟨b, _, by'⟩ := List.mem_map.mp ym
  let q : Fin 4 := 3
  have freshQ (k : Fin 3) : T.anchor q ≠ strong k := by
    intro h
    have he := congrArg (fun i : Fin 4 => i.val) (T.inj h)
    have cap := k.isLt
    change 3 = k.val at he
    omega
  have dq : 2 ≤ G.neighbourCountOn C.left (T.anchor q) := T.fourth
  obtain ⟨i,hi,_⟩ := G.exists_neighbourOn_avoiding C.left (T.anchor q) [] (by simp; omega)
  obtain ⟨j,hj,ne⟩ := G.exists_neighbourOn_avoiding C.left (T.anchor q) [i] (by simp; omega)
  obtain ⟨i',ei⟩ := surj i
  obtain ⟨j',ej⟩ := surj j
  have iBlue : G.Adj (T.anchor q) (A i') := by simpa [A,ei] using hi
  have jBlue : G.Adj (T.anchor q) (A j') := by simpa [A,ej] using hj
  have small (l : Fin 7) (h : G.Adj (T.anchor q) (A l)) : l.val < 4 := by
    have e := T.support _ (T.mem q) dq (order l) h
    have z := expose l
    change G.neighbourProfile C.left (T.anchor 0) (order l) = decide (l.val < 4) at z
    rw [show G.neighbourProfile C.left (T.anchor 0) (order l) = true by simpa [Graph.neighbourProfile] using e] at z
    exact of_decide_eq_true z.symm
  obtain ⟨l,hl,hcheck⟩ := pair_detour_checks i' j'
    (fun h => ne (List.mem_singleton.mpr (ej.symm.trans (h ▸ ei)))) (small i' iBlue) (small j' jBlue)
  exact close q k.castSucc (fun h => freshQ a (h.trans ax.symm))
    (fun h => freshQ b (h.trans by'.symm)) tx ty (Ne.symm (freshQ k))
    (pairSites i' j') (fun t h => by
      have e : t = i' ∨ t = j' := by simpa [pairSites,Bool.or_eq_true_iff] using h
      exact e.elim (fun v => v.symm ▸ iBlue) (fun v => v.symm ▸ jBlue))
    (ready k) i' l (ax ▸ ready a i' (small i' iBlue)) (by' ▸ ready b l hl) hcheck

private theorem regular_red_iff_not_blue {colour : EdgeColouring 41} {red : Fin 3}
    {C : BlueCliquePair colour red 7 10} {hsym : ∀ u v, colour u v = colour v u}
    {E : Stable17Exterior C hsym} (v : Fin 41) (hv : v ∈ E.P) (i : Fin 7) :
    (colourGraph colour hsym red).Adj v (C.left i) ↔
      ¬ (colourGraph colour hsym C.blue).Adj v (C.left i) := by
  constructor
  · intro h he
    exact C.red_ne_blue (h.2.symm.trans he.2)
  · intro h
    exact adj_blue_of_no_red_green C.red_ne_blue.symm C.blue_ne_green C.red_ne_green
      (E.fresh_left v (List.mem_append_left _ hv) i) h (E.P_no_green_left v hv i)

private theorem regular_red_degree {colour : EdgeColouring 41} {red : Fin 3}
    {C : BlueCliquePair colour red 7 10} {hsym : ∀ u v, colour u v = colour v u}
    {E : Stable17Exterior C hsym} (v : Fin 41) (hv : v ∈ E.P) :
    (colourGraph colour hsym red).neighbourCountOn C.left v +
      (colourGraph colour hsym C.blue).neighbourCountOn C.left v = 7 := by
  have sum := colour_neighbourCountOn_sum colour hsym C.left v
    (E.fresh_left v (List.mem_append_left _ hv)) red C.blue C.green
    C.red_ne_blue C.red_ne_green C.blue_ne_green
  rw [((colourGraph colour hsym C.green).neighbourCountOn_eq_zero C.left v).mpr
    (E.P_no_green_left v hv), Nat.add_zero] at sum
  exact sum

-- Sites 0..3 form the common blue support. Sites 4..6 see every
-- multiply attached vertex in red. The remaining labels index P.
private def regularRedEdge (m : Nat) (missing : List (Fin 7)) (u v : Fin 15) : Bool :=
  let attach (a x : Fin 15) :=
    if x.val < 7 + m then decide (4 ≤ a.val)
    else match missing[x.val - (7 + m)]? with
      | some hole => a.val != hole.val
      | none => false
  if u.val < 7 then
    if v.val < 7 then false else attach u v
  else if v.val < 7 then attach v u
  else decide (u.val < 7 + m ∧ v.val < 7 + m ∧ u ≠ v)

private def redConnectorWords (edge : Fin 15 → Fin 15 → Bool) :
    List (Fin 15) → List (Option Bool) → List (Fin 15) → Option (List (Fin 15))
  | u :: v :: spine, slot :: slots, used =>
    match slot with
    | none => if edge u v then (redConnectorWords edge (v :: spine) slots used).map (u :: ·) else none
    | some inT =>
      let sites : List (Fin 15) := if inT then [0,1,2,3] else [4,5,6]
      sites.findSome? fun a =>
        if !used.contains a && edge u a && edge a v then
          (redConnectorWords edge (v :: spine) slots (a :: used)).map (fun w => u :: a :: w)
        else none
  | [u], [], _ => some [u]
  | _, _, _ => none

private def regularRedWord (m : Nat) (missing : List (Fin 7)) : List (Fin 15) :=
  let edge := regularRedEdge m missing
  let low (j : Nat) : Fin 15 := Fin.ofNat _ (7+m+j)
  let U := some false
  let T := some true
  let run (spine : List (Fin 15)) (slots : List (Option Bool)) :=
    redConnectorWords edge spine slots []
  let word :=
    match m with
    | 2 =>
      (List.finRange 4).findSome? fun a =>
        ((List.finRange 4).erase a).findSome? fun b =>
          (((List.finRange 4).erase a).erase b).findSome? fun c =>
            let d := ((((List.finRange 4).erase a).erase b).erase c).headD 0
            run [7,low a.val,low b.val,low c.val,low d.val,8] [U,T,T,T,U]
    | 3 => run [7,low 0,low 1,low 2,8,9] [U,T,T,U,U]
    | 4 => run [7,low 0,low 1,low 2,8,9,10] [U,T,T,U,none,none]
    | 5 | 6 => run [7,low 0,low 1,8,9,10,11] [U,T,U,U,none,none]
    | 7 => run [7,low 0,8,9,10,11,12,13] [U,U,U,none,none,none,none]
    | 8 => run [7,8,9,10,11,12,13,14] [U,U,U,none,none,none,none]
    | _ => none
  word.getD []

private def regularRedCheck (m : Nat) (missing : List (Fin 7)) : Bool :=
  let word := regularRedWord m missing
  decide (word.length = 11) && decide word.Nodup &&
    (List.finRange 11).all fun i =>
      regularRedEdge m missing (word[i.val]?.getD 0) (word[(next i).val]?.getD 0)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 100000000 in
private theorem regular_red_checks_two (a : Fin 7) :
    ∀ b c d : Fin 7, regularRedCheck 2 [a,b,c,d] = true := by
  have cases : ∀ i : Fin 7, i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 := by decide
  rcases cases a with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 100000000 in
private theorem regular_red_checks_small :
    (∀ a b c : Fin 7, regularRedCheck 3 [a,b,c] = true ∧ regularRedCheck 4 [a,b,c] = true) ∧
    (∀ a b : Fin 7, regularRedCheck 5 [a,b] = true ∧ regularRedCheck 6 [a,b] = true) ∧
    (∀ a : Fin 7, regularRedCheck 7 [a] = true) ∧ regularRedCheck 8 [] = true :=
  by decide +kernel

private theorem regularRedCheck_sound {R : Graph n} (m : Nat) (missing : List (Fin 7))
    (vertices : Fin 15 → Fin n) (hinj : Function.Injective vertices)
    (hedge : ∀ u v, regularRedEdge m missing u v = true → R.Adj (vertices u) (vertices v))
    (h : regularRedCheck m missing = true) : ContainsC11 R := by
  simp only [regularRedCheck, Bool.and_eq_true_iff, decide_eq_true_eq] at h
  obtain ⟨⟨len, nd⟩, edges⟩ := h
  let word := regularRedWord m missing
  change word.length = 11 at len
  let f (i : Fin 11) := word[i.val]'(by omega)
  refine ⟨vertices ∘ f, fun _ _ e => Fin.ext (nd.eq_of_getElem_eq _ _ (hinj e)), fun i => ?_⟩
  apply hedge
  have hi : i.val < word.length := by omega
  have hj : (next i).val < word.length := by omega
  have he := List.all_eq_true.mp edges i (List.mem_finRange _)
  change regularRedEdge m missing (word[i.val]?.getD 0) (word[(next i).val]?.getD 0) = true at he
  simpa only [f,List.getElem?_eq_getElem hi,List.getElem?_eq_getElem hj,Option.getD_some] using he

/-- A red clique on the multiply attached vertices and the red
complements of the blue profiles force a cycle on eight exterior sites. -/
private theorem regular_red_cycle_on_eight {R : Graph n} (A : Fin 7 → Fin n)
    (f : Fin 8 → Fin n) (hA : Function.Injective A) (hf : Function.Injective f)
    (fresh : ∀ i j, f i ≠ A j) (m : Nat) (lo : 2 ≤ m) (hi : m ≤ 8)
    (clique : ∀ i j, i.val < m → j.val < m → i ≠ j → R.Adj (f i) (f j))
    (outside : ∀ i j, i.val < m → 4 ≤ j.val → R.Adj (f i) (A j))
    (low : ∀ i, m ≤ i.val → ∃ hole, ∀ j, j ≠ hole → R.Adj (f i) (A j)) : ContainsC11 R := by
  classical
  let missing (i : Fin 8) : Fin 7 := if h : m ≤ i.val then Classical.choose (low i h) else 0
  have red (i : Fin 8) (j : Fin 7) (h : m ≤ i.val) (ne : j ≠ missing i) : R.Adj (f i) (A j) := by
    have hn : j ≠ Classical.choose (low i h) := by simpa only [missing, dite_eq_left h] using ne
    exact Classical.choose_spec (low i h) j hn
  have orders : m = 2 ∨ m = 3 ∨ m = 4 ∨ m = 5 ∨ m = 6 ∨ m = 7 ∨ m = 8 := by omega
  obtain ⟨holes, check, supports⟩ : ∃ holes : List (Fin 7), regularRedCheck m holes = true ∧
      ∀ (i : Fin 8) (h : m ≤ i.val) (hole : Fin 7),
        holes[i.val - m]? = some hole → hole = missing i := by
    let k := if m = 2 then 4 else if m = 3 ∨ m = 4 then 3 else if m = 8 then 0 else if m = 7 then 1 else 2
    have cap : m + k ≤ 8 := by
      rcases orders with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    let holes := (List.finRange k).map fun j => missing ⟨m+j.val, by have := j.isLt; omega⟩
    refine ⟨holes, ?_, ?_⟩
    · rcases orders with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact regular_red_checks_two _ _ _ _
      · exact (regular_red_checks_small.1 _ _ _).1
      · exact (regular_red_checks_small.1 _ _ _).2
      · exact (regular_red_checks_small.2.1 _ _).1
      · exact (regular_red_checks_small.2.1 _ _).2
      · exact regular_red_checks_small.2.2.1 _
      · exact regular_red_checks_small.2.2.2
    · intro i h hole hh
      have hl : i.val - m < holes.length := by
        apply Classical.byContradiction
        intro hn
        rw [List.getElem?_eq_none (by omega)] at hh
        contradiction
      rw [List.getElem?_eq_getElem hl] at hh
      have hk : i.val - m < k := by simpa [holes] using hl
      have e : holes[i.val - m]'hl = missing i := by
        simp only [holes, List.getElem_map, List.getElem_finRange]
        apply congrArg missing
        exact Fin.ext (by change m+(i.val-m) = i.val; omega)
      exact (Option.some.inj hh).symm.trans e
  let left (i : Fin 15) (h : i.val < 7) : Fin 7 := ⟨i.val,h⟩
  let right (i : Fin 15) : Fin 8 := ⟨i.val - 7, by have := i.isLt; omega⟩
  let vertex (i : Fin 15) : Fin n := if h : i.val < 7 then A (left i h) else f (right i)
  have vleft (i) (h : i.val < 7) : vertex i = A (left i h) := dite_eq_left h
  have vright (i) (h : ¬ i.val < 7) : vertex i = f (right i) := dite_eq_right h
  have vinj : Function.Injective vertex := by
    intro u v e
    by_cases hu : u.val < 7 <;> by_cases hv : v.val < 7
    · rw [vleft _ hu,vleft _ hv] at e
      exact Fin.ext (congrArg (fun j : Fin 7 => j.val) (hA e))
    · rw [vleft _ hu,vright _ hv] at e
      exact False.elim (fresh _ _ e.symm)
    · rw [vright _ hu,vleft _ hv] at e
      exact False.elim (fresh _ _ e)
    · rw [vright _ hu,vright _ hv] at e
      have eq := congrArg (fun j : Fin 8 => j.val) (hf e)
      change u.val - 7 = v.val - 7 at eq
      exact Fin.ext (by omega)
  have attach (a x : Fin 15) (ha : a.val < 7) (hx : ¬ x.val < 7)
      (h : (if x.val < 7 + m then decide (4 ≤ a.val)
        else match holes[x.val - (7 + m)]? with
          | some hole => a.val != hole.val
          | none => false) = true) : R.Adj (f (right x)) (A (left a ha)) := by
    by_cases inner : x.val < 7 + m
    · exact outside _ _ (by change x.val - 7 < m; omega) (by
        simpa only [ite_eq_left inner, decide_eq_true_eq] using h)
    · have hlow : m ≤ (right x).val := by change m ≤ x.val - 7; omega
      rw [ite_eq_right inner] at h
      cases hhole : holes[x.val - (7 + m)]? with
      | none => simp [hhole] at h
      | some hole =>
        rw [hhole] at h
        have e : hole = missing (right x) := supports _ hlow _ (by
          change holes[x.val - 7 - m]? = some hole
          rwa [show x.val - 7 - m = x.val - (7 + m) by omega])
        apply red _ _ hlow
        intro he
        have ee := congrArg (fun i : Fin 7 => i.val) (he.trans e.symm)
        exact (bne_iff_ne.mp h) ee
  apply regularRedCheck_sound m holes vertex vinj _ check
  intro u v e
  by_cases hu : u.val < 7 <;> by_cases hv : v.val < 7
  · simp [regularRedEdge,hu,hv] at e
  · rw [vleft _ hu,vright _ hv]
    exact R.symmetric (attach u v hu hv (by simpa only [regularRedEdge, ite_eq_left hu, ite_eq_right hv] using e))
  · rw [vright _ hu,vleft _ hv]
    exact attach v u hv hu (by simpa only [regularRedEdge, ite_eq_right hu, ite_eq_left hv] using e)
  · rw [vright _ hu,vright _ hv]
    have e' : u.val < 7+m ∧ v.val < 7+m ∧ u ≠ v := by simpa [regularRedEdge,hu,hv] using e
    exact clique _ _ (by change u.val - 7 < m; omega) (by change v.val - 7 < m; omega) (fun h =>
      e'.2.2 (Fin.ext (by
        have eq := congrArg (fun j : Fin 8 => j.val) h
        change u.val - 7 = v.val - 7 at eq
        omega)))

private theorem count_two {p : Fin m → Bool} (i j : Fin m)
    (ne : i ≠ j) (hi : p i = true) (hj : p j = true) :
    2 ≤ (List.finRange m).countP p := by
  rw [List.countP_eq_length_filter]
  have sub : [i,j] ⊆ (List.finRange m).filter p := by
    intro k hk
    rcases (show k = i ∨ k = j by simpa using hk) with rfl | rfl
    · simp [hi]
    · simp [hj]
  exact (show [i,j].Nodup by simp [ne]).length_le_of_subset sub

private theorem RegularCommonFour.no_cross_red {colour : EdgeColouring 41} {red : Fin 3}
    {C : BlueCliquePair colour red 7 10} {hsym : ∀ u v, colour u v = colour v u}
    {E : Stable17Exterior C hsym} (T : RegularCommonFour E) (K : GreenStarCut C)
    (havoid : ¬ MonochromaticC11 colour) (size : 12 ≤ E.W.length)
    (p : Fin 41) (hp : p ∈ E.P) (w : Fin 41) (hw : w ∈ E.W) :
    ¬ (colourGraph colour hsym red).Adj p w := by
  classical
  let B := colourGraph colour hsym C.blue
  let R := colourGraph colour hsym red
  let G := colourGraph colour hsym C.green
  by_cases small : B.neighbourCountOn C.left p ≤ 1
  · exact E.no_red_edge_of_twelve K havoid (by decide) 4 E.W E.W_nodup size
      (fun _ h => h) (fun v hv => T.degree_bound v (List.mem_append_right _ hv))
      p hp (by
        have sum := regular_red_degree p hp
        change R.neighbourCountOn C.left p + B.neighbourCountOn C.left p = 7 at sum
        change 6 ≤ R.neighbourCountOn C.left p
        omega) w hw
  intro edge
  obtain ⟨order, inj, _, eq⟩ := order_support (B.neighbourProfile C.left (T.anchor 0)) T.size
  let core (i : Fin 3) : Fin 7 := order ⟨4+i.val, by have := i.isLt; omega⟩
  have coreInj : Function.Injective core := by
    intro i j e
    have h := congrArg (fun k : Fin 7 => k.val) (inj e)
    change 4+i.val = 4+j.val at h
    exact Fin.ext (by omega)
  let U := C.left ∘ core
  have outside (i : Fin 3) : ¬ B.Adj (T.anchor 0) (U i) := by
    have h := eq ⟨4+i.val, by have := i.isLt; omega⟩
    have hf : ¬ 4 + i.val < 4 := by omega
    simpa [U,core,Graph.neighbourProfile,hf] using h
  have pRed (i : Fin 3) : R.Adj p (U i) := by
    apply (regular_red_iff_not_blue p hp (core i)).mpr
    exact fun he => outside i (T.support p (List.mem_append_left _ hp) (show 2 ≤ B.neighbourCountOn C.left p by omega) _ he)
  let W' := E.W.erase w
  have nW' : 11 ≤ W'.length := by
    change 11 ≤ (E.W.erase w).length
    rw [List.length_erase, ite_eq_left hw]
    omega
  have green (v : Fin 41) (hv : v ∈ W') : 2 ≤ G.neighbourCountOn C.left v := by
    have m := E.W_nodup.mem_erase_iff.mp hv
    have noR := (R.neighbourCountOn_eq_zero U v).mpr fun i =>
      E.red_edge_blocks_left havoid (by decide) (by omega) p hp w v hw m.2 (Ne.symm m.1)
        edge (core i) (pRed i)
    have one := B.neighbourCountOn_le_one U v (fun i j ha hb => by
      apply Classical.byContradiction
      intro ne
      have two : 2 ≤ B.neighbourCountOn C.left v := count_two (core i) (core j)
        (fun e => ne (coreInj e)) (by simpa [U,Graph.neighbourProfile] using ha)
        (by simpa [U,Graph.neighbourProfile] using hb)
      exact outside i (T.support v (List.mem_append_right _ m.2) two _ ha))
    have sum := colour_neighbourCountOn_sum colour hsym U v
      (fun i => E.fresh_left v (List.mem_append_right _ m.2) (core i)) red C.blue C.green
      C.red_ne_blue C.red_ne_green C.blue_ne_green
    change R.neighbourCountOn U v + B.neighbourCountOn U v + G.neighbourCountOn U v = 3 at sum
    obtain ⟨i,hi,_⟩ := G.exists_neighbourOn_avoiding U v [] (by simp; omega)
    obtain ⟨j,hj,hn⟩ := G.exists_neighbourOn_avoiding U v [i] (by simp; omega)
    exact count_two (core j) (core i) (fun e => hn (List.mem_singleton.mpr (coreInj e)))
      (by simpa [U,Graph.neighbourProfile] using hj) (by simpa [U,Graph.neighbourProfile] using hi)
  apply havoid ((monochromatic_iff_colour_graph colour hsym).mpr
    ⟨C.blue, containsC11_of_clique_list W' (E.W_nodup.erase _) nW' ?_⟩)
  intro u hu v hv ne
  have hU := List.mem_of_mem_erase hu
  have hV := List.mem_of_mem_erase hv
  exact adj_blue_of_no_red_green C.red_ne_blue C.red_ne_green C.blue_ne_green ne
    (E.W_independent (by omega) u hU v hV)
    (E.no_green_edge_with_left_contacts K havoid (by decide) u v hU hV (green u hu) (green v hv))

private theorem RegularCommonFour.no_two_multiple_in_large_P {colour : EdgeColouring 41} {red : Fin 3}
    {C : BlueCliquePair colour red 7 10} {hsym : ∀ u v, colour u v = colour v u}
    {E : Stable17Exterior C hsym} (T : RegularCommonFour E) (havoid : ¬ MonochromaticC11 colour)
    (size : 8 ≤ E.P.length) (u v : Fin 41) (hu : u ∈ E.P) (hv : v ∈ E.P) (ne : u ≠ v)
    (du : 2 ≤ (colourGraph colour hsym C.blue).neighbourCountOn C.left u)
    (dv : 2 ≤ (colourGraph colour hsym C.blue).neighbourCountOn C.left v) : False := by
  classical
  let R := colourGraph colour hsym red
  let B := colourGraph colour hsym C.blue
  obtain ⟨iu, eu⟩ := exists_inList_of_mem hu
  obtain ⟨iv, ev⟩ := exists_inList_of_mem hv
  have ij : iu ≠ iv := fun e => ne (eu.symm.trans (e ▸ ev))
  obtain ⟨others, hinj, free⟩ := choose_indices (s := 6) [iu,iv] (by simp; omega)
  let indices : Fin 8 → Fin E.P.length := Fin.lastCases iv (Fin.lastCases iu others)
  have indicesInj : Function.Injective indices := by
    apply injective_lastCases
    · apply injective_lastCases _ hinj
      intro i h
      exact free i (by simp [h])
    · intro i
      induction i using Fin.lastCases with
      | last => simpa only [Fin.lastCases_last] using ij
      | cast i =>
        simp only [Fin.lastCases_castSucc]
        intro h
        exact free i (by simp [h])
  let before := inList E.P ∘ indices
  let pr (i : Fin 8) : Bool := decide (2 ≤ B.neighbourCountOn C.left (before i))
  let m := (List.finRange 8).countP pr
  have bu : before 6 = u := eu
  have bv : before 7 = v := ev
  have lo : 2 ≤ m := count_two (6 : Fin 8) 7 (by decide)
    (by simpa only [pr,bu,decide_eq_true_eq] using du)
    (by simpa only [pr,bv,decide_eq_true_eq] using dv)
  have hi : m ≤ 8 := by
    have hm := List.countP_le_length (l := List.finRange 8) (p := pr)
    simpa only [List.length_finRange] using hm
  obtain ⟨s,si,_,sEq⟩ := order_support pr (rfl : (List.finRange 8).countP pr = m)
  let f := before ∘ s
  have fInj := ((inList_injective E.P E.P_nodup).comp indicesInj).comp si
  have fm (i : Fin 8) : f i ∈ E.P := inList_mem _ _
  have multi (i : Fin 8) (h : i.val < m) : 2 ≤ B.neighbourCountOn C.left (f i) := by
    have e := sEq i
    change decide (2 ≤ B.neighbourCountOn C.left (f i)) = decide (i.val < m) at e
    rw [decide_eq_true h] at e
    exact of_decide_eq_true e
  have low (i : Fin 8) (h : m ≤ i.val) : 6 ≤ R.neighbourCountOn C.left (f i) := by
    have e := sEq i
    change decide (2 ≤ B.neighbourCountOn C.left (f i)) = decide (i.val < m) at e
    rw [decide_eq_false (show ¬ i.val < m by omega)] at e
    have bound := of_decide_eq_false e
    have sum := regular_red_degree (f i) (fm i)
    change R.neighbourCountOn C.left (f i) + B.neighbourCountOn C.left (f i) = 7 at sum
    omega
  obtain ⟨order, oi, surj, eq⟩ := order_support (B.neighbourProfile C.left (T.anchor 0)) T.size
  have cycle := regular_red_cycle_on_eight (R := R) (C.left ∘ order) f (C.left_injective.comp oi)
    fInj (fun i j => E.fresh_left _ (List.mem_append_left _ (fm i)) (order j)) m lo hi
    (fun i j hi hj ne => adj_blue_of_no_red_green C.red_ne_blue.symm C.blue_ne_green C.red_ne_green
      (fun e => ne (fInj e))
      (T.no_blue_between_multiple havoid _ _ (List.mem_append_left _ (fm i)) (List.mem_append_left _ (fm j))
        (multi i hi) (multi j hj)) (E.P_no_green _ (fm i) _ (fm j))) (fun i j h h' => by
      apply (regular_red_iff_not_blue (f i) (fm i) (order j)).mpr
      intro blue
      have he := T.support (f i) (List.mem_append_left _ (fm i)) (multi i h) (order j) blue
      have no : ¬ B.Adj (T.anchor 0) (C.left (order j)) := by
        simpa [Graph.neighbourProfile, show ¬ j.val < 4 by omega] using eq j
      exact no he) (fun i h => by
      obtain ⟨bad,hbad⟩ := all_but_one_neighbours C.left (f i) (low i h)
      obtain ⟨hole, he⟩ := surj bad
      exact ⟨hole, fun j ne => hbad (order j) (fun e => ne (oi (e.trans he.symm)))⟩)
  exact havoid ((monochromatic_iff_colour_graph colour hsym).mpr ⟨red,cycle⟩)

theorem RegularCommonFour.exclude {colour : EdgeColouring 41} {red : Fin 3}
    {C : BlueCliquePair colour red 7 10} {hsym : ∀ u v, colour u v = colour v u}
    {E : Stable17Exterior C hsym} (T : RegularCommonFour E) (K : GreenStarCut C)
    (havoid : ¬ MonochromaticC11 colour) : False := by
  classical
  let B := colourGraph colour hsym C.blue
  let R := colourGraph colour hsym red
  have total := E.total
  have bound := E.W_bound
  by_cases many : 8 ≤ E.P.length
  · let L := E.P.filter fun v => decide (B.neighbourCountOn C.left v ≤ 1)
    have props (v : Fin 41) (h : v ∈ L) : v ∈ E.P ∧ B.neighbourCountOn C.left v ≤ 1 := by simpa [L] using h
    have nd : L.Nodup := List.Pairwise.filter _ E.P_nodup
    have few : E.P.length ≤ L.length+1 := by
      by_cases ex : ∃ u ∈ E.P, 2 ≤ B.neighbourCountOn C.left u
      · obtain ⟨u, hu, du⟩ := ex
        have sub : E.P.erase u ⊆ L := by
          intro v hv
          have h := E.P_nodup.mem_erase_iff.mp hv
          have d : B.neighbourCountOn C.left v ≤ 1 := by
            apply Classical.byContradiction
            intro hn
            exact T.no_two_multiple_in_large_P havoid many u v hu h.2 (Ne.symm h.1) du (show 2 ≤ B.neighbourCountOn C.left v by omega)
          simp [L,h.2,d]
        have len := (E.P_nodup.erase u).length_le_of_subset sub
        rw [List.length_erase, ite_eq_left hu] at len
        omega
      · have sub : E.P ⊆ L := by
          intro v hv
          have cap : B.neighbourCountOn C.left v ≤ 1 := by
            have h : ¬ 2 ≤ B.neighbourCountOn C.left v := fun h => ex ⟨v,hv,h⟩
            omega
          simp [L,hv,cap]
        have := E.P_nodup.length_le_of_subset sub
        omega
    have noR (u) (hu : u ∈ L) (v) (hv : v ∈ L) : ¬ R.Adj u v := by
      have no := independent_of_five_common_neighbours (G := R)
        (fun h => havoid ((monochromatic_iff_colour_graph colour hsym).mpr ⟨red,h⟩))
        C.left (inList L) (by omega) C.left_injective (inList_injective L nd)
        (fun i => E.fresh_left _ (List.mem_append_left _ (props _ (inList_mem L i)).1)) (by
          intro i j _
          have li := (props _ (inList_mem L i)).2
          have lj := (props _ (inList_mem L j)).2
          have di := regular_red_degree _ (props _ (inList_mem L i)).1
          have dj := regular_red_degree _ (props _ (inList_mem L j)).1
          have lb := R.commonNeighbourCountOn_lower C.left (inList L i) (inList L j)
          change R.neighbourCountOn C.left (inList L i) + B.neighbourCountOn C.left (inList L i) = 7 at di
          change R.neighbourCountOn C.left (inList L j) + B.neighbourCountOn C.left (inList L j) = 7 at dj
          omega)
      obtain ⟨i,hi⟩ := exists_inList_of_mem hu
      obtain ⟨j,hj⟩ := exists_inList_of_mem hv
      rw [← hi, ← hj]
      exact no i j
    have cap : L.length ≤ 10 := by
      apply Classical.byContradiction
      intro large
      apply havoid ((monochromatic_iff_colour_graph colour hsym).mpr
        ⟨C.blue,containsC11_of_clique_list L nd (by omega) ?_⟩)
      intro u hu v hv ne
      exact adj_blue_of_no_red_green C.red_ne_blue C.red_ne_green C.blue_ne_green ne
        (noR u hu v hv) (E.P_no_green _ (props _ hu).1 _ (props _ hv).1)
    exact E.no_large_red_join havoid L nd (fun _ h => (props _ h).1) (by omega) (by omega) noR
      (fun p hp w hw => T.no_cross_red K havoid (by omega) p (props _ hp).1 w hw)
  · obtain ⟨p,hp,_⟩ := find_outside (used := []) E.P_nodup (by simp; omega)
    exact E.no_large_red_join havoid [p] (by simp) (fun u h => (List.mem_singleton.mp h).symm ▸ hp)
      (by omega) (by simp; omega)
      (fun u hu v hv => by
        rw [List.mem_singleton.mp hu, List.mem_singleton.mp hv]
        exact R.loopless _)
      (fun u hu v hv => by rw [List.mem_singleton.mp hu]; exact T.no_cross_red K havoid (by omega) p hp v hv)

/-- Four exterior blue degrees of at least four force the common
quadruplet, which is incompatible with the red connector graphs. -/
theorem Stable17Exterior.exclude_four_large_attachments {colour : EdgeColouring 41} {red : Fin 3}
    {C : BlueCliquePair colour red 7 10} {hsym : ∀ u v, colour u v = colour v u}
    (E : Stable17Exterior C hsym) (K : GreenStarCut C) (havoid : ¬ MonochromaticC11 colour)
    (many : 4 ≤ (E.P ++ E.W).countP (fun v => decide
      (4 ≤ (colourGraph colour hsym C.blue).neighbourCountOn C.left v))) : False := by
  obtain ⟨T⟩ := regular_common_four E havoid many
  exact T.exclude K havoid

/-- Three degree-four anchors and a fourth degree-three attachment suffice
for the common-support exclusion. -/
theorem Stable17Exterior.exclude_three_large_and_four_high {colour : EdgeColouring 41} {red : Fin 3}
    {C : BlueCliquePair colour red 7 10} {hsym : ∀ u v, colour u v = colour v u}
    (E : Stable17Exterior C hsym) (K : GreenStarCut C) (havoid : ¬ MonochromaticC11 colour)
    (three : 3 ≤ (E.P ++ E.W).countP (fun v => decide
      (4 ≤ (colourGraph colour hsym C.blue).neighbourCountOn C.left v)))
    (four : 4 ≤ (E.P ++ E.W).countP (fun v => decide
      (3 ≤ (colourGraph colour hsym C.blue).neighbourCountOn C.left v))) : False := by
  obtain ⟨T⟩ := regular_common_four_from_three E havoid three four
  exact T.exclude K havoid

end RamseyC11
end

section
namespace RamseyC11

open RamseyC9

private theorem Stable17Exterior.group17_no_red_low_blue_group {colour : EdgeColouring 41}
    {red : Fin 3} {C : BlueCliquePair colour red 7 b} {hsym : ∀ u v, colour u v = colour v u}
    (E : Stable17Exterior C hsym) (havoid : ¬ MonochromaticC11 colour)
    (L : List (Fin 41)) (nd : L.Nodup) (sub : L ⊆ E.P) (size : 6 ≤ L.length)
    (small : ∀ u ∈ L, (colourGraph colour hsym C.blue).neighbourCountOn C.left u ≤ 2)
    (u : Fin 41) (hu : u ∈ L) (v : Fin 41) (hv : v ∈ L) :
    ¬ (colourGraph colour hsym red).Adj u v := by
  classical
  let R := colourGraph colour hsym red
  let B := colourGraph colour hsym C.blue
  intro edge
  have ne : u ≠ v := fun e => R.loopless v (e ▸ edge)
  obtain ⟨i, hi⟩ := exists_inList_of_mem hu
  obtain ⟨j, hj⟩ := exists_inList_of_mem hv
  let complete : Graph L.length := ⟨(· ≠ ·), Ne.symm, fun _ e => e rfl⟩
  obtain ⟨order, _⟩ := complete.clique_paths (length := 5) id (fun _ _ e => e) (fun _ _ e => e)
    i j (fun e => ne (hi.symm.trans (e ▸ hj))) (by decide) (by omega)
  let f : Fin 6 → Fin 41 := inList L ∘ order.vertex
  have mem (i : Fin 6) : f i ∈ L := inList_mem L _
  obtain ⟨path⟩ := ten_path_of_sparse_attachments (R := R) C.left f C.left_injective
    ((inList_injective L nd).comp order.injective)
    (fun i j => (E.fresh_left _ (List.mem_append_left _ (sub (mem j))) i).symm)
    (fun u => B.neighbourProfile C.left (f u)) (fun i => small _ (mem i)) (by
      intro i j e
      have blue : ¬ B.Adj (f i) (C.left j) := by simpa [Graph.neighbourProfile] using e
      exact adj_blue_of_no_red_green C.red_ne_blue.symm C.blue_ne_green C.red_ne_green
        (E.fresh_left _ (List.mem_append_left _ (sub (mem i))) j) blue
        (E.P_no_green_left _ (sub (mem i)) j))
  have f0 : f 0 = u := (congrArg (inList L) order.first).trans hi
  have f5 : f 5 = v := (congrArg (inList L) order.last).trans hj
  exact havoid ((monochromatic_iff_colour_graph colour hsym).mpr
    ⟨red,containsC11_of_ten_path path (by rw [f0, f5]; exact R.symmetric edge)⟩)

private theorem Stable17Exterior.no_red_join_lists {colour : EdgeColouring 41} {red : Fin 3}
    {C : BlueCliquePair colour red 7 b} {hsym : ∀ u v, colour u v = colour v u}
    (E : Stable17Exterior C hsym) (havoid : ¬ MonochromaticC11 colour) (L V : List (Fin 41))
    (ndL : L.Nodup) (ndV : V.Nodup) (subL : L ⊆ E.P) (subV : V ⊆ E.W) (largeW : 6 ≤ E.W.length)
    (size : 18 ≤ L.length + V.length)
    (redL : ∀ u ∈ L, ∀ v ∈ L, ¬ (colourGraph colour hsym red).Adj u v)
    (cross : ∀ u ∈ L, ∀ v ∈ V, ¬ (colourGraph colour hsym red).Adj u v) : False := by
  let xs := L ++ V
  have hn : xs.Nodup := List.nodup_append.mpr ⟨ndL,ndV,
    fun u hu v hv he => E.separate u (subL hu) (he ▸ subV hv)⟩
  have hlen : 18 ≤ xs.length := by simpa [xs] using size
  let f := inList xs ∘ Fin.castLE hlen
  apply no_independent_eighteen colour hsym havoid red
  refine ⟨f, (inList_injective xs hn).comp (fun _ _ e => Fin.ext (congrArg
    (fun i : Fin xs.length => i.val) e)), ?_⟩
  intro i j
  have hm (i : Fin 18) : f i ∈ xs := inList_mem _ _
  rcases List.mem_append.mp (hm i) with hi | hi <;> rcases List.mem_append.mp (hm j) with hj | hj
  · exact redL _ hi _ hj
  · exact cross _ hi _ hj
  · exact fun h => cross _ hj _ hi ((colourGraph colour hsym red).symmetric h)
  · exact E.W_independent largeW _ (subV hi) _ (subV hj)

theorem red_degree_from_small_blue {colour : EdgeColouring 41} {red : Fin 3}
    {C : BlueCliquePair colour red 7 b} {hsym : ∀ u v, colour u v = colour v u}
    {E : Stable17Exterior C hsym} (v : Fin 41) (hv : v ∈ E.P) :
    (colourGraph colour hsym red).neighbourCountOn C.left v +
      (colourGraph colour hsym C.blue).neighbourCountOn C.left v = 7 := by
  have sum := colour_neighbourCountOn_sum colour hsym C.left v
    (E.fresh_left v (List.mem_append_left _ hv)) red C.blue C.green
    C.red_ne_blue C.red_ne_green C.blue_ne_green
  rw [((colourGraph colour hsym C.green).neighbourCountOn_eq_zero C.left v).mpr
    (E.P_no_green_left v hv), Nat.add_zero] at sum
  exact sum

private theorem Stable17Exterior.relay_after_red_edge {colour : EdgeColouring 41} {red : Fin 3}
    {C : BlueCliquePair colour red 7 b} {hsym : ∀ u v, colour u v = colour v u}
    (E : Stable17Exterior C hsym) (havoid : ¬ MonochromaticC11 colour) (hb : 9 ≤ b)
    (size : 5 ≤ E.W.length) (d : Nat) (p : Fin 41) (hp : p ∈ E.P)
    (dp : d + 2 ≤ (colourGraph colour hsym red).neighbourCountOn C.left p)
    (w : Fin 41) (hw : w ∈ E.W) (e : (colourGraph colour hsym red).Adj p w)
    (v : Fin 41) (hv : v ∈ E.W) (ne : w ≠ v)
    (small : (colourGraph colour hsym C.blue).neighbourCountOn C.left v ≤ d) :
    2 ≤ (colourGraph colour hsym C.green).neighbourCountOn C.left v := by
  classical
  let R := colourGraph colour hsym red
  let B := colourGraph colour hsym C.blue
  let G := colourGraph colour hsym C.green
  have none : R.commonNeighbourCountOn C.left p v = 0 := by
    have empty : R.commonProfile C.left p v = fun _ => false := by
      funext i
      apply Bool.eq_false_iff.mpr
      intro ht
      have adj := Bool.and_eq_true_iff.mp ht
      exact E.red_edge_blocks_left havoid hb size p hp w v hw hv ne e i
        (of_decide_eq_true adj.1) (of_decide_eq_true adj.2)
    change (List.finRange 7).countP (R.commonProfile C.left p v) = 0
    simp [empty]
  have lower := R.commonNeighbourCountOn_lower C.left p v
  rw [none] at lower
  have sum := colour_neighbourCountOn_sum colour hsym C.left v
    (E.fresh_left v (List.mem_append_right _ hv)) red C.blue C.green
    C.red_ne_blue C.red_ne_green C.blue_ne_green
  change R.neighbourCountOn C.left v + B.neighbourCountOn C.left v + G.neighbourCountOn C.left v = 7 at sum
  change 2 ≤ G.neighbourCountOn C.left v
  change d + 2 ≤ R.neighbourCountOn C.left p at dp
  change B.neighbourCountOn C.left v ≤ d at small
  omega

/-- Eleven eligible vertices suffice when two distinct endpoints of red
edges are present. Retaining all but one vertex of W is then possible. -/
private theorem Stable17Exterior.at_most_one_red_relay {colour : EdgeColouring 41} {red : Fin 3}
    {C : BlueCliquePair colour red 7 b} {hsym : ∀ u v, colour u v = colour v u}
    (E : Stable17Exterior C hsym) (K : GreenStarCut C) (havoid : ¬ MonochromaticC11 colour) (hb : 9 ≤ b)
    (d : Nat) (L M : List (Fin 41)) (subL : L ⊆ E.P) (subM : M ⊆ E.W) (ndM : M.Nodup) (size : 11 ≤ M.length)
    (dL : ∀ p ∈ L, d + 2 ≤ (colourGraph colour hsym red).neighbourCountOn C.left p)
    (dM : ∀ v ∈ M, (colourGraph colour hsym C.blue).neighbourCountOn C.left v ≤ d)
    (p q w z : Fin 41) (hp : p ∈ L) (hq : q ∈ L) (hw : w ∈ E.W) (hz : z ∈ E.W)
    (e : (colourGraph colour hsym red).Adj p w) (f : (colourGraph colour hsym red).Adj q z) :
    w = z := by
  apply Classical.byContradiction
  intro ne
  have largeW := Nat.le_trans size (ndM.length_le_of_subset subM)
  have good (v : Fin 41) (hv : v ∈ M) :
      2 ≤ (colourGraph colour hsym C.green).neighbourCountOn C.left v := by
    by_cases h : w = v
    · exact E.relay_after_red_edge havoid hb (by omega) d q (subL hq) (dL q hq) z hz f v (subM hv)
        (fun e => ne (h.trans e.symm)) (dM v hv)
    · exact E.relay_after_red_edge havoid hb (by omega) d p (subL hp) (dL p hp) w hw e v (subM hv) h (dM v hv)
  apply havoid ((monochromatic_iff_colour_graph colour hsym).mpr
    ⟨C.blue,containsC11_of_clique_list M ndM size ?_⟩)
  intro u hu v hv ne
  exact adj_blue_of_no_red_green C.red_ne_blue C.red_ne_green C.blue_ne_green ne
    (E.W_independent (by omega) u (subM hu) v (subM hv))
    (E.no_green_edge_with_left_contacts K havoid (by omega) u v (subM hu) (subM hv) (good u hu) (good v hv))

private theorem Stable17Exterior.low_green_on_left {colour : EdgeColouring 41} {red : Fin 3}
    {C : BlueCliquePair colour red 7 b} {hsym : ∀ u v, colour u v = colour v u}
    (E : Stable17Exterior C hsym) (K : GreenStarCut C) (havoid : ¬ MonochromaticC11 colour)
    (hb : 9 ≤ b) (largeW : 6 ≤ E.W.length) (M : List (Fin 41)) (subM : M ⊆ E.W) (ndM : M.Nodup) :
    M.length ≤ ((M.filter fun v => decide ((colourGraph colour hsym C.green).neighbourCountOn C.left v ≤ 1))).length + 10 := by
  classical
  let G := colourGraph colour hsym C.green
  let low (v : Fin 41) := decide (G.neighbourCountOn C.left v ≤ 1)
  let large := M.filter fun v => !low v
  have len : M.length = (M.filter low).length + large.length := by
    simpa only [List.countP_eq_length_filter,Bool.decide_coe,decide_not,large] using
      List.length_eq_countP_add_countP low (l := M)
  have high (v : Fin 41) (hv : v ∈ large) : 2 ≤ G.neighbourCountOn C.left v := by
    have h : ¬ G.neighbourCountOn C.left v ≤ 1 := by simpa [large,low] using (List.mem_filter.mp hv).2
    omega
  have cap : large.length ≤ 10 := by
    apply Classical.byContradiction
    intro ng
    apply havoid ((monochromatic_iff_colour_graph colour hsym).mpr
      ⟨C.blue,containsC11_of_clique_list large (List.Pairwise.filter _ ndM) (by omega) ?_⟩)
    intro u hu v hv ne
    have mu := subM ((List.mem_filter.mp hu).1)
    have mv := subM ((List.mem_filter.mp hv).1)
    exact adj_blue_of_no_red_green C.red_ne_blue C.red_ne_green C.blue_ne_green ne
      (E.W_independent largeW u mu v mv)
      (E.no_green_edge_with_left_contacts K havoid (by omega) u v mu mv (high u hu) (high v hv))
  change M.length ≤ (M.filter low).length + 10
  omega

private def redPathCycleOrder (gap : Fin 4) (i : Fin 11) : Fin 11 :=
  let p := (List.finRange 5).flatMap fun j =>
    [j.castLE (by decide : 5 ≤ 11)] ++ (if j.val = gap.val then [9] else [])
  ([5,10,6,7] ++ p ++ [8])[i.val]?.getD 0

private theorem redPathCycleOrder_injective :
    ∀ g : Fin 4, ∀ i j, redPathCycleOrder g i = redPathCycleOrder g j → i = j := by decide

private theorem redPathCycleOrder_middle : ∀ g : Fin 4, ∀ i : Fin 11,
    4 ≤ i.val → i.val ≤ 8 →
    let u := redPathCycleOrder g i
    let v := redPathCycleOrder g (next i)
    (u.val = g.val ∧ v = 9) ∨ (u = 9 ∧ v.val = g.val + 1) ∨
    (∃ j : Fin 4, j ≠ g ∧ u.val = j.val ∧ v.val = j.val + 1) := by decide

/-- Two red paths through five vertices of P can be joined using
three connectors on the left and a two-edge detour through W on the right. -/
private theorem red_cycle_five_and_two {R : Graph n}
    (p : Fin 5 → Fin n) (u v : Fin n) (a : Fin 3 → Fin n) (b : Fin n)
    (ip : Function.Injective p) (ia : Function.Injective a) (uv : u ≠ v)
    (pu : ∀ i, p i ≠ u) (pv : ∀ i, p i ≠ v)
    (pa : ∀ i j, p i ≠ a j) (ua : ∀ j, u ≠ a j) (va : ∀ j, v ≠ a j)
    (pb : ∀ i, p i ≠ b) (ub : u ≠ b) (vb : v ≠ b) (ab : ∀ j, a j ≠ b)
    (gap : Fin 4) (walk : ∀ i : Fin 4, i ≠ gap → R.Adj (p i.castSucc) (p i.succ))
    (first : R.Adj v (a 0) ∧ R.Adj (p 0) (a 0))
    (last : R.Adj (p 4) (a 1) ∧ R.Adj u (a 1))
    (mid : R.Adj (p gap.castSucc) (a 2) ∧ R.Adj (p gap.succ) (a 2))
    (right : R.Adj u b ∧ R.Adj v b) : ContainsC11 R := by
  let P := (List.finRange 5).map p
  let W := [u,v]
  let C := (List.finRange 3).map a ++ [b]
  let bag := P ++ (W ++ C)
  have size : bag.length = 11 := by simp [bag,P,W,C]
  have inc (x) (hx : x ∈ C) : (∃ i, a i = x) ∨ x = b := by
    simpa [C] using hx
  have ndC : C.Nodup := List.nodup_append.mpr
    ⟨List.pairwise_map.mpr ((List.nodup_finRange 3).imp (fun h eq => h (ia eq))),by simp,by
      intro x hx y hy e
      obtain ⟨i,_,rfl⟩ := List.mem_map.mp hx
      exact ab i (e.trans (List.mem_singleton.mp hy))⟩
  have ndW : (W ++ C).Nodup := List.nodup_append.mpr ⟨by simp [W,uv],ndC,by
    intro x hx y hy e
    rcases (show x = u ∨ x = v by simpa [W] using hx) with rfl | rfl
    · rcases inc y hy with ⟨i,hi⟩ | rfl
      · exact ua i (e.trans hi.symm)
      · exact ub e
    · rcases inc y hy with ⟨i,hi⟩ | rfl
      · exact va i (e.trans hi.symm)
      · exact vb e⟩
  have nd : bag.Nodup := List.nodup_append.mpr
    ⟨List.pairwise_map.mpr ((List.nodup_finRange 5).imp (fun h eq => h (ip eq))),ndW,by
      intro x hx y hy e
      obtain ⟨i,_,rfl⟩ := List.mem_map.mp hx
      rcases List.mem_append.mp hy with wy | cy
      · rcases (show y = u ∨ y = v by simpa [W] using wy) with rfl | rfl
        · exact pu i e
        · exact pv i e
      · rcases inc y cy with ⟨j,hj⟩ | rfl
        · exact pa i j (e.trans hj.symm)
        · exact pb i e⟩
  let f : Fin 11 → Fin n := inList bag ∘ Fin.cast size.symm
  have castInj : Function.Injective (Fin.cast size.symm) :=
    fun _ _ h => Fin.ext (congrArg (fun i : Fin bag.length => i.val) h)
  have fi := (inList_injective bag nd).comp castInj
  have onP (u : Fin 11) (j : Fin 5) (h : u.val = j.val) : f u = p j := by
    have eq : u = j.castLE (by decide : 5 ≤ 11) := Fin.ext h
    rw [eq]
    change bag[j.val]'(by rw [size]; exact Nat.lt_trans j.isLt (by decide)) = _
    rw [List.getElem_append_left (by simp [P,j.isLt])]
    simp [P]
  have midF : f 9 = a 2 := rfl
  refine ⟨f ∘ redPathCycleOrder gap,
    fi.comp (redPathCycleOrder_injective gap), fun i => ?_⟩
  have ends : ∀ g : Fin 4,
      redPathCycleOrder g 0 = 5 ∧ redPathCycleOrder g 1 = 10 ∧
      redPathCycleOrder g 2 = 6 ∧ redPathCycleOrder g 3 = 7 ∧
      redPathCycleOrder g 4 = 0 ∧ redPathCycleOrder g 9 = 4 ∧ redPathCycleOrder g 10 = 8 :=
    by decide
  by_cases h : 4 ≤ i.val ∧ i.val ≤ 8
  · change R.Adj (f (redPathCycleOrder gap i)) (f (redPathCycleOrder gap (next i)))
    rcases redPathCycleOrder_middle gap i h.1 h.2 with ⟨hu,hv⟩ | ⟨hu,hv⟩ | ⟨j,ne,hu,hv⟩
    · rw [onP _ gap.castSucc hu,hv,midF]
      exact mid.1
    · rw [hu,midF,onP _ gap.succ hv]
      exact R.symmetric mid.2
    · rw [onP _ j.castSucc hu,onP _ j.succ hv]
      exact walk j ne
  · have e : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 9 ∨ i = 10 := by
      have dec : ∀ i : Fin 11, ¬ (4 ≤ i.val ∧ i.val ≤ 8) →
          i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 9 ∨ i = 10 := by decide
      exact dec i h
    obtain ⟨e0,e1,e2,e3,e4,e9,e10⟩ := ends gap
    rcases e with rfl | rfl | rfl | rfl | rfl | rfl
    · change R.Adj (f (redPathCycleOrder gap 0)) (f (redPathCycleOrder gap 1))
      rw [e0,e1]; exact right.1
    · change R.Adj (f (redPathCycleOrder gap 1)) (f (redPathCycleOrder gap 2))
      rw [e1,e2]; exact R.symmetric right.2
    · change R.Adj (f (redPathCycleOrder gap 2)) (f (redPathCycleOrder gap 3))
      rw [e2,e3]; exact first.1
    · change R.Adj (f (redPathCycleOrder gap 3)) (f (redPathCycleOrder gap 4))
      rw [e3,e4]; exact R.symmetric first.2
    · change R.Adj (f (redPathCycleOrder gap 9)) (f (redPathCycleOrder gap 10))
      rw [e9,e10]; exact last.1
    · change R.Adj (f (redPathCycleOrder gap 10)) (f (redPathCycleOrder gap 0))
      rw [e10,e0]; exact R.symmetric last.2

private theorem Stable17Exterior.five_low_with_two_paths {colour : EdgeColouring 41} {red : Fin 3}
    {C : BlueCliquePair colour red 7 b} {hsym : ∀ u v, colour u v = colour v u}
    (E : Stable17Exterior C hsym) (havoid : ¬ MonochromaticC11 colour) (hb : 9 ≤ b)
    (p : Fin 5 → Fin 41) (inj : Function.Injective p) (pm : ∀ i, p i ∈ E.P)
    (low : ∀ i, (colourGraph colour hsym C.blue).neighbourCountOn C.left (p i) ≤ 2)
    (u v : Fin 41) (hu : u ∈ E.W) (hv : v ∈ E.W) (ne : u ≠ v)
    (du : 4 ≤ (colourGraph colour hsym red).neighbourCountOn C.left u)
    (dv : 4 ≤ (colourGraph colour hsym red).neighbourCountOn C.left v)
    (gap : Fin 4)
    (walk : ∀ i : Fin 4, i ≠ gap →
      (colourGraph colour hsym red).Adj (p i.castSucc) (p i.succ)) : False := by
  let R := colourGraph colour hsym red
  let B := colourGraph colour hsym C.blue
  have deg (i : Fin 5) : 5 ≤ R.neighbourCountOn C.left (p i) := by
    have sum := red_degree_from_small_blue _ (pm i)
    have dd := low i
    change R.neighbourCountOn C.left (p i) + B.neighbourCountOn C.left (p i) = 7 at sum
    change B.neighbourCountOn C.left (p i) ≤ 2 at dd
    omega
  let a₁ (i : Fin 3) : Fin 41 := ([v,p 4,p gap.castSucc] : List (Fin 41))[i.val]'i.isLt
  let a₂ (i : Fin 3) : Fin 41 := ([p 0,u,p gap.succ] : List (Fin 41))[i.val]'i.isLt
  obtain ⟨pick, hi, h⟩ := R.commonNeighbour_representatives C.left a₁ a₂ (by
    intro i
    rcases (show ∀ i : Fin 3, i = 0 ∨ i = 1 ∨ i = 2 by decide) i with rfl | rfl | rfl
    · change 0 < R.commonNeighbourCountOn C.left v (p 0)
      have l := R.commonNeighbourCountOn_lower C.left v (p 0)
      have := deg 0
      change 4 ≤ R.neighbourCountOn C.left v at dv
      omega
    · change 1 < R.commonNeighbourCountOn C.left (p 4) u
      have l := R.commonNeighbourCountOn_lower C.left (p 4) u
      have := deg 4
      change 4 ≤ R.neighbourCountOn C.left u at du
      omega
    · change 2 < R.commonNeighbourCountOn C.left (p gap.castSucc) (p gap.succ)
      have l := R.commonNeighbourCountOn_lower C.left (p gap.castSucc) (p gap.succ)
      have := deg gap.castSucc
      have := deg gap.succ
      omega)
  obtain ⟨site,hU,hV,_⟩ := R.exists_commonNeighbourOn_avoiding C.right u v [] (by
    have h := E.W_red_common hb u hu v hv
    change 5 ≤ R.commonNeighbourCountOn C.right u v at h
    simp
    omega)
  apply havoid ((monochromatic_iff_colour_graph colour hsym).mpr ⟨red,?_⟩)
  exact red_cycle_five_and_two p u v (C.left ∘ pick) (C.right site)
    inj (C.left_injective.comp hi) ne (fun i eq => E.separate _ (pm i) (eq ▸ hu))
    (fun i eq => E.separate _ (pm i) (eq ▸ hv))
    (fun i j => E.fresh_left _ (List.mem_append_left _ (pm i)) (pick j))
    (fun j => E.fresh_left _ (List.mem_append_right _ hu) (pick j))
    (fun j => E.fresh_left _ (List.mem_append_right _ hv) (pick j))
    (fun i => E.fresh_right _ (List.mem_append_left _ (pm i)) site)
    (E.fresh_right _ (List.mem_append_right _ hu) site)
    (E.fresh_right _ (List.mem_append_right _ hv) site) (fun j => C.disjoint (pick j) site)
    gap walk (h 0) (h 1) (h 2) ⟨hU,hV⟩

private theorem Stable17Exterior.five_low_not_red_clique {colour : EdgeColouring 41} {red : Fin 3}
    {C : BlueCliquePair colour red 7 b} {hsym : ∀ u v, colour u v = colour v u}
    (E : Stable17Exterior C hsym) (havoid : ¬ MonochromaticC11 colour) (hb : 9 ≤ b)
    (L : List (Fin 41)) (nd : L.Nodup) (sub : L ⊆ E.P) (size : 5 ≤ L.length)
    (low : ∀ u ∈ L, (colourGraph colour hsym C.blue).neighbourCountOn C.left u ≤ 2)
    (u v : Fin 41) (hu : u ∈ E.W) (hv : v ∈ E.W) (ne : u ≠ v)
    (du : 4 ≤ (colourGraph colour hsym red).neighbourCountOn C.left u)
    (dv : 4 ≤ (colourGraph colour hsym red).neighbourCountOn C.left v)
    (clique : ∀ x ∈ L, ∀ y ∈ L, x ≠ y → (colourGraph colour hsym red).Adj x y) : False := by
  let p : Fin 5 → Fin 41 := inList L ∘ Fin.castLE size
  have pinj : Function.Injective p := (inList_injective L nd).comp
    (fun _ _ e => Fin.ext (congrArg (fun i : Fin L.length => i.val) e))
  have pm (i : Fin 5) : p i ∈ L := inList_mem _ _
  apply E.five_low_with_two_paths havoid hb p pinj (fun i => sub (pm i)) (fun i => low _ (pm i))
    u v hu hv ne du dv 0
  intro i _
  exact clique _ (pm _) _ (pm _) (fun e => by
    have eq := congrArg (fun i : Fin 5 => i.val) (pinj e)
    simp at eq)

/-- Six low-blue vertices of P and eleven eligible vertices of W
would give an eighteen-vertex red stable after at most one deletion. -/
theorem Stable17Exterior.exclude_large_low_blue_groups {colour : EdgeColouring 41} {red : Fin 3}
    {C : BlueCliquePair colour red 7 10} {hsym : ∀ u v, colour u v = colour v u}
    (E : Stable17Exterior C hsym) (K : GreenStarCut C) (havoid : ¬ MonochromaticC11 colour)
    (L M : List (Fin 41)) (ndL : L.Nodup) (ndM : M.Nodup) (subL : L ⊆ E.P) (subM : M ⊆ E.W)
    (nL : 6 ≤ L.length) (nM : 11 ≤ M.length) (sum : 19 ≤ L.length + E.W.length)
    (dL : ∀ v ∈ L, (colourGraph colour hsym C.blue).neighbourCountOn C.left v ≤ 2)
    (dM : ∀ v ∈ M, (colourGraph colour hsym C.blue).neighbourCountOn C.left v ≤ 3) : False := by
  classical
  let R := colourGraph colour hsym red
  let B := colourGraph colour hsym C.blue
  have redL := E.group17_no_red_low_blue_group havoid L ndL subL nL dL
  have good (p) (hp : p ∈ L) : 5 ≤ R.neighbourCountOn C.left p := by
    have h := red_degree_from_small_blue p (subL hp)
    change R.neighbourCountOn C.left p + B.neighbourCountOn C.left p = 7 at h
    have cap := dL p hp
    change B.neighbourCountOn C.left p ≤ 2 at cap
    omega
  have wBound := ndM.length_le_of_subset subM
  have rsize : 6 ≤ E.W.length := by omega
  by_cases cut : ∃ p ∈ L, ∃ w ∈ E.W, R.Adj p w
  · obtain ⟨p,hp,w,hw,e⟩ := cut
    have er := List.length_erase (a := w) (l := E.W)
    rw [ite_eq_left hw] at er
    apply E.no_red_join_lists havoid L (E.W.erase w) ndL (E.W_nodup.erase _) subL
      (fun _ h => List.mem_of_mem_erase h) rsize (by omega) redL
    intro q hq v hv f
    have mem := E.W_nodup.mem_erase_iff.mp hv
    exact mem.1 ((E.at_most_one_red_relay K havoid (by decide) 3 L M subL subM ndM nM
      good dM p q w v hp hq hw mem.2 e f).symm)
  · exact E.no_large_red_join havoid L ndL subL rsize (by omega) redL
      (fun p hp w hw e => cut ⟨p,hp,w,hw,e⟩)

/-- The sparse red path certificate and the two-endpoint relay close
the regular core when at most three exterior vertices have blue degree
at least three in the small clique. -/
theorem Stable17Exterior.exclude_at_most_three_high {colour : EdgeColouring 41} {red : Fin 3}
    {C : BlueCliquePair colour red 7 10} {hsym : ∀ u v, colour u v = colour v u}
    (E : Stable17Exterior C hsym) (K : GreenStarCut C) (havoid : ¬ MonochromaticC11 colour)
    (few : (E.P ++ E.W).countP (fun v => decide
      (3 ≤ (colourGraph colour hsym C.blue).neighbourCountOn C.left v)) ≤ 3) : False := by
  classical
  let B := colourGraph colour hsym C.blue
  let R := colourGraph colour hsym red
  let G := colourGraph colour hsym C.green
  let low (v : Fin 41) := decide (B.neighbourCountOn C.left v ≤ 2)
  let L := E.P.filter low
  let M := E.W.filter low
  have lp (v) (hv : v ∈ L) : v ∈ E.P ∧ B.neighbourCountOn C.left v ≤ 2 := by simpa [L,low] using hv
  have mw (v) (hv : v ∈ M) : v ∈ E.W ∧ B.neighbourCountOn C.left v ≤ 2 := by simpa [M,low] using hv
  have lNd : L.Nodup := List.Pairwise.filter _ E.P_nodup
  have mNd : M.Nodup := List.Pairwise.filter _ E.W_nodup
  have subL : L ⊆ E.P := fun u h => (lp u h).1
  have subM : M ⊆ E.W := fun u h => (mw u h).1
  have good (p : Fin 41) (hp : p ∈ L) : 5 ≤ R.neighbourCountOn C.left p := by
    have sum := red_degree_from_small_blue p (subL hp)
    change R.neighbourCountOn C.left p + B.neighbourCountOn C.left p = 7 at sum
    have lo := (lp p hp).2
    omega
  have budget (xs : List (Fin 41)) :
      xs.length = (xs.filter low).length + xs.countP (fun v => decide (3 ≤ B.neighbourCountOn C.left v)) := by
    have eq : (fun u => !low u) = (fun u => decide (3 ≤ B.neighbourCountOn C.left u)) := by
      funext u
      by_cases h : B.neighbourCountOn C.left u ≤ 2
      · simp [low,h,show ¬ 3 ≤ B.neighbourCountOn C.left u by omega]
      · simp [low,h,show 3 ≤ B.neighbourCountOn C.left u by omega]
    simpa only [List.countP_eq_length_filter,Bool.decide_coe,decide_not,eq] using
      List.length_eq_countP_add_countP low (l := xs)
  have pBudget := budget E.P
  have wBudget := budget E.W
  change E.P.length = L.length + _ at pBudget
  change E.W.length = M.length + _ at wBudget
  change (E.P ++ E.W).countP (fun v => decide (3 ≤ B.neighbourCountOn C.left v)) ≤ 3 at few
  rw [List.countP_append] at few
  have total := E.total
  have cap := E.W_bound
  have LMin : 4 ≤ L.length := by omega
  by_cases big : 6 ≤ L.length
  · have redL := E.group17_no_red_low_blue_group havoid L lNd subL big (fun v hv => (lp v hv).2)
    have lcap : L.length ≤ 10 := by
      apply Classical.byContradiction
      intro ht
      apply havoid ((monochromatic_iff_colour_graph colour hsym).mpr
        ⟨C.blue,containsC11_of_clique_list L lNd (by omega) ?_⟩)
      intro u hu v hv ne
      exact adj_blue_of_no_red_green C.red_ne_blue C.red_ne_green C.blue_ne_green ne
        (redL _ hu _ hv) (E.P_no_green _ (subL hu) _ (subL hv))
    exact E.exclude_large_low_blue_groups K havoid L M lNd mNd subL subM big
      (by omega) (by omega) (fun v hv => (lp v hv).2)
      (fun v hv => Nat.le_trans (mw v hv).2 (by decide : 2 ≤ 3))
  · have wLarge : 16 ≤ E.W.length := by omega
    have mLarge : 13 ≤ M.length := by omega
    have cross (p) (hp : p ∈ L) (w) (hw : w ∈ E.W) : ¬ R.Adj p w :=
      E.no_red_edge_of_twelve K havoid (by decide) 2 M mNd (by omega)
        subM (fun v hv => (mw v hv).2) p (subL hp) (Nat.le_trans (by decide : 4 ≤ 5) (good p hp)) w hw
    by_cases pSmall : E.P.length ≤ 7
    · obtain ⟨p,hp,_⟩ := find_outside (used := []) lNd (by simp; omega)
      exact E.no_large_red_join havoid [p] (by simp) (fun u h => (List.mem_singleton.mp h).symm ▸ subL hp)
        (by omega) (by simp; omega)
        (fun u hu v hv => by rw [List.mem_singleton.mp hu,List.mem_singleton.mp hv]; exact R.loopless _)
        (fun u hu v hv => by rw [List.mem_singleton.mp hu]; exact cross p hp v hv)
    have lsize : 5 ≤ L.length := by omega
    let V := M.filter fun v => decide (G.neighbourCountOn C.left v ≤ 1)
    have vmin : 3 ≤ V.length := by
      have h := E.low_green_on_left K havoid (by decide) (by omega) M subM mNd
      change M.length ≤ V.length + 10 at h
      omega
    have vNd : V.Nodup := List.Pairwise.filter _ mNd
    obtain ⟨u,hu,_⟩ := find_outside (used := []) vNd (by simp; omega)
    obtain ⟨v,hv,ne⟩ := find_outside (used := [u]) vNd (by simp; omega)
    have red4 (w) (hw : w ∈ V) :
        w ∈ E.W ∧ 4 ≤ (colourGraph colour hsym red).neighbourCountOn C.left w := by
      have hm := (List.mem_filter.mp hw).1
      have wg : G.neighbourCountOn C.left w ≤ 1 := by simpa [V] using (List.mem_filter.mp hw).2
      have wb := (mw w hm).2
      have sum := colour_neighbourCountOn_sum colour hsym C.left w
        (E.fresh_left w (List.mem_append_right _ (subM hm))) red C.blue C.green
        C.red_ne_blue C.red_ne_green C.blue_ne_green
      change R.neighbourCountOn C.left w + B.neighbourCountOn C.left w + G.neighbourCountOn C.left w = 7 at sum
      exact ⟨subM hm,show 4 ≤ R.neighbourCountOn C.left w by omega⟩
    obtain ⟨x,hx,y,hy,xy,none⟩ : ∃ x ∈ L, ∃ y ∈ L, x ≠ y ∧ ¬ R.Adj x y := by
      apply Classical.byContradiction
      intro hn
      exact E.five_low_not_red_clique havoid (by decide) L lNd subL lsize
        (fun p hp => (lp p hp).2) u v (red4 u hu).1 (red4 v hv).1
        (fun e => ne (List.mem_singleton.mpr e.symm)) (red4 u hu).2 (red4 v hv).2
        (fun x hx y hy hxy => Classical.byContradiction fun he => hn ⟨x,hx,y,hy,hxy,he⟩)
    have sub : [x,y] ⊆ L := by
      intro p hp
      rcases (show p = x ∨ p = y by simpa using hp) with rfl | rfl
      · exact hx
      · exact hy
    apply E.no_large_red_join havoid [x,y] (by simp [xy]) (fun _ h => subL (sub h))
      (by omega) (by simp; omega) _ (fun p hp w hw => cross p (sub hp) w hw)
    intro a ha b hb e
    rcases (show a = x ∨ a = y by simpa using ha) with ea | ea <;>
      rcases (show b = x ∨ b = y by simpa using hb) with eb | eb <;> rw [ea,eb] at e
    · exact R.loopless _ e
    · exact none e
    · exact none (R.symmetric e)
    · exact R.loopless _ e

/-- The remaining regular core can have six low-blue vertices in P
only when P has at least twelve vertices. -/
theorem Stable17Exterior.low_P_bound_of_at_most_eleven {colour : EdgeColouring 41} {red : Fin 3}
    {C : BlueCliquePair colour red 7 10} {hsym : ∀ u v, colour u v = colour v u}
    (E : Stable17Exterior C hsym) (K : GreenStarCut C) (havoid : ¬ MonochromaticC11 colour)
    (few : (E.P ++ E.W).countP (fun v => decide
      (4 ≤ (colourGraph colour hsym C.blue).neighbourCountOn C.left v)) ≤ 2)
    (small : E.P.length ≤ 11) :
    (E.P.filter (fun v => decide
      ((colourGraph colour hsym C.blue).neighbourCountOn C.left v ≤ 2))).length ≤ 5 := by
  classical
  let B := colourGraph colour hsym C.blue
  let L := E.P.filter fun v => decide (B.neighbourCountOn C.left v ≤ 2)
  let eligible (v : Fin 41) := decide (B.neighbourCountOn C.left v ≤ 3)
  let M := E.W.filter eligible
  have mtotal := List.length_eq_countP_add_countP eligible (l := E.W)
  have e : (fun v => !eligible v) = (fun v => decide (4 ≤ B.neighbourCountOn C.left v)) := by
    funext v
    by_cases h : B.neighbourCountOn C.left v ≤ 3
    · simp [eligible,h,show ¬ 4 ≤ B.neighbourCountOn C.left v by omega]
    · simp [eligible,h,show 4 ≤ B.neighbourCountOn C.left v by omega]
  simp only [Bool.decide_coe,decide_not,e,List.countP_eq_length_filter (p := eligible)] at mtotal
  change E.W.length = M.length + _ at mtotal
  change (E.P ++ E.W).countP (fun v => decide (4 ≤ B.neighbourCountOn C.left v)) ≤ 2 at few
  rw [List.countP_append] at few
  have total := E.total
  have p (u) (h : u ∈ L) : u ∈ E.P ∧ B.neighbourCountOn C.left u ≤ 2 := by simpa [L] using h
  have w (u) (h : u ∈ M) : u ∈ E.W ∧ B.neighbourCountOn C.left u ≤ 3 := by simpa [M,eligible] using h
  change L.length ≤ 5
  apply Classical.byContradiction
  intro large
  exact E.exclude_large_low_blue_groups K havoid L M (List.Pairwise.filter _ E.P_nodup)
    (List.Pairwise.filter _ E.W_nodup) (fun u h => (p u h).1) (fun u h => (w u h).1)
    (by omega) (by omega) (by omega) (fun u h => (p u h).2) (fun u h => (w u h).2)


private theorem injective_cons {f : Fin k → Fin n} {x : Fin n}
    (hf : Function.Injective f) (fresh : ∀ i, f i ≠ x) :
    Function.Injective (Fin.cases x f) := by
  intro i j e
  induction i using Fin.cases with
  | zero =>
    induction j using Fin.cases with
    | zero => rfl
    | succ j => exact False.elim (fresh j e.symm)
  | succ i =>
    induction j using Fin.cases with
    | zero => exact False.elim (fresh i e)
    | succ j => exact congrArg Fin.succ (hf e)

private theorem alternating_from_low_neighbours {R : Graph n} (A : Fin 7 → Fin n)
    (hA : Function.Injective A) (f : Fin 6 → Fin n)
    (hf : Function.Injective f) (fresh : ∀ i j, f i ≠ A j)
    (first : 2 ≤ R.neighbourCountOn A (f 0))
    (last : 3 ≤ R.neighbourCountOn A (f 5))
    (inner : ∀ i : Fin 4, 6 ≤ R.neighbourCountOn A (f i.succ.castSucc)) :
    Nonempty (R.SimplePath 10 (f 0) (f 5)) := by
  let order (i : Fin 5) : Fin 5 := ([0,4,1,2,3] : List (Fin 5))[i.val]'i.isLt
  let inv (i : Fin 5) : Fin 5 := ([0,2,3,4,1] : List (Fin 5))[i.val]'i.isLt
  have hi : ∀ i, order (inv i) = i := by decide
  have inj : Function.Injective inv := fun _ _ e => (hi _).symm.trans ((congrArg order e).trans (hi _))
  let s (i : Fin 5) := f (order i).castSucc
  let t (i : Fin 5) := f (order i).succ
  obtain ⟨pick, hPick, edges⟩ := R.commonNeighbour_representatives A s t (by
    intro i
    have lower := R.commonNeighbourCountOn_lower A (s i) (t i)
    rcases (show ∀ i : Fin 5, i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 by decide) i with
      rfl | rfl | rfl | rfl | rfl
    · change 0 < R.commonNeighbourCountOn A (f 0) (f 1)
      have h : 6 ≤ R.neighbourCountOn A (f 1) := inner 0
      change R.neighbourCountOn A (f 0) + R.neighbourCountOn A (f 1) ≤
        7 + R.commonNeighbourCountOn A (f 0) (f 1) at lower
      omega
    · have h : 6 ≤ R.neighbourCountOn A (f 4) := inner 3
      change 1 < R.commonNeighbourCountOn A (f 4) (f 5)
      change R.neighbourCountOn A (f 4) + R.neighbourCountOn A (f 5) ≤
        7 + R.commonNeighbourCountOn A (f 4) (f 5) at lower
      omega
    · have h : 6 ≤ R.neighbourCountOn A (f 1) := inner 0
      have h' : 6 ≤ R.neighbourCountOn A (f 2) := inner 1
      change R.neighbourCountOn A (f 1) + R.neighbourCountOn A (f 2) ≤
        7 + R.commonNeighbourCountOn A (f 1) (f 2) at lower
      change 2 < R.commonNeighbourCountOn A (f 1) (f 2)
      omega
    · have h : 6 ≤ R.neighbourCountOn A (f 2) := inner 1
      have h' : 6 ≤ R.neighbourCountOn A (f 3) := inner 2
      change R.neighbourCountOn A (f 2) + R.neighbourCountOn A (f 3) ≤
        7 + R.commonNeighbourCountOn A (f 2) (f 3) at lower
      change 3 < R.commonNeighbourCountOn A (f 2) (f 3)
      omega
    · have h : 6 ≤ R.neighbourCountOn A (f 3) := inner 2
      have h' : 6 ≤ R.neighbourCountOn A (f 4) := inner 3
      change R.neighbourCountOn A (f 3) + R.neighbourCountOn A (f 4) ≤
        7 + R.commonNeighbourCountOn A (f 3) (f 4) at lower
      change 4 < R.commonNeighbourCountOn A (f 3) (f 4)
      omega)
  have use (i : Fin 5) : R.commonProfile A (f i.castSucc) (f i.succ) (pick (inv i)) = true := by
    have h := edges (inv i)
    change R.Adj (f (order (inv i)).castSucc) (A (pick (inv i))) ∧
      R.Adj (f (order (inv i)).succ) (A (pick (inv i))) at h
    rw [hi i] at h
    simpa [Graph.commonProfile,Graph.neighbourProfile] using h
  obtain ⟨p,_⟩ := R.alternatingPath_of_representatives A f hA hf fresh (pick ∘ inv) (hPick.comp inj) use
  exact ⟨p⟩

theorem Stable17Exterior.blue_to_low_clique {colour : EdgeColouring 41} {red : Fin 3}
    {C : BlueCliquePair colour red 7 10} {hsym : ∀ u v, colour u v = colour v u}
    (E : Stable17Exterior C hsym) (havoid : ¬ MonochromaticC11 colour)
    (L S : List (Fin 41)) (sub : L ⊆ E.P) (sSub : S ⊆ L) (nd : S.Nodup) (size : 5 ≤ S.length)
    (dL : ∀ y ∈ L, (colourGraph colour hsym C.blue).neighbourCountOn C.left y ≤ 4)
    (dS : ∀ y ∈ S, (colourGraph colour hsym C.blue).neighbourCountOn C.left y ≤ 1)
    (x y : Fin 41) (hx : x ∈ E.P) (hxl : x ∉ L) (hy : y ∈ L)
    (small : (colourGraph colour hsym C.blue).neighbourCountOn C.left x ≤ 5) :
    (colourGraph colour hsym C.blue).Adj x y := by
  classical
  let R := colourGraph colour hsym red
  let B := colourGraph colour hsym C.blue
  have ne : x ≠ y := fun h => hxl (h.symm ▸ hy)
  apply adj_blue_of_no_red_green C.red_ne_blue C.red_ne_green C.blue_ne_green
    ne _ (E.P_no_green _ hx _ (sub hy))
  intro edge
  let middle := S.erase y
  have len : 4 ≤ middle.length := by
    change 4 ≤ (S.erase y).length
    rw [List.length_erase]
    split <;> omega
  let q : Fin 4 → Fin 41 := inList middle ∘ Fin.castLE len
  have qS (i : Fin 4) : q i ∈ S := List.mem_of_mem_erase (inList_mem _ _)
  have qi : Function.Injective q := (inList_injective middle (nd.erase _)).comp
    (fun _ _ h => Fin.ext (congrArg (fun i : Fin middle.length => i.val) h))
  have qy (i : Fin 4) : q i ≠ y := (nd.mem_erase_iff.mp (inList_mem _ _)).1
  let tail : Fin 5 → Fin 41 := Fin.lastCases y q
  let f : Fin 6 → Fin 41 := Fin.cases x tail
  have tailL (i : Fin 5) : tail i ∈ L := by
    induction i using Fin.lastCases with
    | last => exact hy
    | cast i => simpa only [tail,Fin.lastCases_castSucc] using sSub (qS i)
  have fi : Function.Injective f :=
    injective_cons (injective_lastCases y qi qy) (fun i e => hxl (e ▸ tailL i))
  have fm (i : Fin 6) : f i ∈ E.P := by
    induction i using Fin.cases with
    | zero => exact hx
    | succ i => exact sub (tailL i)
  have rx : 2 ≤ R.neighbourCountOn C.left x := by
    have sum := red_degree_from_small_blue x hx
    change R.neighbourCountOn C.left x + B.neighbourCountOn C.left x = 7 at sum
    change B.neighbourCountOn C.left x ≤ 5 at small
    omega
  have ry : 3 ≤ R.neighbourCountOn C.left y := by
    have sum := red_degree_from_small_blue y (sub hy)
    have d := dL y hy
    change R.neighbourCountOn C.left y + B.neighbourCountOn C.left y = 7 at sum
    change B.neighbourCountOn C.left y ≤ 4 at d
    omega
  have rm (i : Fin 4) : 6 ≤ R.neighbourCountOn C.left (f i.succ.castSucc) := by
    have eq : f i.succ.castSucc = q i := by
      have v : i.succ.castSucc = i.castSucc.succ := rfl
      rw [v]
      simp only [f,Fin.cases_succ,tail,Fin.lastCases_castSucc]
    rw [eq]
    have sum := red_degree_from_small_blue _ (sub (sSub (qS i)))
    have d := dS _ (qS i)
    change R.neighbourCountOn C.left (q i) + B.neighbourCountOn C.left (q i) = 7 at sum
    change B.neighbourCountOn C.left (q i) ≤ 1 at d
    omega
  obtain ⟨path⟩ := alternating_from_low_neighbours C.left C.left_injective f fi
    (fun i => E.fresh_left _ (List.mem_append_left _ (fm i))) rx ry rm
  exact havoid ((monochromatic_iff_colour_graph colour hsym).mpr
    ⟨red,containsC11_of_ten_path path (R.symmetric edge)⟩)

private def cliqueJoinEdge (k : Nat) (u v : Fin 11) : Bool :=
  decide (u ≠ v ∧ (u.val < k ∨ v.val < k))

private theorem clique_join_check : ∀ k : Fin 11, 6 ≤ k.val →
    checksPath (cliqueJoinEdge k.val) 0 1 10 (finitePath (cliqueJoinEdge k.val) 0 1 10) = true :=
  by decide

theorem cycle_of_large_clique_join {G : Graph n} (L M : List (Fin n))
    (ndL : L.Nodup) (ndM : M.Nodup) (disjoint : ∀ x ∈ L, x ∉ M)
    (lo : 6 ≤ L.length) (hi : L.length ≤ 10) (size : 11 ≤ L.length + M.length)
    (clique : ∀ x ∈ L, ∀ y ∈ L, x ≠ y → G.Adj x y)
    (cross : ∀ x ∈ L, ∀ y ∈ M, G.Adj x y) : ContainsC11 G := by
  let k := L.length
  let f (i : Fin 11) : Fin n :=
    if h : i.val < k then inList L ⟨i.val,h⟩ else inList M ⟨i.val-k, by have := i.isLt; omega⟩
  have left (i) (h : i.val < k) : f i = inList L ⟨i.val,h⟩ := dite_eq_left h
  have right (i) (h : ¬ i.val < k) : f i = inList M ⟨i.val-k, by have := i.isLt; omega⟩ :=
    dite_eq_right h
  have fi : Function.Injective f := by
    intro u v eq
    by_cases hu : u.val < k <;> by_cases hv : v.val < k
    · rw [left _ hu,left _ hv] at eq
      exact Fin.ext (congrArg (fun i : Fin L.length => i.val) (inList_injective L ndL eq))
    · rw [left _ hu,right _ hv] at eq
      exact False.elim (disjoint _ (inList_mem _ _) (eq.symm ▸ inList_mem _ _))
    · rw [right _ hu,left _ hv] at eq
      exact False.elim (disjoint _ (inList_mem _ _) (eq ▸ inList_mem _ _))
    · rw [right _ hu,right _ hv] at eq
      have e := congrArg (fun i : Fin M.length => i.val) (inList_injective M ndM eq)
      change u.val-k = v.val-k at e
      exact Fin.ext (by omega)
  have medge (u v) (h : cliqueJoinEdge k u v = true) : G.Adj (f u) (f v) := by
    obtain ⟨ne,loc⟩ := of_decide_eq_true h
    by_cases hu : u.val < k <;> by_cases hv : v.val < k
    · rw [left _ hu,left _ hv]
      exact clique _ (inList_mem _ _) _ (inList_mem _ _) (fun e =>
        ne (Fin.ext (congrArg (fun i : Fin L.length => i.val) (inList_injective L ndL e))))
    · rw [left _ hu,right _ hv]
      exact cross _ (inList_mem _ _) _ (inList_mem _ _)
    · rw [right _ hu,left _ hv]
      exact G.symmetric (cross _ (inList_mem _ _) _ (inList_mem _ _))
    · exact False.elim (loc.elim hu hv)
  obtain ⟨p,_⟩ := lift_checked_path f fi _ medge _ 0 1 10 (clique_join_check ⟨k,by omega⟩ lo)
  exact containsC11_of_ten_path p (medge 1 0 (by
    change decide ((1 : Fin 11) ≠ 0 ∧ (1 < k ∨ 0 < k)) = true
    exact decide_eq_true ⟨by decide,Or.inr (by omega)⟩))

private theorem Stable17Exterior.at_most_one_six_attachment {colour : EdgeColouring 41} {red : Fin 3}
    {C : BlueCliquePair colour red 7 10} {hsym : ∀ u v, colour u v = colour v u}
    (E : Stable17Exterior C hsym) (havoid : ¬ MonochromaticC11 colour)
    (four : 4 ≤ (E.P ++ E.W).countP (fun v => decide
      (3 ≤ (colourGraph colour hsym C.blue).neighbourCountOn C.left v)))
    (u v : Fin 41) (hu : u ∈ E.P ++ E.W) (hv : v ∈ E.P ++ E.W)
    (du : 6 ≤ (colourGraph colour hsym C.blue).neighbourCountOn C.left u)
    (dv : 6 ≤ (colourGraph colour hsym C.blue).neighbourCountOn C.left v) : u = v := by
  classical
  let B := colourGraph colour hsym C.blue
  let H := (E.P ++ E.W).filter fun v => decide (3 ≤ B.neighbourCountOn C.left v)
  have hLen : 4 ≤ H.length := by simpa only [H,← List.countP_eq_length_filter] using four
  have hAll : (E.P ++ E.W).Nodup :=
    List.nodup_append.mpr ⟨E.P_nodup,E.W_nodup,fun x hx y hy e => E.separate x hx (e ▸ hy)⟩
  have hd : H.Nodup := List.Pairwise.filter _ hAll
  have hp (x) (h : x ∈ H) : x ∈ E.P ++ E.W ∧ 3 ≤ B.neighbourCountOn C.left x :=
    by simpa only [H,List.mem_filter,decide_eq_true_eq] using h
  apply Classical.byContradiction
  intro neq
  obtain ⟨s,hs,ns⟩ := find_outside (used := [u,v]) hd (by simp; omega)
  obtain ⟨t,ht,nt⟩ := find_outside (used := [u,v,s]) hd (by simp; omega)
  let f : Fin 4 → Fin 41 := inList [u,v,s,t]
  have nd : [u,v,s,t].Nodup := by
    have nsu : u ≠ s := fun e => ns (by simp [e])
    have nsv : v ≠ s := fun e => ns (by simp [e])
    have ntu : u ≠ t := fun e => nt (by simp [e])
    have ntv : v ≠ t := fun e => nt (by simp [e])
    have nts : s ≠ t := fun e => nt (by simp [e])
    simp [neq, nsu,nsv,ntu,ntv,nts]
  have fm (i : Fin 4) : f i ∈ E.P ++ E.W := by
    have h := inList_mem [u,v,s,t] i
    change f i ∈ [u,v,s,t] at h
    rcases (show f i = u ∨ f i = v ∨ f i = s ∨ f i = t by simpa using h) with e | e | e | e
    · exact e.symm ▸ hu
    · exact e.symm ▸ hv
    · exact e.symm ▸ (hp _ hs).1
    · exact e.symm ▸ (hp _ ht).1
  apply havoid ((monochromatic_iff_colour_graph colour hsym).mpr ⟨C.blue,?_⟩)
  exact c11_of_two_six_two_three (G := B) C.left f C.left_injective (inList_injective _ nd)
    (fun i j => E.fresh_left _ (fm i) j)
    (fun i j ne => ⟨fun eq => ne (C.left_injective eq), C.left_clique i j ne⟩) du dv (hp _ hs).2 (hp _ ht).2

/-- With four strong attachments, six low-blue vertices in P force
P to have at most eleven vertices. The only possible vertices outside
the blue join would need two distinct six-neighbour attachments. -/
theorem Stable17Exterior.P_bound_of_large_low_group {colour : EdgeColouring 41} {red : Fin 3}
    {C : BlueCliquePair colour red 7 10} {hsym : ∀ u v, colour u v = colour v u}
    (E : Stable17Exterior C hsym) (havoid : ¬ MonochromaticC11 colour)
    (four : 4 ≤ (E.P ++ E.W).countP (fun v => decide
      (3 ≤ (colourGraph colour hsym C.blue).neighbourCountOn C.left v)))
    (size : 6 ≤ (E.P.filter fun v => decide
      ((colourGraph colour hsym C.blue).neighbourCountOn C.left v ≤ 2)).length) :
    E.P.length ≤ 11 := by
  classical
  let B := colourGraph colour hsym C.blue
  let L := E.P.filter fun v => decide (B.neighbourCountOn C.left v ≤ 2)
  let M := E.P.filter fun v => decide (v ∉ L ∧ B.neighbourCountOn C.left v ≤ 5)
  have l (x : Fin 41) (hx : x ∈ L) : x ∈ E.P ∧ B.neighbourCountOn C.left x ≤ 2 := by simpa [L] using hx
  have m (x : Fin 41) (hx : x ∈ M) : x ∈ E.P ∧ x ∉ L ∧ B.neighbourCountOn C.left x ≤ 5 :=
    by simpa only [M,List.mem_filter,decide_eq_true_eq] using hx
  have ndL : L.Nodup := List.Pairwise.filter _ E.P_nodup
  have ndM : M.Nodup := List.Pairwise.filter _ E.P_nodup
  have sub : L ⊆ E.P := fun x hx => (l x hx).1
  change 6 ≤ L.length at size
  have redFree := E.group17_no_red_low_blue_group havoid L ndL sub size (fun x hx => (l x hx).2)
  have blueL (u) (hu : u ∈ L) (v) (hv : v ∈ L) (ne : u ≠ v) : B.Adj u v :=
    adj_blue_of_no_red_green C.red_ne_blue C.red_ne_green C.blue_ne_green ne
      (redFree _ hu _ hv) (E.P_no_green _ (sub hu) _ (sub hv))
  have no : ¬ ContainsC11 B :=
    fun h => havoid ((monochromatic_iff_colour_graph colour hsym).mpr ⟨C.blue,h⟩)
  have lCap : L.length ≤ 10 := by
    apply Classical.byContradiction
    intro h
    exact no (containsC11_of_clique_list L ndL (by omega) blueL)
  obtain ⟨S,sNd,sSub,sLen,sDeg⟩ : ∃ S : List (Fin 41), S.Nodup ∧ S ⊆ L ∧
      5 ≤ S.length ∧ ∀ y ∈ S, B.neighbourCountOn C.left y ≤ 1 := by
    by_cases h : ∃ x ∈ L, 2 ≤ B.neighbourCountOn C.left x
    · obtain ⟨x,hx,dx⟩ := h
      refine ⟨L.erase x,ndL.erase _,fun _ h => List.mem_of_mem_erase h,?_,?_⟩
      · rw [List.length_erase,ite_eq_left hx]
        omega
      · intro y hy
        have hy' := ndL.mem_erase_iff.mp hy
        exact E.blue_attachment_unique_large havoid L ndL sub (by omega) blueL x hx y hy'.2 hy'.1.symm dx
    · refine ⟨L,ndL,fun _ h => h,by omega,fun x hx => ?_⟩
      have hn : ¬ 2 ≤ B.neighbourCountOn C.left x := fun d => h ⟨x,hx,d⟩
      omega
  have joinBound : L.length + M.length ≤ 10 := by
    apply Classical.byContradiction
    intro large
    exact no (cycle_of_large_clique_join L M ndL ndM (fun x hx hM => (m x hM).2.1 hx)
      size lCap (by omega) blueL (fun y hy x hx =>
        B.symmetric (E.blue_to_low_clique havoid L S sub sSub sNd sLen
          (fun x hx => Nat.le_trans (l x hx).2 (by decide : 2 ≤ 4)) sDeg x y (m x hx).1 (m x hx).2.1 hy (m x hx).2.2)))
  have incl (x) (hx : x ∈ E.P) (dx : B.neighbourCountOn C.left x ≤ 5) : x ∈ L ++ M := by
    by_cases h : x ∈ L
    · exact List.mem_append_left _ h
    · exact List.mem_append_right _ (by simp [M,h,hx,dx])
  by_cases big : ∃ x ∈ E.P, 6 ≤ B.neighbourCountOn C.left x
  · obtain ⟨x,hx,dx⟩ := big
    have eraseSub : E.P.erase x ⊆ L ++ M := by
      intro y hy
      have hm := E.P_nodup.mem_erase_iff.mp hy
      apply incl _ hm.2
      apply Classical.byContradiction
      intro hy'
      exact hm.1 (E.at_most_one_six_attachment havoid four y x (List.mem_append_left _ hm.2)
        (List.mem_append_left _ hx) (show 6 ≤ B.neighbourCountOn C.left y by omega) dx)
    have hn := (E.P_nodup.erase x).length_le_of_subset eraseSub
    rw [List.length_erase,ite_eq_left hx,List.length_append] at hn
    omega
  · have covered : E.P ⊆ L ++ M := by
      intro x hx
      have hn : ¬ 6 ≤ B.neighbourCountOn C.left x := fun h => big ⟨x,hx,h⟩
      exact incl x hx (by omega)
    have hn := E.P_nodup.length_le_of_subset covered
    rw [List.length_append] at hn
    omega

/-- Combining the two blue insertions with the red path bound gives
the low-support cap, irrespective of the size of P. -/
theorem Stable17Exterior.low_P_bound {colour : EdgeColouring 41} {red : Fin 3}
    {C : BlueCliquePair colour red 7 10} {hsym : ∀ u v, colour u v = colour v u}
    (E : Stable17Exterior C hsym) (K : GreenStarCut C) (havoid : ¬ MonochromaticC11 colour)
    (four : 4 ≤ (E.P ++ E.W).countP (fun v => decide
      (3 ≤ (colourGraph colour hsym C.blue).neighbourCountOn C.left v)))
    (few : (E.P ++ E.W).countP (fun v => decide
      (4 ≤ (colourGraph colour hsym C.blue).neighbourCountOn C.left v)) ≤ 2) :
    (E.P.filter (fun v => decide
      ((colourGraph colour hsym C.blue).neighbourCountOn C.left v ≤ 2))).length ≤ 5 := by
  apply Classical.byContradiction
  intro h
  have p := E.P_bound_of_large_low_group havoid four (by omega)
  exact h (E.low_P_bound_of_at_most_eleven K havoid few p)


private def fivePairs (i : Fin 10) : Fin 5 × Fin 5 :=
  ([(0,1),(0,2),(0,3),(0,4),(1,2),(1,3),(1,4),(2,3),(2,4),(3,4)] :
    List (Fin 5 × Fin 5))[i.val]'i.isLt

private def fiveIndex (u v : Fin 5) : Fin 10 :=
  Fin.ofNat 10 (if u.val = 0 then v.val-1 else if u.val = 1 then v.val+2
    else if u.val = 2 then v.val+4 else 9)

private def fiveEdge (mask : Nat) (u v : Fin 5) : Bool :=
  if u = v then false
  else mask.testBit (if u < v then (fiveIndex u v).val else (fiveIndex v u).val)

private theorem fivePair_index : ∀ u v : Fin 5, u < v → fivePairs (fiveIndex u v) = (u,v) := by decide

private def fiveWalk (m : Nat) (word : List (Fin 5)) (gap : Fin 4) : Bool :=
  decide (word.length = 5) && decide word.Nodup &&
    (List.finRange 4).all fun i =>
      i == gap || fiveEdge m (word[i.val]?.getD 0) (word[i.val+1]?.getD 0)

private structure FivePathPattern where
  needed : Nat
  word : List (Fin 5)
  gap : Fin 4

-- A three-edge path and a singleton, or a two-edge path and an edge.
-- The kernel checks each row's word against its own edge mask.
private def fivePathPatterns : List FivePathPattern :=
  [⟨21, [2,1,0,3,4], 3⟩, ⟨22, [1,2,0,3,4], 3⟩, ⟨25, [2,1,0,4,3], 3⟩,
   ⟨26, [1,2,0,4,3], 3⟩, ⟨28, [1,2,3,0,4], 1⟩, ⟨35, [2,0,1,3,4], 3⟩,
   ⟨38, [1,3,0,2,4], 3⟩, ⟨41, [2,3,1,0,4], 0⟩, ⟨42, [1,3,2,0,4], 1⟩,
   ⟨44, [1,3,0,4,2], 3⟩, ⟨50, [0,2,1,3,4], 3⟩, ⟨52, [0,3,1,2,4], 3⟩,
   ⟨56, [0,4,2,1,3], 1⟩, ⟨67, [2,0,1,4,3], 3⟩, ⟨69, [2,3,0,1,4], 0⟩,
   ⟨70, [1,4,2,0,3], 1⟩, ⟨74, [1,4,0,2,3], 3⟩, ⟨76, [1,4,0,3,2], 3⟩,
   ⟨82, [0,2,1,4,3], 3⟩, ⟨84, [0,3,2,1,4], 1⟩, ⟨88, [0,4,1,2,3], 3⟩,
   ⟨98, [0,2,3,1,4], 1⟩, ⟨100, [0,3,1,4,2], 3⟩, ⟨104, [0,4,1,3,2], 3⟩,
   ⟨131, [1,0,2,3,4], 3⟩, ⟨133, [1,0,3,2,4], 3⟩, ⟨137, [1,0,4,2,3], 2⟩,
   ⟨138, [1,3,2,0,4], 0⟩, ⟨140, [1,2,3,0,4], 0⟩, ⟨145, [0,1,2,3,4], 3⟩,
   ⟨148, [0,3,2,1,4], 3⟩, ⟨152, [0,4,1,2,3], 1⟩, ⟨161, [0,1,3,2,4], 3⟩,
   ⟨162, [0,2,3,1,4], 3⟩, ⟨168, [0,4,1,3,2], 1⟩, ⟨193, [0,1,4,2,3], 2⟩,
   ⟨194, [0,2,3,1,4], 2⟩, ⟨196, [0,3,2,1,4], 2⟩, ⟨200, [0,4,1,2,3], 2⟩,
   ⟨208, [0,3,2,1,4], 0⟩, ⟨224, [0,2,3,1,4], 0⟩, ⟨259, [1,0,2,4,3], 3⟩,
   ⟨261, [1,0,3,2,4], 2⟩, ⟨262, [1,3,0,2,4], 0⟩, ⟨265, [1,0,4,2,3], 3⟩,
   ⟨268, [1,2,4,0,3], 0⟩, ⟨273, [0,1,2,4,3], 3⟩, ⟨276, [0,3,1,2,4], 1⟩,
   ⟨280, [0,4,2,1,3], 3⟩, ⟨289, [0,1,3,2,4], 2⟩, ⟨290, [0,2,4,1,3], 2⟩,
   ⟨292, [0,3,1,2,4], 2⟩, ⟨296, [0,4,2,1,3], 2⟩, ⟨304, [0,3,1,2,4], 0⟩,
   ⟨321, [0,1,4,2,3], 3⟩, ⟨322, [0,2,4,1,3], 3⟩, ⟨324, [0,3,1,4,2], 1⟩,
   ⟨352, [0,2,4,1,3], 0⟩, ⟨385, [0,1,3,2,4], 1⟩, ⟨388, [0,3,2,4,1], 3⟩,
   ⟨392, [0,4,2,3,1], 3⟩, ⟨416, [0,1,3,2,4], 0⟩, ⟨448, [0,1,4,2,3], 0⟩,
   ⟨515, [1,0,2,3,4], 2⟩, ⟨517, [1,0,3,4,2], 3⟩, ⟨518, [1,2,0,3,4], 0⟩,
   ⟨521, [1,0,4,3,2], 3⟩, ⟨522, [1,2,0,4,3], 0⟩, ⟨529, [0,1,2,3,4], 2⟩,
   ⟨530, [0,2,1,3,4], 2⟩, ⟨532, [0,3,4,1,2], 2⟩, ⟨536, [0,4,3,1,2], 2⟩,
   ⟨545, [0,1,3,4,2], 3⟩, ⟨546, [0,2,1,3,4], 1⟩, ⟨552, [0,4,3,1,2], 3⟩,
   ⟨560, [0,2,1,3,4], 0⟩, ⟨577, [0,1,4,3,2], 3⟩, ⟨578, [0,2,1,4,3], 1⟩,
   ⟨580, [0,3,4,1,2], 3⟩, ⟨592, [0,2,1,4,3], 0⟩, ⟨641, [0,1,2,3,4], 1⟩,
   ⟨642, [0,2,3,4,1], 3⟩, ⟨648, [0,4,3,2,1], 3⟩, ⟨656, [0,1,2,3,4], 0⟩,
   ⟨704, [0,1,4,3,2], 0⟩, ⟨769, [0,1,2,4,3], 1⟩, ⟨770, [0,2,4,3,1], 3⟩,
   ⟨772, [0,3,4,2,1], 3⟩, ⟨784, [0,1,2,4,3], 0⟩, ⟨800, [0,1,3,4,2], 0⟩]

private def patternFits (m : Nat) (p : FivePathPattern) : Bool :=
  (m &&& p.needed) == p.needed

private theorem five_patterns_valid :
    fivePathPatterns.all (fun p => fiveWalk p.needed p.word p.gap) = true := by decide +kernel

private theorem five_pattern_transfer (m : Nat) {p : FivePathPattern}
    (ok : p ∈ fivePathPatterns) (fits : patternFits m p = true) :
    fiveWalk m p.word p.gap = true := by
  have old := List.all_eq_true.mp five_patterns_valid p ok
  simp only [fiveWalk,Bool.and_eq_true_iff,decide_eq_true_eq] at old ⊢
  obtain ⟨⟨len,nd⟩,walk⟩ := old
  refine ⟨⟨len,nd⟩,List.all_eq_true.mpr fun i hi => ?_⟩
  have h := List.all_eq_true.mp walk i hi
  apply Bool.or_eq_true_iff.mpr
  rcases Bool.or_eq_true_iff.mp h with h | h
  · exact Or.inl h
  · right
    let u := p.word[i.val]?.getD 0
    let v := p.word[i.val+1]?.getD 0
    change fiveEdge p.needed u v = true at h
    change fiveEdge m u v = true
    have mn : m &&& p.needed = p.needed := beq_iff_eq.mp fits
    have bit (j : Nat) (hb : p.needed.testBit j = true) : m.testBit j = true := by
      have e := congrArg (fun x : Nat => x.testBit j) mn
      simpa [Nat.testBit_and,hb] using e
    by_cases eq : u = v
    · simp [fiveEdge,eq] at h
    · simpa only [fiveEdge,ite_eq_right eq] using bit _ (by simpa only [fiveEdge,ite_eq_right eq] using h)

private def fiveIndependentTriple (m : Nat) : Prop :=
  ∃ a b c : Fin 5, a < b ∧ b < c ∧
    fiveEdge m a b = false ∧ fiveEdge m a c = false ∧ fiveEdge m b c = false

private instance (m : Nat) : Decidable (fiveIndependentTriple m) :=
  inferInstanceAs (Decidable (∃ a b c : Fin 5, a < b ∧ b < c ∧
    fiveEdge m a b = false ∧ fiveEdge m a c = false ∧ fiveEdge m b c = false))

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12000 in
private theorem five_path_cover_check : ∀ m : Fin 1024, ¬ fiveIndependentTriple m.val →
    fivePathPatterns.any (patternFits m.val) = true := by decide +kernel

theorem five_path_cover {G : Graph n} (f : Fin 5 → Fin n)
    (hi : Function.Injective f)
    (hNo : ¬ ∃ a b c : Fin 5, a < b ∧ b < c ∧
      ¬ G.Adj (f a) (f b) ∧ ¬ G.Adj (f a) (f c) ∧ ¬ G.Adj (f b) (f c)) :
    ∃ order : Fin 5 → Fin n, Function.Injective order ∧ (∀ i, ∃ j, order i = f j) ∧
      ∃ gap : Fin 4, ∀ i : Fin 4, i ≠ gap → G.Adj (order i.castSucc) (order i.succ) := by
  classical
  let bits (i : Fin 10) := decide (G.Adj (f (fivePairs i).1) (f (fivePairs i).2))
  let m : Fin 1024 := ⟨packMask bits,packMask_bound bits⟩
  have edge (a b : Fin 5) : fiveEdge m.val a b = true ↔ G.Adj (f a) (f b) := by
    rcases Nat.lt_trichotomy a.val b.val with ab | eq | ba
    · have h : a < b := ab
      have ne : a ≠ b := fun e => (Nat.ne_of_lt ab) (congrArg Fin.val e)
      change fiveEdge (packMask bits) a b = true ↔ _
      simp [fiveEdge,ne,h,packMask_bits,bits,fivePair_index _ _ h]
    · have eq' : a = b := Fin.ext eq
      subst b
      simp [fiveEdge,G.loopless]
    · have h : b < a := ba
      have hn : ¬ a < b := by omega
      have ne : a ≠ b := fun e => (Nat.ne_of_lt ba) (congrArg Fin.val e.symm)
      have e : fiveEdge m.val a b = true ↔ G.Adj (f b) (f a) := by
        change fiveEdge (packMask bits) a b = true ↔ _
        simp [fiveEdge,ne,hn,packMask_bits,bits,fivePair_index _ _ h]
      exact e.trans ⟨G.symmetric,G.symmetric⟩
  have no : ¬ fiveIndependentTriple m.val := by
    rintro ⟨a,b,c,ab,bc,hab,hac,hbc⟩
    exact hNo ⟨a,b,c,ab,bc,fun e => Bool.false_ne_true (hab.symm.trans ((edge a b).mpr e)),
      fun e => Bool.false_ne_true (hac.symm.trans ((edge a c).mpr e)),
      fun e => Bool.false_ne_true (hbc.symm.trans ((edge b c).mpr e))⟩
  obtain ⟨pat,hp,fit⟩ := List.any_eq_true.mp (five_path_cover_check m no)
  have walk := five_pattern_transfer m.val hp fit
  let w := pat.word
  let gap := pat.gap
  change fiveWalk m.val w gap = true at walk
  simp only [fiveWalk,Bool.and_eq_true_iff,decide_eq_true_eq] at walk
  obtain ⟨⟨size,nd⟩,es⟩ := walk
  let order (i : Fin 5) : Fin 5 := w[i.val]'(by rw [size]; exact i.isLt)
  refine ⟨f ∘ order,hi.comp (fun _ _ h => Fin.ext (nd.eq_of_getElem_eq _ _ h)),
    fun i => ⟨order i,rfl⟩,gap,fun i ne => ?_⟩
  have e := List.all_eq_true.mp es i (List.mem_finRange _)
  have h0 : i.val < w.length := by rw [size]; have := i.isLt; omega
  have h1 : i.val+1 < w.length := by rw [size]; have := i.isLt; omega
  have he (a b : Fin 5) : fiveEdge m.val a b = true → G.Adj (f a) (f b) := fun h => (edge a b).mp h
  exact he _ _ (by simpa [ne,List.getElem?_eq_getElem h0,List.getElem?_eq_getElem h1,order] using e)


private theorem Stable17Exterior.four_low_not_red_clique {colour : EdgeColouring 41} {red : Fin 3}
    {C : BlueCliquePair colour red 7 10} {hsym : ∀ u v, colour u v = colour v u}
    (E : Stable17Exterior C hsym) (havoid : ¬ MonochromaticC11 colour)
    (L : List (Fin 41)) (nd : L.Nodup) (sub : L ⊆ E.P) (size : 4 ≤ L.length)
    (low : ∀ x ∈ L, (colourGraph colour hsym C.blue).neighbourCountOn C.left x ≤ 2)
    (u v : Fin 41) (hu : u ∈ E.W) (hv : v ∈ E.W) (ne : u ≠ v)
    (wsize : 3 ≤ E.W.length)
    (du : 4 ≤ (colourGraph colour hsym red).neighbourCountOn C.left u)
    (dv : 4 ≤ (colourGraph colour hsym red).neighbourCountOn C.left v)
    (clique : ∀ x ∈ L, ∀ y ∈ L, x ≠ y → (colourGraph colour hsym red).Adj x y) : False := by
  let R := colourGraph colour hsym red
  let B := colourGraph colour hsym C.blue
  let x := inList L ⟨0,by omega⟩
  let y := inList L ⟨1,by omega⟩
  have hx : x ∈ L := inList_mem _ _
  have hy : y ∈ L := inList_mem _ _
  obtain ⟨p,pIn⟩ := R.clique_paths (length := 3) (inList L) (inList_injective L nd)
    (fun i j ne => clique _ (inList_mem _ _) _ (inList_mem _ _) (fun e => ne (inList_injective L nd e)))
    ⟨0,by omega⟩ ⟨1,by omega⟩ (fun e => (by decide : (0 : Nat) ≠ 1) (congrArg Fin.val e))
    (by decide) size
  have memP (i) : p.vertex i ∈ E.P := by
    obtain ⟨j,h⟩ := pIn i
    exact h.symm ▸ sub (inList_mem L j)
  have degree (a) (ha : a ∈ L) : 5 ≤ R.neighbourCountOn C.left a := by
    have s := red_degree_from_small_blue a (sub ha)
    have b := low a ha
    change R.neighbourCountOn C.left a + B.neighbourCountOn C.left a = 7 at s
    change B.neighbourCountOn C.left a ≤ 2 at b
    omega
  have lower {a w} (ha : a ∈ L) (dw : 4 ≤ R.neighbourCountOn C.left w) :
      2 ≤ R.commonNeighbourCountOn C.left w a := by
    have e := R.commonNeighbourCountOn_lower C.left w a
    have := degree a ha
    omega
  obtain ⟨i,ui,xi,_⟩ := R.exists_commonNeighbourOn_avoiding C.left u x [] (by simp; have := lower hx du; omega)
  obtain ⟨j,vj,yj,ji⟩ := R.exists_commonNeighbourOn_avoiding C.left v y [i] (by simp; have := lower hy dv; omega)
  obtain ⟨q,qIn⟩ := R.alternating_path_in_list C.right C.right_injective E.W E.W_nodup
    (fun z hz => E.fresh_right _ (List.mem_append_right _ hz)) wsize (fun a ha b hb _ =>
      Nat.le_trans (by decide : 2 ≤ 5) (E.W_red_common (by decide) a ha b hb)) u v hu hv ne
    (show 0 < 2 by decide)
  have notA (k : Fin 7) (l) : q.vertex l ≠ C.left k := by
    intro e
    rcases qIn l with h | ⟨r,hr⟩
    · exact E.fresh_left _ (List.mem_append_right _ h) k e
    · exact C.disjoint k r (e.symm.trans hr)
  have notP (z) (hz : z ∈ E.P) (l) : q.vertex l ≠ z := by
    intro e
    rcases qIn l with h | ⟨r,hr⟩
    · exact E.separate z hz (e ▸ h)
    · exact E.fresh_right z (List.mem_append_left _ hz) r (e.symm.trans hr)
  obtain ⟨r,rIn⟩ := append_two_edges q (notA j) (notP y (sub hy)) (R.symmetric yj) vj
  obtain ⟨s,sIn⟩ := append_two_edges r.reverse (u := C.left i) (v := x) (fun k e => by
    rcases rIn k.rev with h | h | ⟨l,h⟩
    · exact ji (List.mem_singleton.mpr (C.left_injective (h.symm.trans e)))
    · exact E.fresh_left y (List.mem_append_left _ (sub hy)) i (h.symm.trans e)
    · exact notA i l (h.symm.trans e)) (fun k e => by
    rcases rIn k.rev with h | h | ⟨l,h⟩
    · exact E.fresh_left x (List.mem_append_left _ (sub hx)) j (e.symm.trans h)
    · exact (by
        intro xy
        have val := congrArg Fin.val (inList_injective L nd
          (show x = y from xy))
        exact (by decide : (0 : Nat) ≠ 1) val : x ≠ y) (e.symm.trans h)
    · exact notP x (sub hx) l (h.symm.trans e)) (R.symmetric xi) ui
  apply havoid ((monochromatic_iff_colour_graph colour hsym).mpr ⟨red,?_⟩)
  apply R.cycle_of_two_paths p s (by decide) (by decide)
  intro a b ha hb eq
  rcases sIn b with h | h | ⟨k,h⟩
  · exact E.fresh_left _ (List.mem_append_left _ (memP a)) i (eq.trans h)
  · have last := s.injective (h.trans s.last.symm)
    have val := congrArg Fin.val last
    change b.val = 8 at val
    omega
  · rcases rIn k.rev with e | e | ⟨l,e⟩
    · exact E.fresh_left _ (List.mem_append_left _ (memP a)) j (eq.trans (h.trans e))
    · have last := p.injective (eq.trans (h.trans (e.trans p.last.symm)))
      have val := congrArg Fin.val last
      change a.val = 3 at val
      omega
    · exact notP _ (memP a) l ((eq.trans (h.trans e)).symm)


theorem filter_budget {α : Type} (degree : α → Nat) (d : Nat) (xs : List α) :
    xs.length = (xs.filter fun v => decide (degree v ≤ d)).length +
      xs.countP (fun v => decide (d+1 ≤ degree v)) := by
  let p (v : α) := decide (degree v ≤ d)
  have eq : (fun v => !p v) = (fun v => decide (d+1 ≤ degree v)) := by
    funext v
    by_cases h : degree v ≤ d
    · simp [p,h,show ¬ d+1 ≤ degree v by omega]
    · simp [p,h,show d+1 ≤ degree v by omega]
  simpa only [List.countP_eq_length_filter (p := p),Bool.decide_coe,decide_not,eq] using
    List.length_eq_countP_add_countP p (l := xs)

/-- Four strong attachments are ruled out by the low-support cap and
red paths through the two groups of exterior vertices. -/
theorem Stable17Exterior.exclude_exactly_four_high {colour : EdgeColouring 41} {red : Fin 3}
    {C : BlueCliquePair colour red 7 10} {hsym : ∀ u v, colour u v = colour v u}
    (E : Stable17Exterior C hsym) (K : GreenStarCut C) (havoid : ¬ MonochromaticC11 colour)
    (four : (E.P ++ E.W).countP (fun v => decide
      (3 ≤ (colourGraph colour hsym C.blue).neighbourCountOn C.left v)) = 4)
    (few : (E.P ++ E.W).countP (fun v => decide
      (4 ≤ (colourGraph colour hsym C.blue).neighbourCountOn C.left v)) ≤ 2) : False := by
  classical
  let B := colourGraph colour hsym C.blue
  let R := colourGraph colour hsym red
  let G := colourGraph colour hsym C.green
  let deg := B.neighbourCountOn C.left
  let L := E.P.filter fun v => decide (deg v ≤ 2)
  let M := E.W.filter fun v => decide (deg v ≤ 2)
  let M₃ := E.W.filter fun v => decide (deg v ≤ 3)
  have props (u) (h : u ∈ L) : u ∈ E.P ∧ deg u ≤ 2 :=
    by simpa only [L,List.mem_filter,decide_eq_true_eq] using h
  have propsM (u) (h : u ∈ M) : u ∈ E.W ∧ deg u ≤ 2 :=
    by simpa only [M,List.mem_filter,decide_eq_true_eq] using h
  have propsM₃ (u) (h : u ∈ M₃) : u ∈ E.W ∧ deg u ≤ 3 :=
    by simpa only [M₃,List.mem_filter,decide_eq_true_eq] using h
  have nd : L.Nodup := List.Pairwise.filter _ E.P_nodup
  have ndM : M.Nodup := List.Pairwise.filter _ E.W_nodup
  have sub : L ⊆ E.P := fun u h => (props u h).1
  have subM : M ⊆ E.W := fun u h => (propsM u h).1
  have lcap := E.low_P_bound K havoid (Nat.le_of_eq four.symm) few
  change L.length ≤ 5 at lcap
  have pBudget := filter_budget deg 2 E.P
  have wBudget := filter_budget deg 2 E.W
  have wBudget₃ := filter_budget deg 3 E.W
  change E.P.length = L.length + E.P.countP (fun v => decide (3 ≤ deg v)) at pBudget
  change E.W.length = M.length + E.W.countP (fun v => decide (3 ≤ deg v)) at wBudget
  change E.W.length = M₃.length + E.W.countP (fun v => decide (4 ≤ deg v)) at wBudget₃
  change (E.P ++ E.W).countP (fun v => decide (3 ≤ deg v)) = 4 at four
  change (E.P ++ E.W).countP (fun v => decide (4 ≤ deg v)) ≤ 2 at few
  rw [List.countP_append] at four few
  have total := E.total
  have maxW := E.W_bound
  have cross (p) (hp : p ∈ L) (w) (hw : w ∈ E.W) : ¬ R.Adj p w := by
    have rdeg := red_degree_from_small_blue p (sub hp)
    change R.neighbourCountOn C.left p + deg p = 7 at rdeg
    have pd := (props p hp).2
    exact E.no_red_edge_of_twelve K havoid (by decide) 3 M₃ (List.Pairwise.filter _ E.W_nodup)
      (by omega) (fun u h => (propsM₃ u h).1) (fun u h => (propsM₃ u h).2)
      p (sub hp) (show 5 ≤ R.neighbourCountOn C.left p by omega) w hw
  have close (L' : List (Fin 41)) (nd' : L'.Nodup) (sub' : L' ⊆ L) (size : E.P.length ≤ L'.length + 6)
      (stable : ∀ x ∈ L', ∀ y ∈ L', ¬ R.Adj x y) : False :=
    E.no_large_red_join havoid L' nd' (fun u h => sub (sub' h))
      (by omega) (by omega) stable (fun u h w hw => cross u (sub' h) w hw)
  by_cases small : E.P.length ≤ 7
  · obtain ⟨p,hp,_⟩ := find_outside (used := []) nd (by simp; omega)
    exact close [p] (by simp) (fun u h => List.mem_singleton.mp h ▸ hp)
      (by simp; omega) (fun x hx y hy => by rw [List.mem_singleton.mp hx,List.mem_singleton.mp hy]; exact R.loopless _)
  have mSize : 14 ≤ M.length := by omega
  let V := M.filter fun v => decide (G.neighbourCountOn C.left v ≤ 1)
  have vSize : 4 ≤ V.length := by
    have h := E.low_green_on_left K havoid (by decide) (by omega) M subM ndM
    change M.length ≤ V.length + 10 at h
    omega
  have vNd : V.Nodup := List.Pairwise.filter _ ndM
  obtain ⟨u,hu,_⟩ := find_outside (used := []) vNd (by simp; omega)
  obtain ⟨v,hv,hne⟩ := find_outside (used := [u]) vNd (by simp; omega)
  have ne : u ≠ v := fun eq => hne (List.mem_singleton.mpr eq.symm)
  have red4 (w) (hw : w ∈ V) :
      w ∈ E.W ∧ 4 ≤ (colourGraph colour hsym red).neighbourCountOn C.left w := by
    have hm : w ∈ M := (List.mem_filter.mp hw).1
    have wg : G.neighbourCountOn C.left w ≤ 1 := by simpa [V] using (List.mem_filter.mp hw).2
    have wb := (propsM w hm).2
    have sum := colour_neighbourCountOn_sum colour hsym C.left w
      (E.fresh_left w (List.mem_append_right _ (subM hm))) red C.blue C.green
      C.red_ne_blue C.red_ne_green C.blue_ne_green
    change R.neighbourCountOn C.left w + deg w + G.neighbourCountOn C.left w = 7 at sum
    exact ⟨subM hm,show 4 ≤ R.neighbourCountOn C.left w by omega⟩
  by_cases eight : E.P.length = 8
  · obtain ⟨x,hx,y,hy,xy,none⟩ : ∃ x ∈ L, ∃ y ∈ L, x ≠ y ∧ ¬ R.Adj x y := by
      apply Classical.byContradiction
      intro no
      exact E.four_low_not_red_clique havoid L nd sub (by omega) (fun p hp => (props p hp).2)
        u v (red4 u hu).1 (red4 v hv).1 ne (by omega) (red4 u hu).2 (red4 v hv).2
        (fun x hx y hy xy => Classical.byContradiction fun h => no ⟨x,hx,y,hy,xy,h⟩)
    apply close [x,y] (by simp [xy]) (fun z hz => by
      have h : z = x ∨ z = y := by simpa using hz
      exact h.elim (fun e => e.symm ▸ hx) (fun e => e.symm ▸ hy)) (by simp; omega)
    intro a ha b hb e
    rcases (show a = x ∨ a = y by simpa using ha) with ea | ea <;>
      rcases (show b = x ∨ b = y by simpa using hb) with eb | eb <;> rw [ea,eb] at e
    · exact R.loopless _ e
    · exact none e
    · exact none (R.symmetric e)
    · exact R.loopless _ e
  have five : 5 ≤ L.length := by omega
  let f : Fin 5 → Fin 41 := inList L ∘ Fin.castLE five
  have fi : Function.Injective f := (inList_injective L nd).comp
    (fun _ _ h => Fin.ext (congrArg (fun i : Fin L.length => i.val) h))
  have fm (i : Fin 5) : f i ∈ L := inList_mem _ _
  obtain ⟨a,b,c,ab,bc,nab,nac,nbc⟩ : ∃ a b c : Fin 5, a < b ∧ b < c ∧
      ¬ R.Adj (f a) (f b) ∧ ¬ R.Adj (f a) (f c) ∧ ¬ R.Adj (f b) (f c) := by
    apply Classical.byContradiction
    intro h
    obtain ⟨p,pi,pm,gap,walk⟩ := five_path_cover (G := R) f fi h
    have inL (i) : p i ∈ L := by obtain ⟨j,e⟩ := pm i; exact e.symm ▸ fm j
    exact E.five_low_with_two_paths havoid (by decide) p pi
      (fun i => sub (inL i)) (fun i => (props _ (inL i)).2)
      u v (red4 u hu).1 (red4 v hv).1 ne (red4 u hu).2 (red4 v hv).2 gap walk
  let x := f a
  let y := f b
  let z := f c
  have nab' : x ≠ y := fun e => (Nat.ne_of_lt ab) (congrArg Fin.val (fi e))
  have nbc' : y ≠ z := fun e => (Nat.ne_of_lt bc) (congrArg Fin.val (fi e))
  have nac' : x ≠ z := fun e => (Nat.ne_of_lt (Nat.lt_trans ab bc)) (congrArg Fin.val (fi e))
  apply close [x,y,z] (by simp [nab',nbc',nac']) (fun u hu => by
    rcases (show u = x ∨ u = y ∨ u = z by simpa using hu) with h | h | h
    · exact h.symm ▸ fm a
    · exact h.symm ▸ fm b
    · exact h.symm ▸ fm c) (by simp; omega)
  intro a ha b hb e
  rcases (show a = x ∨ a = y ∨ a = z by simpa using ha) with ea | ea | ea <;>
    rcases (show b = x ∨ b = y ∨ b = z by simpa using hb) with eb | eb | eb <;> rw [ea,eb] at e
  · exact R.loopless _ e
  · exact nab e
  · exact nac e
  · exact nab (R.symmetric e)
  · exact R.loopless _ e
  · exact nbc e
  · exact nac (R.symmetric e)
  · exact nbc (R.symmetric e)
  · exact R.loopless _ e

private theorem count_on_indices_le (p : Fin k → Bool) (q : Fin l → Fin k)
    (qi : Function.Injective q) :
    (List.finRange l).countP (p ∘ q) ≤ (List.finRange k).countP p := by
  let s := (List.finRange l).filter (p ∘ q)
  let t := (List.finRange k).filter p
  have nd : (s.map q).Nodup :=
    List.pairwise_map.mpr ((List.Pairwise.filter _ (List.nodup_finRange l)).imp (fun h e => h (qi e)))
  have sub : s.map q ⊆ t := by
    intro i h
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp h
    exact List.mem_filter.mpr ⟨List.mem_finRange _,(List.mem_filter.mp hj).2⟩
  have count := nd.length_le_of_subset sub
  simpa only [List.length_map,s,t,← List.countP_eq_length_filter] using count

/-- Passing to fewer distinct sites cannot increase an attachment degree. -/
private theorem degree_on_sites_le {G : Graph n} (A : Fin k → Fin n) (q : Fin l → Fin k)
    (qi : Function.Injective q) (v : Fin n) :
    G.neighbourCountOn (A ∘ q) v ≤ G.neighbourCountOn A v :=
  count_on_indices_le (G.neighbourProfile A v) q qi

/-- The twelve-vertex test also works on prescribed sites where each
eligible W vertex has at least two fewer blue contacts than P has red contacts. -/
theorem Stable17Exterior.no_red_edge_on_sites {colour : EdgeColouring 41} {red : Fin 3}
    {C : BlueCliquePair colour red 7 10} {hsym : ∀ u v, colour u v = colour v u}
    (E : Stable17Exterior C hsym) (K : GreenStarCut C) (no : ¬ MonochromaticC11 colour)
    (q : Fin l → Fin 7) (qi : Function.Injective q)
    (p : Fin 41) (hp : p ∈ E.P)
    (redOn : ∀ j, (colourGraph colour hsym red).Adj p (C.left (q j)))
    (M : List (Fin 41)) (nd : M.Nodup) (len : 12 ≤ M.length) (sub : M ⊆ E.W)
    (blueOn : ∀ v ∈ M, (colourGraph colour hsym C.blue).neighbourCountOn (C.left ∘ q) v + 2 ≤ l)
    (w : Fin 41) (hw : w ∈ E.W) : ¬ (colourGraph colour hsym red).Adj p w := by
  classical
  intro edge
  let R := colourGraph colour hsym red
  let B := colourGraph colour hsym C.blue
  let G := colourGraph colour hsym C.green
  let Q := C.left ∘ q
  let xs := M.erase w
  have wSize : 12 ≤ E.W.length := Nat.le_trans len (nd.length_le_of_subset sub)
  have xsSize : 11 ≤ xs.length := by
    change 11 ≤ (M.erase w).length
    rw [List.length_erase]
    split <;> omega
  have green (v) (hv : v ∈ xs) : 2 ≤ G.neighbourCountOn C.left v := by
    have h := nd.mem_erase_iff.mp hv
    have noRed := (R.neighbourCountOn_eq_zero Q v).mpr (fun j =>
      E.red_edge_blocks_left no (by decide) (by omega) p hp w v hw (sub h.2) (Ne.symm h.1) edge (q j) (redOn j))
    have sum := colour_neighbourCountOn_sum colour hsym Q v
      (fun j => E.fresh_left v (List.mem_append_right _ (sub h.2)) (q j))
      red C.blue C.green C.red_ne_blue C.red_ne_green C.blue_ne_green
    change R.neighbourCountOn Q v + B.neighbourCountOn Q v + G.neighbourCountOn Q v = l at sum
    have b : B.neighbourCountOn Q v + 2 ≤ l := blueOn v h.2
    have d : G.neighbourCountOn Q v ≤ G.neighbourCountOn C.left v :=
      degree_on_sites_le (G := G) C.left q qi v
    omega
  apply no ((monochromatic_iff_colour_graph colour hsym).mpr ⟨C.blue,
    containsC11_of_clique_list xs (nd.erase _) xsSize ?_⟩)
  intro u hu v hv ne
  have wu := sub (List.mem_of_mem_erase hu)
  have wv := sub (List.mem_of_mem_erase hv)
  exact adj_blue_of_no_red_green C.red_ne_blue C.red_ne_green C.blue_ne_green ne
    (E.W_independent (by omega) u wu v wv)
    (E.no_green_edge_with_left_contacts K no (by decide) u v wu wv (green u hu) (green v hv))

/-- Three copies of the common triplet in P force red edges from the
copies to every other nonempty attachment in P outside the spill vertex. -/
theorem Stable17Exterior.red_edges_from_repeated_triplet {colour : EdgeColouring 41} {red : Fin 3}
    {C : BlueCliquePair colour red 7 10} {hsym : ∀ u v, colour u v = colour v u}
    (E : Stable17Exterior C hsym) (no : ¬ MonochromaticC11 colour)
    (r q : Fin 41) (hq : q ∈ E.P ++ E.W)
    (triplet : (colourGraph colour hsym C.blue).neighbourCountOn C.left r = 3)
    (multiple : 2 ≤ (colourGraph colour hsym C.blue).neighbourCountOn C.left q)
    (spill : ∃ i : Fin 7, (colourGraph colour hsym C.blue).Adj q (C.left i) ∧
      ¬ (colourGraph colour hsym C.blue).Adj r (C.left i))
    (copies : 3 ≤ (E.P.filter fun x => decide (∀ j : Fin 7,
      (colourGraph colour hsym C.blue).neighbourProfile C.left r j =
        (colourGraph colour hsym C.blue).neighbourProfile C.left x j)).length)
    (x y : Fin 41) (hx : x ∈ E.P) (hy : y ∈ E.P) (xy : x ≠ y) (yq : y ≠ q)
    (xcopy : ∀ j : Fin 7, (colourGraph colour hsym C.blue).neighbourProfile C.left r j =
        (colourGraph colour hsym C.blue).neighbourProfile C.left x j)
    (nonempty : 1 ≤ (colourGraph colour hsym C.blue).neighbourCountOn C.left y) :
    (colourGraph colour hsym red).Adj x y := by
  classical
  let B := colourGraph colour hsym C.blue
  change 2 ≤ B.neighbourCountOn C.left q at multiple
  change 1 ≤ B.neighbourCountOn C.left y at nonempty
  let J := E.P.filter fun x => decide (∀ j : Fin 7,
    B.neighbourProfile C.left r j = B.neighbourProfile C.left x j)
  have nd : J.Nodup := List.Pairwise.filter _ E.P_nodup
  obtain ⟨t,ht,tf⟩ := find_outside (used := [x,y]) nd (by simp; exact copies)
  have mt : t ∈ E.P := (List.mem_filter.mp ht).1
  have tc : ∀ j : Fin 7, B.neighbourProfile C.left r j = B.neighbourProfile C.left t j := by
    simpa only [decide_eq_true_eq] using (List.mem_filter.mp ht).2
  obtain ⟨a,qa,ra⟩ := spill
  change B.Adj q (C.left a) at qa
  change ¬ B.Adj r (C.left a) at ra
  obtain ⟨b,qb,bne⟩ := B.exists_neighbourOn_avoiding C.left q [a] (by simp; omega)
  obtain ⟨j,yj,_⟩ := B.exists_neighbourOn_avoiding C.left y [] (by simp; omega)
  have qDiff (v : Fin 41) (h : ∀ j : Fin 7, B.neighbourProfile C.left r j = B.neighbourProfile C.left v j) : v ≠ q := by
    intro e
    have p := h a
    rw [e] at p
    simp [Graph.neighbourProfile,ra,qa] at p
  have ta : ¬ B.Adj t (C.left a) := by
    intro ha
    have p := tc a
    simp [Graph.neighbourProfile,ra,ha] at p
  change B.neighbourCountOn C.left r = 3 at triplet
  have tDegree : B.neighbourCountOn C.left t = 3 := by
    rw [← triplet,Graph.neighbourCountOn_eq_countP,Graph.neighbourCountOn_eq_countP]
    exact congrArg (fun p => (List.finRange 7).countP p) (funext tc).symm
  have noB : ¬ B.Adj x y :=
    no_blue_edge_with_spill
      (fun h => no ((monochromatic_iff_colour_graph colour hsym).mpr ⟨C.blue,h⟩))
      C.left C.left_injective
      (fun i j ne => ⟨fun h => ne (C.left_injective h),C.left_clique i j ne⟩)
      q t x y (E.fresh_left q hq) (E.fresh_left t (List.mem_append_left _ mt))
      (E.fresh_left x (List.mem_append_left _ hx)) (E.fresh_left y (List.mem_append_left _ hy))
      (qDiff _ tc) (qDiff _ xcopy).symm yq.symm (fun e => tf (by simp [e]))
      (fun e => tf (by simp [e])) tDegree
      (fun i h => by
        have p := (xcopy i).symm.trans (tc i)
        have b : B.neighbourProfile C.left t i = true := by simpa [Graph.neighbourProfile] using h
        rw [b] at p
        simpa [Graph.neighbourProfile] using p.symm)
      a b j (fun e => bne (List.mem_singleton.mpr e.symm)) qa qb ta yj
  exact adj_blue_of_no_red_green C.red_ne_blue.symm C.blue_ne_green C.red_ne_green
    xy noB (E.P_no_green x hx y hy)


private def repeatProfiles (i : Fin 7) : Nat := [15,3,5,9,6,10,12][i.val]?.getD 0

private def repeatTriple (a b c : Fin 7) (i : Fin 3) : Fin 7 :=
  if i = 0 then a else if i = 1 then b else c

private def connectorEdge {k m : Nat} (size : k + m = 7) (profiles : Fin m → Fin 7)
    (extra : Fin m → Fin m → Bool) (i j : Fin 11) : Bool :=
  let u := min i.val j.val
  let v := max i.val j.val
  if ul : u < k then
    if vl : v < k then u != v
    else if hv : v < 7 then profiles ⟨v-k,by omega⟩ != 0
    else true
  else if hu : u < 7 then
    if hv : v < 7 then extra ⟨u-k,by omega⟩ ⟨v-k,by omega⟩
    else (repeatProfiles (profiles ⟨u-k,by omega⟩)).testBit (v-7)
  else false

private def repeatRedEdge (profiles : Fin 3 → Fin 7) : Fin 11 → Fin 11 → Bool :=
  connectorEdge (k := 4) (by decide) profiles (fun _ _ => false)

private def repeatRedWord (profiles : Fin 3 → Fin 7) : List (Fin 11) :=
  (List.finRange 11).findSome? (fun endSite =>
    if repeatRedEdge profiles endSite 0 then
      (searchFinitePath (repeatRedEdge profiles) endSite 9 0
        ((List.finRange 11).filter fun i => i != 0 && i != endSite))
    else none) |>.getD []

def checksRedWord (edge : Fin 11 → Fin 11 → Bool) (word : List (Fin 11)) : Bool :=
  decide (word.length = 11) && decide word.Nodup &&
    (List.finRange 11).all fun i => edge (word[i.val]?.getD 0) (word[(next i).val]?.getD 0)

private def repeatRedCheck (profiles : Fin 3 → Fin 7) : Bool :=
  checksRedWord (repeatRedEdge profiles) (repeatRedWord profiles)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 100000000 in
private theorem repeat_red_checks : ∀ a b c : Fin 7, repeatRedCheck (repeatTriple a b c) = true := by
  decide +kernel

theorem checked_red_word_sound {R : Graph n} (edge : Fin 11 → Fin 11 → Bool)
    (word : List (Fin 11)) (vertices : Fin 11 → Fin n) (vinj : Function.Injective vertices)
    (hedge : ∀ u v, edge u v = true → R.Adj (vertices u) (vertices v))
    (h : checksRedWord edge word = true) : ContainsC11 R := by
  simp only [checksRedWord,Bool.and_eq_true_iff,decide_eq_true_eq] at h
  obtain ⟨⟨len,nd⟩,edges⟩ := h
  let f (i : Fin 11) := word[i.val]'(by omega)
  refine ⟨vertices ∘ f,fun _ _ e => Fin.ext (nd.eq_of_getElem_eq _ _ (vinj e)),fun i => ?_⟩
  apply hedge
  have he := List.all_eq_true.mp edges i (List.mem_finRange _)
  have hi : i.val < word.length := by omega
  have hj : (next i).val < word.length := by omega
  simpa only [f,List.getElem?_eq_getElem hi,List.getElem?_eq_getElem hj,Option.getD_some] using he

private theorem repeat_choose_pair : ∀ a b : Fin 4, a ≠ b →
    ∃ w : Fin 7, w ≠ 0 ∧ ∀ j : Fin 4, (repeatProfiles w).testBit j.val = true → j = a ∨ j = b := by
  decide

private theorem cycle_from_connector_links {G : Graph n} {k m : Nat} (size : k + m = 7)
    (extra : Fin m → Fin m → Bool) (word : (Fin m → Fin 7) → List (Fin 11))
    (check : ∀ profiles, checksRedWord (connectorEdge size profiles extra) (word profiles) = true)
    (J : Fin k → Fin n) (Q : Fin 4 → Fin n) (Y : Fin m → Fin n)
    (ji : Function.Injective J) (qi : Function.Injective Q) (yi : Function.Injective Y)
    (jq : ∀ i j, J i ≠ Q j) (jy : ∀ i j, J i ≠ Y j) (yq : ∀ i j, Y i ≠ Q j)
    (clique : ∀ i j, i ≠ j → G.Adj (J i) (J j))
    (attach : ∀ i j, G.Adj (J i) (Q j))
    (extraEdges : ∀ i j, extra i j = true → G.Adj (Y i) (Y j))
    (links : ∀ i : Fin m,
      (∀ j, G.Adj (Y i) (Q j)) ∨
      (2 ≤ G.neighbourCountOn Q (Y i) ∧ ∀ j, G.Adj (J j) (Y i))) : ContainsC11 G := by
  classical
  have patterns (i : Fin m) : ∃ w : Fin 7,
      (∀ j : Fin 4, (repeatProfiles w).testBit j.val = true → G.Adj (Y i) (Q j)) ∧
      (w ≠ 0 → ∀ j, G.Adj (J j) (Y i)) := by
    rcases links i with all | ⟨two,jr⟩
    · exact ⟨0,fun j _ => all j,fun h => False.elim (h rfl)⟩
    · obtain ⟨a,ha,_⟩ := G.exists_neighbourOn_avoiding Q (Y i) [] (by simp; omega)
      obtain ⟨b,hb,bn⟩ := G.exists_neighbourOn_avoiding Q (Y i) [a] (by simp; omega)
      obtain ⟨w,wn,covers⟩ := repeat_choose_pair a b (fun e => bn (List.mem_singleton.mpr e.symm))
      exact ⟨w,fun j hj => (covers j hj).elim (fun e => e.symm ▸ ha) (fun e => e.symm ▸ hb),fun _ => jr⟩
  let p (i : Fin m) := Classical.choose (patterns i)
  let vertex (i : Fin 11) :=
    if h : i.val < k then J ⟨i.val,h⟩
    else if h' : i.val < 7 then Y ⟨i.val-k,by omega⟩
    else Q ⟨i.val-7,by omega⟩
  have Jmap (i : Fin 11) (h : i.val < k) : vertex i = J ⟨i.val,h⟩ := dite_eq_left h
  have Ymap (i : Fin 11) (h : ¬ i.val < k) (h' : i.val < 7) :
      vertex i = Y ⟨i.val-k,by omega⟩ := by simp [vertex,h,h']
  have Qmap (i : Fin 11) (h : ¬ i.val < 7) :
      vertex i = Q ⟨i.val-7,by omega⟩ := by simp [vertex,h,show ¬ i.val < k by omega]
  have ordered : ∀ u v : Fin 11, u.val ≤ v.val → vertex u = vertex v → u = v := by
    intro u v le eq
    by_cases vl : v.val < k
    · rw [Jmap u (by omega),Jmap v vl] at eq
      exact Fin.ext (congrArg (fun i : Fin k => i.val) (ji eq))
    by_cases ul : u.val < k
    · by_cases vm : v.val < 7
      · rw [Jmap u ul,Ymap v vl vm] at eq
        exact False.elim (jy _ _ eq)
      · rw [Jmap u ul,Qmap v vm] at eq
        exact False.elim (jq _ _ eq)
    by_cases vm : v.val < 7
    · rw [Ymap u ul (by omega),Ymap v vl vm] at eq
      exact Fin.ext (by have h := congrArg Fin.val (yi eq); change u.val-k = v.val-k at h; omega)
    by_cases um : u.val < 7
    · rw [Ymap u ul um,Qmap v vm] at eq
      exact False.elim (yq _ _ eq)
    · rw [Qmap u um,Qmap v vm] at eq
      exact Fin.ext (by have h := congrArg Fin.val (qi eq); change u.val-7 = v.val-7 at h; omega)
  have vinj : Function.Injective vertex := by
    intro u v he
    exact (Nat.le_total u.val v.val).elim (fun l => ordered u v l he)
      (fun l => (ordered v u l he.symm).symm)
  have edgeOrdered : ∀ u v : Fin 11, u.val ≤ v.val →
      connectorEdge size p extra u v = true → G.Adj (vertex u) (vertex v) := by
    intro u v le h
    simp only [connectorEdge,Nat.min_eq_left le,Nat.max_eq_right le] at h
    by_cases ul : u.val < k
    · rw [Jmap u ul]
      by_cases vl : v.val < k
      · rw [Jmap v vl]
        have ne : u.val ≠ v.val := by simpa [ul,vl] using h
        apply clique
        intro e
        exact ne (congrArg (fun i : Fin k => i.val) e)
      by_cases vm : v.val < 7
      · rw [Ymap v vl vm]
        have hp : p ⟨v.val-k,by omega⟩ ≠ 0 := by
          simpa [ul,vl,vm] using h
        exact (Classical.choose_spec (patterns _)).2 hp _
      · rw [Qmap v vm]
        exact attach _ _
    by_cases um : u.val < 7
    · rw [Ymap u ul um]
      by_cases vm : v.val < 7
      · rw [Ymap v (by omega) vm]
        apply extraEdges
        simpa [ul,um,vm] using h
      rw [Qmap v vm]
      apply (Classical.choose_spec (patterns _)).1
      simpa [ul,um,vm] using h
    · simp [ul,um] at h
  apply checked_red_word_sound (connectorEdge size p extra) (word p) vertex vinj ?_ (check p)
  intro u v h
  rcases Nat.le_total u.val v.val with l | l
  · exact edgeOrdered u v l h
  · apply G.symmetric (edgeOrdered v u l ?_)
    simpa only [connectorEdge,Nat.min_comm v.val u.val,Nat.max_comm v.val u.val] using h


/-- The red links from the triplet copies to three extra vertices and
their common four connectors suffice for a red C₁₁. -/
private theorem cycle_from_repeat_links {G : Graph n} (J Q : Fin 4 → Fin n) (Y : Fin 3 → Fin n)
    (ji : Function.Injective J) (qi : Function.Injective Q) (yi : Function.Injective Y)
    (jq : ∀ i j, J i ≠ Q j) (jy : ∀ i j, J i ≠ Y j) (yq : ∀ i j, Y i ≠ Q j)
    (clique : ∀ i j, i ≠ j → G.Adj (J i) (J j))
    (attach : ∀ i j, G.Adj (J i) (Q j))
    (links : ∀ i : Fin 3,
      (∀ j, G.Adj (Y i) (Q j)) ∨
      (2 ≤ G.neighbourCountOn Q (Y i) ∧ ∀ j, G.Adj (J j) (Y i))) : ContainsC11 G :=
  cycle_from_connector_links (by decide) (fun _ _ => false) repeatRedWord (by
    intro profiles
    have eq : profiles = repeatTriple (profiles 0) (profiles 1) (profiles 2) := by
      funext i
      rcases (show ∀ i : Fin 3, i = 0 ∨ i = 1 ∨ i = 2 by decide) i with rfl | rfl | rfl <;> rfl
    exact eq.symm ▸ repeat_red_checks (profiles 0) (profiles 1) (profiles 2))
    J Q Y ji qi yi jq jy yq clique attach (by simp) links

-- The extra edges are one matching or one triangle on the four low vertices.
private def lowPattern (triangle : Bool) (i j : Fin 4) : Bool :=
  (i == 0 && j == 1) ||
    (if triangle then (i == 0 && j == 2) || (i == 1 && j == 2) else i == 2 && j == 3)

-- The template rows are indexed by the nonempty-attachment mask.
-- Connector labels 7 through 10 may be permuted within each row.
private def lowCycleTemplates (triangle : Bool) : List (List (List (Fin 11))) :=
  if triangle then
  [[[0,1,2,7,3,4,8,5,9,6,10]],
   [[0,1,2,3,7,4,8,5,9,6,10]],
   [[0,1,2,4,7,3,8,5,9,6,10]],
   [[0,1,2,7,3,4,8,5,9,6,10]],
   [[0,1,2,5,7,3,8,4,9,6,10]],
   [[0,1,2,7,3,5,8,4,9,6,10]],
   [[0,1,2,7,3,8,4,5,9,6,10]],
   [[0,1,7,2,8,3,4,5,9,6,10]],
   [[0,1,2,6,7,3,8,4,9,5,10]],
   [[0,1,3,2,7,4,8,5,9,6,10]],
   [[0,1,4,2,7,3,8,5,9,6,10]],
   [[0,3,4,1,7,2,8,5,9,6,10]],
   [[0,1,5,2,7,3,8,4,9,6,10]],
   [[0,3,5,1,7,2,8,4,9,6,10]],
   [[0,4,5,1,7,2,8,3,9,6,10]],
   [[0,6,7,1,8,2,9,3,4,5,10], [0,3,4,5,7,6,8,1,9,2,10]]]
  else
  [[[0,1,2,7,3,4,8,5,9,6,10]],
   [[0,1,2,3,7,4,8,5,9,6,10]],
   [[0,1,2,4,7,3,8,5,9,6,10]],
   [[0,1,2,7,3,4,8,5,9,6,10]],
   [[0,1,2,5,7,3,8,4,9,6,10]],
   [[0,1,3,2,7,4,8,5,9,6,10]],
   [[0,1,4,2,7,3,8,5,9,6,10]],
   [[0,3,4,1,7,2,8,5,9,6,10]],
   [[0,1,2,6,7,3,8,4,9,5,10]],
   [[0,1,3,2,7,4,8,5,9,6,10]],
   [[0,1,4,2,7,3,8,5,9,6,10]],
   [[0,3,4,1,7,2,8,5,9,6,10]],
   [[0,1,2,7,3,8,4,9,5,6,10]],
   [[0,3,1,7,2,8,4,9,5,6,10]],
   [[0,4,1,7,2,8,3,9,5,6,10]],
   [[0,3,4,7,1,8,2,9,5,6,10], [0,3,4,7,5,6,8,1,9,2,10]]]

private def connectorOrders : List (List (Fin 11)) :=
  [[7,8,9,10], [7,8,10,9], [7,9,8,10], [7,9,10,8], [7,10,8,9], [7,10,9,8],
   [8,7,9,10], [8,7,10,9], [8,9,7,10], [8,9,10,7], [8,10,7,9], [8,10,9,7],
   [9,7,8,10], [9,7,10,8], [9,8,7,10], [9,8,10,7], [9,10,7,8], [9,10,8,7],
   [10,7,8,9], [10,7,9,8], [10,8,7,9], [10,8,9,7], [10,9,7,8], [10,9,8,7]]

private def fourProfiles (a b c d : Fin 7) (i : Fin 4) : Fin 7 :=
  ([a,b,c,d] : List (Fin 7))[i.val]'i.isLt

private def lowConnectorEdge (triangle : Bool) (p : Fin 4 → Fin 7) : Fin 11 → Fin 11 → Bool :=
  connectorEdge (k := 3) (by decide) p (lowPattern triangle)

private def lowCycleWord (triangle : Bool) (p : Fin 4 → Fin 7) : List (Fin 11) :=
  let status := packMask (fun i : Fin 4 => p i != 0)
  let templates := (lowCycleTemplates triangle)[status]?.getD []
  let edge := lowConnectorEdge triangle p
  (templates.findSome? fun template =>
    connectorOrders.findSome? fun order =>
      let word := template.map fun i =>
        if 7 ≤ i.val then order[i.val-7]?.getD i else i
      if checksRedWord edge word then some word else none).getD []

set_option maxRecDepth 16000 in
set_option maxHeartbeats 100000000 in
private theorem low_cycle_checks (triangle : Bool) (a : Fin 7) :
    ∀ b c d : Fin 7, checksRedWord (lowConnectorEdge triangle (fourProfiles a b c d))
      (lowCycleWord triangle (fourProfiles a b c d)) = true := by
  have cases : ∀ i : Fin 7, i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 := by decide
  cases triangle <;> rcases cases a with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals decide +kernel

private theorem cycle_from_three_copy_links {G : Graph n} (J : Fin 3 → Fin n) (Q Y : Fin 4 → Fin n)
    (ji : Function.Injective J) (qi : Function.Injective Q) (yi : Function.Injective Y)
    (jq : ∀ i j, J i ≠ Q j) (jy : ∀ i j, J i ≠ Y j) (yq : ∀ i j, Y i ≠ Q j)
    (clique : ∀ i j, i ≠ j → G.Adj (J i) (J j))
    (attach : ∀ i j, G.Adj (J i) (Q j))
    (triangle : Bool) (extraEdges : ∀ i j, lowPattern triangle i j = true → G.Adj (Y i) (Y j))
    (links : ∀ i : Fin 4,
      (∀ j, G.Adj (Y i) (Q j)) ∨
      (2 ≤ G.neighbourCountOn Q (Y i) ∧ ∀ j, G.Adj (J j) (Y i))) : ContainsC11 G :=
  cycle_from_connector_links (by decide) (lowPattern triangle) (lowCycleWord triangle) (by
    intro profiles
    change checksRedWord (lowConnectorEdge triangle profiles) (lowCycleWord triangle profiles) = true
    have eq : profiles = fourProfiles (profiles 0) (profiles 1) (profiles 2) (profiles 3) := by
      funext i
      rcases (show ∀ i : Fin 4, i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 by decide) i with rfl | rfl | rfl | rfl <;> rfl
    exact eq.symm ▸ low_cycle_checks triangle (profiles 0) (profiles 1) (profiles 2) (profiles 3))
    J Q Y ji qi yi jq jy yq clique attach extraEdges links

/-- Four copies of the repeated triplet in P are impossible once P
has at least eight vertices. -/
theorem Stable17Exterior.exclude_four_repeated_triplets {colour : EdgeColouring 41} {red : Fin 3}
    {C : BlueCliquePair colour red 7 10} {hsym : ∀ u v, colour u v = colour v u}
    (E : Stable17Exterior C hsym) (no : ¬ MonochromaticC11 colour)
    (r q : Fin 41) (hq : q ∈ E.P ++ E.W)
    (triplet : (colourGraph colour hsym C.blue).neighbourCountOn C.left r = 3)
    (multiple : 2 ≤ (colourGraph colour hsym C.blue).neighbourCountOn C.left q)
    (spill : ∃ i : Fin 7, (colourGraph colour hsym C.blue).Adj q (C.left i) ∧
      ¬ (colourGraph colour hsym C.blue).Adj r (C.left i))
    (copies : 4 ≤ (E.P.filter fun x => decide (∀ j : Fin 7,
      (colourGraph colour hsym C.blue).neighbourProfile C.left r j =
        (colourGraph colour hsym C.blue).neighbourProfile C.left x j)).length)
    (uniform : ∀ x ∈ E.P, x ≠ q →
      3 ≤ (colourGraph colour hsym C.blue).neighbourCountOn C.left x →
      ∀ j : Fin 7, (colourGraph colour hsym C.blue).neighbourProfile C.left r j =
        (colourGraph colour hsym C.blue).neighbourProfile C.left x j)
    (large : 8 ≤ E.P.length) : False := by
  classical
  let B := colourGraph colour hsym C.blue
  let R := colourGraph colour hsym red
  let G := colourGraph colour hsym C.green
  let copiesInP := E.P.filter fun x => decide (∀ j : Fin 7,
    B.neighbourProfile C.left r j = B.neighbourProfile C.left x j)
  change 4 ≤ copiesInP.length at copies
  let L := copiesInP.take 4
  have len : L.length = 4 := by simp [L,Nat.min_eq_left copies]
  have cn : copiesInP.Nodup := List.Pairwise.filter _ E.P_nodup
  have ln : L.Nodup := cn.sublist (List.take_sublist _ _)
  have lo (x : Fin 41) (hx : x ∈ L) : x ∈ E.P ∧
      ∀ j : Fin 7, B.neighbourProfile C.left r j = B.neighbourProfile C.left x j := by
    simpa only [copiesInP,List.mem_filter,decide_eq_true_eq] using List.mem_of_mem_take hx
  let J := inList L ∘ Fin.cast len.symm
  have ji : Function.Injective J := (inList_injective L ln).comp (fun _ _ e => Fin.ext (congrArg (fun i : Fin L.length => i.val) e))
  have jm (i : Fin 4) : J i ∈ L := inList_mem _ _
  let tail := E.P.filter fun x => decide (x ≠ q ∧ x ∉ L)
  have tn : tail.Nodup := List.Pairwise.filter _ E.P_nodup
  have tm (x : Fin 41) (hx : x ∈ tail) : x ∈ E.P ∧ x ≠ q ∧ x ∉ L := by
    simpa only [tail,List.mem_filter,decide_eq_true_eq] using hx
  have available : 3 ≤ tail.length := by
    have sub : E.P ⊆ (q :: L) ++ tail := by
      intro x hx
      by_cases e : x = q
      · simp [e]
      by_cases a : x ∈ L
      · simp [a]
      · simp [tail,hx,e,a]
    have bound := E.P_nodup.length_le_of_subset sub
    simp only [List.length_append,List.length_cons,len] at bound
    omega
  let Y := inList tail ∘ Fin.castLE available
  have yi : Function.Injective Y := (inList_injective tail tn).comp (fun _ _ e => Fin.ext (congrArg (fun i : Fin tail.length => i.val) e))
  have ym (i : Fin 3) : Y i ∈ E.P ∧ Y i ≠ q ∧ Y i ∉ L := tm _ (inList_mem _ _)
  obtain ⟨order,oi,_,expose⟩ := order_support (B.neighbourProfile C.left r) triplet
  let core (i : Fin 4) : Fin 7 := order ⟨3+i.val,by omega⟩
  let Q := C.left ∘ core
  have ci : Function.Injective core := by
    intro u v e
    have h := congrArg (fun j : Fin 7 => j.val) (oi e)
    exact Fin.ext (by change 3+u.val = 3+v.val at h; omega)
  have out (i : Fin 4) : B.neighbourProfile C.left r (core i) = false := by
    simpa [core,show ¬ 3+i.val < 3 by omega] using expose ⟨3+i.val,by omega⟩
  have redOfNo (x : Fin 41) (hx : x ∈ E.P) (i : Fin 7) (hb : ¬ B.Adj x (C.left i)) :
      R.Adj x (C.left i) :=
    adj_blue_of_no_red_green C.red_ne_blue.symm C.blue_ne_green C.red_ne_green
      (E.fresh_left x (List.mem_append_left _ hx) i) hb (E.P_no_green_left x hx i)
  have degree (x : Fin 41) (hx : x ∈ E.P) (xq : x ≠ q) : 2 ≤ R.neighbourCountOn Q x := by
    have bc : B.neighbourCountOn Q x ≤ 2 := by
      by_cases hi : 3 ≤ B.neighbourCountOn C.left x
      · have z := (B.neighbourCountOn_eq_zero Q x).mpr (fun i h => by
          have co := uniform x hx xq hi (core i)
          rw [out i] at co
          have h' : B.neighbourProfile C.left x (core i) = true := by
            simpa [Q,Graph.neighbourProfile] using h
          rw [h'] at co
          contradiction)
        omega
      · have restrict : B.neighbourCountOn Q x ≤ B.neighbourCountOn C.left x :=
          degree_on_sites_le (G := B) C.left core ci x
        omega
    have sum := colour_neighbourCountOn_sum colour hsym Q x
      (fun i => E.fresh_left x (List.mem_append_left _ hx) (core i))
      red C.blue C.green C.red_ne_blue C.red_ne_green C.blue_ne_green
    have zero := (G.neighbourCountOn_eq_zero Q x).mpr (fun i => E.P_no_green_left x hx (core i))
    change R.neighbourCountOn Q x + B.neighbourCountOn Q x + G.neighbourCountOn Q x = 4 at sum
    omega
  have redEdge (x y : Fin 41) (hx : x ∈ L) (hy : y ∈ E.P) (xy : x ≠ y)
      (yq : y ≠ q) (nonempty : 1 ≤ B.neighbourCountOn C.left y) : R.Adj x y :=
    E.red_edges_from_repeated_triplet no r q hq triplet multiple spill (Nat.le_trans (by decide : 3 ≤ 4) copies)
      x y (lo x hx).1 hy xy yq (lo x hx).2 nonempty
  have qm (x : Fin 41) (hx : x ∈ L) : x ≠ q := by
    intro e
    subst x
    obtain ⟨i,hi,ni⟩ := spill
    change B.Adj q (C.left i) at hi
    change ¬ B.Adj r (C.left i) at ni
    have f := (lo q hx).2 i
    simp [Graph.neighbourProfile,hi,ni] at f
  change B.neighbourCountOn C.left r = 3 at triplet
  have pos (x : Fin 41) (hx : x ∈ L) : 1 ≤ B.neighbourCountOn C.left x := by
    have d : B.neighbourCountOn C.left r = B.neighbourCountOn C.left x := by
      simp only [Graph.neighbourCountOn_eq_countP]
      exact congrArg (fun p => (List.finRange 7).countP p) (funext (lo x hx).2)
    omega
  apply no ((monochromatic_iff_colour_graph colour hsym).mpr ⟨red,?_⟩)
  apply cycle_from_repeat_links J Q Y ji (C.left_injective.comp ci) yi
    (fun i j => E.fresh_left _ (List.mem_append_left _ (lo _ (jm i)).1) (core j))
    (fun i j e => (ym j).2.2 (e ▸ jm i))
    (fun i j => E.fresh_left _ (List.mem_append_left _ (ym i).1) (core j))
    (fun i j ne => redEdge _ _ (jm i) (lo _ (jm j)).1 (fun e => ne (ji e)) (qm _ (jm j)) (pos _ (jm j)))
    (fun i j => redOfNo _ (lo _ (jm i)).1 (core j) (fun h => by
      have e := (lo _ (jm i)).2 (core j)
      have z : B.neighbourProfile C.left (J i) (core j) = true := by simpa [Graph.neighbourProfile] using h
      rw [out j,z] at e
      contradiction))
  intro i
  obtain ⟨memY,neq,_⟩ := ym i
  by_cases nonempty : 1 ≤ B.neighbourCountOn C.left (Y i)
  · exact Or.inr ⟨degree _ memY neq,fun j =>
      redEdge _ _ (jm j) memY (fun e => (ym i).2.2 (e ▸ jm j)) neq nonempty⟩
  · exact Or.inl fun j => redOfNo _ memY (core j)
      ((B.neighbourCountOn_eq_zero C.left (Y i)).mp (by omega) (core j))


/-- If the strong supports repeat a triplet and a multiple attachment
leaves it, the remaining work is confined to groups P of size at most nine. -/
theorem Stable17Exterior.P_bound_of_repeated_triplet {colour : EdgeColouring 41} {red : Fin 3}
    {C : BlueCliquePair colour red 7 10} {hsym : ∀ u v, colour u v = colour v u}
    (E : Stable17Exterior C hsym) (no : ¬ MonochromaticC11 colour)
    (r q : Fin 41) (hq : q ∈ E.P ++ E.W)
    (triplet : (colourGraph colour hsym C.blue).neighbourCountOn C.left r = 3)
    (multiple : 2 ≤ (colourGraph colour hsym C.blue).neighbourCountOn C.left q)
    (spill : ∃ i : Fin 7, (colourGraph colour hsym C.blue).Adj q (C.left i) ∧
      ¬ (colourGraph colour hsym C.blue).Adj r (C.left i))
    (lowCap : (E.P.filter (fun v => decide
      ((colourGraph colour hsym C.blue).neighbourCountOn C.left v ≤ 2))).length ≤ 5)
    (uniform : ∀ x ∈ E.P, x ≠ q →
      3 ≤ (colourGraph colour hsym C.blue).neighbourCountOn C.left x →
      ∀ j : Fin 7, (colourGraph colour hsym C.blue).neighbourProfile C.left r j =
        (colourGraph colour hsym C.blue).neighbourProfile C.left x j) :
    E.P.length ≤ 9 := by
  classical
  let B := colourGraph colour hsym C.blue
  let J := E.P.filter fun x => decide (∀ j : Fin 7,
    B.neighbourProfile C.left r j = B.neighbourProfile C.left x j)
  let L := E.P.filter fun x => decide (B.neighbourCountOn C.left x ≤ 2)
  change L.length ≤ 5 at lowCap
  have sub : E.P ⊆ L ++ (q :: J) := by
    intro x hx
    by_cases h : B.neighbourCountOn C.left x ≤ 2
    · exact List.mem_append_left _ (List.mem_filter.mpr ⟨hx,decide_eq_true h⟩)
    by_cases eq : x = q
    · exact List.mem_append_right _ (List.mem_cons.mpr (Or.inl eq))
    have strong : 3 ≤ B.neighbourCountOn C.left x := by omega
    exact List.mem_append_right _ (List.mem_cons.mpr (Or.inr
      (List.mem_filter.mpr ⟨hx,decide_eq_true (uniform x hx eq strong)⟩)))
  have count := E.P_nodup.length_le_of_subset sub
  simp only [List.length_append,List.length_cons] at count
  apply Classical.byContradiction
  intro large
  exact E.exclude_four_repeated_triplets no r q hq triplet multiple spill
    (show 4 ≤ J.length by omega) uniform (by omega)

private theorem Stable17Exterior.no_red_cross_of_triplet {colour : EdgeColouring 41} {red : Fin 3}
    {C : BlueCliquePair colour red 7 10} {hsym : ∀ u v, colour u v = colour v u}
    (E : Stable17Exterior C hsym) (K : GreenStarCut C) (no : ¬ MonochromaticC11 colour)
    (r q : Fin 41) (triplet : (colourGraph colour hsym C.blue).neighbourCountOn C.left r = 3)
    (uniform : ∀ x ∈ E.W, x ≠ q →
      3 ≤ (colourGraph colour hsym C.blue).neighbourCountOn C.left x →
      ∀ j : Fin 7, (colourGraph colour hsym C.blue).neighbourProfile C.left r j =
        (colourGraph colour hsym C.blue).neighbourProfile C.left x j)
    (largeW : 13 ≤ E.W.length)
    (x : Fin 41) (hx : x ∈ E.P)
    (copy : ∀ j : Fin 7, (colourGraph colour hsym C.blue).neighbourProfile C.left r j =
      (colourGraph colour hsym C.blue).neighbourProfile C.left x j)
    (w : Fin 41) (hw : w ∈ E.W) :
    ¬ (colourGraph colour hsym red).Adj x w := by
  classical
  let B := colourGraph colour hsym C.blue
  obtain ⟨order,oi,_,expose⟩ := order_support (B.neighbourProfile C.left r) triplet
  let core (i : Fin 4) : Fin 7 := order ⟨3+i.val,by omega⟩
  have ci : Function.Injective core := by
    intro u v e
    have h := congrArg (fun j : Fin 7 => j.val) (oi e)
    exact Fin.ext (by change 3+u.val = 3+v.val at h; omega)
  have out (i : Fin 4) : B.neighbourProfile C.left r (core i) = false := by
    simpa [core,show ¬ 3+i.val < 3 by omega] using expose ⟨3+i.val,by omega⟩
  let M := E.W.erase q
  have len : 12 ≤ M.length := by
    change 12 ≤ (E.W.erase q).length
    rw [List.length_erase]
    split <;> omega
  apply E.no_red_edge_on_sites K no core ci x hx _ M (E.W_nodup.erase _) len
    (fun _ h => List.mem_of_mem_erase h) _ w hw
  · intro j
    apply adj_blue_of_no_red_green C.red_ne_blue.symm C.blue_ne_green C.red_ne_green
      (E.fresh_left x (List.mem_append_left _ hx) (core j)) _ (E.P_no_green_left x hx (core j))
    have b := (copy (core j)).symm.trans (out j)
    intro h
    simp [Graph.neighbourProfile,h] at b
  · intro v hv
    have mem := E.W_nodup.mem_erase_iff.mp hv
    change B.neighbourCountOn (C.left ∘ core) v + 2 ≤ 4
    by_cases high : 3 ≤ B.neighbourCountOn C.left v
    · have eq := uniform v mem.2 mem.1 high
      have zero := (B.neighbourCountOn_eq_zero (C.left ∘ core) v).mpr (fun j h => by
        have b := (eq (core j)).symm.trans (out j)
        have nb : ¬ B.Adj v (C.left (core j)) := by simpa [Graph.neighbourProfile] using b
        exact nb h)
      omega
    · have cap := degree_on_sites_le (G := B) C.left core ci v
      omega

private theorem Stable17Exterior.no_red_cross_of_small_triplet {colour : EdgeColouring 41} {red : Fin 3}
    {C : BlueCliquePair colour red 7 10} {hsym : ∀ u v, colour u v = colour v u}
    (E : Stable17Exterior C hsym) (K : GreenStarCut C) (no : ¬ MonochromaticC11 colour)
    (r q : Fin 41) (triplet : (colourGraph colour hsym C.blue).neighbourCountOn C.left r = 3)
    (uniform : ∀ x ∈ E.P ++ E.W, x ≠ q →
      3 ≤ (colourGraph colour hsym C.blue).neighbourCountOn C.left x →
      ∀ j : Fin 7, (colourGraph colour hsym C.blue).neighbourProfile C.left r j =
        (colourGraph colour hsym C.blue).neighbourProfile C.left x j)
    (few : (E.P ++ E.W).countP (fun v => decide
      (4 ≤ (colourGraph colour hsym C.blue).neighbourCountOn C.left v)) ≤ 2)
    (pSize : E.P.length ≤ 9) (x : Fin 41) (hx : x ∈ E.P) (xq : x ≠ q)
    (w : Fin 41) (hw : w ∈ E.W) : ¬ (colourGraph colour hsym red).Adj x w := by
  classical
  let B := colourGraph colour hsym C.blue
  let R := colourGraph colour hsym red
  have total := E.total
  by_cases high : 3 ≤ B.neighbourCountOn C.left x
  · exact E.no_red_cross_of_triplet K no r q triplet
      (fun u hu => uniform u (List.mem_append_right _ hu)) (by omega)
      x hx (uniform x (List.mem_append_left _ hx) xq high) w hw
  let M := E.W.filter fun v => decide (B.neighbourCountOn C.left v ≤ 3)
  have budget := filter_budget (B.neighbourCountOn C.left) 3 E.W
  change E.W.length = M.length + E.W.countP (fun v => decide (4 ≤ B.neighbourCountOn C.left v)) at budget
  change (E.P ++ E.W).countP (fun v => decide (4 ≤ B.neighbourCountOn C.left v)) ≤ 2 at few
  rw [List.countP_append] at few
  have sum := red_degree_from_small_blue x hx
  change R.neighbourCountOn C.left x + B.neighbourCountOn C.left x = 7 at sum
  exact E.no_red_edge_of_twelve K no (by decide) 3 M (List.Pairwise.filter _ E.W_nodup)
    (by omega) (fun _ h => (List.mem_filter.mp h).1)
    (fun _ h => of_decide_eq_true (List.mem_filter.mp h).2) x hx (show 5 ≤ R.neighbourCountOn C.left x by omega) w hw

private theorem degree_eq_of_profile {G : Graph n} (A : Fin k → Fin n) (r x : Fin n)
    (same : ∀ j, G.neighbourProfile A r j = G.neighbourProfile A x j) :
    G.neighbourCountOn A r = G.neighbourCountOn A x := by
  rw [Graph.neighbourCountOn_eq_countP,Graph.neighbourCountOn_eq_countP]
  exact congrArg (fun p => (List.finRange k).countP p) (funext same)

/-- With seven vertices in P, a single vertex from the low-degree
group or the repeated triplet extends W to a red independent set of size 18. -/
theorem Stable17Exterior.exclude_repeated_triplet_at_seven {colour : EdgeColouring 41} {red : Fin 3}
    {C : BlueCliquePair colour red 7 10} {hsym : ∀ u v, colour u v = colour v u}
    (E : Stable17Exterior C hsym) (K : GreenStarCut C) (no : ¬ MonochromaticC11 colour)
    (r q : Fin 41) (triplet : (colourGraph colour hsym C.blue).neighbourCountOn C.left r = 3)
    (uniform : ∀ x ∈ E.P ++ E.W, x ≠ q →
      3 ≤ (colourGraph colour hsym C.blue).neighbourCountOn C.left x →
      ∀ j : Fin 7, (colourGraph colour hsym C.blue).neighbourProfile C.left r j =
        (colourGraph colour hsym C.blue).neighbourProfile C.left x j)
    (few : (E.P ++ E.W).countP (fun v => decide
      (4 ≤ (colourGraph colour hsym C.blue).neighbourCountOn C.left v)) ≤ 2)
    (pSize : E.P.length ≤ 7) : False := by
  classical
  let R := colourGraph colour hsym red
  have total := E.total
  have cap := E.W_bound
  obtain ⟨x,hx,xq⟩ := find_outside (used := [q]) E.P_nodup (by simp; omega)
  have xq : x ≠ q := fun e => xq (List.mem_singleton.mpr e)
  have noRed (w) (hw : w ∈ E.W) : ¬ R.Adj x w := by
    exact E.no_red_cross_of_small_triplet K no r q triplet uniform few (by omega) x hx xq w hw
  apply E.no_large_red_join no [x] (by simp) (fun u h => List.mem_singleton.mp h ▸ hx)
    (by omega) (by simp; omega) _ (fun u h w hw => List.mem_singleton.mp h ▸ noRed w hw)
  intro u hu v hv
  rw [List.mem_singleton.mp hu,List.mem_singleton.mp hv]
  exact R.loopless _

private def cliqueCycleOrder (i : Fin 11) : Fin 11 :=
  ([0,10,1,7,2,8,3,9,4,5,6] : List (Fin 11))[i.val]'i.isLt

private theorem cycle_in_seven_clique_with_connectors {G : Graph n} (A f : Fin 7 → Fin n)
    (ai : Function.Injective A) (fi : Function.Injective f)
    (fresh : ∀ i j, f i ≠ A j)
    (clique : ∀ i j, i ≠ j → G.Adj (f i) (f j))
    (first : 2 ≤ G.commonNeighbourCountOn A (f 1) (f 2))
    (second : 3 ≤ G.commonNeighbourCountOn A (f 2) (f 3))
    (third : 3 ≤ G.commonNeighbourCountOn A (f 3) (f 4))
    (fourth : 4 ≤ G.commonNeighbourCountOn A (f 0) (f 1)) : ContainsC11 G := by
  let a (i : Fin 4) : Fin 7 := ([1,2,3,0] : List (Fin 7))[i.val]'i.isLt
  let b (i : Fin 4) : Fin 7 := ([2,3,4,1] : List (Fin 7))[i.val]'i.isLt
  have cases : ∀ i : Fin 4, i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by decide
  have counts (i : Fin 4) : i.val < G.commonNeighbourCountOn A (f (a i)) (f (b i)) := by
    rcases cases i with rfl | rfl | rfl | rfl
    · exact Nat.lt_of_lt_of_le (by decide : 0 < 2) first
    · exact Nat.lt_of_lt_of_le (by decide : 1 < 3) second
    · exact Nat.lt_of_lt_of_le (by decide : 2 < 3) third
    · exact fourth
  obtain ⟨s,si,hs⟩ := G.commonNeighbour_representatives A (f ∘ a) (f ∘ b) counts
  let g : Fin 11 → Fin n := Fin.addCases (m := 7) (n := 4) (motive := fun _ => Fin n) f (A ∘ s)
  have left (i : Fin 7) : g (Fin.castAdd 4 i) = f i := Fin.addCases_left i
  have right (i : Fin 4) : g (Fin.natAdd 7 i) = A (s i) := Fin.addCases_right i
  have gi : Function.Injective g := by
    intro i j
    refine Fin.addCases (m := 7) (n := 4) (motive := fun i => g i = g j → i = j) ?_ ?_ i
    · intro i
      refine Fin.addCases (m := 7) (n := 4)
        (motive := fun j => g (Fin.castAdd 4 i) = g j → Fin.castAdd 4 i = j) ?_ ?_ j
      · intro j eq
        exact congrArg (Fin.castAdd 4) (fi ((left i).symm.trans (eq.trans (left j))))
      · intro j eq
        exact False.elim (fresh i (s j) ((left i).symm.trans (eq.trans (right j))))
    · intro i
      refine Fin.addCases (m := 7) (n := 4)
        (motive := fun j => g (Fin.natAdd 7 i) = g j → Fin.natAdd 7 i = j) ?_ ?_ j
      · intro j eq
        exact False.elim (fresh j (s i) ((left j).symm.trans (eq.symm.trans (right i))))
      · intro j eq
        exact congrArg (Fin.natAdd 7) (si (ai ((right i).symm.trans (eq.trans (right j)))))
  have orderInj : Function.Injective cliqueCycleOrder :=
    (by decide : ∀ i j : Fin 11, cliqueCycleOrder i = cliqueCycleOrder j → i = j)
  refine ⟨g ∘ cliqueCycleOrder,gi.comp orderInj,?_⟩
  intro i
  have all : ∀ i : Fin 11, i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨
      i = 7 ∨ i = 8 ∨ i = 9 ∨ i = 10 := by decide
  rcases all i with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change G.Adj (g (Fin.castAdd 4 0)) (g (Fin.natAdd 7 (3 : Fin 4)))
    rw [left,right]
    exact (hs 3).1
  · change G.Adj (g (Fin.natAdd 7 (3 : Fin 4))) (g (Fin.castAdd 4 1))
    rw [right,left]
    exact G.symmetric (hs 3).2
  · change G.Adj (g (Fin.castAdd 4 1)) (g (Fin.natAdd 7 (0 : Fin 4)))
    rw [left,right]
    exact (hs 0).1
  · change G.Adj (g (Fin.natAdd 7 (0 : Fin 4))) (g (Fin.castAdd 4 2))
    rw [right,left]
    exact G.symmetric (hs 0).2
  · change G.Adj (g (Fin.castAdd 4 2)) (g (Fin.natAdd 7 (1 : Fin 4)))
    rw [left,right]
    exact (hs 1).1
  · change G.Adj (g (Fin.natAdd 7 (1 : Fin 4))) (g (Fin.castAdd 4 3))
    rw [right,left]
    exact G.symmetric (hs 1).2
  · change G.Adj (g (Fin.castAdd 4 3)) (g (Fin.natAdd 7 (2 : Fin 4)))
    rw [left,right]
    exact (hs 2).1
  · change G.Adj (g (Fin.natAdd 7 (2 : Fin 4))) (g (Fin.castAdd 4 4))
    rw [right,left]
    exact G.symmetric (hs 2).2
  · change G.Adj (g (Fin.castAdd 4 4)) (g (Fin.castAdd 4 5))
    rw [left,left]
    exact clique _ _ (by decide)
  · change G.Adj (g (Fin.castAdd 4 5)) (g (Fin.castAdd 4 6))
    rw [left,left]
    exact clique _ _ (by decide)
  · change G.Adj (g (Fin.castAdd 4 6)) (g (Fin.castAdd 4 0))
    rw [left,left]
    exact clique _ _ (by decide)

private def lowPairs (i : Fin 6) : Fin 4 × Fin 4 :=
  ([(0,1),(0,2),(0,3),(1,2),(1,3),(2,3)] : List (Fin 4 × Fin 4))[i.val]'i.isLt

private def lowPairIndex (u v : Fin 4) : Nat :=
  if u = 0 then v.val-1 else if u = 1 then v.val+1 else 5

private def lowMaskEdge (mask : Nat) (u v : Fin 4) : Bool :=
  if u = v then false
  else mask.testBit (if u < v then lowPairIndex u v else lowPairIndex v u)

private theorem lowPairIndex_bounds : ∀ u v : Fin 4, u < v →
    ∃ i : Fin 6, i.val = lowPairIndex u v ∧ lowPairs i = (u,v) := by decide

private def orderFour (a b c d : Fin 4) (i : Fin 4) : Fin 4 :=
  ([a,b,c,d] : List (Fin 4))[i.val]'i.isLt

private theorem low_pattern_check : ∀ mask : Fin 64,
    (¬ ∃ a b c : Fin 4, a < b ∧ b < c ∧
      lowMaskEdge mask.val a b = false ∧ lowMaskEdge mask.val a c = false ∧
      lowMaskEdge mask.val b c = false) →
    ∃ (triangle : Bool) (a b c d : Fin 4), [a,b,c,d].Nodup ∧
      ∀ i j, lowPattern triangle i j = true →
        lowMaskEdge mask.val (orderFour a b c d i) (orderFour a b c d j) = true := by
  decide +kernel

private theorem low_pattern_of_no_independent_triple {G : Graph n} (f : Fin 4 → Fin n)
    (no : ¬ ∃ a b c : Fin 4, a < b ∧ b < c ∧
      ¬ G.Adj (f a) (f b) ∧ ¬ G.Adj (f a) (f c) ∧ ¬ G.Adj (f b) (f c)) :
    ∃ (triangle : Bool) (order : Fin 4 → Fin 4), Function.Injective order ∧
      ∀ i j, lowPattern triangle i j = true → G.Adj (f (order i)) (f (order j)) := by
  classical
  let bits (i : Fin 6) := decide (G.Adj (f (lowPairs i).1) (f (lowPairs i).2))
  let mask : Fin 64 := ⟨packMask bits,packMask_bound bits⟩
  have increasing (a b : Fin 4) (ab : a < b) :
      lowMaskEdge mask.val a b = true ↔ G.Adj (f a) (f b) := by
    obtain ⟨i,eq,pair⟩ := lowPairIndex_bounds a b ab
    have ne : a ≠ b := fun e => (Nat.ne_of_lt ab) (congrArg Fin.val e)
    change lowMaskEdge (packMask bits) a b = true ↔ _
    simp [lowMaskEdge,ne,ab,← eq,packMask_bits,bits,pair]
  have edge (a b : Fin 4) : lowMaskEdge mask.val a b = true ↔ G.Adj (f a) (f b) := by
    rcases Nat.lt_trichotomy a.val b.val with ab | e | ba
    · exact increasing a b ab
    · have eq : a = b := Fin.ext e
      subst b
      simp [lowMaskEdge,G.loopless]
    · have hab : ¬ a < b := by
        change ¬ a.val < b.val
        omega
      have hba : b < a := ba
      have ne : a ≠ b := fun e => (Nat.ne_of_lt ba) (congrArg Fin.val e.symm)
      have same : lowMaskEdge mask.val a b = lowMaskEdge mask.val b a := by
        simp only [lowMaskEdge,ite_eq_right ne,ite_eq_right ne.symm,ite_eq_right hab,ite_eq_left hba]
      rw [same,increasing b a hba]
      exact ⟨G.symmetric,G.symmetric⟩
  have safe : ¬ ∃ a b c : Fin 4, a < b ∧ b < c ∧ lowMaskEdge mask.val a b = false ∧
      lowMaskEdge mask.val a c = false ∧ lowMaskEdge mask.val b c = false := by
    rintro ⟨a,b,c,ab,bc,hab,hac,hbc⟩
    exact no ⟨a,b,c,ab,bc,fun h => Bool.false_ne_true (hab.symm.trans ((edge a b).mpr h)),
      fun h => Bool.false_ne_true (hac.symm.trans ((edge a c).mpr h)),
      fun h => Bool.false_ne_true (hbc.symm.trans ((edge b c).mpr h))⟩
  obtain ⟨triangle,a,b,c,d,nd,es⟩ := low_pattern_check mask safe
  exact ⟨triangle,orderFour a b c d,fun _ _ h => Fin.ext (nd.eq_of_getElem_eq _ _ h),
    fun i j h => (edge _ _).mp (es i j h)⟩

theorem stable_of_pairwise {G : Graph n} {xs : List (Fin n)}
    (h : xs.Pairwise fun u v => ¬ G.Adj u v) :
    ∀ u ∈ xs, ∀ v ∈ xs, ¬ G.Adj u v := by
  induction xs with
  | nil => simp
  | cons x tail ih =>
    have p := List.pairwise_cons.mp h
    intro u hu v hv edge
    rcases List.mem_cons.mp hu with e | hu
    · subst u
      rcases List.mem_cons.mp hv with e | hv
      · subst v
        exact G.loopless _ edge
      · exact p.1 v hv edge
    · rcases List.mem_cons.mp hv with e | hv
      · subst v
        exact p.1 u hu (G.symmetric edge)
      · exact ih p.2 u hu v hv edge

/-- The common-triplet branch is impossible for the last two sizes of P.
The twelve-vertex criterion removes the red cut to W. With eight
vertices the remaining red clique has four distinct connectors. With
nine, the low vertices supply a matching or a triangle for the red cycle. -/
theorem Stable17Exterior.exclude_repeated_triplet_at_eight_or_nine
    {colour : EdgeColouring 41} {red : Fin 3}
    {C : BlueCliquePair colour red 7 10} {hsym : ∀ u v, colour u v = colour v u}
    (E : Stable17Exterior C hsym) (K : GreenStarCut C) (no : ¬ MonochromaticC11 colour)
    (r q : Fin 41) (hq : q ∈ E.P ++ E.W)
    (triplet : (colourGraph colour hsym C.blue).neighbourCountOn C.left r = 3)
    (multiple : 2 ≤ (colourGraph colour hsym C.blue).neighbourCountOn C.left q)
    (spill : ∃ i : Fin 7, (colourGraph colour hsym C.blue).Adj q (C.left i) ∧
      ¬ (colourGraph colour hsym C.blue).Adj r (C.left i))
    (uniform : ∀ x ∈ E.P ++ E.W, x ≠ q →
      3 ≤ (colourGraph colour hsym C.blue).neighbourCountOn C.left x →
      ∀ j : Fin 7, (colourGraph colour hsym C.blue).neighbourProfile C.left r j =
        (colourGraph colour hsym C.blue).neighbourProfile C.left x j)
    (few : (E.P ++ E.W).countP (fun v => decide
      (4 ≤ (colourGraph colour hsym C.blue).neighbourCountOn C.left v)) ≤ 2)
    (lowCap : (E.P.filter (fun v => decide
      ((colourGraph colour hsym C.blue).neighbourCountOn C.left v ≤ 2))).length ≤ 5)
    (size : E.P.length = 8 ∨ E.P.length = 9) : False := by
  classical
  let B := colourGraph colour hsym C.blue
  let R := colourGraph colour hsym red
  let G := colourGraph colour hsym C.green
  let D := E.P.erase q
  let low (x : Fin 41) := decide (B.neighbourCountOn C.left x ≤ 2)
  let repeated (x : Fin 41) := decide (∀ j : Fin 7,
    B.neighbourProfile C.left r j = B.neighbourProfile C.left x j)
  let J := D.filter repeated
  let L := D.filter low
  have pMin : 8 ≤ E.P.length := by rcases size with s | s <;> omega
  have pMax : E.P.length ≤ 9 := by rcases size with s | s <;> omega
  have total := E.total
  have dmin : E.P.length ≤ D.length + 1 := by
    change E.P.length ≤ (E.P.erase q).length + 1
    rw [List.length_erase]
    split <;> omega
  have dn : D.Nodup := E.P_nodup.erase _
  have jm (x) (h : x ∈ J) : x ∈ D ∧ ∀ j : Fin 7,
      B.neighbourProfile C.left r j = B.neighbourProfile C.left x j := by
    simpa only [J,repeated,List.mem_filter,decide_eq_true_eq] using h
  have lm (x) (h : x ∈ L) : x ∈ D ∧ B.neighbourCountOn C.left x ≤ 2 := by
    simpa only [L,low,List.mem_filter,decide_eq_true_eq] using h
  have dp (x) (h : x ∈ D) : x ≠ q ∧ x ∈ E.P := E.P_nodup.mem_erase_iff.mp h
  have jn : J.Nodup := List.Pairwise.filter _ dn
  have ln : L.Nodup := List.Pairwise.filter _ dn
  have du (x) (h : x ∈ J) : B.neighbourCountOn C.left x = 3 :=
    (degree_eq_of_profile C.left r x (jm x h).2).symm.trans triplet
  have jcap : J.length ≤ 3 := by
    apply Classical.byContradiction
    intro large
    have jIn : J ⊆ E.P.filter repeated := fun x h =>
      List.mem_filter.mpr ⟨(dp x (jm x h).1).2,decide_eq_true (jm x h).2⟩
    have full := jn.length_le_of_subset jIn
    exact E.exclude_four_repeated_triplets no r q hq triplet multiple spill
      (show 4 ≤ (E.P.filter repeated).length by omega)
      (fun x hx ne dx => uniform x (List.mem_append_left _ hx) ne dx) pMin
  have lcap : L.length ≤ 5 := by
    have lIn : L ⊆ E.P.filter low := fun x h =>
      List.mem_filter.mpr ⟨(dp x (lm x h).1).2,decide_eq_true (lm x h).2⟩
    change (E.P.filter low).length ≤ 5 at lowCap
    exact Nat.le_trans (ln.length_le_of_subset lIn) lowCap
  have split : D.length = L.length + J.length := by
    have same : D.countP (fun x => decide (3 ≤ B.neighbourCountOn C.left x)) = D.countP repeated := by
      apply List.countP_congr
      intro x hx
      simp only [repeated,decide_eq_true_eq]
      constructor
      · exact uniform x (List.mem_append_left _ (dp x hx).2) (dp x hx).1
      · intro h
        have he := degree_eq_of_profile C.left r x h
        have ht : B.neighbourCountOn C.left r = 3 := triplet
        omega
    have b := filter_budget (B.neighbourCountOn C.left) 2 D
    change D.length = L.length + D.countP (fun x => decide (3 ≤ B.neighbourCountOn C.left x)) at b
    rw [same,List.countP_eq_length_filter] at b
    exact b
  have close (s : List (Fin 41)) (nd : s.Nodup) (sub : s ⊆ D)
      (enough : E.P.length ≤ s.length + 6)
      (stable : s.Pairwise fun u v => ¬ R.Adj u v) : False :=
    E.no_large_red_join no s nd (fun u h => (dp u (sub h)).2)
      (by omega) (by omega) (stable_of_pairwise stable) (fun u h w hw =>
        E.no_red_cross_of_small_triplet K no r q triplet uniform few pMax u
          (dp u (sub h)).2 (dp u (sub h)).1 w hw)
  obtain ⟨order,oi,_,expose⟩ := order_support (B.neighbourProfile C.left r) triplet
  let core (i : Fin 4) : Fin 7 := order ⟨3+i.val,by omega⟩
  let Q := C.left ∘ core
  have ci : Function.Injective core := by
    intro a b e
    have h := congrArg (fun j : Fin 7 => j.val) (oi e)
    exact Fin.ext (by change 3+a.val = 3+b.val at h; omega)
  have out (i : Fin 4) : B.neighbourProfile C.left r (core i) = false := by
    simpa [core,show ¬ 3+i.val < 3 by omega] using expose ⟨3+i.val,by omega⟩
  have redOfNo (x : Fin 41) (hx : x ∈ D) (i : Fin 7) (hb : ¬ B.Adj x (C.left i)) :
      R.Adj x (C.left i) :=
    adj_blue_of_no_red_green C.red_ne_blue.symm C.blue_ne_green C.red_ne_green
      (E.fresh_left x (List.mem_append_left _ (dp x hx).2) i) hb (E.P_no_green_left x (dp x hx).2 i)
  have redAttach (x) (hx : x ∈ J) (i : Fin 4) : R.Adj x (Q i) := by
    apply redOfNo x (jm x hx).1 (core i)
    have b := ((jm x hx).2 (core i)).symm.trans (out i)
    simpa [Graph.neighbourProfile] using b
  have redDegree (x) (hx : x ∈ D) :
      R.neighbourCountOn C.left x + B.neighbourCountOn C.left x = 7 :=
    red_degree_from_small_blue x (dp x hx).2
  have noCycle : ¬ ContainsC11 R :=
    fun h => no ((monochromatic_iff_colour_graph colour hsym).mpr ⟨red,h⟩)
  rcases size with eight | nine
  · have clique (x y) (hx : x ∈ D) (hy : y ∈ D) (ne : x ≠ y) : R.Adj x y := by
      apply Classical.byContradiction
      intro missing
      exact close [x,y] (by simp [ne]) (by simp [hx,hy]) (by simp; omega) (by simpa using missing)
    let first := J.take 2
    let last := J.drop 2
    let seq := first ++ (L ++ last)
    have fLen : first.length = 2 := by
      have : 2 ≤ J.length := by omega
      simp [first,Nat.min_eq_left this]
    have reorder : first ++ last = J := List.take_append_drop _ _
    have dropLen : first.length + last.length = J.length := by
      rw [← List.length_append,reorder]
    have enough : 7 ≤ seq.length := by
      simp only [seq,List.length_append,fLen] at *
      omega
    have pair : (first ++ last).Nodup := reorder.symm ▸ jn
    have sep (a b) (ha : a ∈ J) (hb : b ∈ L) : a ≠ b := by
      intro e
      subst b
      have hd := du a ha
      have hl := (lm a hb).2
      omega
    have nd : seq.Nodup := List.nodup_append.mpr
      ⟨(List.nodup_append.mp pair).1,List.nodup_append.mpr ⟨ln,(List.nodup_append.mp pair).2.1,
        fun a ha b hb e => sep b a (List.mem_of_mem_drop hb) ha e.symm⟩,
        fun a ha b hb => (List.mem_append.mp hb).elim
          (sep a b (List.mem_of_mem_take ha)) ((List.nodup_append.mp pair).2.2 a ha b)⟩
    let f := inList seq ∘ Fin.castLE enough
    have fi : Function.Injective f := (inList_injective seq nd).comp
      (fun _ _ h => Fin.ext (congrArg (fun j : Fin seq.length => j.val) h))
    have fm (i : Fin 7) : f i ∈ D := by
      have hx := inList_mem seq (Fin.castLE enough i)
      rcases List.mem_append.mp hx with h | h
      · exact (jm _ (List.mem_of_mem_take h)).1
      · rcases List.mem_append.mp h with h | h
        · exact (lm _ h).1
        · exact (jm _ (List.mem_of_mem_drop h)).1
    have fromJ (i : Fin 7) (hi : i.val < 2) : f i ∈ J := by
      change (first ++ (L ++ last))[i.val]'(Nat.lt_of_lt_of_le i.isLt enough) ∈ J
      rw [List.getElem_append_left (by omega : i.val < first.length)]
      exact List.mem_of_mem_take (List.getElem_mem _)
    have fromL (i : Fin 7) (lo : 2 ≤ i.val) (hi : i.val < 5) : f i ∈ L := by
      have enoughL : 4 ≤ L.length := by omega
      change (first ++ (L ++ last))[i.val]'(Nat.lt_of_lt_of_le i.isLt enough) ∈ L
      rw [List.getElem_append_right (by omega : first.length ≤ i.val),
        List.getElem_append_left (by omega : i.val-first.length < L.length)]
      exact List.getElem_mem _
    have jd (i : Fin 7) (h : i.val < 2) : 4 ≤ R.neighbourCountOn C.left (f i) := by
      have a := redDegree _ (fm i)
      have b := du _ (fromJ i h)
      omega
    have ld (i : Fin 7) (lo : 2 ≤ i.val) (hi : i.val < 5) : 5 ≤ R.neighbourCountOn C.left (f i) := by
      have a := redDegree _ (fm i)
      have b := (lm _ (fromL i lo hi)).2
      omega
    have both : 4 ≤ R.commonNeighbourCountOn C.left (f 0) (f 1) := by
      have every : R.commonProfile C.left (f 0) (f 1) ∘ core = fun _ => true := by
        funext i
        have r₀ := redAttach _ (fromJ 0 (by decide)) i
        have r₁ := redAttach _ (fromJ 1 (by decide)) i
        change R.Adj (f 0) (C.left (core i)) at r₀
        change R.Adj (f 1) (C.left (core i)) at r₁
        simp [Graph.commonProfile,Graph.neighbourProfile,r₀,r₁]
      have le := count_on_indices_le (R.commonProfile C.left (f 0) (f 1)) core ci
      rw [every] at le
      change 4 ≤ (List.finRange 7).countP (R.commonProfile C.left (f 0) (f 1))
      simpa using le
    apply noCycle (cycle_in_seven_clique_with_connectors C.left f C.left_injective fi
      (fun i j => E.fresh_left _ (List.mem_append_left _ (dp _ (fm i)).2) j)
      (fun i j ne => clique _ _ (fm i) (fm j) (fun eq => ne (fi eq))) ?_ ?_ ?_ both)
    · have a := jd 1 (by decide)
      have b := ld 2 (by decide) (by decide)
      have c := R.commonNeighbourCountOn_lower C.left (f 1) (f 2)
      omega
    · have a := ld 2 (by decide) (by decide)
      have b := ld 3 (by decide) (by decide)
      have c := R.commonNeighbourCountOn_lower C.left (f 2) (f 3)
      omega
    · have a := ld 3 (by decide) (by decide)
      have b := ld 4 (by decide) (by decide)
      have c := R.commonNeighbourCountOn_lower C.left (f 3) (f 4)
      omega
  · have jSize : 3 ≤ J.length := by omega
    have lSize : 4 ≤ L.length := by omega
    let v := inList L ∘ Fin.castLE lSize
    have vi : Function.Injective v := (inList_injective L ln).comp
      (fun _ _ h => Fin.ext (congrArg (fun j : Fin L.length => j.val) h))
    have vm (i : Fin 4) : v i ∈ L := inList_mem _ _
    have safe : ¬ ∃ a b c : Fin 4, a < b ∧ b < c ∧
        ¬ R.Adj (v a) (v b) ∧ ¬ R.Adj (v a) (v c) ∧ ¬ R.Adj (v b) (v c) := by
      rintro ⟨a,b,c,ab,bc,nab,nac,nbc⟩
      have ane : v a ≠ v b := fun e => (Nat.ne_of_lt ab) (congrArg Fin.val (vi e))
      have bne : v b ≠ v c := fun e => (Nat.ne_of_lt bc) (congrArg Fin.val (vi e))
      have cne : v a ≠ v c := fun e => (Nat.ne_of_lt (Nat.lt_trans ab bc)) (congrArg Fin.val (vi e))
      exact close [v a,v b,v c] (by simp [ane,bne,cne])
        (by simp [(lm _ (vm a)).1,(lm _ (vm b)).1,(lm _ (vm c)).1]) (by simp; omega)
        (by simp [nab,nac,nbc])
    obtain ⟨triangle,route,ri,edges⟩ := low_pattern_of_no_independent_triple (G := R) v safe
    let Y := v ∘ route
    let copies := inList J ∘ Fin.castLE jSize
    have bi : Function.Injective copies := (inList_injective J jn).comp
      (fun _ _ h => Fin.ext (congrArg (fun j : Fin J.length => j.val) h))
    have cm (i : Fin 3) : copies i ∈ J := inList_mem _ _
    have redFromCopy (x y) (hx : x ∈ J) (hy : y ∈ D) (ne : x ≠ y)
        (nonempty : 1 ≤ B.neighbourCountOn C.left y) : R.Adj x y := by
      have subJ : J ⊆ E.P.filter repeated := fun x h =>
        List.mem_filter.mpr ⟨(dp x (jm x h).1).2,decide_eq_true (jm x h).2⟩
      have many := Nat.le_trans jSize (jn.length_le_of_subset subJ)
      exact E.red_edges_from_repeated_triplet no r q hq triplet multiple spill many
        x y (dp x (jm x hx).1).2 (dp y hy).2 ne (dp y hy).1 (jm x hx).2 nonempty
    have isLow (i : Fin 4) : Y i ∈ L ∧ B.neighbourCountOn C.left (Y i) ≤ 2 :=
      ⟨vm (route i),(lm _ (vm (route i))).2⟩
    have apart (i : Fin 3) (j : Fin 4) : copies i ≠ Y j := by
      have a := du _ (cm i)
      have b := (isLow j).2
      intro eq
      rw [eq] at a
      omega
    apply noCycle
    apply cycle_from_three_copy_links copies Q Y bi (C.left_injective.comp ci) (vi.comp ri)
      (fun i j => E.fresh_left _ (List.mem_append_left _ (dp _ (jm _ (cm i)).1).2) (core j))
      apart (fun i j => E.fresh_left _ (List.mem_append_left _ (dp _ (lm _ (isLow i).1).1).2) (core j))
      (fun i j ne => redFromCopy _ _ (cm i) (jm _ (cm j)).1 (fun e => ne (bi e))
        (by have a := du _ (cm j); omega)) (fun i j => redAttach _ (cm i) j) triangle edges
    intro i
    have mem := (lm _ (isLow i).1).1
    by_cases nonempty : 1 ≤ B.neighbourCountOn C.left (Y i)
    · refine Or.inr ⟨?_,fun j => redFromCopy _ _ (cm j) mem (apart j i) nonempty⟩
      have cap : B.neighbourCountOn Q (Y i) ≤ B.neighbourCountOn C.left (Y i) :=
        degree_on_sites_le (G := B) C.left core ci (Y i)
      have zero := (G.neighbourCountOn_eq_zero Q (Y i)).mpr
        (fun j => E.P_no_green_left _ (dp _ mem).2 (core j))
      have sum := colour_neighbourCountOn_sum colour hsym Q (Y i)
        (fun j => E.fresh_left _ (List.mem_append_left _ (dp _ mem).2) (core j))
        red C.blue C.green C.red_ne_blue C.red_ne_green C.blue_ne_green
      change R.neighbourCountOn Q (Y i) + B.neighbourCountOn Q (Y i) + G.neighbourCountOn Q (Y i) = 4 at sum
      have b := (isLow i).2
      omega
    · exact Or.inl (fun j => redOfNo _ mem (core j)
        ((B.neighbourCountOn_eq_zero C.left (Y i)).mp (by omega) (core j)))

end RamseyC11
end

section
namespace RamseyC11

open RamseyC9

/-- Three complementary sites for a four-site confinement. -/
private structure ConfinedSites {colour : EdgeColouring 41} {red : Fin 3}
    {C : BlueCliquePair colour red 7 10} {hsym : ∀ u v, colour u v = colour v u}
    (E : Stable17Exterior C hsym) where
  sites : Fin 3 → Fin 7
  inj : Function.Injective sites
  degree : ∀ x ∈ E.P ++ E.W,
    (colourGraph colour hsym C.blue).neighbourCountOn C.left x ≤ 4
  noBlue : ∀ x ∈ E.P ++ E.W,
    2 ≤ (colourGraph colour hsym C.blue).neighbourCountOn C.left x →
    ∀ i, ¬ (colourGraph colour hsym C.blue).Adj x (C.left (sites i))
  redCross : ∀ x ∈ E.P, ∀ y ∈ E.P,
    1 ≤ (colourGraph colour hsym C.blue).neighbourCountOn (C.left ∘ sites) x →
    (colourGraph colour hsym C.blue).neighbourCountOn (C.left ∘ sites) y = 0 →
    1 ≤ (colourGraph colour hsym C.blue).neighbourCountOn C.left y →
    (colourGraph colour hsym red).Adj x y

private theorem confined_sites {colour : EdgeColouring 41} {red : Fin 3}
    {C : BlueCliquePair colour red 7 10} {hsym : ∀ u v, colour u v = colour v u}
    (E : Stable17Exterior C hsym) (no : ¬ MonochromaticC11 colour)
    (many : 5 ≤ (E.P ++ E.W).countP (fun v => decide
      (3 ≤ (colourGraph colour hsym C.blue).neighbourCountOn C.left v)))
    (cap : blueSupportUnion (colourGraph colour hsym C.blue) C.left
      ((E.P ++ E.W).filter fun v => decide
        (2 ≤ (colourGraph colour hsym C.blue).neighbourCountOn C.left v)) ≤ 4) :
    Nonempty (ConfinedSites E) := by
  classical
  let B := colourGraph colour hsym C.blue
  let O := E.P ++ E.W
  let M := O.filter fun x => decide (2 ≤ B.neighbourCountOn C.left x)
  let F (j : Fin 7) := M.any (fun x => B.neighbourProfile C.left x j)
  have capF : (List.finRange 7).countP F ≤ 4 := cap
  obtain ⟨order,oi,os,expose⟩ := order_support F (rfl : (List.finRange 7).countP F = _)
  let A := C.left ∘ order
  let sites (i : Fin 3) : Fin 7 := order ⟨4+i.val,by omega⟩
  have si : Function.Injective sites := by
    intro i j e
    have eq := congrArg (fun k : Fin 7 => k.val) (oi e)
    exact Fin.ext (by change 4+i.val = 4+j.val at eq; omega)
  have support (x) (hx : x ∈ O) (dx : 2 ≤ B.neighbourCountOn C.left x)
      (i : Fin 7) (edge : B.Adj x (A i)) : i.val < 4 := by
    have h : F (order i) = true := List.any_eq_true.mpr
      ⟨x,List.mem_filter.mpr ⟨hx,decide_eq_true dx⟩,by simpa [Graph.neighbourProfile,A] using edge⟩
    have l := of_decide_eq_true ((expose i).symm.trans h)
    omega
  have permCount (x : Fin 41) : B.neighbourCountOn A x = B.neighbourCountOn C.left x := by
    let l := (List.finRange 7).map order
    have nd : l.Nodup := List.pairwise_map.mpr ((List.nodup_finRange 7).imp (fun h e => h (oi e)))
    have perm : l.Perm (List.finRange 7) := List.perm_ext_iff_of_nodup nd (List.nodup_finRange 7) |>.mpr (by
      intro j
      obtain ⟨i,hi⟩ := os j
      simp [l,← hi])
    rw [Graph.neighbourCountOn_eq_countP,Graph.neighbourCountOn_eq_countP]
    calc
      _ = l.countP (B.neighbourProfile C.left x) := List.countP_map.symm
      _ = _ := perm.countP_eq (B.neighbourProfile C.left x)
  refine ⟨⟨sites,si,?_,?_,?_⟩⟩
  · intro x hx
    by_cases large : 2 ≤ B.neighbourCountOn C.left x
    · change B.neighbourCountOn C.left x ≤ 4
      rw [← permCount,Graph.neighbourCountOn_eq_countP]
      have b : (List.finRange 7).countP (B.neighbourProfile A x) ≤
          (List.finRange 7).countP (fun j => decide (j.val < 4)) :=
        List.countP_mono_left fun j _ h => decide_eq_true (support x hx large j (of_decide_eq_true h))
      exact Nat.le_trans b (by decide)
    · change B.neighbourCountOn C.left x ≤ 4
      omega
  · intro x hx dx i e
    have b := support x hx dx ⟨4+i.val,by omega⟩ e
    change 4+i.val < 4 at b
    omega
  · intro x hx y hy dx dy nonempty
    let Q := C.left ∘ sites
    change 1 ≤ B.neighbourCountOn Q x at dx
    change B.neighbourCountOn Q y = 0 at dy
    change 1 ≤ B.neighbourCountOn C.left y at nonempty
    obtain ⟨i,xi,_⟩ := B.exists_neighbourOn_avoiding Q x [] (by simp; omega)
    obtain ⟨j₀,yj,_⟩ := B.exists_neighbourOn_avoiding C.left y [] (by simp; omega)
    obtain ⟨j,jj⟩ := os j₀
    have jSmall : j.val < 4 := by
      apply Classical.byContradiction
      intro h
      let t : Fin 3 := ⟨j.val-4,by have := j.isLt; omega⟩
      have ht : sites t = j₀ := by
        change order ⟨4+(j.val-4),_⟩ = j₀
        rw [← jj]
        apply congrArg order
        apply Fin.ext
        change 4 + (j.val - 4) = j.val
        omega
      exact ((B.neighbourCountOn_eq_zero Q y).mp dy t) (by simpa [Q,ht] using yj)
    let H := O.filter fun v => decide (3 ≤ B.neighbourCountOn C.left v)
    have hlen : 5 ≤ H.length := by simpa only [H,← List.countP_eq_length_filter] using many
    have allNd : O.Nodup :=
      List.nodup_append.mpr ⟨E.P_nodup,E.W_nodup,fun a ha b hb e => E.separate a ha (e ▸ hb)⟩
    have hn : H.Nodup := List.Pairwise.filter _ allNd
    obtain ⟨q,hq,qFresh⟩ := find_outside (used := [x,y]) hn (by simp; omega)
    obtain ⟨t,ht,tFresh⟩ := find_outside (used := [q,x,y]) hn (by simp; omega)
    have hp (a) (ha : a ∈ H) : a ∈ O ∧ 3 ≤ B.neighbourCountOn C.left a := by
      simpa only [H,List.mem_filter,decide_eq_true_eq] using ha
    have ex (a) (ha : a ∈ O) (i : Fin 7) : a ≠ A i := E.fresh_left a ha (order i)
    have noB : ¬ ContainsC11 B :=
      fun h => no ((monochromatic_iff_colour_graph colour hsym).mpr ⟨C.blue,h⟩)
    have notBlue := no_blue_edge_across_four_sites noB A (C.left_injective.comp oi)
      (fun i j ne => ⟨fun e => ne (oi (C.left_injective e)), C.left_clique _ _ (fun e => ne (oi e))⟩)
      q t x y (ex _ (hp _ hq).1) (ex _ (hp _ ht).1)
      (ex _ (List.mem_append_left _ hx)) (ex _ (List.mem_append_left _ hy))
      (fun h => tFresh (by simp [h])) (fun h => qFresh (by simp [h])) (fun h => qFresh (by simp [h]))
      (fun h => tFresh (by simp [h])) (fun h => tFresh (by simp [h]))
      (by rw [permCount]; exact (hp _ hq).2) (by rw [permCount]; exact (hp _ ht).2)
      (support _ (hp _ hq).1 (Nat.le_trans (by decide : 2 ≤ 3) (hp _ hq).2))
      (support _ (hp _ ht).1 (Nat.le_trans (by decide : 2 ≤ 3) (hp _ ht).2))
      ⟨4+i.val,by omega⟩ j (by simp) jSmall xi (by simpa [A,jj] using yj)
    have ne : x ≠ y := by intro e; subst y; omega
    exact adj_blue_of_no_red_green C.red_ne_blue.symm C.blue_ne_green C.red_ne_green
      ne notBlue (E.P_no_green x hx y hy)

private theorem ConfinedSites.noBlueSix {colour : EdgeColouring 41} {red : Fin 3}
    {C : BlueCliquePair colour red 7 10} {hsym : ∀ u v, colour u v = colour v u}
    {E : Stable17Exterior C hsym} (F : ConfinedSites E) (K : GreenStarCut C)
    (no : ¬ MonochromaticC11 colour) (L : List (Fin 41)) (nd : L.Nodup)
    (sub : L ⊆ E.P) (len : L.length = 6)
    (clique : ∀ x ∈ L, ∀ y ∈ L, x ≠ y → (colourGraph colour hsym C.blue).Adj x y) : False := by
  classical
  let B := colourGraph colour hsym C.blue
  let R := colourGraph colour hsym red
  obtain ⟨S,sNd,sSub,sLen,sDeg⟩ : ∃ S : List (Fin 41), S.Nodup ∧ S ⊆ L ∧
      5 ≤ S.length ∧ ∀ y ∈ S, B.neighbourCountOn C.left y ≤ 1 := by
    by_cases h : ∃ x ∈ L, 2 ≤ B.neighbourCountOn C.left x
    · obtain ⟨x,hx,dx⟩ := h
      refine ⟨L.erase x,nd.erase _,fun _ h => List.mem_of_mem_erase h,?_,?_⟩
      · rw [List.length_erase,ite_eq_left hx,len]
        decide
      · intro y hy
        have y' := nd.mem_erase_iff.mp hy
        exact E.blue_attachment_unique_large no L nd sub (by omega) clique x hx y y'.2 y'.1.symm dx
    · refine ⟨L,nd,fun _ h => h,by omega,fun x hx => ?_⟩
      have n : ¬ 2 ≤ B.neighbourCountOn C.left x := fun e => h ⟨x,hx,e⟩
      omega
  by_cases big : 11 ≤ E.P.length
  · let M := E.P.filter fun x => decide (x ∉ L)
    have dm : M.Nodup := List.Pairwise.filter _ E.P_nodup
    have hm (x) (h : x ∈ M) : x ∈ E.P ∧ x ∉ L := by
      simpa only [M,List.mem_filter,decide_eq_true_eq] using h
    have bound : E.P.length ≤ L.length + M.length := by
      have all : E.P ⊆ L ++ M := by intro x hx; by_cases h : x ∈ L <;> simp [M,h,hx]
      simpa only [List.length_append] using E.P_nodup.length_le_of_subset all
    apply no ((monochromatic_iff_colour_graph colour hsym).mpr ⟨C.blue,?_⟩)
    exact cycle_of_large_clique_join L M nd dm (fun x hx h => (hm x h).2 hx)
      (by omega) (by omega) (by omega) clique (fun y hy x hx => B.symmetric
        (E.blue_to_low_clique no L S sub sSub sNd sLen
          (fun y hy => F.degree y (List.mem_append_left _ (sub hy))) sDeg x y
          (hm x hx).1 (hm x hx).2 hy
          (Nat.le_trans (F.degree x (List.mem_append_left _ (hm x hx).1)) (by decide : 4 ≤ 5))))
  have w := E.total
  have stable (x) (hx : x ∈ S) (y) (hy : y ∈ S) : ¬ R.Adj x y := by
    by_cases e : x = y
    · subst y
      exact R.loopless _
    · intro h
      exact C.red_ne_blue (h.2.symm.trans (clique x (sSub hx) y (sSub hy) e).2)
  exact E.no_large_red_join no S sNd (fun x hx => sub (sSub hx)) (by omega) (by omega) stable
    (fun x hx y hy => by
      have hp := sub (sSub hx)
      have sum := red_degree_from_small_blue x hp
      have d := sDeg x hx
      change R.neighbourCountOn C.left x + B.neighbourCountOn C.left x = 7 at sum
      exact E.no_red_edge_of_twelve K no (by decide) 4 E.W E.W_nodup (by omega)
        (fun _ h => h) (fun u hu => F.degree u (List.mem_append_right _ hu)) x hp
        (show 6 ≤ R.neighbourCountOn C.left x by omega) y hy)

private theorem ConfinedSites.blueOnSites_unique {colour : EdgeColouring 41} {red : Fin 3}
    {C : BlueCliquePair colour red 7 10} {hsym : ∀ u v, colour u v = colour v u}
    {E : Stable17Exterior C hsym} (F : ConfinedSites E) (x : Fin 41) (hx : x ∈ E.P ++ E.W) :
    ∀ i j, (colourGraph colour hsym C.blue).Adj x (C.left (F.sites i)) →
      (colourGraph colour hsym C.blue).Adj x (C.left (F.sites j)) → i = j := by
  let B := colourGraph colour hsym C.blue
  intro i j hi hj
  apply Classical.byContradiction
  intro ne
  have e : (List.finRange 7).countP (B.neighbourProfile C.left x) ≥ 2 := by
    have sub : [F.sites i,F.sites j] ⊆ (List.finRange 7).filter (B.neighbourProfile C.left x) := by
      intro a ha
      rcases (show a = F.sites i ∨ a = F.sites j by simpa using ha) with rfl | rfl
      · exact List.mem_filter.mpr ⟨List.mem_finRange _,by simpa only [Graph.neighbourProfile,decide_eq_true_eq] using hi⟩
      · exact List.mem_filter.mpr ⟨List.mem_finRange _,by simpa only [Graph.neighbourProfile,decide_eq_true_eq] using hj⟩
    have sitesNe : F.sites i ≠ F.sites j := fun h => ne (F.inj h)
    have dn : [F.sites i,F.sites j].Nodup := by simp [sitesNe]
    simpa only [← List.countP_eq_length_filter,List.length_cons,List.length_nil] using dn.length_le_of_subset sub
  exact F.noBlue x hx (by simpa only [Graph.neighbourCountOn_eq_countP] using e) i hi


private theorem ConfinedSites.blueOnSites_le_one {colour : EdgeColouring 41} {red : Fin 3}
    {C : BlueCliquePair colour red 7 10} {hsym : ∀ u v, colour u v = colour v u}
    {E : Stable17Exterior C hsym} (F : ConfinedSites E) (x : Fin 41) (hx : x ∈ E.P ++ E.W) :
    (colourGraph colour hsym C.blue).neighbourCountOn (C.left ∘ F.sites) x ≤ 1 :=
  (colourGraph colour hsym C.blue).neighbourCountOn_le_one _ _ (F.blueOnSites_unique x hx)

private def walkFrom (G : Graph n) (a : Fin n) : List (Fin n) → Prop
  | [] => True
  | b :: xs => G.Adj a b ∧ walkFrom G b xs

private def redWalk (G : Graph n) : List (Fin n) → Prop
  | [] => True
  | a :: xs => walkFrom G a xs

private theorem walkFrom_join {G : Graph n} {a b : Fin n} {xs ys : List (Fin n)}
    (walk : walkFrom G a xs) (edge : G.Adj (xs.getLast?.getD a) b)
    (tail : walkFrom G b ys) : walkFrom G a (xs ++ b :: ys) := by
  induction xs generalizing a with
  | nil => exact ⟨edge,tail⟩
  | cons x xs ih =>
    obtain ⟨ax,rest⟩ := walk
    exact ⟨ax,ih rest (by
      cases xs with
      | nil => exact edge
      | cons y ys =>
        have h : y :: ys ≠ [] := by simp
        rw [← List.getLast?_cons_of_ne_nil (x := x) h]
        simpa only [List.getLast?_cons,Option.getD_some] using edge)⟩

private theorem redWalk_join {G : Graph n} {xs ys : List (Fin n)} {a b : Fin n}
    (walk₁ : redWalk G xs) (walk₂ : redWalk G ys)
    (last : xs.getLast? = some a) (first : ys.head? = some b) (edge : G.Adj a b) :
    redWalk G (xs ++ ys) := by
  cases xs with
  | nil => simp at last
  | cons x xs =>
    cases ys with
    | nil => simp at first
    | cons y ys =>
      have e : y = b := by simpa using first
      subst y
      apply walkFrom_join walk₁ ?_ walk₂
      cases xs with
      | nil =>
        have e : x = a := by simpa using last
        exact e.symm ▸ edge
      | cons x xs =>
        have e : (x :: xs).getLast? = some a := by simpa using last
        rw [e]
        exact edge

private theorem redWalk_reverse {G : Graph n} {xs : List (Fin n)} (h : redWalk G xs) :
    redWalk G xs.reverse := by
  induction xs with
  | nil => exact h
  | cons x tail ih =>
    cases tail with
    | nil => trivial
    | cons y tail =>
      obtain ⟨edge,rest⟩ := h
      rw [List.reverse_cons]
      apply redWalk_join (ih rest) (show redWalk G [x] from trivial) ?_ rfl (G.symmetric edge)
      simp

private theorem walkFrom_consecutive {G : Graph n} {x : Fin n} {xs : List (Fin n)}
    (h : walkFrom G x xs) (i : Nat) (hi : i+1 < (x :: xs).length) :
    G.Adj ((x :: xs)[i]'(by omega)) ((x :: xs)[i+1]'hi) := by
  induction xs generalizing x i with
  | nil => simp at hi
  | cons y tail ih =>
    cases i with
    | zero => exact h.1
    | succ i =>
      have hi' : i+1 < (y :: tail).length := by simp only [List.length_cons] at hi ⊢; omega
      exact ih h.2 i hi'

private theorem cycle_of_red_word {G : Graph n} (xs : List (Fin n)) (len : xs.length = 11)
    (nd : xs.Nodup) (walk : redWalk G xs)
    (close : ∀ x y, xs.getLast? = some x → xs.head? = some y → G.Adj x y) : ContainsC11 G := by
  cases xs with
  | nil => simp at len
  | cons x tail =>
    let f (i : Fin 11) := inList (x :: tail) (Fin.cast len.symm i)
    have fi : Function.Injective f := (inList_injective _ nd).comp
      (fun _ _ h => Fin.ext (congrArg (fun j : Fin (x :: tail).length => j.val) h))
    refine ⟨f,fi,?_⟩
    intro i
    by_cases last : i.val = 10
    · have eq : next i = 0 := by
        apply Fin.ext
        change (i.val+1)%11 = 0
        rw [last]
      rw [eq]
      apply close _ _ ?_ rfl
      rw [List.getLast?_eq_getElem?]
      have hi : (x :: tail).length - 1 < (x :: tail).length := by omega
      rw [List.getElem?_eq_getElem hi]
      congr 1
      change inList (x :: tail) ⟨(x :: tail).length-1,hi⟩ =
        inList (x :: tail) (Fin.cast len.symm i)
      apply congrArg (inList (x :: tail))
      exact Fin.ext (by simp [last,len])
    · have h : i.val+1 < (x :: tail).length := by have := i.isLt; omega
      have eq : (next i).val = i.val+1 := by
        change (i.val+1)%11 = i.val+1
        exact Nat.mod_eq_of_lt (by omega)
      have he := walkFrom_consecutive walk i.val h
      change G.Adj ((x :: tail)[i.val]'(by omega)) ((x :: tail)[(next i).val]'(by have := (next i).isLt; omega))
      simpa only [eq] using he

private structure ThreePaths (G : Graph n) (S : List (Fin n)) where
  paths : Fin 3 → List (Fin n)
  nonempty : ∀ i, paths i ≠ []
  walk : ∀ i, redWalk G (paths i)
  nd : ∀ i, (paths i).Nodup
  sub : ∀ i, paths i ⊆ S
  disjoint : ∀ i j, i ≠ j → ∀ x ∈ paths i, x ∉ paths j

private def ThreePaths.used {G : Graph n} {S : List (Fin n)} (P : ThreePaths G S) : List (Fin n) :=
  P.paths 0 ++ (P.paths 1 ++ P.paths 2)

private theorem fin_three : ∀ i : Fin 3, i = 0 ∨ i = 1 ∨ i = 2 := by decide

private theorem ThreePaths.mem_used {G : Graph n} {S : List (Fin n)} (P : ThreePaths G S) (x : Fin n) :
    x ∈ P.used ↔ ∃ i, x ∈ P.paths i := by
  simp only [ThreePaths.used,List.mem_append]
  refine ⟨fun h => ?_,?_⟩
  · rcases h with h | h | h
    · exact ⟨0,h⟩
    · exact ⟨1,h⟩
    · exact ⟨2,h⟩
  · rintro ⟨i,h⟩
    rcases fin_three i with rfl | rfl | rfl
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr h)

private theorem ThreePaths.used_nodup {G : Graph n} {S : List (Fin n)} (P : ThreePaths G S) :
    P.used.Nodup := by
  unfold ThreePaths.used
  apply List.nodup_append.mpr
  refine ⟨P.nd 0,List.nodup_append.mpr ⟨P.nd 1,P.nd 2,?_⟩,?_⟩
  · intro a ha b hb e
    exact P.disjoint 1 2 (by decide) a ha (e ▸ hb)
  · intro a ha b hb e
    rcases List.mem_append.mp hb with h | h
    · exact P.disjoint 0 1 (by decide) a ha (e ▸ h)
    · exact P.disjoint 0 2 (by decide) a ha (e ▸ h)

private theorem ThreePaths.used_sub {G : Graph n} {S : List (Fin n)} (P : ThreePaths G S) :
    P.used ⊆ S := fun x h => by
  obtain ⟨i,hi⟩ := (P.mem_used x).mp h
  exact P.sub i hi

private def ThreePaths.first {G : Graph n} {S : List (Fin n)} (P : ThreePaths G S) (i : Fin 3) :=
  (P.paths i).head (P.nonempty i)

private theorem ThreePaths.first_mem {G : Graph n} {S : List (Fin n)} (P : ThreePaths G S) (i : Fin 3) :
    P.first i ∈ P.paths i := List.head_mem (P.nonempty i)

private theorem ThreePaths.first_some {G : Graph n} {S : List (Fin n)} (P : ThreePaths G S) (i : Fin 3) :
    (P.paths i).head? = some (P.first i) := List.head?_eq_some_head (P.nonempty i)

private theorem ThreePaths.changed {G : Graph n} {S : List (Fin n)} (P : ThreePaths G S)
    (i : Fin 3) (path : List (Fin n)) (nonempty : path ≠ []) (walk : redWalk G path)
    (nd : path.Nodup) (sub : path ⊆ S)
    (apart : ∀ j, i ≠ j → ∀ x ∈ path, x ∉ P.paths j) :
    ∃ Q : ThreePaths G S, Q.used.length + (P.paths i).length = P.used.length + path.length := by
  let ps (j : Fin 3) := if j = i then path else P.paths j
  have same (j) (ne : j ≠ i) : ps j = P.paths j := ite_eq_right ne
  have repl : ps i = path := ite_eq_left rfl
  let Q : ThreePaths G S := ⟨ps,
    fun j => by by_cases h : j = i <;> simp [ps,h,nonempty,P.nonempty],
    fun j => by by_cases h : j = i <;> simp [ps,h,walk,P.walk],
    fun j => by by_cases h : j = i <;> simp [ps,h,nd,P.nd],
    fun j => by by_cases h : j = i <;> simp [ps,h,sub,P.sub],
    fun j k ne x hx hy => by
      by_cases h : j = i
      · subst j
        exact apart k ne x (repl ▸ hx) (same k ne.symm ▸ hy)
      by_cases h' : k = i
      · subst k
        exact apart j (Ne.symm h) x (repl ▸ hy) (same j h ▸ hx)
      exact P.disjoint j k ne x (same j h ▸ hx) (same k h' ▸ hy)⟩
  refine ⟨Q,?_⟩
  simp only [ThreePaths.used,List.length_append,Q]
  rcases fin_three i with rfl | rfl | rfl <;> simp [ps] <;> omega

private def namedPaths (a b c : List (Fin n)) (i : Fin 3) : List (Fin n) :=
  ([a,b,c] : List (List (Fin n)))[i.val]'i.isLt

private theorem make_three_paths {G : Graph n} {S a b c : List (Fin n)}
    (ha : a ≠ []) (hb : b ≠ []) (hc : c ≠ [])
    (wa : redWalk G a) (wb : redWalk G b) (wc : redWalk G c)
    (nd : (a ++ (b ++ c)).Nodup) (sub : a ++ (b ++ c) ⊆ S) :
    ∃ P : ThreePaths G S, P.used.length = a.length + b.length + c.length := by
  have na := List.nodup_append.mp nd
  have nb := List.nodup_append.mp na.2.1
  let paths := namedPaths a b c
  have out (i : Fin 3) (x : Fin n) (h : x ∈ paths i) : x ∈ a ++ (b ++ c) := by
    rcases fin_three i with rfl | rfl | rfl
    · exact List.mem_append_left _ h
    · exact List.mem_append_right _ (List.mem_append_left _ h)
    · exact List.mem_append_right _ (List.mem_append_right _ h)
  have nonempty (i) : paths i ≠ [] := by rcases fin_three i with rfl | rfl | rfl; exact ha; exact hb; exact hc
  have walk (i) : redWalk G (paths i) := by rcases fin_three i with rfl | rfl | rfl; exact wa; exact wb; exact wc
  have each_nd (i) : (paths i).Nodup := by rcases fin_three i with rfl | rfl | rfl; exact na.1; exact nb.1; exact nb.2.1
  have disj (i j : Fin 3) (ne : i ≠ j) (x) (hx : x ∈ paths i) (hy : x ∈ paths j) : False := by
    rcases fin_three i with rfl | rfl | rfl <;> rcases fin_three j with rfl | rfl | rfl
    · exact ne rfl
    · exact na.2.2 _ hx _ (List.mem_append_left _ hy) rfl
    · exact na.2.2 _ hx _ (List.mem_append_right _ hy) rfl
    · exact na.2.2 _ hy _ (List.mem_append_left _ hx) rfl
    · exact ne rfl
    · exact nb.2.2 _ hx _ hy rfl
    · exact na.2.2 _ hy _ (List.mem_append_right _ hx) rfl
    · exact nb.2.2 _ hy _ hx rfl
    · exact ne rfl

  let P : ThreePaths G S := ⟨paths,nonempty,walk,each_nd,fun i _ h => sub (out i _ h),disj⟩
  exact ⟨P,by change (a ++ (b ++ c)).length = _; simp; omega⟩

private theorem headSome_of_ne_nil {xs : List (Fin n)} (h : xs ≠ []) :
    ∃ x ∈ xs, xs.head? = some x := by
  cases xs with
  | nil => contradiction
  | cons x xs => exact ⟨x,by simp,rfl⟩

private theorem lastSome_of_ne_nil {xs : List (Fin n)} (h : xs ≠ []) :
    ∃ x ∈ xs, xs.getLast? = some x := by
  exact ⟨xs.getLast h,List.getLast_mem h,List.getLast?_eq_some_getLast h⟩

private theorem three_paths_close {G : Graph n} {S : List (Fin n)}
    (Q : Fin 3 → Fin n) (qi : Function.Injective Q) (fresh : ∀ j, Q j ∉ S)
    (red : ∀ x ∈ S, ∀ j, G.Adj x (Q j))
    (P : ThreePaths G S) (len : P.used.length = 8) : ContainsC11 G := by
  let block (i : Fin 3) := Q i :: P.paths i
  have nd (i : Fin 3) : (block i).Nodup :=
    List.nodup_cons.mpr ⟨fun h => fresh i (P.sub i h),P.nd i⟩
  have diff (i j : Fin 3) (ne : i ≠ j) (u) (hu : u ∈ block i) (v) (hv : v ∈ block j) : u ≠ v := by
    intro e
    subst v
    rcases List.mem_cons.mp hu with e | e <;> rcases List.mem_cons.mp hv with k | k
    · exact ne (qi (e.symm.trans k))
    · exact fresh i (P.sub j (e ▸ k))
    · exact fresh j (P.sub i (k ▸ e))
    · exact P.disjoint i j ne u e k
  have walk (i : Fin 3) : redWalk G (block i) := by
    obtain ⟨a,ma,eq⟩ := headSome_of_ne_nil (P.nonempty i)
    exact redWalk_join (show redWalk G [Q i] from trivial) (P.walk i) rfl eq
      (G.symmetric (red a (P.sub i ma) i))
  have last (i : Fin 3) : ∃ a ∈ S, (block i).getLast? = some a := by
    obtain ⟨a,ha,eq⟩ := lastSome_of_ne_nil (P.nonempty i)
    exact ⟨a,P.sub i ha,by simp [block,List.getLast?_cons_of_ne_nil (P.nonempty i),eq]⟩
  obtain ⟨a,ha,ea⟩ := last 0
  obtain ⟨b,hb,eb⟩ := last 1
  obtain ⟨c,hc,ec⟩ := last 2
  have w12 := redWalk_join (walk 1) (walk 2) eb (show (block 2).head? = some (Q 2) from rfl) (red _ hb 2)
  have w := redWalk_join (walk 0) w12 ea
    (show (block 1 ++ block 2).head? = some (Q 1) from rfl) (red _ ha 1)
  refine cycle_of_red_word (block 0 ++ (block 1 ++ block 2)) ?_ ?_ w ?_
  · simp only [block,ThreePaths.used,List.length_append,List.length_cons] at len ⊢
    omega
  · apply List.nodup_append.mpr
    refine ⟨nd 0,List.nodup_append.mpr ⟨nd 1,nd 2,diff 1 2 (by decide)⟩,?_⟩
    intro u hu v hv
    exact (List.mem_append.mp hv).elim (diff 0 1 (by decide) _ hu _) (diff 0 2 (by decide) _ hu _)
  · intro u v hu hv
    have hu' : u = c := by simpa only [List.getLast?_append,ec,Option.some_or,Option.some.injEq] using hu.symm
    change some (Q 0) = some v at hv
    have hv' := Option.some.inj hv
    subst u
    subst v
    exact red _ hc 0

private theorem three_paths_permute_size {G : Graph n} {S : List (Fin n)} (P : ThreePaths G S)
    (i j k : Fin 3) (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k) :
    (P.paths i).length + (P.paths j).length + (P.paths k).length = P.used.length := by
  simp only [ThreePaths.used,List.length_append]
  rcases fin_three i with rfl | rfl | rfl <;>
    rcases fin_three j with rfl | rfl | rfl <;>
    rcases fin_three k with rfl | rfl | rfl <;> first | contradiction | omega

private theorem maximum_three_path_stable {G : Graph n} (S : List (Fin n))
    (nd : S.Nodup) (Q : Fin 3 → Fin n) (qi : Function.Injective Q)
    (fresh : ∀ j, Q j ∉ S) (red : ∀ x ∈ S, ∀ j, G.Adj x (Q j))
    (no : ¬ ContainsC11 G) (k : Fin 3) (size : 8 + 2*k.val ≤ S.length) :
    ∃ L : List (Fin n), L.Nodup ∧ L ⊆ S ∧ 4+k.val ≤ L.length ∧
      L.Pairwise (fun a b => ¬ G.Adj a b) := by
  classical
  obtain ⟨x,hx,_⟩ := find_outside (used := []) nd (by simp; omega)
  obtain ⟨y,hy,ny⟩ := find_outside (used := [x]) nd (by simp; omega)
  obtain ⟨z,hz,nz⟩ := find_outside (used := [x,y]) nd (by simp; omega)
  have xy : x ≠ y := fun e => ny (by simp [e])
  have xz : x ≠ z := fun e => nz (by simp [e])
  have yz : y ≠ z := fun e => nz (by simp [e])
  let candidate (d : Nat) := d ≤ 8 ∧ ∃ P : ThreePaths G S, P.used.length = d
  obtain ⟨start,hs⟩ := make_three_paths (G := G) (S := S) (a := [x]) (b := [y]) (c := [z])
    (by simp) (by simp) (by simp) (by trivial) (by trivial) (by trivial)
    (by simp [xy,xz,yz]) (by simp [hx,hy,hz])
  obtain ⟨d,⟨le,⟨P,pd⟩⟩,maximum⟩ := exists_maximal_nat_of_bound candidate 8
    ⟨3,by decide,start,hs⟩ (fun d h => h.1)
  have cap : d ≤ 7 := by
    apply Classical.byContradiction
    intro h
    exact no (three_paths_close Q qi fresh red P (by omega))
  have block (T : ThreePaths G S) (h : T.used.length = d+1) : False := by
    have e := maximum (d+1) ⟨by omega,T,h⟩
    omega
  let X := S.filter fun x => decide (x ∉ P.used)
  have xm (x) (hx : x ∈ X) : x ∈ S ∧ x ∉ P.used := by
    simpa only [X,List.mem_filter,decide_eq_true_eq] using hx
  have xn : X.Nodup := List.Pairwise.filter _ nd
  have xtot : S.length ≤ P.used.length + X.length := by
    have sub : S ⊆ P.used ++ X := fun x hx => by
      by_cases h : x ∈ P.used <;> simp [X,h,hx]
    simpa only [List.length_append] using nd.length_le_of_subset sub
  have xsize : 1 + 2*k.val ≤ X.length := by omega
  have noX (i : Fin 3) (v) (hv : v ∈ X) : ¬ G.Adj (P.first i) v := by
    intro edge
    have newWalk : redWalk G (v :: P.paths i) := redWalk_join
      (show redWalk G [v] from trivial) (P.walk i) rfl (P.first_some i) (G.symmetric edge)
    obtain ⟨T,len⟩ := P.changed i (v :: P.paths i) (by simp) newWalk
      (List.nodup_cons.mpr ⟨fun h => (xm v hv).2 ((P.mem_used v).mpr ⟨i,h⟩),P.nd i⟩)
      (by simp [List.cons_subset,(xm v hv).1,P.sub i])
      (fun j ne w hw e => by
        rcases List.mem_cons.mp hw with eq | h
        · subst w
          exact (xm v hv).2 ((P.mem_used v).mpr ⟨j,e⟩)
        · exact P.disjoint i j ne _ h e)
    apply block T
    simp only [List.length_cons] at len
    omega
  have noIJ (i j : Fin 3) (ij : i ≠ j) : ¬ G.Adj (P.first i) (P.first j) := by
    intro edge
    obtain ⟨k,ik,jk⟩ := (show ∀ i j : Fin 3, i ≠ j → ∃ k : Fin 3, i ≠ k ∧ j ≠ k by decide) i j ij
    obtain ⟨v,hv,_⟩ := find_outside (used := []) xn (by simp; omega)
    let a := (P.paths i).reverse
    let b := P.paths j
    let c := P.paths k
    have ab : (a ++ b).Nodup := List.nodup_append.mpr
      ⟨((List.reverse_perm (P.paths i)).nodup_iff.mpr (P.nd i)),P.nd j,fun u hu w hw e =>
        P.disjoint i j ij u (List.mem_reverse.mp hu) (e ▸ hw)⟩
    have abwalk : redWalk G (a ++ b) := redWalk_join (redWalk_reverse (P.walk i)) (P.walk j)
      (by simp [a,P.first_some]) (P.first_some j) edge
    have newNd : ((a ++ b) ++ (c ++ [v])).Nodup := by
      apply List.nodup_append.mpr
      refine ⟨ab,List.nodup_append.mpr ⟨P.nd k,by simp,?_⟩,?_⟩
      · intro u hu w hw e
        have eq : w = v := by simpa using hw
        exact (xm v hv).2 ((P.mem_used v).mpr ⟨k,(e.trans eq) ▸ hu⟩)
      · intro u hu w hw e
        subst w
        rcases List.mem_append.mp hw with hk | hv'
        · rcases List.mem_append.mp hu with hi | hj
          · exact P.disjoint i k ik u (List.mem_reverse.mp hi) hk
          · exact P.disjoint j k jk u hj hk
        · have he : u = v := by simpa using hv'
          rcases List.mem_append.mp hu with hi | hj
          · exact (xm v hv).2 ((P.mem_used v).mpr ⟨i,he ▸ List.mem_reverse.mp hi⟩)
          · exact (xm v hv).2 ((P.mem_used v).mpr ⟨j,he ▸ hj⟩)
    have newSub : (a ++ b) ++ (c ++ [v]) ⊆ S := by
      intro u hu
      rcases List.mem_append.mp hu with h | h
      · rcases List.mem_append.mp h with hi | hj
        · exact P.sub i (List.mem_reverse.mp hi)
        · exact P.sub j hj
      · rcases List.mem_append.mp h with hk | h
        · exact P.sub k hk
        · exact (List.mem_singleton.mp h).symm ▸ (xm v hv).1
    obtain ⟨T,len⟩ := make_three_paths (G := G) (a := a ++ b) (b := c) (c := [v])
      (by simp [b,P.nonempty]) (P.nonempty k) (by simp) abwalk (P.walk k) (by trivial) newNd newSub
    have ed := three_paths_permute_size P i j k ij ik jk
    apply block T
    simp only [List.length_append,a,b,c,List.length_reverse,List.length_cons,List.length_nil] at len
    omega
  have short : ∃ i : Fin 3, (P.paths i).length ≤ 2 := by
    apply Classical.byContradiction
    intro h
    have l (i) : 3 ≤ (P.paths i).length := by
      have n : ¬ (P.paths i).length ≤ 2 := fun a => h ⟨i,a⟩
      omega
    have a := l 0
    have b := l 1
    have c := l 2
    simp only [ThreePaths.used,List.length_append] at pd
    omega
  have noThree (a b c) (ha : a ∈ X) (hb : b ∈ X) (hc : c ∈ X)
      (ac : a ≠ c) (ab : G.Adj a b) (bc : G.Adj b c) : False := by
    obtain ⟨i,small⟩ := short
    have pos : 0 < (P.paths i).length := List.length_pos_iff.mpr (P.nonempty i)
    have abn : a ≠ b := fun e => G.loopless _ (e ▸ ab)
    have bcn : b ≠ c := fun e => G.loopless _ (e ▸ bc)
    let L := if (P.paths i).length = 1 then [a,b] else [a,b,c]
    have ls : L ⊆ X := by
      intro u hu
      by_cases h : (P.paths i).length = 1 <;> simp [L,h] at hu
      · rcases hu with rfl | rfl <;> assumption
      · rcases hu with rfl | rfl | rfl <;> assumption
    have len : L.length = (P.paths i).length + 1 := by
      by_cases h : (P.paths i).length = 1
      · simp [L,h]
      · have h' : (P.paths i).length = 2 := by omega
        simp [L,h']
    obtain ⟨T,ed⟩ := P.changed i L (by intro e; simp [e] at len)
      (by by_cases h : (P.paths i).length = 1 <;> simp [L,h,redWalk,walkFrom,ab,bc])
      (by by_cases h : (P.paths i).length = 1 <;> simp [L,h,abn,bcn,ac])
      (fun _ h => (xm _ (ls h)).1)
      (fun j _ u h e => (xm u (ls h)).2 ((P.mem_used u).mpr ⟨j,e⟩))
    exact block T (by omega)
  have choiceX : ∃ L : List (Fin n), L.Nodup ∧ L ⊆ X ∧ 1+k.val ≤ L.length ∧
      L.Pairwise (fun a b => ¬ G.Adj a b) := by
    rcases fin_three k with rfl | rfl | rfl
    · obtain ⟨a,ha,_⟩ := find_outside (used := []) xn (by simp; omega)
      exact ⟨[a],by simp,by simp [ha],(by change 1 ≤ 1; decide),by simp⟩
    · obtain ⟨a,ha,_⟩ := find_outside (used := []) xn (by simp; omega)
      obtain ⟨b,hb,nb⟩ := find_outside (used := [a]) xn (by simp; omega)
      obtain ⟨c,hc,nc⟩ := find_outside (used := [a,b]) xn (by simp; omega)
      have an : a ≠ b := fun e => nb (by simp [e])
      have cn : a ≠ c := fun e => nc (by simp [e])
      have bn : b ≠ c := fun e => nc (by simp [e])
      by_cases e : G.Adj a b
      · exact ⟨[b,c],by simp [bn],by simp [hb,hc],(by change 2 ≤ 2; decide),
          by simpa using (noThree a b c ha hb hc cn e)⟩
      · exact ⟨[a,b],by simp [an],by simp [ha,hb],(by change 2 ≤ 2; decide),by simpa using e⟩
    · have len : 5 ≤ X.length := by omega
      let f := inList X ∘ Fin.castLE len
      have fi : Function.Injective f := (inList_injective X xn).comp
        (fun _ _ h => Fin.ext (congrArg (fun i : Fin X.length => i.val) h))
      have yes : ∃ a b c : Fin 5, a < b ∧ b < c ∧
          ¬ G.Adj (f a) (f b) ∧ ¬ G.Adj (f a) (f c) ∧ ¬ G.Adj (f b) (f c) := by
        apply Classical.byContradiction
        intro hn
        obtain ⟨w,wi,inside,gap,edges⟩ := five_path_cover (G := G) f fi hn
        obtain ⟨i,ni,nj⟩ := (show ∀ g : Fin 4, ∃ i : Fin 3,
          i.castSucc ≠ g ∧ i.succ ≠ g by decide) gap
        have xm (j : Fin 5) : w j ∈ X := by
          obtain ⟨u,e⟩ := inside j
          exact e.symm ▸ inList_mem X (Fin.castLE len u)
        let a : Fin 5 := i.castSucc.castSucc
        let b : Fin 5 := i.castSucc.succ
        let c : Fin 5 := i.succ.succ
        have ac : a ≠ c := by intro e; have h := congrArg Fin.val e; change i.val = i.val+2 at h; omega
        exact noThree _ _ _ (xm a) (xm b) (xm c) (fun e => ac (wi e))
          (edges i.castSucc ni) (edges i.succ nj)
      obtain ⟨a,b,c,ab,bc,e₁,e₂,e₃⟩ := yes
      have ac := Nat.lt_trans ab bc
      have dne (u v : Fin 5) (lt : u < v) : f u ≠ f v :=
        fun e => (Nat.ne_of_lt lt) (congrArg Fin.val (fi e))
      have fm (i : Fin 5) : f i ∈ X := inList_mem _ _
      exact ⟨[f a,f b,f c],by simp [dne _ _ ab,dne _ _ ac,dne _ _ bc],
        by simp [fm],(by change 3 ≤ 3; decide),by simp [e₁,e₂,e₃]⟩
  obtain ⟨Y,yn,ys,ylen,yred⟩ := choiceX
  let H := (List.finRange 3).map P.first
  have hi : Function.Injective P.first := by
    intro i j e
    apply Classical.byContradiction
    intro ne
    exact P.disjoint i j ne _ (P.first_mem i) (e.symm ▸ P.first_mem j)
  have hn : H.Nodup := List.pairwise_map.mpr ((List.nodup_finRange 3).imp (fun h e => h (hi e)))
  have sep (u) (hu : u ∈ H) (v) (hv : v ∈ Y) : u ≠ v := by
    intro e
    obtain ⟨i,_,h⟩ := List.mem_map.mp hu
    exact (xm v (ys hv)).2 ((P.mem_used v).mpr ⟨i,(h.trans e) ▸ P.first_mem i⟩)
  have hsub : H ⊆ S := by
    intro u hu
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp hu
    exact P.sub i (P.first_mem i)
  have hred : H.Pairwise (fun u v => ¬ G.Adj u v) :=
    List.pairwise_map.mpr ((List.nodup_finRange 3).imp (fun h => noIJ _ _ h))
  refine ⟨H ++ Y,List.nodup_append.mpr ⟨hn,yn,sep⟩,?_,?_,?_⟩
  · intro u hu
    exact (List.mem_append.mp hu).elim (fun h => hsub h) (fun h => (xm _ (ys h)).1)
  · simp only [H,List.length_append,List.length_map,List.length_finRange]
    omega
  · apply List.pairwise_append.mpr
    refine ⟨hred,yred,?_⟩
    intro u hu v hv
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp hu
    exact noX i v (ys hv)


private def appendFin (a : Fin k → Fin n) (b : Fin m → Fin n) (i : Fin (k+m)) : Fin n :=
  if h : i.val < k then a ⟨i.val,h⟩ else b ⟨i.val-k,by have := i.isLt; omega⟩

private theorem appendFin_injective (a : Fin k → Fin n) (b : Fin m → Fin n)
    (ai : Function.Injective a) (bi : Function.Injective b) (sep : ∀ i j, a i ≠ b j) :
    Function.Injective (appendFin a b) := by
  intro i j he
  by_cases hi : i.val < k <;> by_cases hj : j.val < k
  · simp only [appendFin,dite_eq_left hi,dite_eq_left hj] at he
    exact Fin.ext (congrArg (fun x : Fin k => x.val) (ai he))
  · simp only [appendFin,dite_eq_left hi,dite_eq_right hj] at he
    exact False.elim (sep _ _ he)
  · simp only [appendFin,dite_eq_right hi,dite_eq_left hj] at he
    exact False.elim (sep _ _ he.symm)
  · simp only [appendFin,dite_eq_right hi,dite_eq_right hj] at he
    have h := congrArg (fun x : Fin m => x.val) (bi he)
    exact Fin.ext (by change i.val-k = j.val-k at h; omega)

private def smallModel (mode : Fin 12) (holes : Fin 5 → Fin 3) (i j : Fin 11) : Bool :=
  let a := min i.val j.val
  let b := max i.val j.val
  let v := if mode.val < 6 then mode.val else
    ([2,2,2,3,3,4] : List Nat)[mode.val-6]?.getD 0
  let z := ([4,5,6,4,5,4] : List Nat)[mode.val-6]?.getD 0
  if a ≥ 8 then false
  else if b ≥ 8 then
    if ha : a < 5 then decide (v ≤ a ∨ b-8 ≠ (holes ⟨a,ha⟩).val) else true
  else if mode.val < 6 then a != b
  else decide ((a < v ∧ v ≤ b ∧ b < v+z) ∨ (v = 2 ∧ a = v ∧ b = v+1))

private def holes5 (a b c d e : Fin 3) (i : Fin 5) : Fin 3 :=
  ([a,b,c,d,e] : List (Fin 3))[i.val]'i.isLt

-- A fixed cycle order for each group size, with the three connector
-- labels permuted to accommodate the missing red attachments.
private def smallCycleOrders : List (List (Fin 11)) :=
  [[0,8,1,9,2,10,3,4,5,6,7],
   [1,8,2,9,3,10,4,0,5,6,7],
   [2,8,3,9,4,10,5,0,1,6,7],
   [3,8,4,9,5,10,6,0,1,2,7],
   [4,8,5,9,6,10,7,0,1,2,3],
   [5,8,6,9,7,10,0,1,2,3,4],
   [0,2,3,1,4,8,6,9,7,10,5],
   [0,2,3,1,4,8,5,9,7,10,6],
   [0,2,3,1,4,8,5,9,6,10,7],
   [0,3,1,4,2,5,8,6,9,7,10],
   [0,3,1,4,2,5,8,6,9,7,10],
   [0,4,1,5,2,6,8,7,9,3,10]]

private def smallCycleWord (mode : Fin 12) (holes : Fin 5 → Fin 3) : List (Fin 11) :=
  let order := smallCycleOrders[mode.val]?.getD []
  let permutations : List (List (Fin 11)) :=
    [[8,9,10],[8,10,9],[9,8,10],[9,10,8],[10,8,9],[10,9,8]]
  (permutations.findSome? fun p =>
    let word := order.map fun i => if 8 ≤ i.val then p[i.val-8]?.getD i else i
    if checksRedWord (smallModel mode holes) word then some word else none).getD []

section
set_option maxHeartbeats 5000000
set_option maxRecDepth 12000

private theorem smallModelMode0 (a b c d e : Fin 3) :
    checksRedWord (smallModel 0 (holes5 a b c d e))
      (smallCycleWord 0 (holes5 a b c d e)) = true := by
  rfl

private theorem smallModelMode1 (a b c d e : Fin 3) :
    checksRedWord (smallModel 1 (holes5 a b c d e))
      (smallCycleWord 1 (holes5 a b c d e)) = true := by
  rfl

private theorem smallModelMode2 (a b c d e : Fin 3) :
    checksRedWord (smallModel 2 (holes5 a b c d e))
      (smallCycleWord 2 (holes5 a b c d e)) = true := by
  rfl

private theorem smallModelMode3 (a b c d e : Fin 3) :
    checksRedWord (smallModel 3 (holes5 a b c d e))
      (smallCycleWord 3 (holes5 a b c d e)) = true := by
  rfl

private theorem smallModelMode4 (a b c d e : Fin 3) :
    checksRedWord (smallModel 4 (holes5 a b c d e))
      (smallCycleWord 4 (holes5 a b c d e)) = true := by
  rfl

private theorem smallModelMode5 (a b c d e : Fin 3) :
    checksRedWord (smallModel 5 (holes5 a b c d e))
      (smallCycleWord 5 (holes5 a b c d e)) = true := by
  have cases3 : ∀ i : Fin 3, i = 0 ∨ i = 1 ∨ i = 2 := by decide
  rcases cases3 a with rfl | rfl | rfl <;> rfl

private theorem smallModelMode6 (a b c d e : Fin 3) :
    checksRedWord (smallModel 6 (holes5 a b c d e))
      (smallCycleWord 6 (holes5 a b c d e)) = true := by
  rfl

private theorem smallModelMode7 (a b c d e : Fin 3) :
    checksRedWord (smallModel 7 (holes5 a b c d e))
      (smallCycleWord 7 (holes5 a b c d e)) = true := by
  rfl

private theorem smallModelMode8 (a b c d e : Fin 3) :
    checksRedWord (smallModel 8 (holes5 a b c d e))
      (smallCycleWord 8 (holes5 a b c d e)) = true := by
  rfl

private theorem smallModelMode9 (a b c d e : Fin 3) :
    checksRedWord (smallModel 9 (holes5 a b c d e))
      (smallCycleWord 9 (holes5 a b c d e)) = true := by
  have cases3 : ∀ i : Fin 3, i = 0 ∨ i = 1 ∨ i = 2 := by decide
  rcases cases3 a with rfl | rfl | rfl <;> rfl

private theorem smallModelMode10 (a b c d e : Fin 3) :
    checksRedWord (smallModel 10 (holes5 a b c d e))
      (smallCycleWord 10 (holes5 a b c d e)) = true := by
  have cases3 : ∀ i : Fin 3, i = 0 ∨ i = 1 ∨ i = 2 := by decide
  rcases cases3 a with rfl | rfl | rfl <;> rfl

private theorem smallModelMode11 (a b c d e : Fin 3) :
    checksRedWord (smallModel 11 (holes5 a b c d e))
      (smallCycleWord 11 (holes5 a b c d e)) = true := by
  have cases3 : ∀ i : Fin 3, i = 0 ∨ i = 1 ∨ i = 2 := by decide
  rcases cases3 a with rfl | rfl | rfl <;> rcases cases3 d with rfl | rfl | rfl <;> rfl

private theorem small_model_checks (mode : Fin 12) :
    ∀ a b c d e : Fin 3, checksRedWord (smallModel mode (holes5 a b c d e))
      (smallCycleWord mode (holes5 a b c d e)) = true := by
  have modes : ∀ i : Fin 12, i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨
      i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11 := by decide
  rcases modes mode with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact smallModelMode0
  · exact smallModelMode1
  · exact smallModelMode2
  · exact smallModelMode3
  · exact smallModelMode4
  · exact smallModelMode5
  · exact smallModelMode6
  · exact smallModelMode7
  · exact smallModelMode8
  · exact smallModelMode9
  · exact smallModelMode10
  · exact smallModelMode11

private theorem small_model_check (mode : Fin 12) (holes : Fin 5 → Fin 3) :
    checksRedWord (smallModel mode holes) (smallCycleWord mode holes) = true := by
  have h : holes = holes5 (holes 0) (holes 1) (holes 2) (holes 3) (holes 4) := by
    funext i
    rcases (show ∀ i : Fin 5, i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 by decide) i with
      rfl | rfl | rfl | rfl | rfl <;> rfl
  exact h.symm ▸ small_model_checks mode (holes 0) (holes 1) (holes 2) (holes 3) (holes 4)

end

private def firstGroup (mode : Fin 12) : Nat :=
  if mode.val < 6 then mode.val else
    ([2,2,2,3,3,4] : List Nat)[mode.val-6]?.getD 0

private def secondGroup (mode : Fin 12) : Nat :=
  ([4,5,6,4,5,4] : List Nat)[mode.val-6]?.getD 0

private theorem small_cycle_with_red_connectors {G : Graph n} (mode : Fin 12)
    (f : Fin 8 → Fin n) (Q : Fin 3 → Fin n) (fi : Function.Injective f) (qi : Function.Injective Q)
    (sep : ∀ i j, f i ≠ Q j)
    (miss : ∀ i : Fin 8, ∃ b : Fin 3, ∀ j : Fin 3, firstGroup mode ≤ i.val ∨ j ≠ b → G.Adj (f i) (Q j))
    (within : ∀ i j : Fin 8, i.val ≤ j.val →
      (if mode.val < 6 then i ≠ j else
        (i.val < firstGroup mode ∧ firstGroup mode ≤ j.val ∧ j.val < firstGroup mode + secondGroup mode) ∨
        (firstGroup mode = 2 ∧ i.val = firstGroup mode ∧ j.val = firstGroup mode+1)) →
      G.Adj (f i) (f j)) : ContainsC11 G := by
  classical
  let bad (i : Fin 8) := Classical.choose (miss i)
  let holes (i : Fin 5) := bad (Fin.castLE (by decide : 5 ≤ 8) i)
  let vert := appendFin f Q
  have cap : firstGroup mode ≤ 5 := (show ∀ i : Fin 12, firstGroup i ≤ 5 by decide) mode
  have forward (u v : Fin 11) (uv : u.val ≤ v.val) (e : smallModel mode holes u v = true) :
      G.Adj (vert u) (vert v) := by
    simp only [smallModel,Nat.min_eq_left uv,Nat.max_eq_right uv] at e
    change (if u.val ≥ 8 then false else if v.val ≥ 8 then
        if hu : u.val < 5 then decide (firstGroup mode ≤ u.val ∨ v.val-8 ≠ (holes ⟨u.val,hu⟩).val) else true
      else if mode.val < 6 then u.val != v.val else
        decide ((u.val < firstGroup mode ∧ firstGroup mode ≤ v.val ∧ v.val < firstGroup mode+secondGroup mode) ∨
          (firstGroup mode = 2 ∧ u.val = firstGroup mode ∧ v.val = firstGroup mode+1))) = true at e
    by_cases hu : u.val < 8
    · rw [show vert u = f ⟨u.val,hu⟩ from dite_eq_left hu]
      by_cases hv : v.val < 8
      · rw [show vert v = f ⟨v.val,hv⟩ from dite_eq_left hv]
        apply within _ _ uv
        by_cases h : mode.val < 6
        · have nz : u.val ≠ v.val := by simpa [Nat.not_le.mpr hu,Nat.not_le.mpr hv,h] using e
          simpa only [h,ite_true] using (fun eq : (⟨u.val,hu⟩ : Fin 8) = ⟨v.val,hv⟩ =>
            nz (congrArg (fun i : Fin 8 => i.val) eq))
        · simpa [Nat.not_le.mpr hu,Nat.not_le.mpr hv,h] using e
      · have j : v.val - 8 < 3 := by have := v.isLt; omega
        rw [show vert v = Q ⟨v.val-8,j⟩ from dite_eq_right hv]
        apply Classical.choose_spec (miss ⟨u.val,hu⟩)
        by_cases h : u.val < 5
        · have al : firstGroup mode ≤ u.val ∨ v.val-8 ≠ (holes ⟨u.val,h⟩).val := by
            simpa [Nat.not_le.mpr hu,Nat.le_of_not_gt hv,h] using e
          exact al.elim Or.inl (fun n => Or.inr (fun eq => n (congrArg Fin.val eq)))
        · apply Or.inl
          change firstGroup mode ≤ u.val
          omega
    · simp [Nat.le_of_not_gt hu] at e
  exact checked_red_word_sound (smallModel mode holes) (smallCycleWord mode holes) vert
    (appendFin_injective f Q fi qi sep) (fun i j e => by
    rcases Nat.le_total i.val j.val with h | h
    · exact forward i j h e
    · apply G.symmetric (forward j i h ?_)
      simpa only [smallModel,Nat.min_comm j.val i.val,Nat.max_comm j.val i.val] using e)
    (small_model_check mode holes)


private def retainedSix (triangle : Bool) (i : Fin 6) : Fin 8 :=
  ((if triangle then [0,3,4,5,6,7] else [0,2,4,5,6,7]) : List (Fin 8))[i.val]?.getD 0

private theorem retained_six_injective (triangle : Bool) : Function.Injective (retainedSix triangle) := by
  change ∀ i j : Fin 6, retainedSix triangle i = retainedSix triangle j → i = j
  cases triangle <;> decide

private def matchingOrTriangle (triangle : Bool) (u v : Nat) : Prop :=
  (u = 0 ∧ v = 1) ∨
    (if triangle then (u = 0 ∧ v = 2) ∨ (u = 1 ∧ v = 2) else u = 2 ∧ v = 3)

private theorem matchingOrTriangle_bounds (triangle : Bool) {u v : Nat}
    (h : matchingOrTriangle triangle u v) : u < 4 ∧ v < 4 := by
  cases triangle
  · change (u = 0 ∧ v = 1) ∨ (u = 2 ∧ v = 3) at h
    rcases h with h | h <;> omega
  · change (u = 0 ∧ v = 1) ∨ (u = 0 ∧ v = 2) ∨ (u = 1 ∧ v = 2) at h
    rcases h with h | h | h <;> omega

private instance (triangle : Bool) (u v : Nat) : Decidable (matchingOrTriangle triangle u v) :=
  inferInstanceAs (Decidable ((u = 0 ∧ v = 1) ∨
    (if triangle then (u = 0 ∧ v = 2) ∨ (u = 1 ∧ v = 2) else u = 2 ∧ v = 3)))

private def checksCycleWord {m : Nat} [NeZero m] (edge : Fin m → Fin m → Bool)
    (word : List (Fin m)) : Bool :=
  decide (word.length = 11) && decide word.Nodup &&
    (List.finRange 11).all fun i => edge (word[i.val]?.getD 0) (word[(next i).val]?.getD 0)

private theorem checkedCycleWord_sound {G : Graph n} [NeZero m] (edge : Fin m → Fin m → Bool)
    (word : List (Fin m)) (vertices : Fin m → Fin n) (vinj : Function.Injective vertices)
    (hedge : ∀ u v, edge u v = true → G.Adj (vertices u) (vertices v))
    (h : checksCycleWord edge word = true) : ContainsC11 G := by
  simp only [checksCycleWord,Bool.and_eq_true_iff,decide_eq_true_eq] at h
  obtain ⟨⟨len,nd⟩,edges⟩ := h
  let f (i : Fin 11) := word[i.val]'(by omega)
  refine ⟨vertices ∘ f,fun _ _ e => Fin.ext (nd.eq_of_getElem_eq _ _ (vinj e)),fun i => ?_⟩
  apply hedge
  have he := List.all_eq_true.mp edges i (List.mem_finRange _)
  have hi : i.val < word.length := by omega
  have hj : (next i).val < word.length := by omega
  simpa only [f,List.getElem?_eq_getElem hi,List.getElem?_eq_getElem hj,Option.getD_some] using he

private def twelveModel (triangle : Bool) (a b : Fin 6) (i j : Fin 12) : Bool :=
  let u := min i.val j.val
  let v := max i.val j.val
  decide ((u < 8 ∧ 9 ≤ v) ∨ (u < 7 ∧ v = 8) ∨ matchingOrTriangle triangle u v ∨
    (u = (retainedSix triangle a).val ∧ v = (retainedSix triangle b).val))

section
set_option maxHeartbeats 0
set_option maxRecDepth 9000

private theorem twelveModel_false_0_1 : ∃ word, checksCycleWord (twelveModel false 0 1) word = true :=
  ⟨[9, 1, 0, 2, 3, 8, 4, 10, 5, 11, 6], by decide +kernel⟩

private theorem twelveModel_false_0_2 : ∃ word, checksCycleWord (twelveModel false 0 2) word = true :=
  ⟨[9, 1, 0, 4, 8, 2, 3, 10, 5, 11, 6], by decide +kernel⟩

private theorem twelveModel_false_0_3 : ∃ word, checksCycleWord (twelveModel false 0 3) word = true :=
  ⟨[9, 1, 0, 5, 8, 2, 3, 10, 4, 11, 6], by decide +kernel⟩

private theorem twelveModel_false_0_4 : ∃ word, checksCycleWord (twelveModel false 0 4) word = true :=
  ⟨[9, 1, 0, 6, 8, 2, 3, 10, 4, 11, 5], by decide +kernel⟩

private theorem twelveModel_false_0_5 : ∃ word, checksCycleWord (twelveModel false 0 5) word = true :=
  ⟨[9, 1, 0, 7, 10, 2, 3, 8, 4, 11, 5], by decide +kernel⟩

private theorem twelveModel_false_1_2 : ∃ word, checksCycleWord (twelveModel false 1 2) word = true :=
  ⟨[9, 0, 1, 8, 3, 2, 4, 10, 5, 11, 6], by decide +kernel⟩

private theorem twelveModel_false_1_3 : ∃ word, checksCycleWord (twelveModel false 1 3) word = true :=
  ⟨[9, 0, 1, 8, 3, 2, 5, 10, 4, 11, 6], by decide +kernel⟩

private theorem twelveModel_false_1_4 : ∃ word, checksCycleWord (twelveModel false 1 4) word = true :=
  ⟨[9, 0, 1, 8, 3, 2, 6, 10, 4, 11, 5], by decide +kernel⟩

private theorem twelveModel_false_1_5 : ∃ word, checksCycleWord (twelveModel false 1 5) word = true :=
  ⟨[9, 0, 1, 8, 3, 2, 7, 10, 4, 11, 5], by decide +kernel⟩

private theorem twelveModel_false_2_3 : ∃ word, checksCycleWord (twelveModel false 2 3) word = true :=
  ⟨[9, 0, 1, 8, 2, 3, 10, 4, 5, 11, 6], by decide +kernel⟩

private theorem twelveModel_false_2_4 : ∃ word, checksCycleWord (twelveModel false 2 4) word = true :=
  ⟨[9, 0, 1, 8, 2, 3, 10, 4, 6, 11, 5], by decide +kernel⟩

private theorem twelveModel_false_2_5 : ∃ word, checksCycleWord (twelveModel false 2 5) word = true :=
  ⟨[9, 0, 1, 8, 2, 3, 10, 4, 7, 11, 5], by decide +kernel⟩

private theorem twelveModel_false_3_4 : ∃ word, checksCycleWord (twelveModel false 3 4) word = true :=
  ⟨[9, 0, 1, 8, 2, 3, 10, 4, 11, 5, 6], by decide +kernel⟩

private theorem twelveModel_false_3_5 : ∃ word, checksCycleWord (twelveModel false 3 5) word = true :=
  ⟨[9, 0, 1, 8, 2, 3, 10, 4, 11, 5, 7], by decide +kernel⟩

private theorem twelveModel_false_4_5 : ∃ word, checksCycleWord (twelveModel false 4 5) word = true :=
  ⟨[9, 0, 1, 8, 2, 3, 10, 4, 11, 6, 7], by decide +kernel⟩

private theorem twelveModel_true_0_1 : ∃ word, checksCycleWord (twelveModel true 0 1) word = true :=
  ⟨[9, 1, 2, 0, 3, 8, 4, 10, 5, 11, 6], by decide +kernel⟩

private theorem twelveModel_true_0_2 : ∃ word, checksCycleWord (twelveModel true 0 2) word = true :=
  ⟨[9, 1, 2, 0, 4, 8, 3, 10, 5, 11, 6], by decide +kernel⟩

private theorem twelveModel_true_0_3 : ∃ word, checksCycleWord (twelveModel true 0 3) word = true :=
  ⟨[9, 1, 2, 0, 5, 8, 3, 10, 4, 11, 6], by decide +kernel⟩

private theorem twelveModel_true_0_4 : ∃ word, checksCycleWord (twelveModel true 0 4) word = true :=
  ⟨[9, 1, 2, 0, 6, 8, 3, 10, 4, 11, 5], by decide +kernel⟩

private theorem twelveModel_true_0_5 : ∃ word, checksCycleWord (twelveModel true 0 5) word = true :=
  ⟨[9, 1, 2, 0, 7, 10, 3, 8, 4, 11, 5], by decide +kernel⟩

private theorem twelveModel_true_1_2 : ∃ word, checksCycleWord (twelveModel true 1 2) word = true :=
  ⟨[9, 0, 1, 2, 8, 3, 4, 10, 5, 11, 6], by decide +kernel⟩

private theorem twelveModel_true_1_3 : ∃ word, checksCycleWord (twelveModel true 1 3) word = true :=
  ⟨[9, 0, 1, 2, 8, 3, 5, 10, 4, 11, 6], by decide +kernel⟩

private theorem twelveModel_true_1_4 : ∃ word, checksCycleWord (twelveModel true 1 4) word = true :=
  ⟨[9, 0, 1, 2, 8, 3, 6, 10, 4, 11, 5], by decide +kernel⟩

private theorem twelveModel_true_1_5 : ∃ word, checksCycleWord (twelveModel true 1 5) word = true :=
  ⟨[9, 0, 1, 2, 8, 3, 7, 10, 4, 11, 5], by decide +kernel⟩

private theorem twelveModel_true_2_3 : ∃ word, checksCycleWord (twelveModel true 2 3) word = true :=
  ⟨[9, 0, 1, 2, 8, 3, 10, 4, 5, 11, 6], by decide +kernel⟩

private theorem twelveModel_true_2_4 : ∃ word, checksCycleWord (twelveModel true 2 4) word = true :=
  ⟨[9, 0, 1, 2, 8, 3, 10, 4, 6, 11, 5], by decide +kernel⟩

private theorem twelveModel_true_2_5 : ∃ word, checksCycleWord (twelveModel true 2 5) word = true :=
  ⟨[9, 0, 1, 2, 8, 3, 10, 4, 7, 11, 5], by decide +kernel⟩

private theorem twelveModel_true_3_4 : ∃ word, checksCycleWord (twelveModel true 3 4) word = true :=
  ⟨[9, 0, 1, 2, 8, 3, 10, 4, 11, 5, 6], by decide +kernel⟩

private theorem twelveModel_true_3_5 : ∃ word, checksCycleWord (twelveModel true 3 5) word = true :=
  ⟨[9, 0, 1, 2, 8, 3, 10, 4, 11, 5, 7], by decide +kernel⟩

private theorem twelveModel_true_4_5 : ∃ word, checksCycleWord (twelveModel true 4 5) word = true :=
  ⟨[9, 0, 1, 2, 8, 3, 10, 4, 11, 6, 7], by decide +kernel⟩

private theorem twelve_model_check (triangle : Bool) (a b : Fin 6) (ordered : a < b) :
    ∃ word, checksCycleWord (twelveModel triangle a b) word = true := by
  have indices : ∀ i : Fin 6, i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 := by decide
  cases triangle <;> rcases indices a with rfl | rfl | rfl | rfl | rfl | rfl <;>
    rcases indices b with rfl | rfl | rfl | rfl | rfl | rfl
  all_goals try contradiction
  all_goals first
    | exact False.elim ((by decide : ¬ ((0 : Fin 6) < 0)) ordered)
    | exact False.elim ((by decide : ¬ ((1 : Fin 6) < 0)) ordered)
    | exact False.elim ((by decide : ¬ ((1 : Fin 6) < 1)) ordered)
    | exact False.elim ((by decide : ¬ ((2 : Fin 6) < 0)) ordered)
    | exact False.elim ((by decide : ¬ ((2 : Fin 6) < 1)) ordered)
    | exact False.elim ((by decide : ¬ ((2 : Fin 6) < 2)) ordered)
    | exact False.elim ((by decide : ¬ ((3 : Fin 6) < 0)) ordered)
    | exact False.elim ((by decide : ¬ ((3 : Fin 6) < 1)) ordered)
    | exact False.elim ((by decide : ¬ ((3 : Fin 6) < 2)) ordered)
    | exact False.elim ((by decide : ¬ ((3 : Fin 6) < 3)) ordered)
    | exact False.elim ((by decide : ¬ ((4 : Fin 6) < 0)) ordered)
    | exact False.elim ((by decide : ¬ ((4 : Fin 6) < 1)) ordered)
    | exact False.elim ((by decide : ¬ ((4 : Fin 6) < 2)) ordered)
    | exact False.elim ((by decide : ¬ ((4 : Fin 6) < 3)) ordered)
    | exact False.elim ((by decide : ¬ ((4 : Fin 6) < 4)) ordered)
    | exact False.elim ((by decide : ¬ ((5 : Fin 6) < 0)) ordered)
    | exact False.elim ((by decide : ¬ ((5 : Fin 6) < 1)) ordered)
    | exact False.elim ((by decide : ¬ ((5 : Fin 6) < 2)) ordered)
    | exact False.elim ((by decide : ¬ ((5 : Fin 6) < 3)) ordered)
    | exact False.elim ((by decide : ¬ ((5 : Fin 6) < 4)) ordered)
    | exact False.elim ((by decide : ¬ ((5 : Fin 6) < 5)) ordered)
    | exact twelveModel_false_0_1
    | exact twelveModel_false_0_2
    | exact twelveModel_false_0_3
    | exact twelveModel_false_0_4
    | exact twelveModel_false_0_5
    | exact twelveModel_false_1_2
    | exact twelveModel_false_1_3
    | exact twelveModel_false_1_4
    | exact twelveModel_false_1_5
    | exact twelveModel_false_2_3
    | exact twelveModel_false_2_4
    | exact twelveModel_false_2_5
    | exact twelveModel_false_3_4
    | exact twelveModel_false_3_5
    | exact twelveModel_false_4_5
    | exact twelveModel_true_0_1
    | exact twelveModel_true_0_2
    | exact twelveModel_true_0_3
    | exact twelveModel_true_0_4
    | exact twelveModel_true_0_5
    | exact twelveModel_true_1_2
    | exact twelveModel_true_1_3
    | exact twelveModel_true_1_4
    | exact twelveModel_true_1_5
    | exact twelveModel_true_2_3
    | exact twelveModel_true_2_4
    | exact twelveModel_true_2_5
    | exact twelveModel_true_3_4
    | exact twelveModel_true_3_5
    | exact twelveModel_true_4_5

end

private theorem twelve_model_sound {G : Graph n} (triangle : Bool) (f : Fin 8 → Fin n)
    (v : Fin n) (Q : Fin 3 → Fin n) (fi : Function.Injective f) (qi : Function.Injective Q)
    (fv : ∀ i, f i ≠ v) (fq : ∀ i j, f i ≠ Q j) (vq : ∀ j, v ≠ Q j)
    (join : ∀ i j, G.Adj (f i) (Q j))
    (vZ : ∀ i : Fin 8, i.val < 7 → G.Adj (f i) v)
    (matching : ∀ i j : Fin 8, matchingOrTriangle triangle i.val j.val → G.Adj (f i) (f j))
    (a b : Fin 6) (ab : a < b)
    (extra : G.Adj (f (retainedSix triangle a)) (f (retainedSix triangle b))) : ContainsC11 G := by
  let one : Fin 1 → Fin n := fun _ => v
  let tail := appendFin one Q
  have ti := appendFin_injective one Q (fun i j _ => Fin.ext (by omega)) qi (fun _ j => vq j)
  have st (i : Fin 8) (j : Fin 4) : f i ≠ tail j := by
    by_cases h : j.val < 1
    · rw [show tail j = v from dite_eq_left h]
      exact fv i
    · rw [show tail j = Q ⟨j.val-1,by omega⟩ from dite_eq_right h]
      exact fq i _
  let vert := appendFin f tail
  have first (i : Fin 12) (h : i.val < 8) : vert i = f ⟨i.val,h⟩ := dite_eq_left h
  have atV (i : Fin 12) (h : i.val = 8) : vert i = v := by
    unfold vert
    rw [show appendFin f tail i = tail ⟨i.val-8,by have := i.isLt; omega⟩ from
      dite_eq_right (show ¬ i.val < 8 by omega)]
    exact dite_eq_left (show i.val-8 < 1 by omega)
  have atQ (i : Fin 12) (h : 9 ≤ i.val) : vert i = Q ⟨i.val-9,by have := i.isLt; omega⟩ := by
    unfold vert
    rw [show appendFin f tail i = tail ⟨i.val-8,by have := i.isLt; omega⟩ from
      dite_eq_right (show ¬ i.val < 8 by omega)]
    rw [show tail ⟨i.val-8,by have := i.isLt; omega⟩ = Q ⟨i.val-8-1,by have := i.isLt; omega⟩ from
      dite_eq_right (show ¬ i.val-8 < 1 by omega)]
    congr 1
  have forward (i j : Fin 12) (ij : i.val ≤ j.val) (e : twelveModel triangle a b i j = true) :
      G.Adj (vert i) (vert j) := by
    simp only [twelveModel,Nat.min_eq_left ij,Nat.max_eq_right ij,decide_eq_true_eq] at e
    rcases e with ⟨hi,hj⟩ | ⟨hi,hj⟩ | shape | ⟨hi,hj⟩
    · rw [first i hi,atQ j hj]
      exact join _ _
    · rw [first i (by omega),atV j hj]
      exact vZ _ hi
    · have b : i.val < 8 ∧ j.val < 8 := by
        have b := matchingOrTriangle_bounds triangle shape
        omega
      rw [first i b.1,first j b.2]
      exact matching _ _ shape
    · have ib := (retainedSix triangle a).isLt
      have jb := (retainedSix triangle b).isLt
      rw [first i (by omega),first j (by omega)]
      have e₁ : (⟨i.val,by omega⟩ : Fin 8) = retainedSix triangle a := Fin.ext hi
      have e₂ : (⟨j.val,by omega⟩ : Fin 8) = retainedSix triangle b := Fin.ext hj
      exact e₁.symm ▸ e₂.symm ▸ extra
  obtain ⟨word,hword⟩ := twelve_model_check triangle a b ab
  exact checkedCycleWord_sound (twelveModel triangle a b) word vert (appendFin_injective f tail fi ti st) (fun i j e => by
    rcases Nat.le_total i.val j.val with h | h
    · exact forward i j h e
    · apply G.symmetric (forward j i h ?_)
      simpa only [twelveModel,Nat.min_comm j.val i.val,Nat.max_comm j.val i.val] using e)
    hword


private theorem extend_list {α : Type} [DecidableEq α] (pool seed : List α)
    (nd : pool.Nodup) (ns : seed.Nodup) (sub : seed ⊆ pool)
    (k : Nat) (lo : seed.length ≤ k) (hi : k ≤ pool.length) :
    ∃ tail : List α, tail.length = k-seed.length ∧ (seed ++ tail).Nodup ∧ (seed ++ tail) ⊆ pool := by
  let rest := pool.filter fun x => decide (x ∉ seed)
  have cover : pool ⊆ seed ++ rest := by
    intro x hx
    by_cases h : x ∈ seed <;> simp [rest,h,hx]
  have enough := nd.length_le_of_subset cover
  simp only [List.length_append] at enough
  let t := rest.take (k-seed.length)
  refine ⟨t,by simp [t,Nat.min_eq_left (show k-seed.length ≤ rest.length by omega)],?_,?_⟩
  · exact List.nodup_append.mpr ⟨ns,(List.Pairwise.filter _ nd).sublist (List.take_sublist _ _),
      fun x hx y hy e => (of_decide_eq_true (List.mem_filter.mp (List.mem_of_mem_take hy)).2) (e ▸ hx)⟩
  · intro x hx
    exact (List.mem_append.mp hx).elim (fun h => sub h)
      (fun h => (List.mem_filter.mp (List.mem_of_mem_take h)).1)

private theorem choose_edge_or_stable {G : Graph n} (L : List (Fin n)) (nd : L.Nodup)
    (k : Nat) (len : k ≤ L.length)
    (no : ∀ S : List (Fin n), S.Nodup → S ⊆ L → S.length = k →
      S.Pairwise (fun u v => ¬ G.Adj u v) → False) : ∃ u ∈ L, ∃ v ∈ L, G.Adj u v := by
  classical
  apply Classical.byContradiction
  intro none
  let S := L.take k
  have ns : S.Nodup := nd.sublist (List.take_sublist _ _)
  have s : S ⊆ L := fun _ h => List.mem_of_mem_take h
  exact no S ns s (by simp [S,Nat.min_eq_left len])
    (ns.imp_of_mem (fun ha hb _ he => none ⟨_,s ha,_,s hb,he⟩))

private theorem choose_matching_or_triangle {G : Graph n} (Z : List (Fin n)) (zn : Z.Nodup)
    (size : 7 ≤ Z.length)
    (edgeSix : ∀ L : List (Fin n), L.Nodup → L ⊆ Z → 6 ≤ L.length → ∃ x ∈ L, ∃ y ∈ L, G.Adj x y) :
    ∃ (triangle : Bool) (a b c d : Fin n), [a,b,c,d].Nodup ∧ [a,b,c,d] ⊆ Z ∧
      ∀ i j : Fin 4, matchingOrTriangle triangle i.val j.val →
        G.Adj ([a,b,c,d][i.val]'i.isLt) ([a,b,c,d][j.val]'j.isLt) := by
  classical
  by_cases matchPair : ∃ a b c d : Fin n, a ∈ Z ∧ b ∈ Z ∧ c ∈ Z ∧ d ∈ Z ∧
      [a,b,c,d].Nodup ∧ G.Adj a b ∧ G.Adj c d
  · obtain ⟨a,b,c,d,ha,hb,hc,hd,nd,ab,cd⟩ := matchPair
    refine ⟨false,a,b,c,d,nd,by simp [ha,hb,hc,hd],fun i j e => ?_⟩
    change (i.val = 0 ∧ j.val = 1) ∨ (i.val = 2 ∧ j.val = 3) at e
    rcases e with ⟨h,k⟩ | ⟨h,k⟩
    · rw [show i = 0 from Fin.ext h,show j = 1 from Fin.ext k]
      exact ab
    · rw [show i = 2 from Fin.ext h,show j = 3 from Fin.ext k]
      exact cd
  obtain ⟨a,ha,b,hb,ab⟩ := edgeSix Z zn (fun _ h => h) (by omega)
  have abn : a ≠ b := fun e => G.loopless _ (e ▸ ab)
  have incident (p q : Fin n) (hp : p ∈ Z) (hq : q ∈ Z) (pq : G.Adj p q) :
      p = a ∨ p = b ∨ q = a ∨ q = b := by
    apply Classical.byContradiction
    intro h
    have pa : p ≠ a := fun e => h (Or.inl e)
    have pb : p ≠ b := fun e => h (Or.inr (Or.inl e))
    have qa : q ≠ a := fun e => h (Or.inr (Or.inr (Or.inl e)))
    have qb : q ≠ b := fun e => h (Or.inr (Or.inr (Or.inr e)))
    have pn : p ≠ q := fun e => G.loopless _ (e ▸ pq)
    exact matchPair ⟨a,b,p,q,ha,hb,hp,hq,by simp [abn,pa.symm,pb.symm,qa.symm,qb.symm,pn],ab,pq⟩
  have other (x y : Fin n) (hy : y ∈ Z) (xy : x ≠ y)
      (cover : ∀ p q, p ∈ Z → q ∈ Z → G.Adj p q → p = x ∨ p = y ∨ q = x ∨ q = y) :
      ∃ c ∈ Z, c ≠ x ∧ c ≠ y ∧ G.Adj x c := by
    let L := Z.erase y
    have len : 6 ≤ L.length := by rw [show L = Z.erase y from rfl,List.length_erase,ite_eq_left hy]; omega
    obtain ⟨p,hp,q,hq,pq⟩ := edgeSix L (zn.erase _) (fun _ h => List.mem_of_mem_erase h) len
    have pm := zn.mem_erase_iff.mp hp
    have qm := zn.mem_erase_iff.mp hq
    rcases cover p q pm.2 qm.2 pq with h | h | h | h
    · subst p
      exact ⟨q,qm.2,fun e => G.loopless _ (e ▸ pq),qm.1,pq⟩
    · exact False.elim (pm.1 h)
    · subst q
      exact ⟨p,pm.2,fun e => G.loopless _ (e ▸ pq),pm.1,G.symmetric pq⟩
    · exact False.elim (qm.1 h)
  obtain ⟨c,hc,ca,cb,ac⟩ := other a b hb abn incident
  obtain ⟨d,hd,db,da,bd⟩ := other b a ha abn.symm
    (fun p q hp hq pq => by simpa [or_left_comm,or_comm,or_assoc] using incident p q hp hq pq)
  have cd : c = d := by
    apply Classical.byContradiction
    intro ne
    exact matchPair ⟨a,c,b,d,ha,hc,hb,hd,by simp [ca.symm,abn,da.symm,cb,ne,db.symm],ac,bd⟩
  subst d
  obtain ⟨e,he,ef⟩ := find_outside (used := [a,b,c]) zn (by simp; omega)
  have ea : a ≠ e := fun h => ef (by simp [h])
  have eb : b ≠ e := fun h => ef (by simp [h])
  have ec : c ≠ e := fun h => ef (by simp [h])
  refine ⟨true,a,b,c,e,by simp [abn,ca.symm,cb.symm,ea,eb,ec],by simp [ha,hb,hc,he],fun i j h => ?_⟩
  change (i.val = 0 ∧ j.val = 1) ∨ (i.val = 0 ∧ j.val = 2) ∨ (i.val = 1 ∧ j.val = 2) at h
  rcases h with ⟨h,k⟩ | ⟨h,k⟩ | ⟨h,k⟩
  · rw [show i = 0 from Fin.ext h,show j = 1 from Fin.ext k]
    exact ab
  · rw [show i = 0 from Fin.ext h,show j = 2 from Fin.ext k]
    exact ac
  · rw [show i = 1 from Fin.ext h,show j = 2 from Fin.ext k]
    exact bd

private theorem ConfinedSites.exclude {colour : EdgeColouring 41} {red : Fin 3}
    {C : BlueCliquePair colour red 7 10} {hsym : ∀ u v, colour u v = colour v u}
    {E : Stable17Exterior C hsym} (F : ConfinedSites E) (K : GreenStarCut C)
    (no : ¬ MonochromaticC11 colour)
    (lowCap : (E.P.filter fun x => decide
      ((colourGraph colour hsym C.blue).neighbourCountOn C.left x ≤ 2)).length ≤ 5) : False := by
  classical
  let B := colourGraph colour hsym C.blue
  let R := colourGraph colour hsym red
  let Q := C.left ∘ F.sites
  let V := E.P.filter fun x => decide (1 ≤ B.neighbourCountOn Q x)
  let S := E.P.filter fun x => decide (B.neighbourCountOn Q x = 0)
  let Z := S.filter fun x => decide (1 ≤ B.neighbourCountOn C.left x)
  let O := S.filter fun x => decide (B.neighbourCountOn C.left x = 0)
  have vm (x) (h : x ∈ V) : x ∈ E.P ∧ 1 ≤ B.neighbourCountOn Q x := by simpa [V] using h
  have sm (x) (h : x ∈ S) : x ∈ E.P ∧ B.neighbourCountOn Q x = 0 := by simpa [S] using h
  have zm (x) (h : x ∈ Z) : x ∈ S ∧ 1 ≤ B.neighbourCountOn C.left x := by simpa [Z] using h
  have om (x) (h : x ∈ O) : x ∈ S ∧ B.neighbourCountOn C.left x = 0 := by simpa [O] using h
  have subV : V ⊆ E.P := fun x h => (vm x h).1
  have subS : S ⊆ E.P := fun x h => (sm x h).1
  have subZ : Z ⊆ S := fun x h => (zm x h).1
  have subO : O ⊆ S := fun x h => (om x h).1
  have vn : V.Nodup := List.Pairwise.filter _ E.P_nodup
  have sn : S.Nodup := List.Pairwise.filter _ E.P_nodup
  have zn : Z.Nodup := List.Pairwise.filter _ sn
  have onn : O.Nodup := List.Pairwise.filter _ sn
  have sepVS (x) (hx : x ∈ V) : x ∉ S := fun h => by
    have a := (vm x hx).2
    have b := (sm x h).2
    omega
  have sepZO (x) (hx : x ∈ Z) : x ∉ O := fun h => by
    have a := (zm x hx).2
    have b := (om x h).2
    omega
  have splitP : E.P.length = S.length + V.length := by
    have a := filter_budget (B.neighbourCountOn Q) 0 E.P
    simpa only [S,V,Nat.le_zero, Nat.zero_add,List.countP_eq_length_filter] using a
  have splitS : S.length = O.length + Z.length := by
    have a := filter_budget (B.neighbourCountOn C.left) 0 S
    simpa only [O,Z,Nat.le_zero,Nat.zero_add,List.countP_eq_length_filter] using a
  have vlow (x) (hx : x ∈ V) : B.neighbourCountOn C.left x ≤ 1 := by
    have a := (vm x hx).2
    apply Classical.byContradiction
    intro big
    have e := (B.neighbourCountOn_eq_zero Q x).mpr (fun i =>
      F.noBlue x (List.mem_append_left _ (subV hx)) (show 2 ≤ B.neighbourCountOn C.left x by omega) i)
    omega
  have vcap : V.length ≤ 5 := by
    let L := E.P.filter fun x => decide (B.neighbourCountOn C.left x ≤ 2)
    have sub : V ⊆ L := fun x h => List.mem_filter.mpr
      ⟨subV h,decide_eq_true (Nat.le_trans (vlow x h) (by decide : 1 ≤ 2))⟩
    exact Nat.le_trans (vn.length_le_of_subset sub) lowCap
  have zmin : E.P.length ≤ Z.length + 5 := by
    let L := E.P.filter fun x => decide (B.neighbourCountOn C.left x ≤ 2)
    have sub : E.P ⊆ Z ++ L := by
      intro x hx
      by_cases low : B.neighbourCountOn C.left x ≤ 2
      · exact List.mem_append_right _ (List.mem_filter.mpr ⟨hx,decide_eq_true low⟩)
      apply List.mem_append_left _
      have e := (B.neighbourCountOn_eq_zero Q x).mpr (fun i =>
        F.noBlue x (List.mem_append_left _ hx) (show 2 ≤ B.neighbourCountOn C.left x by omega) i)
      exact List.mem_filter.mpr
        ⟨List.mem_filter.mpr ⟨hx,decide_eq_true e⟩,decide_eq_true (by omega)⟩
    have le := E.P_nodup.length_le_of_subset sub
    change L.length ≤ 5 at lowCap
    rw [List.length_append] at le
    omega
  have redOfNo (x) (hx : x ∈ E.P) (i : Fin 3) (e : ¬ B.Adj x (Q i)) : R.Adj x (Q i) :=
    adj_blue_of_no_red_green C.red_ne_blue.symm C.blue_ne_green C.red_ne_green
      (E.fresh_left x (List.mem_append_left _ hx) (F.sites i)) e (E.P_no_green_left x hx (F.sites i))
  have reS (x) (hx : x ∈ S) (i : Fin 3) : R.Adj x (Q i) :=
    redOfNo x (subS hx) i ((B.neighbourCountOn_eq_zero Q x).mp (sm x hx).2 i)
  have reV (x) (hx : x ∈ V) : ∃ bad : Fin 3, ∀ i, i ≠ bad → R.Adj x (Q i) := by
    have d := (vm x hx).2
    obtain ⟨b,hb,_⟩ := B.exists_neighbourOn_avoiding Q x [] (by simp; omega)
    refine ⟨b,fun i ne => redOfNo x (subV hx) i (fun h => ?_)⟩
    exact ne (F.blueOnSites_unique x (List.mem_append_left _ (subV hx)) i b h hb)
  have reVZ (x) (hx : x ∈ V) (y) (hy : y ∈ Z) : R.Adj x y :=
    F.redCross x (subV hx) y (subS (subZ hy)) (vm x hx).2 (sm y (subZ hy)).2 (zm y hy).2
  have qt := C.left_injective.comp F.inj
  have qFresh (x) (hx : x ∈ E.P) (i : Fin 3) : x ≠ Q i :=
    E.fresh_left x (List.mem_append_left _ hx) (F.sites i)
  have noCycle : ¬ ContainsC11 R :=
    fun h => no ((monochromatic_iff_colour_graph colour hsym).mpr ⟨red,h⟩)
  have noSix (L : List (Fin 41)) (nd : L.Nodup) (sub : L ⊆ E.P) (len : 6 ≤ L.length)
      (stable : L.Pairwise fun u v => ¬ R.Adj u v) : False := by
    let six := L.take 6
    have sixSub : six ⊆ E.P := fun _ h => sub (List.mem_of_mem_take h)
    apply F.noBlueSix K no six (nd.sublist (List.take_sublist _ _)) sixSub (by simp [six,Nat.min_eq_left len])
    intro x hx y hy ne
    exact adj_blue_of_no_red_green C.red_ne_blue C.red_ne_green C.blue_ne_green ne
      (stable_of_pairwise stable x (List.mem_of_mem_take hx) y (List.mem_of_mem_take hy))
      (E.P_no_green x (sixSub hx) y (sixSub hy))
  have edgeSix (L : List (Fin 41)) (nd : L.Nodup) (sub : L ⊆ E.P) (len : 6 ≤ L.length) :
      ∃ x ∈ L, ∃ y ∈ L, R.Adj x y :=
    choose_edge_or_stable L nd 6 len (fun M mn ms ml mr => noSix M mn (fun _ h => sub (ms h)) (by omega) mr)
  have total := E.total
  have wBound := E.W_bound
  have redFreeS (hw : 12 ≤ E.W.length) (x) (hx : x ∈ S) (y) (hy : y ∈ E.W) : ¬ R.Adj x y :=
    E.no_red_edge_on_sites K no F.sites F.inj x (subS hx) (reS x hx) E.W E.W_nodup hw
      (fun _ h => h) (fun z hz => by
        have b := F.blueOnSites_le_one z (List.mem_append_right _ hz)
        change B.neighbourCountOn Q z ≤ 1 at b
        change B.neighbourCountOn Q z + 2 ≤ 3
        omega) y hy
  have redFreeP (small : E.P.length ≤ 9) (x) (hx : x ∈ E.P) (y) (hy : y ∈ E.W) : ¬ R.Adj x y := by
    by_cases p : x ∈ S
    · exact redFreeS (by omega) x p y hy
    have qdeg : 1 ≤ B.neighbourCountOn Q x := by
      by_cases h : B.neighbourCountOn Q x = 0
      · exact False.elim (p (List.mem_filter.mpr ⟨hx,decide_eq_true h⟩))
      · omega
    have vx : x ∈ V := List.mem_filter.mpr ⟨hx,decide_eq_true qdeg⟩
    have low := vlow x vx
    have sum := red_degree_from_small_blue x hx
    change R.neighbourCountOn C.left x + B.neighbourCountOn C.left x = 7 at sum
    exact E.no_red_edge_of_twelve K no (by decide) 4 E.W E.W_nodup (by omega)
      (fun _ h => h) (fun z hz => F.degree z (List.mem_append_right _ hz)) x hx
      (show 6 ≤ R.neighbourCountOn C.left x by omega) y hy
  have close (L : List (Fin 41)) (nd : L.Nodup) (sub : L ⊆ E.P)
      (hw : 12 ≤ E.W.length) (large : E.P.length ≤ L.length+6)
      (stable : L.Pairwise fun u v => ¬ R.Adj u v)
      (cross : ∀ x ∈ L, ∀ y ∈ E.W, ¬ R.Adj x y) : False :=
    E.no_large_red_join no L nd sub (by omega) (by omega) (stable_of_pairwise stable) cross
  have closeS (pSize : E.P.length ≤ 12) (L : List (Fin 41)) (nd : L.Nodup) (sub : L ⊆ S)
      (large : E.P.length ≤ L.length+6) (stable : L.Pairwise fun u v => ¬ R.Adj u v) : False :=
    close L nd (fun _ h => subS (sub h)) (by omega) large stable
      (fun x hx => redFreeS (by omega) x (sub hx))
  have closeP (small : E.P.length ≤ 9) (L : List (Fin 41)) (nd : L.Nodup) (sub : L ⊆ E.P)
      (large : E.P.length ≤ L.length+6) (stable : L.Pairwise fun u v => ¬ R.Adj u v) : False :=
    close L nd sub (by omega) large stable (fun x hx => redFreeP small x (sub hx))
  have model (mode : Fin 12) (Vl Zl Ol : List (Fin 41))
      (vN : Vl.Nodup) (zN : Zl.Nodup) (oN : Ol.Nodup)
      (vsub : Vl ⊆ V) (zsub : Zl ⊆ Z) (osub : Ol ⊆ S)
      (apart : ∀ x ∈ Zl, x ∉ Ol)
      (hV : Vl.length = firstGroup mode) (hZ : mode.val ≥ 6 → Zl.length = secondGroup mode)
      (size : Vl.length + Zl.length + Ol.length = 8)
      (dense : mode.val < 6 → ∀ x ∈ E.P, ∀ y ∈ E.P, x ≠ y → R.Adj x y)
      (pair : ∀ a b : Fin Zl.length, mode.val ≥ 6 → firstGroup mode = 2 → a.val = 0 → b.val = 1 →
        R.Adj (inList Zl a) (inList Zl b)) : False := by
    let L := Vl ++ (Zl ++ Ol)
    have len : L.length = 8 := by simpa [L,Nat.add_assoc] using size
    have lN : L.Nodup := List.nodup_append.mpr ⟨vN,List.nodup_append.mpr ⟨zN,oN,
      fun x hx y hy e => apart x hx (e ▸ hy)⟩,fun x hx y hy e => by
        have h := List.mem_append.mp hy
        exact sepVS x (vsub hx) (e ▸ h.elim (fun h => subZ (zsub h)) (fun h => osub h))⟩
    let f (i : Fin 8) := inList L (Fin.cast len.symm i)
    have fi : Function.Injective f := (inList_injective L lN).comp
      (fun _ _ h => Fin.ext (congrArg (fun i : Fin L.length => i.val) h))
    have fm (i : Fin 8) : f i ∈ E.P :=
      (List.mem_append.mp (inList_mem L (Fin.cast len.symm i))).elim
        (fun h => subV (vsub h)) (fun h =>
          (List.mem_append.mp h).elim (fun h => subS (subZ (zsub h))) (fun h => subS (osub h)))
    have first (i : Fin 8) (h : i.val < Vl.length) : f i ∈ V := by
      apply vsub
      change (Vl ++ (Zl ++ Ol))[i.val]'(Nat.lt_of_lt_of_le i.isLt (Nat.le_of_eq len.symm)) ∈ Vl
      rw [List.getElem_append_left h]
      exact List.getElem_mem _
    have middle (i : Fin 8) (lo : Vl.length ≤ i.val) (hi : i.val < Vl.length + Zl.length) :
        f i = inList Zl ⟨i.val-Vl.length,by omega⟩ := by
      change (Vl ++ (Zl ++ Ol))[i.val]'(Nat.lt_of_lt_of_le i.isLt (Nat.le_of_eq len.symm)) = _
      rw [List.getElem_append_right lo,List.getElem_append_left (by omega : i.val-Vl.length < Zl.length)]
      rfl
    have rest (i : Fin 8) (lo : Vl.length ≤ i.val) : f i ∈ S := by
      have h : f i ∈ Zl ++ Ol := by
        change (Vl ++ (Zl ++ Ol))[i.val]'(Nat.lt_of_lt_of_le i.isLt (Nat.le_of_eq len.symm)) ∈ Zl ++ Ol
        rw [List.getElem_append_right lo]
        exact List.getElem_mem _
      exact (List.mem_append.mp h).elim (fun h => subZ (zsub h)) (fun h => osub h)
    apply noCycle
    apply small_cycle_with_red_connectors mode f Q fi qt (fun i => qFresh _ (fm i)) ?_ ?_
    · intro i
      by_cases h : Vl.length ≤ i.val
      · exact ⟨0,fun j _ => reS _ (rest i h) j⟩
      · obtain ⟨bad,rb⟩ := reV _ (first i (by omega))
        exact ⟨bad,fun j e => rb j (e.resolve_left (by omega))⟩
    · intro i j le e
      by_cases cl : mode.val < 6
      · exact dense cl _ (fm i) _ (fm j) (fun he => (by simpa [cl] using e : i ≠ j) (fi he))
      have zz := hZ (by omega)
      simp only [cl,ite_false] at e
      rcases e with ⟨iv,vj,jz⟩ | ⟨hv,iv,jv⟩
      · rw [middle j (by omega) (by omega)]
        exact reVZ _ (first i (by omega)) _ (zsub (inList_mem _ _))
      · have zpos : 2 ≤ secondGroup mode :=
          (show ∀ mode : Fin 12, 6 ≤ mode.val → 2 ≤ secondGroup mode by decide) mode (by omega)
        rw [middle i (by omega) (by omega),middle j (by omega) (by omega)]
        exact pair _ _ (by omega) hv (by change i.val-Vl.length = 0; omega)
          (by change j.val-Vl.length = 1; omega)
  have fromGroups (mode : Fin 12) (v z o : Nat)
      (hv : v = firstGroup mode) (hz : z = secondGroup mode) (modeLarge : 6 ≤ mode.val)
      (vv : v ≤ V.length) (zz : z ≤ Z.length) (oo : o ≤ O.length) (size : v+z+o=8)
      (edge : v = 2 → ∃ a ∈ Z, ∃ b ∈ Z, R.Adj a b) : False := by
    let Vl := V.take v
    let Ol := O.take o
    have zSelect : ∃ Zl : List (Fin 41), Zl.Nodup ∧ Zl ⊆ Z ∧ Zl.length = z ∧
        (v = 2 → ∀ a b : Fin Zl.length, a.val = 0 → b.val = 1 → R.Adj (inList Zl a) (inList Zl b)) := by
      by_cases h : v = 2
      · obtain ⟨a,ha,b,hb,ab⟩ := edge h
        have ne : a ≠ b := fun he => R.loopless _ (he ▸ ab)
        have lo : 2 ≤ z :=
          (show ∀ mode : Fin 12, 6 ≤ mode.val → 2 ≤ secondGroup mode by decide) mode modeLarge |> fun h => hz.symm ▸ h
        obtain ⟨tail,tl,tn,ts⟩ := extend_list Z [a,b] zn (by simp [ne]) (by simp [ha,hb]) z lo zz
        refine ⟨[a,b] ++ tail,tn,ts,by simp at tl ⊢; omega,fun _ i j hi hj => ?_⟩
        change R.Adj (([a,b] ++ tail)[i.val]'i.isLt) (([a,b] ++ tail)[j.val]'j.isLt)
        rw [List.getElem_append_left (by simp [hi]),List.getElem_append_left (by simp [hj])]
        simpa [hi,hj] using ab
      · exact ⟨Z.take z,zn.sublist (List.take_sublist _ _),fun _ h => List.mem_of_mem_take h,
          by simp [Nat.min_eq_left zz],fun he => False.elim (h he)⟩
    obtain ⟨Zl,nd,sub,len,firstPair⟩ := zSelect
    have lenV : Vl.length = v := by simp [Vl,Nat.min_eq_left vv]
    have lenO : Ol.length = o := by simp [Ol,Nat.min_eq_left oo]
    exact model mode Vl Zl Ol (vn.sublist (List.take_sublist _ _)) nd (onn.sublist (List.take_sublist _ _))
      (fun _ h => List.mem_of_mem_take h) sub (fun _ h => subO (List.mem_of_mem_take h))
      (fun x hx h => sepZO x (sub hx) (List.mem_of_mem_take h))
      (lenV.trans hv) (fun _ => len.trans hz) (by omega)
      (fun h => False.elim (by omega)) (fun a b _ h => firstPair (hv.trans h) a b)
  have freshS (i : Fin 3) : Q i ∉ S := fun h => qFresh _ (subS h) i rfl
  have stableS (k : Fin 3) (size : 8+2*k.val ≤ S.length) :=
    maximum_three_path_stable S sn Q qt freshS reS noCycle k size
  by_cases seven : E.P.length ≤ 7
  · obtain ⟨p,hp,_⟩ := find_outside (used := []) E.P_nodup (by simp; omega)
    exact closeP (by omega) [p] (by simp) (by simp [hp]) (by simp; omega) (by simp)
  by_cases eight : E.P.length = 8
  · have allRed (x) (hx : x ∈ E.P) (y) (hy : y ∈ E.P) (ne : x ≠ y) : R.Adj x y := by
      apply Classical.byContradiction
      intro e
      exact closeP (by omega) [x,y] (by simp [ne]) (by simp [hx,hy]) (by simp; omega) (by simpa using e)
    let mode : Fin 12 := ⟨V.length,by omega⟩
    have small : mode.val < 6 := by change V.length < 6; omega
    exact model mode V [] S vn (by simp) sn (fun _ h => h) (by simp) (fun _ h => h)
      (by simp) (by simp [firstGroup,small,mode]) (fun h => False.elim (by omega))
      (by simp; omega) (fun _ => allRed) (by simp)
  by_cases bigBoth : 3 ≤ V.length ∧ 5 ≤ Z.length
  · exact fromGroups 10 3 5 0 rfl rfl (by decide) bigBoth.1 bigBoth.2 (by omega) (by decide)
      (fun h => False.elim (by omega))
  by_cases pairSix : 2 ≤ V.length ∧ 6 ≤ Z.length
  · exact fromGroups 8 2 6 0 rfl rfl (by decide) pairSix.1 pairSix.2 (by omega) (by decide)
      (fun _ => edgeSix Z zn (fun _ h => subS (subZ h)) pairSix.2)
  by_cases nine : E.P.length = 9
  · by_cases short : V.length ≤ 1
    · obtain ⟨L,nd,sub,size,stable⟩ := stableS 0 (by omega)
      exact closeS (by omega) L nd sub (by omega) stable
    have e : ∃ a ∈ Z, ∃ b ∈ Z, R.Adj a b :=
      choose_edge_or_stable Z zn 3 (by omega) (fun L nd sub len st =>
        closeP (by omega) L nd (fun _ h => subS (subZ (sub h))) (by omega) st)
    have zv : Z.length ≤ 5 := by
      apply Classical.byContradiction; intro h; exact pairSix ⟨by omega,by omega⟩
    by_cases v₂ : V.length = 2
    · by_cases z₄ : Z.length = 4
      · exact fromGroups 6 2 4 2 rfl rfl (by decide) (by omega) (by omega) (by omega) (by decide) (fun _ => e)
      · exact fromGroups 7 2 5 1 rfl rfl (by decide) (by omega) (by omega) (by omega) (by decide) (fun _ => e)
    have z₄ : Z.length = 4 := by
      apply Classical.byContradiction; intro h; exact bigBoth ⟨by omega,by omega⟩
    by_cases v₃ : V.length = 3
    · exact fromGroups 9 3 4 1 rfl rfl (by decide) (by omega) (by omega) (by omega) (by decide) (fun h => False.elim (by omega))
    · exact fromGroups 11 4 4 0 rfl rfl (by decide) (by omega) (by omega) (by omega) (by decide) (fun h => False.elim (by omega))
  by_cases ten : E.P.length = 10
  · have vCap : V.length ≤ 2 := by
      apply Classical.byContradiction; intro h; exact bigBoth ⟨by omega,by omega⟩
    obtain ⟨L,nd,sub,size,stable⟩ := stableS 0 (by omega)
    exact closeS (by omega) L nd sub (by omega) stable
  have vCap : V.length ≤ 1 := by
    apply Classical.byContradiction; intro h; exact pairSix ⟨by omega,by omega⟩
  by_cases eleven : E.P.length = 11
  · obtain ⟨L,nd,sub,size,stable⟩ := stableS 1 (by omega)
    exact closeS (by omega) L nd sub (by omega) stable
  by_cases sLarge : 12 ≤ S.length
  · obtain ⟨L,nd,sub,size,stable⟩ := stableS 2 (by omega)
    exact noSix L nd (fun _ h => subS (sub h)) (by omega) stable
  have p12 : E.P.length = 12 := by omega
  have vOne : V.length = 1 := by omega
  have s11 : S.length = 11 := by omega
  have zSeven : 7 ≤ Z.length := by omega
  obtain ⟨tri,a,b,c,d,nd,sub,pattern⟩ := choose_matching_or_triangle Z zn zSeven
    (fun L n h l => edgeSix L n (fun _ e => subS (subZ (h e))) l)
  obtain ⟨tail,tl,tn,ts⟩ := extend_list Z [a,b,c,d] zn nd sub 7 (by simp) zSeven
  let Seven := [a,b,c,d] ++ tail
  have sevenLen : Seven.length = 7 := by simp [Seven] at tl ⊢; omega
  obtain ⟨e,he,ef⟩ := find_outside (used := Seven) sn (by omega)
  obtain ⟨v,hv,_⟩ := find_outside (used := []) vn (by simp; omega)
  let L := Seven ++ [e]
  have len : L.length = 8 := by simp [L,sevenLen]
  have Lₙ : L.Nodup := List.nodup_append.mpr
    ⟨tn,by simp,fun x hx y hy eq => ef ((eq.trans (List.mem_singleton.mp hy)) ▸ hx)⟩
  have ls : L ⊆ S := by
    intro x hx
    exact (List.mem_append.mp hx).elim (fun h => subZ (ts h)) (fun h => (List.mem_singleton.mp h).symm ▸ he)
  let f (i : Fin 8) := inList L (Fin.cast len.symm i)
  have fi : Function.Injective f := (inList_injective L Lₙ).comp
    (fun _ _ h => Fin.ext (congrArg (fun i : Fin L.length => i.val) h))
  have fm (i : Fin 8) : f i ∈ S := ls (inList_mem _ _)
  have fz (i : Fin 8) (h : i.val < 7) : f i ∈ Z := by
    change (Seven ++ [e])[i.val]'(Nat.lt_of_lt_of_le i.isLt (Nat.le_of_eq len.symm)) ∈ Z
    rw [List.getElem_append_left (by omega : i.val < Seven.length)]
    exact ts (List.getElem_mem _)
  have fg (i : Fin 8) (h : i.val < 4) :
      f i = ([a,b,c,d] : List (Fin 41))[i.val]'h := by
    change (([a,b,c,d] ++ tail) ++ [e])[i.val]'(Nat.lt_of_lt_of_le i.isLt (Nat.le_of_eq len.symm)) = _
    rw [List.getElem_append_left (by change i.val < Seven.length; omega),List.getElem_append_left h]
  have shape (i j : Fin 8) (h : matchingOrTriangle tri i.val j.val) : R.Adj (f i) (f j) := by
    have bounds : i.val < 4 ∧ j.val < 4 := by
      exact matchingOrTriangle_bounds tri h
    rw [fg i bounds.1,fg j bounds.2]
    exact pattern ⟨i.val,bounds.1⟩ ⟨j.val,bounds.2⟩ h
  let six := (List.finRange 6).map (f ∘ retainedSix tri)
  have sixNd : six.Nodup := List.pairwise_map.mpr ((List.nodup_finRange 6).imp
    (fun h e => h ((fi.comp (retained_six_injective tri)) e)))
  have sixSub : six ⊆ E.P := fun x hx => by
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp hx
    exact subS (fm _)
  obtain ⟨u,hu,w,hw,edge⟩ := edgeSix six sixNd sixSub (by simp [six])
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp hu
  obtain ⟨j,_,rfl⟩ := List.mem_map.mp hw
  have finish (i j : Fin 6) (ij : i < j)
      (ed : R.Adj (f (retainedSix tri i)) (f (retainedSix tri j))) : False :=
    noCycle (twelve_model_sound tri f v Q fi qt
      (fun l eq => sepVS v hv (eq ▸ fm l))
      (fun l => qFresh _ (subS (fm l))) (qFresh v (subV hv))
      (fun l k => reS _ (fm l) k)
      (fun l h => R.symmetric (reVZ v hv _ (fz l h)))
      shape i j ij ed)
  rcases Nat.lt_trichotomy i.val j.val with h | h | h
  · exact finish i j h edge
  · have eq : i = j := Fin.ext h
    subst j
    exact R.loopless _ edge
  · exact finish j i h (R.symmetric edge)

/-- Four-site confinement is incompatible with a red stable seventeen. -/
theorem Stable17Exterior.exclude_confined_attachments {colour : EdgeColouring 41} {red : Fin 3}
    {C : BlueCliquePair colour red 7 10} {hsym : ∀ u v, colour u v = colour v u}
    (E : Stable17Exterior C hsym) (K : GreenStarCut C) (no : ¬ MonochromaticC11 colour)
    (many : 5 ≤ (E.P ++ E.W).countP (fun x => decide
      (3 ≤ (colourGraph colour hsym C.blue).neighbourCountOn C.left x)))
    (low : (E.P.filter fun x => decide
      ((colourGraph colour hsym C.blue).neighbourCountOn C.left x ≤ 2)).length ≤ 5)
    (cap : blueSupportUnion (colourGraph colour hsym C.blue) C.left
      ((E.P ++ E.W).filter fun v => decide
        (2 ≤ (colourGraph colour hsym C.blue).neighbourCountOn C.left v)) ≤ 4) : False := by
  obtain ⟨F⟩ := confined_sites E no many cap
  exact F.exclude K no low

end RamseyC11
end
