module
import all RamseyC9.StableExterior

namespace RamseyC9

structure Stable14Core (paint : EdgeColouring n) where
  rightSize : Nat
  blue : Fin 3
  green : Fin 3
  left : Fin 6 → Fin n
  right : Fin rightSize → Fin n
  left_injective : Function.Injective left
  right_injective : Function.Injective right
  disjoint : ∀ i j, left i ≠ right j
  left_clique : ∀ i j, i ≠ j → paint (left i) (left j) = blue
  right_clique : ∀ i j, i ≠ j → paint (right i) (right j) = blue

def Stable14Core.HasCutShape {colour : EdgeColouring n} (S : Stable14Core colour)
    (hsym : ∀ u v, colour u v = colour v u) : Prop :=
  (S.rightSize = 7 ∧ (∀ i j, colour (S.left i) (S.right j) = S.green) ∧
    ∃ q, (∀ i, S.left i ≠ q) ∧ (∀ j, S.right j ≠ q) ∧
      4 ≤ (colourGraph colour hsym S.blue).neighbourCountOn S.left q) ∨
  (S.rightSize = 8 ∧
    ((∃ i₀ j₀, ∀ i j, i ≠ i₀ ∨ j ≠ j₀ → colour (S.left i) (S.right j) = S.green) ∨
     (∃ j₀, (∀ i j, j ≠ j₀ → colour (S.left i) (S.right j) = S.green) ∧
       3 ≤ (colourGraph colour hsym S.green).neighbourCountOn S.left (S.right j₀))))

private theorem StableTwoColouring.graph_edge {colour : EdgeColouring n} {red : Fin 3}
    (T : StableTwoColouring colour red order) (hsym : ∀ u v, colour u v = colour v u)
    (c : Bool) (i j : Fin order) :
    (colourGraph colour hsym (T.colours c)).Adj (T.vertices i) (T.vertices j) ↔
      (T.paint.graph T.symmetric c).Adj i j := by
  constructor
  · rintro ⟨hne, hc⟩
    have he : i ≠ j := fun hi => hne (congrArg T.vertices hi)
    exact ⟨he, T.colours_injective ((T.edge i j he).symm.trans hc)⟩
  · rintro ⟨hne, hc⟩
    exact ⟨fun he => hne (T.injective he), (T.edge i j hne).trans (congrArg T.colours hc)⟩

private theorem StableTwoColouring.map_neighbourCount {colour : EdgeColouring n} {red : Fin 3}
    (T : StableTwoColouring colour red order) (hsym : ∀ u v, colour u v = colour v u)
    (c : Bool) (A : Fin a → Fin order) (i : Fin order) :
    (colourGraph colour hsym (T.colours c)).neighbourCountOn (T.vertices ∘ A) (T.vertices i) =
      (T.paint.graph T.symmetric c).neighbourCountOn A i := by
  classical
  simp only [Graph.neighbourCountOn_eq_countP]
  apply List.countP_congr
  intro j _
  simpa [Graph.neighbourProfile] using T.graph_edge hsym c i (A j)

private def TwoCliqueSplit.liftCore {colour : EdgeColouring n} {red : Fin 3}
    (T : StableTwoColouring colour red order) (S : TwoCliqueSplit T.paint 6 b) :
    Stable14Core colour where
  rightSize := b
  blue := T.colours S.colour
  green := T.colours (!S.colour)
  left := T.vertices ∘ S.left
  right := T.vertices ∘ S.right
  left_injective := fun _ _ h => S.left_injective (T.injective h)
  right_injective := fun _ _ h => S.right_injective (T.injective h)
  disjoint := fun i j h => S.disjoint i j (T.injective h)
  left_clique := fun i j h =>
    (T.edge _ _ (fun he => h (S.left_injective he))).trans (congrArg T.colours (S.left_clique i j h))
  right_clique := fun i j h =>
    (T.edge _ _ (fun he => h (S.right_injective he))).trans (congrArg T.colours (S.right_clique i j h))

private theorem extend_clique {paint : EdgeColouring n} (hsym : ∀ u v, paint u v = paint v u)
    (blue : Fin 3) (A : Fin a → Fin n) (q : Fin n)
    (hA : ∀ i j, i ≠ j → paint (A i) (A j) = blue)
    (join : ∀ i, paint q (A i) = blue) (i j : Fin (a + 1)) (he : i ≠ j) :
    paint (Fin.lastCases q A i) (Fin.lastCases q A j) = blue := by
  induction i using Fin.lastCases with
  | last =>
    induction j using Fin.lastCases with
    | last => exact False.elim (he rfl)
    | cast j => simpa only [Fin.lastCases_last, Fin.lastCases_castSucc] using join j
  | cast i =>
    induction j using Fin.lastCases with
    | last => simpa only [Fin.lastCases_last, Fin.lastCases_castSucc, hsym (A i) q] using join i
    | cast j => simpa only [Fin.lastCases_castSucc] using hA i j (fun h => he (congrArg Fin.castSucc h))

private theorem extend_cut_disjoint {A : Fin a → Fin n} {B : Fin b → Fin n} {q : Fin n}
    (hab : ∀ i j, A i ≠ B j) (hq : ∀ j, q ≠ B j) :
    ∀ i j, Fin.lastCases q A i ≠ B j := by
  intro i j
  induction i using Fin.lastCases with
  | last => simpa only [Fin.lastCases_last] using hq j
  | cast i => simpa only [Fin.lastCases_castSucc] using hab i j

private theorem opposite_ne (c : Bool) : c ≠ !c := by cases c <;> decide

/-- The three cut configurations from which the exterior proof of
answer-5 starts. For the complete 6-by-7 cut the distinguished outside
vertex has at least four blue neighbours on the left, so there cannot
be two other outside vertices with three blue neighbours there. -/
theorem stable14_core_in_colouring (stability : StableSplit14) (colour : EdgeColouring n)
    (hsym : ∀ u v, colour u v = colour v u) (havoid : ¬ MonochromaticC9 colour)
    (red : Fin 3) (hstable : (colourGraph colour hsym red).HasIndependentSet 14) :
    ∃ S : Stable14Core colour, S.blue ≠ red ∧ S.green ≠ red ∧ S.blue ≠ S.green ∧ S.HasCutShape hsym := by
  classical
  obtain ⟨T⟩ := stable_two_colouring colour hsym havoid red hstable
  have cross {a b} (D : TwoCliqueSplit T.paint a b) (i j) :
      colour (T.vertices (D.left i)) (T.vertices (D.right j)) = T.colours (!D.colour) :=
    (T.edge _ _ (D.disjoint i j)).trans (congrArg T.colours (D.cross i j))
  rcases stable14_first_split stability T.paint T.symmetric T.no_cycle with ⟨D, hjoin⟩ | ⟨D, hq | hq⟩
  · let A := T.vertices ∘ D.left
    let B := T.vertices ∘ D.right
    let q := T.vertices D.outside
    have ha : Function.Injective A := fun _ _ h => D.left_injective (T.injective h)
    have hb : Function.Injective B := fun _ _ h => D.right_injective (T.injective h)
    have hqa (i) : A i ≠ q := fun he => D.left_fresh i (T.injective he)
    have hqb (i) : B i ≠ q := fun he => D.right_fresh i (T.injective he)
    have hab (i j) : A i ≠ B j := fun he => D.disjoint i j (T.injective he)
    have clA (i j) (he : i ≠ j) : colour (A i) (A j) = T.colours D.colour :=
      (T.edge _ _ (fun h => he (D.left_injective h))).trans (congrArg T.colours (D.left_clique i j he))
    have clB (i j) (he : i ≠ j) : colour (B i) (B j) = T.colours D.colour :=
      (T.edge _ _ (fun h => he (D.right_injective h))).trans (congrArg T.colours (D.right_clique i j he))
    have jq (i) : colour q (A i) = T.colours D.colour :=
      (T.edge _ _ (D.left_fresh i).symm).trans (congrArg T.colours (hjoin i))
    let blue := colourGraph colour hsym (T.colours D.colour)
    have hblue : ¬ blue.ContainsC9 :=
      fun hc => havoid ((monochromatic_iff_colour_graph colour hsym).mpr ⟨_, hc⟩)
    have hname : T.colours D.colour ≠ T.colours (!D.colour) :=
      fun he => opposite_ne _ (T.colours_injective he)
    have hgreen (i) (h : ¬ blue.Adj q (B i)) : colour q (B i) = T.colours (!D.colour) := by
      have h' : T.paint D.outside (D.right i) ≠ D.colour := fun he =>
        h ((T.graph_edge hsym D.colour _ _).mpr ⟨(D.right_fresh i).symm, he⟩)
      have hb' : ∀ a b : Bool, a ≠ b → a = !b := by decide
      exact (T.edge _ _ (D.right_fresh i).symm).trans (congrArg T.colours (hb' _ _ h'))
    have exc : ∃ j₀, ∀ j, j ≠ j₀ → colour q (B j) = T.colours (!D.colour) := by
      by_cases h : ∃ j, blue.Adj q (B j)
      · obtain ⟨j₀, hj⟩ := h
        exact ⟨j₀, fun j hne => hgreen j (fun he =>
          hne (blue.clique8_attachment_at_most_one hblue B hb
            (fun i j h => ⟨fun e => h (hb e), clB i j h⟩) q hqb j j₀ he hj))⟩
      · exact ⟨0, fun j _ => hgreen j (fun he => h ⟨j, he⟩)⟩
    obtain ⟨j₀, hj₀⟩ := exc
    refine ⟨⟨8, T.colours D.colour, T.colours (!D.colour), Fin.lastCases q A, B,
      injective_lastCases q ha hqa, hb, extend_cut_disjoint hab (fun j => (hqb j).symm),
      extend_clique hsym _ A q clA jq, clB⟩, T.not_red _, T.not_red _, hname, Or.inr ⟨rfl, Or.inl ?_⟩⟩
    refine ⟨Fin.last 5, j₀, fun i j h => ?_⟩
    induction i using Fin.lastCases with
    | last => simpa only [Fin.lastCases_last] using hj₀ j (h.resolve_left (fun hn => hn rfl))
    | cast i => simpa only [Fin.lastCases_castSucc, A, B, Function.comp_apply] using cross D i j
  · exact ⟨D.liftCore T, T.not_red _, T.not_red _, fun h => opposite_ne _ (T.colours_injective h),
      Or.inl ⟨rfl, cross D, T.vertices D.outside,
        fun i he => D.left_fresh i (T.injective he), fun j he => D.right_fresh j (T.injective he),
        (T.map_neighbourCount hsym D.colour D.left D.outside).symm ▸ hq⟩⟩
  · obtain ⟨hqg, hjoin⟩ := hq
    let S := D.liftCore T
    let B : Fin 7 → Fin n := T.vertices ∘ D.right
    let q := T.vertices D.outside
    have hqa (i) : S.left i ≠ q := fun he => D.left_fresh i (T.injective he)
    have hqb (i) : B i ≠ q := fun he => D.right_fresh i (T.injective he)
    have jq (i) : colour q (B i) = S.blue :=
      (T.edge _ _ (D.right_fresh i).symm).trans (congrArg T.colours (hjoin i))
    have hdisj (j) (i) : B j ≠ S.left i := (S.disjoint i j).symm
    refine ⟨⟨8, S.blue, S.green, S.left, Fin.lastCases q B,
      S.left_injective, injective_lastCases q (show Function.Injective B from S.right_injective) hqb,
      fun i j => (extend_cut_disjoint hdisj (fun i => (hqa i).symm) j i).symm,
      S.left_clique, extend_clique hsym _ B q S.right_clique jq⟩,
      T.not_red _, T.not_red _, fun h => opposite_ne _ (T.colours_injective h), Or.inr ⟨rfl, Or.inr ?_⟩⟩
    refine ⟨Fin.last 7, ?_, ?_⟩
    · intro i j h
      induction j using Fin.lastCases with
      | last => exact False.elim (h rfl)
      | cast j =>
        simpa only [Fin.lastCases_castSucc, S, B, TwoCliqueSplit.liftCore, Function.comp_apply] using cross D i j
    · simp only [Fin.lastCases_last, S, TwoCliqueSplit.liftCore, q, T.map_neighbourCount]
      exact hqg

/-- The complete 6-by-7 branch comes with a vertex of blue degree at
least four on the six-side. The attachment certificate leaves room for
at most one other vertex with blue degree at least three there. -/
theorem Graph.clique6_high_degree_exception {B : Graph n} (hB : ¬ B.ContainsC9)
    (A : Fin 6 → Fin n) (hA : Function.Injective A)
    (hclique : ∀ i j, i ≠ j → B.Adj (A i) (A j))
    (q : Fin n) (hq : ∀ i, A i ≠ q) (degree : 4 ≤ B.neighbourCountOn A q)
    (u v : Fin n) (hu : ∀ i, A i ≠ u) (hv : ∀ i, A i ≠ v)
    (hqu : q ≠ u) (hqv : q ≠ v)
    (du : 3 ≤ B.neighbourCountOn A u) (dv : 3 ≤ B.neighbourCountOn A v) : u = v := by
  by_cases h : u = v
  · exact h
  · have hh := (B.clique6_three_attachments hB A hA hclique q u v hqu hqv h hq hu hv
      (by omega) du dv).1
    omega

/-- Once there are three large blue attachment profiles on the six-side,
every large profile is the same three-element set. -/
theorem Graph.clique6_common_triple {B : Graph n} (hB : ¬ B.ContainsC9)
    (A : Fin 6 → Fin n) (hA : Function.Injective A)
    (hclique : ∀ i j, i ≠ j → B.Adj (A i) (A j))
    (x y z : Fin n) (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z)
    (hx : ∀ i, A i ≠ x) (hy : ∀ i, A i ≠ y) (hz : ∀ i, A i ≠ z)
    (dx : 3 ≤ B.neighbourCountOn A x) (dy : 3 ≤ B.neighbourCountOn A y)
    (dz : 3 ≤ B.neighbourCountOn A z) :
    B.neighbourCountOn A x = 3 ∧ ∀ w, (∀ i, A i ≠ w) → 3 ≤ B.neighbourCountOn A w →
      ∀ i, B.Adj x (A i) ↔ B.Adj w (A i) := by
  obtain ⟨hcount, hY, _⟩ := B.clique6_three_attachments hB A hA hclique x y z hxy hxz hyz hx hy hz dx dy dz
  refine ⟨hcount, fun w hfw dw i => ?_⟩
  by_cases hxw : x = w
  · rw [hxw]
  by_cases hyw : y = w
  · exact hyw ▸ hY i
  exact (B.clique6_three_attachments hB A hA hclique x y w hxy hxw hyw hx hy hfw dx dy dw).2.2 i

private def swapLabel (a b i : Fin s) : Fin s := if i = a then b else if i = b then a else i

private theorem swapLabel_inv (a b i : Fin s) : swapLabel a b (swapLabel a b i) = i := by
  by_cases hab : a = b
  · subst b
    by_cases hi : i = a <;> simp [swapLabel, hi]
  by_cases ha : i = a
  · subst i
    simp [swapLabel, Ne.symm hab]
  by_cases hb : i = b
  · subst i
    simp [swapLabel, Ne.symm hab]
  simp [swapLabel, ha, hb]

private theorem swapLabel_inj (a b : Fin s) : Function.Injective (swapLabel a b) :=
  fun i j h => (swapLabel_inv a b i).symm.trans ((congrArg (swapLabel a b) h).trans (swapLabel_inv a b j))

private def starLeft (b : Nat) (i : Fin a) : Fin (a + b) := ⟨i.val, by omega⟩
private def starRight (a : Nat) (j : Fin b) : Fin (a + b) := ⟨a + j.val, by omega⟩

private def starEdge (a b : Nat) (u v : Fin (a + b)) : Bool :=
  if u.val < a then
    decide (a ≤ v.val ∧ (v.val ≠ a ∨ u.val < 2))
  else
    decide (v.val < a ∧ (u.val ≠ a ∨ v.val < 2))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 10000000 in
private theorem starSeven (orders : (a = 6 ∧ (b = 7 ∨ b = 8)) ∨ (a = 7 ∧ b = 6))
    (i : Fin a) (j : Fin b) :
    checksPath (starEdge a b) (starLeft b i) (starRight a j) 7
      (finitePath (starEdge a b) (starLeft b i) (starRight a j) 7) = true := by
  rcases orders with ⟨rfl,rfl | rfl⟩ | ⟨rfl,rfl⟩ <;> revert i j <;> decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 10000000 in
private theorem starSixLeft (orders : (a = 6 ∧ (b = 7 ∨ b = 8)) ∨ (a = 7 ∧ b = 6))
    (i j : Fin a) (ne : i ≠ j) :
    checksPath (starEdge a b) (starLeft b i) (starLeft b j) 6
      (finitePath (starEdge a b) (starLeft b i) (starLeft b j) 6) = true := by
  rcases orders with ⟨rfl,rfl | rfl⟩ | ⟨rfl,rfl⟩ <;> revert i j <;> decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 10000000 in
private theorem starSixRight (orders : (a = 6 ∧ (b = 7 ∨ b = 8)) ∨ (a = 7 ∧ b = 6))
    (i j : Fin b) (ne : i ≠ j) :
    checksPath (starEdge a b) (starRight a i) (starRight a j) 6
      (finitePath (starEdge a b) (starRight a i) (starRight a j) 6) = true := by
  rcases orders with ⟨rfl,rfl | rfl⟩ | ⟨rfl,rfl⟩ <;> revert i j <;> decide +kernel

theorem Graph.paths_of_star_cut {G : Graph n}
    (A : Fin a → Fin n) (B : Fin b → Fin n)
    (orders : (a = 6 ∧ (b = 7 ∨ b = 8)) ∨ (a = 7 ∧ b = 6))
    (hA : Function.Injective A) (hB : Function.Injective B) (hdisj : ∀ i j, A i ≠ B j)
    (centre : Fin b) (hcut : ∀ i j, j ≠ centre → G.Adj (A i) (B j))
    (hdegree : 2 ≤ G.neighbourCountOn A (B centre)) :
    (∀ i j, ∃ path : G.SimplePath 7 (A i) (B j),
      ∀ k, (∃ u, path.vertex k = A u) ∨ ∃ v, path.vertex k = B v) ∧
    (∀ i j, i ≠ j → ∃ path : G.SimplePath 6 (A i) (A j),
      ∀ k, (∃ u, path.vertex k = A u) ∨ ∃ v, path.vertex k = B v) ∧
    (∀ i j, i ≠ j → ∃ path : G.SimplePath 6 (B i) (B j),
      ∀ k, (∃ u, path.vertex k = A u) ∨ ∃ v, path.vertex k = B v) := by
  have atLeastTwo : 2 ≤ a := by rcases orders with h | h <;> omega
  have nonempty : 0 < b := by rcases orders with ⟨_,h | h⟩ | h <;> omega
  let zeroA : Fin a := ⟨0, by omega⟩
  let oneA : Fin a := ⟨1, by omega⟩
  let zeroB : Fin b := ⟨0,nonempty⟩
  obtain ⟨p, hp, _⟩ := G.exists_neighbourOn_avoiding A (B centre) [] (by simp; omega)
  obtain ⟨q, hq, hqp⟩ := G.exists_neighbourOn_avoiding A (B centre) [p] (by simp; omega)
  let q' := swapLabel zeroA p q
  have hq' : q' ≠ zeroA := by
    intro he
    have h := swapLabel_inv zeroA p q
    change swapLabel zeroA p q' = q at h
    rw [he] at h
    exact hqp (List.mem_singleton.mpr (by simpa [swapLabel] using h.symm))
  let left := swapLabel zeroA p ∘ swapLabel oneA q'
  let right := swapLabel zeroB centre
  have hinL : Function.Injective left := fun _ _ h =>
    swapLabel_inj _ _ (swapLabel_inj _ _ h)
  have hiR := swapLabel_inj zeroB centre
  have h0 : swapLabel oneA q' zeroA = zeroA := by simp [swapLabel, Ne.symm hq', zeroA, oneA]
  have h1 : swapLabel oneA q' oneA = q' := by simp [swapLabel]
  have left0 : left zeroA = p := by
    rw [show left zeroA = swapLabel zeroA p (swapLabel oneA q' zeroA) from rfl, h0]
    simp [swapLabel]
  have left1 : left oneA = q := by
    rw [show left oneA = swapLabel zeroA p (swapLabel oneA q' oneA) from rfl, h1]
    exact swapLabel_inv zeroA p q
  have right0 : right zeroB = centre := by simp [right, swapLabel]
  let v (k : Fin (a + b)) := if h : k.val < a then A (left ⟨k.val, h⟩)
    else B (right ⟨k.val - a, by omega⟩)
  have vL (i) : v (starLeft b i) = A (left i) := by simp [v, starLeft, i.isLt]
  have vR (j) : v (starRight a j) = B (right j) := by
    have hn : ¬ a + j.val < a := by omega
    simp [v, starRight, hn]
  have classify (k : Fin (a + b)) : (∃ i, k = starLeft b i) ∨ ∃ j, k = starRight a j := by
    by_cases h : k.val < a
    · exact Or.inl ⟨⟨k.val, h⟩, rfl⟩
    · exact Or.inr ⟨⟨k.val - a, by omega⟩, Fin.ext (by simp [starRight]; omega)⟩
  have hin : Function.Injective v := by
    intro k l h
    rcases classify k with ⟨a,rfl⟩ | ⟨b,rfl⟩ <;> rcases classify l with ⟨c,rfl⟩ | ⟨d,rfl⟩
    · rw [vL, vL] at h
      exact congrArg (starLeft b) (hinL (hA h))
    · rw [vL, vR] at h
      exact False.elim (hdisj _ _ h)
    · rw [vR, vL] at h
      exact False.elim (hdisj _ _ h.symm)
    · rw [vR, vR] at h
      exact congrArg (starRight a) (hiR (hB h))
  have cross (i : Fin a) (j : Fin b) (h : j ≠ zeroB ∨ i.val < 2) :
      G.Adj (A (left i)) (B (right j)) := by
    by_cases hj : j = zeroB
    · subst j
      rw [right0]
      have hi := h.resolve_left (fun he => he rfl)
      have hi' : i = zeroA ∨ i = oneA := by
        if hzero : i.val = 0 then exact Or.inl (Fin.ext hzero)
        else exact Or.inr (Fin.ext (by change i.val = 1; omega))
      rcases hi' with rfl | rfl
      · rw [left0]; exact G.symmetric hp
      · rw [left1]; exact G.symmetric hq
    · exact hcut _ _ (fun h => hj (hiR (h.trans right0.symm)))
  have decidableCross (i : Fin a) (j : Fin b) :
      starEdge a b (starLeft b i) (starRight a j) = true ↔ j ≠ zeroB ∨ i.val < 2 := by
    change (if i.val < a then decide (a ≤ a + j.val ∧ (a + j.val ≠ a ∨ i.val < 2))
      else decide (a + j.val < a ∧ (i.val ≠ a ∨ a + j.val < 2))) = true ↔ _
    rw [ite_eq_left i.isLt, decide_eq_true_eq]
    constructor
    · intro h
      exact h.2.imp_left (fun hj he => hj (by rw [he]; rfl))
    · intro h
      exact ⟨by omega, h.imp_left (fun hj he => hj (Fin.ext (by change j.val = 0; omega)))⟩
  have hedges (k l) (he : starEdge a b k l = true) : G.Adj (v k) (v l) := by
    rcases classify k with ⟨lhs,rfl⟩ | ⟨rhs,rfl⟩ <;> rcases classify l with ⟨c,rfl⟩ | ⟨d,rfl⟩
    · simp [starEdge, starLeft, lhs.isLt, Nat.not_le_of_gt c.isLt] at he
    · rw [vL, vR]
      exact cross _ _ ((decidableCross _ _).mp he)
    · rw [vR, vL]
      have h : starEdge a b (starLeft b c) (starRight a rhs) = true := by
        have hn : ¬ a + rhs.val < a := by omega
        simpa [starEdge, starLeft, starRight, c.isLt, hn] using he
      exact G.symmetric (cross _ _ ((decidableCross _ _).mp h))
    · have hb : ¬ a + rhs.val < a := by omega
      have hd : ¬ a + d.val < a := by omega
      simp [starEdge, starRight, hb, hd] at he
  have lift {k l : Fin (a + b)} {d : Nat}
      (h : checksPath (starEdge a b) k l d (finitePath (starEdge a b) k l d) = true) :
      ∃ path : G.SimplePath d (v k) (v l),
        ∀ i, (∃ a, path.vertex i = A a) ∨ ∃ b, path.vertex i = B b := by
    obtain ⟨path, hmem⟩ := lift_checked_path v hin _ hedges _ _ _ _ h
    refine ⟨path, fun i => ?_⟩
    obtain ⟨j,hj⟩ := hmem i
    rcases classify j with ⟨a,rfl⟩ | ⟨b,rfl⟩
    · exact Or.inl ⟨left a, hj.trans (vL a)⟩
    · exact Or.inr ⟨right b, hj.trans (vR b)⟩
  let invL := swapLabel oneA q' ∘ swapLabel zeroA p
  have inv_left (i) : left (invL i) = i := by
    simp only [left, invL, Function.comp_apply, swapLabel_inv]
  have vL' (i) : v (starLeft b (invL i)) = A i := (vL _).trans (congrArg A (inv_left i))
  have vR' (j) : v (starRight a (right j)) = B j := (vR _).trans (congrArg B (swapLabel_inv zeroB centre j))
  refine ⟨?_, ?_, ?_⟩
  · intro i j
    have hs := lift (starSeven orders (invL i) (right j))
    rw [vL' i, vR' j] at hs
    exact hs
  · intro i j h
    have hinv : invL i ≠ invL j := fun he => h ((inv_left i).symm.trans ((congrArg left he).trans (inv_left j)))
    have hs := lift (starSixLeft orders (invL i) (invL j) hinv)
    rw [vL' i, vL' j] at hs
    exact hs
  · intro i j h
    have hs := lift (starSixRight orders (right i) (right j) (fun he => h (hiR he)))
    rw [vR' i, vR' j] at hs
    exact hs

theorem Graph.paths_of_six_eight_star {G : Graph n}
    (A : Fin 6 → Fin n) (B : Fin 8 → Fin n)
    (hA : Function.Injective A) (hB : Function.Injective B) (hdisj : ∀ i j, A i ≠ B j)
    (centre : Fin 8) (hcut : ∀ i j, j ≠ centre → G.Adj (A i) (B j))
    (hdegree : 2 ≤ G.neighbourCountOn A (B centre)) :
    (∀ i j, ∃ path : G.SimplePath 7 (A i) (B j),
      ∀ k, (∃ u, path.vertex k = A u) ∨ ∃ v, path.vertex k = B v) ∧
    (∀ i j, i ≠ j → ∃ path : G.SimplePath 6 (A i) (A j),
      ∀ k, (∃ u, path.vertex k = A u) ∨ ∃ v, path.vertex k = B v) ∧
    (∀ i j, i ≠ j → ∃ path : G.SimplePath 6 (B i) (B j),
      ∀ k, (∃ u, path.vertex k = A u) ∨ ∃ v, path.vertex k = B v) :=
  Graph.paths_of_star_cut A B (Or.inl ⟨rfl,Or.inr rfl⟩) hA hB hdisj centre hcut hdegree

def Stable14Core.HasCutPaths {colour : EdgeColouring n} (S : Stable14Core colour)
    (hsym : ∀ u v, colour u v = colour v u) : Prop :=
  let G := colourGraph colour hsym S.green
  (∀ i j, ∃ path : G.SimplePath 7 (S.left i) (S.right j),
    ∀ k, (∃ u, path.vertex k = S.left u) ∨ ∃ v, path.vertex k = S.right v) ∧
  (∀ i j, i ≠ j → ∃ path : G.SimplePath 6 (S.left i) (S.left j),
    ∀ k, (∃ u, path.vertex k = S.left u) ∨ ∃ v, path.vertex k = S.right v) ∧
  (∀ i j, i ≠ j → ∃ path : G.SimplePath 6 (S.right i) (S.right j),
    ∀ k, (∃ u, path.vertex k = S.left u) ∨ ∃ v, path.vertex k = S.right v)

theorem Stable14Core.cut_paths {colour : EdgeColouring n} (S : Stable14Core colour)
    (hsym : ∀ u v, colour u v = colour v u) (h : S.HasCutShape hsym) : S.HasCutPaths hsym := by
  let G := colourGraph colour hsym S.green
  have small (hs : 5 ≤ S.rightSize) (a : Fin 6) (b : Fin S.rightSize)
      (hc : ∀ i j, i ≠ a ∨ j ≠ b → G.Adj (S.left i) (S.right j)) : S.HasCutPaths hsym := by
    refine ⟨G.seven_path_of_cut S.left S.right (by decide) hs S.left_injective S.right_injective
      S.disjoint a b hc, G.six_path_of_cut S.left S.right (by decide) (by omega)
      S.left_injective S.right_injective S.disjoint a b hc, ?_⟩
    intro i j hn
    obtain ⟨path, hp⟩ := G.six_path_of_cut S.right S.left (by omega) (by decide)
      S.right_injective S.left_injective (fun j i => (S.disjoint i j).symm) b a
      (fun j i he => G.symmetric (hc i j (he.elim Or.inr Or.inl))) i j hn
    exact ⟨path, fun k => (hp k).elim Or.inr Or.inl⟩
  rcases h with ⟨hs, hc, _⟩ | ⟨hs, ⟨i, j, hc⟩ | ⟨j, hc, hd⟩⟩
  · exact small (by omega) 0 ⟨0, by omega⟩ (fun i j _ => ⟨S.disjoint i j, hc i j⟩)
  · exact small (by omega) i j (fun p q he => ⟨S.disjoint p q, hc p q he⟩)
  · cases S with
    | mk size blue green left right left_inj right_inj disj left_clique right_clique =>
      change size = 8 at hs
      subst size
      change 3 ≤ G.neighbourCountOn left (right j) at hd
      exact G.paths_of_six_eight_star left right left_inj right_inj disj j
        (fun i k hk => ⟨disj i k, hc i k hk⟩) (by omega)

theorem Stable14Core.no_green_on_one_side_of_cut_paths {colour : EdgeColouring n} (S : Stable14Core colour)
    (hsym : ∀ u v, colour u v = colour v u) (paths : S.HasCutPaths hsym)
    (havoid : ¬ MonochromaticC9 colour) (v : Fin n) (hL : ∀ i, S.left i ≠ v)
    (hR : ∀ j, S.right j ≠ v) :
    (∀ i, ¬ (colourGraph colour hsym S.green).Adj v (S.left i)) ∨
      (∀ j, ¬ (colourGraph colour hsym S.green).Adj v (S.right j)) := by
  classical
  let G := colourGraph colour hsym S.green
  by_cases h : ∃ i, G.Adj v (S.left i)
  · obtain ⟨i, hi⟩ := h
    refine Or.inr (fun j hj => havoid ((monochromatic_iff_colour_graph colour hsym).mpr ⟨S.green, ?_⟩))
    obtain ⟨path, hp⟩ := paths.1 i j
    exact G.containsC9_of_seven_path path v (fun k => by
      rcases hp k with ⟨l, hl⟩ | ⟨r, hr⟩
      · rw [hl]; exact hL l
      · rw [hr]; exact hR r) hi (G.symmetric hj)
  · exact Or.inl (fun i he => h ⟨i, he⟩)

theorem Stable14Core.no_green_on_one_side {colour : EdgeColouring n} (S : Stable14Core colour)
    (hsym : ∀ u v, colour u v = colour v u) (shape : S.HasCutShape hsym)
    (havoid : ¬ MonochromaticC9 colour) (v : Fin n) (hL : ∀ i, S.left i ≠ v)
    (hR : ∀ j, S.right j ≠ v) :
    (∀ i, ¬ (colourGraph colour hsym S.green).Adj v (S.left i)) ∨
      (∀ j, ¬ (colourGraph colour hsym S.green).Adj v (S.right j)) :=
  S.no_green_on_one_side_of_cut_paths hsym (S.cut_paths hsym shape) havoid v hL hR

theorem Graph.no_edge_of_two_external_vertices {G : Graph n}
    (havoid : ¬ G.ContainsC9) (A : Fin a → Fin n) (B : Fin b → Fin n)
    (hpath : ∀ i j, i ≠ j → ∃ path : G.SimplePath 6 (A i) (A j),
      ∀ k, (∃ t, path.vertex k = A t) ∨ ∃ t, path.vertex k = B t)
    (u v : Fin n) (huA : ∀ t, A t ≠ u) (huB : ∀ t, B t ≠ u)
    (hvA : ∀ t, A t ≠ v) (hvB : ∀ t, B t ≠ v)
    (hu : 1 ≤ G.neighbourCountOn A u) (hv : 2 ≤ G.neighbourCountOn A v) : ¬ G.Adj u v := by
  intro he
  obtain ⟨i, hi, _⟩ := G.exists_neighbourOn_avoiding A u [] (by simp; omega)
  obtain ⟨j, hj, hj'⟩ := G.exists_neighbourOn_avoiding A v [i] (by simp; omega)
  obtain ⟨path, hmem⟩ := hpath i j (fun hj => hj' (List.mem_singleton.mpr hj.symm))
  have fresh {z : Fin n} (hzA : ∀ t, A t ≠ z) (hzB : ∀ t, B t ≠ z) (k) : path.vertex k ≠ z := by
    rcases hmem k with ⟨l, hl⟩ | ⟨r, hr⟩
    · rw [hl]; exact hzA l
    · rw [hr]; exact hzB r
  exact havoid (G.containsC9_of_six_path path (fresh huA huB) (fresh hvA hvB) hi
    (G.symmetric hj) (G.symmetric he))

/-- Two outer vertices cannot be joined in green if they have distinct
green representatives in the same side of the cut. In particular a
vertex with two green neighbours cannot meet a vertex with one. -/
theorem Stable14Core.no_green_edge_same_side_of_cut_paths {colour : EdgeColouring n} (S : Stable14Core colour)
    (hsym : ∀ u v, colour u v = colour v u) (paths : S.HasCutPaths hsym)
    (havoid : ¬ MonochromaticC9 colour) (u v : Fin n)
    (huL : ∀ t, S.left t ≠ u) (huR : ∀ t, S.right t ≠ u)
    (hvL : ∀ t, S.left t ≠ v) (hvR : ∀ t, S.right t ≠ v) :
    let G := colourGraph colour hsym S.green
    ((1 ≤ G.neighbourCountOn S.left u ∧ 2 ≤ G.neighbourCountOn S.left v) ∨
     (1 ≤ G.neighbourCountOn S.right u ∧ 2 ≤ G.neighbourCountOn S.right v)) →
      ¬ G.Adj u v := by
  dsimp
  let G := colourGraph colour hsym S.green
  have hG : ¬ G.ContainsC9 :=
    fun h => havoid ((monochromatic_iff_colour_graph colour hsym).mpr ⟨S.green, h⟩)
  rcases paths with ⟨_, hleft, hright⟩
  rintro (⟨hu, hv⟩ | ⟨hu, hv⟩)
  · exact G.no_edge_of_two_external_vertices hG S.left S.right hleft u v huL huR hvL hvR hu hv
  · have paths (i j) (h : i ≠ j) :
        ∃ path : G.SimplePath 6 (S.right i) (S.right j),
          ∀ k, (∃ t, path.vertex k = S.right t) ∨ ∃ t, path.vertex k = S.left t := by
      obtain ⟨p, hp⟩ := hright i j h
      exact ⟨p, fun k => (hp k).elim Or.inr Or.inl⟩
    exact G.no_edge_of_two_external_vertices hG S.right S.left paths u v huR huL hvR hvL hu hv

theorem Stable14Core.no_green_edge_same_side {colour : EdgeColouring n} (S : Stable14Core colour)
    (hsym : ∀ u v, colour u v = colour v u) (shape : S.HasCutShape hsym)
    (havoid : ¬ MonochromaticC9 colour) (u v : Fin n)
    (huL : ∀ t, S.left t ≠ u) (huR : ∀ t, S.right t ≠ u)
    (hvL : ∀ t, S.left t ≠ v) (hvR : ∀ t, S.right t ≠ v) :
    let G := colourGraph colour hsym S.green
    ((1 ≤ G.neighbourCountOn S.left u ∧ 2 ≤ G.neighbourCountOn S.left v) ∨
     (1 ≤ G.neighbourCountOn S.right u ∧ 2 ≤ G.neighbourCountOn S.right v)) →
      ¬ G.Adj u v :=
  S.no_green_edge_same_side_of_cut_paths hsym (S.cut_paths hsym shape) havoid u v huL huR hvL hvR

/-- The complete 6-by-7 branch supplies the 17 eligible exterior vertices
used to construct X and Y in answer-5. In the 6-by-8 branches the same
conclusion holds unless three large attachments force the common triple. -/
theorem Stable14Core.exterior_or_common_triple_profiles_of_size {colour : EdgeColouring 33} (S : Stable14Core colour)
    (hsym : ∀ u v, colour u v = colour v u) (size : S.rightSize = 7 ∨ S.rightSize = 8)
    (havoid : ¬ MonochromaticC9 colour) :
    let B := colourGraph colour hsym S.blue
    let outside := fun u => (∀ i, S.left i ≠ u) ∧ (∀ j, S.right j ≠ u)
    (∃ xs : List (Fin 33), xs.length = 17 ∧ xs.Nodup ∧
      ∀ u ∈ xs, outside u ∧ B.neighbourCountOn S.left u ≤ 2 ∧ B.neighbourCountOn S.right u ≤ 2) ∨
    (∃ x, outside x ∧ B.neighbourCountOn S.left x = 3 ∧
      (∀ y, outside y → 3 ≤ B.neighbourCountOn S.left y →
        ∀ i, B.Adj x (S.left i) ↔ B.Adj y (S.left i)) ∧
      (∀ y, outside y → B.neighbourCountOn S.left y = 2 →
        ∀ i, B.Adj y (S.left i) → B.Adj x (S.left i)) ∧
      ∃ y z, outside y ∧ outside z ∧ x ≠ y ∧ x ≠ z ∧ y ≠ z ∧
        3 ≤ B.neighbourCountOn S.left y ∧ 3 ≤ B.neighbourCountOn S.left z) := by
  classical
  dsimp
  let B := colourGraph colour hsym S.blue
  let outside := fun u => (∀ i, S.left i ≠ u) ∧ (∀ j, S.right j ≠ u)
  let all := List.finRange 33
  let badL := all.filter fun u => decide (outside u ∧ 3 ≤ B.neighbourCountOn S.left u)
  let badR := all.filter fun u => decide (outside u ∧ 3 ≤ B.neighbourCountOn S.right u)
  have noblue : ¬ B.ContainsC9 := fun h => havoid ((monochromatic_iff_colour_graph colour hsym).mpr ⟨_, h⟩)
  have clL (i j) (he : i ≠ j) : B.Adj (S.left i) (S.left j) :=
    ⟨fun h => he (S.left_injective h), S.left_clique i j he⟩
  have clR (i j) (he : i ≠ j) : B.Adj (S.right i) (S.right j) :=
    ⟨fun h => he (S.right_injective h), S.right_clique i j he⟩
  have hlmem {u} (hu : u ∈ badL) : outside u ∧ 3 ≤ B.neighbourCountOn S.left u :=
    of_decide_eq_true (List.mem_filter.mp hu).2
  have hrmem {u} (hu : u ∈ badR) : outside u ∧ 3 ≤ B.neighbourCountOn S.right u :=
    of_decide_eq_true (List.mem_filter.mp hu).2
  have hR : badR.length + S.rightSize ≤ 8 := B.clique_attachment_bad_list_bound noblue S.right
    size S.right_injective clR badR
    (List.Pairwise.filter _ (List.nodup_finRange 33)) (fun u hu => ⟨(hrmem hu).1.2, (hrmem hu).2⟩)
  by_cases hL : badL.length ≤ 2
  · apply Or.inl
    exact choose_eligible_exterior B S.left S.right badL badR (by omega)
      (fun u ha hb hu => List.mem_filter.mpr ⟨List.mem_finRange u, decide_eq_true ⟨⟨ha, hb⟩, hu⟩⟩)
      (fun u ha hb hu => List.mem_filter.mpr ⟨List.mem_finRange u, decide_eq_true ⟨⟨ha, hb⟩, hu⟩⟩)
  have hn : badL.Nodup := List.Pairwise.filter _ (List.nodup_finRange 33)
  obtain ⟨x, hx, _⟩ := find_outside (used := []) hn (by simp; omega)
  obtain ⟨y, hy, hxy⟩ := find_outside (used := [x]) hn (by simp; omega)
  obtain ⟨z, hz, hxz⟩ := find_outside (used := [x, y]) hn (by simp; omega)
  have hxy' : x ≠ y := fun he => hxy (by simp [he])
  have hxz' : x ≠ z := fun he => hxz (by simp [he])
  have hyz' : y ≠ z := fun he => hxz (by simp [he])
  have alignment := B.clique6_common_triple noblue S.left S.left_injective clL x y z hxy' hxz' hyz'
    (hlmem hx).1.1 (hlmem hy).1.1 (hlmem hz).1.1 (hlmem hx).2 (hlmem hy).2 (hlmem hz).2
  refine Or.inr ⟨x, (hlmem hx).1, alignment.1, fun w hw => alignment.2 w hw.1,
    ?_, y, z, (hlmem hy).1, (hlmem hz).1, hxy', hxz', hyz', (hlmem hy).2, (hlmem hz).2⟩
  intro w hw htwo
  have wx : w ≠ x := fun e => by rw [e, alignment.1] at htwo; contradiction
  have wy : w ≠ y := fun e => by
    rw [e] at htwo
    have degree := (hlmem hy).2
    change B.neighbourCountOn S.left y = 2 at htwo
    omega
  let vertices := inList [w, x, y]
  exact B.clique6_two_attachment_inside_triple noblue S.left vertices S.left_injective
    (inList_injective _ (by simp [wx, wy, hxy'])) (by
      intro i j
      have cases : ∀ j : Fin 3, j = 0 ∨ j = 1 ∨ j = 2 := by decide
      rcases cases j with h | h | h <;> subst j
      · exact hw.1 i
      · exact (hlmem hx).1.1 i
      · exact (hlmem hy).1.1 i)
    clL htwo alignment.1 (alignment.2 y (hlmem hy).1.1 (hlmem hy).2)

theorem Stable14Core.exterior_or_common_triple_profiles {colour : EdgeColouring 33} (S : Stable14Core colour)
    (hsym : ∀ u v, colour u v = colour v u) (shape : S.HasCutShape hsym)
    (havoid : ¬ MonochromaticC9 colour) :
    let B := colourGraph colour hsym S.blue
    let outside := fun u => (∀ i, S.left i ≠ u) ∧ (∀ j, S.right j ≠ u)
    (∃ xs : List (Fin 33), xs.length = 17 ∧ xs.Nodup ∧
      ∀ u ∈ xs, outside u ∧ B.neighbourCountOn S.left u ≤ 2 ∧ B.neighbourCountOn S.right u ≤ 2) ∨
    (S.rightSize = 8 ∧ ∃ x, outside x ∧ B.neighbourCountOn S.left x = 3 ∧
      (∀ y, outside y → 3 ≤ B.neighbourCountOn S.left y →
        ∀ i, B.Adj x (S.left i) ↔ B.Adj y (S.left i)) ∧
      (∀ y, outside y → B.neighbourCountOn S.left y = 2 →
        ∀ i, B.Adj y (S.left i) → B.Adj x (S.left i)) ∧
      ∃ y z, outside y ∧ outside z ∧ x ≠ y ∧ x ≠ z ∧ y ≠ z ∧
        3 ≤ B.neighbourCountOn S.left y ∧ 3 ≤ B.neighbourCountOn S.left z) := by
  let B := colourGraph colour hsym S.blue
  rcases S.exterior_or_common_triple_profiles_of_size hsym
      (shape.elim (fun h => Or.inl h.1) (fun h => Or.inr h.1)) havoid with ordinary | common
  · exact Or.inl ordinary
  · rcases shape with ⟨_, _, q, fl, fr, dq⟩ | ⟨h8,_⟩
    · obtain ⟨x,_,dx,align,_⟩ := common
      have dq' : 4 ≤ B.neighbourCountOn S.left q := dq
      have he := align q ⟨fl,fr⟩ (show 3 ≤ B.neighbourCountOn S.left q by omega)
      have counts : B.neighbourCountOn S.left x = B.neighbourCountOn S.left q := by
        simp only [Graph.neighbourCountOn_eq_countP]
        apply List.countP_congr
        intro i _
        simpa [Graph.neighbourProfile] using he i
      change B.neighbourCountOn S.left x = 3 at dx
      omega
    · exact Or.inr ⟨h8,common⟩

theorem Stable14Core.exterior_or_common_triple {colour : EdgeColouring 33} (S : Stable14Core colour)
    (hsym : ∀ u v, colour u v = colour v u) (shape : S.HasCutShape hsym)
    (havoid : ¬ MonochromaticC9 colour) :
    let B := colourGraph colour hsym S.blue
    let outside := fun u => (∀ i, S.left i ≠ u) ∧ (∀ j, S.right j ≠ u)
    (∃ xs : List (Fin 33), xs.length = 17 ∧ xs.Nodup ∧
      ∀ u ∈ xs, outside u ∧ B.neighbourCountOn S.left u ≤ 2 ∧ B.neighbourCountOn S.right u ≤ 2) ∨
    (S.rightSize = 8 ∧ ∃ x, outside x ∧ B.neighbourCountOn S.left x = 3 ∧
      ∀ y, outside y → 3 ≤ B.neighbourCountOn S.left y →
        ∀ i, B.Adj x (S.left i) ↔ B.Adj y (S.left i)) := by
  rcases S.exterior_or_common_triple_profiles hsym shape havoid with case₁ | ⟨hs, x, hx, hdx, ha, _⟩
  · exact Or.inl case₁
  · exact Or.inr ⟨hs, x, hx, hdx, ha⟩

/-- Index the two halves of a three-element neighbourhood on a six-clique. -/
theorem Graph.split_neighbourhood_three (B : Graph n) (A : Fin 6 → Fin n)
    (v : Fin n) (degree : B.neighbourCountOn A v = 3) :
    ∃ T U : Fin 3 → Fin 6, Function.Injective T ∧ Function.Injective U ∧
      (∀ i j, T i ≠ U j) ∧
      (∀ i, B.Adj v (A i) ↔ ∃ j, T j = i) ∧
      (∀ i, ¬ B.Adj v (A i) ↔ ∃ j, U j = i) := by
  classical
  let profile := B.neighbourProfile A v
  let yes := (List.finRange 6).filter profile
  let no := (List.finRange 6).filter fun i => !profile i
  have hyes : yes.length = 3 := by
    rw [B.neighbourCountOn_eq_countP, List.countP_eq_length_filter] at degree
    exact degree
  have hno : no.length = 3 := by
    have h := List.length_eq_countP_add_countP profile (l := List.finRange 6)
    have sum : 6 = yes.length + no.length := by
      simpa [yes, no, List.countP_eq_length_filter] using h
    omega
  let T (i : Fin 3) := inList yes (i.cast hyes.symm)
  let U (i : Fin 3) := inList no (i.cast hno.symm)
  have hn := List.nodup_finRange 6
  have norm (i : Fin 6) : profile i = true ↔ B.Adj v (A i) := by simp [profile, Graph.neighbourProfile]
  refine ⟨T, U, fun i j h => Fin.ext (congrArg (fun a : Fin yes.length => a.val)
    (inList_injective yes (hn.filter _) h)), fun i j h => Fin.ext (congrArg (fun a : Fin no.length => a.val)
    (inList_injective no (hn.filter _) h)), ?_, ?_, ?_⟩
  · intro i j he
    have hp := (List.mem_filter.mp (inList_mem yes (i.cast hyes.symm))).2
    have hq := (List.mem_filter.mp (inList_mem no (j.cast hno.symm))).2
    change profile (T i) = true at hp
    change (!profile (U j)) = true at hq
    simp [← he, hp] at hq
  · intro i
    constructor
    · intro h
      obtain ⟨j, hj⟩ := exists_inList_of_mem (xs := yes) (List.mem_filter.mpr ⟨List.mem_finRange i,
        (norm i).mpr h⟩)
      exact ⟨j.cast hyes, by simpa [T] using hj⟩
    · rintro ⟨j, rfl⟩
      exact (norm _).mp (List.mem_filter.mp (inList_mem yes (j.cast hyes.symm))).2
  · intro i
    constructor
    · intro h
      have hv : (!profile i) = true := by
        cases hp : profile i
        · rfl
        · exact False.elim (h ((norm i).mp hp))
      obtain ⟨j, hj⟩ := exists_inList_of_mem (xs := no) (List.mem_filter.mpr ⟨List.mem_finRange i, hv⟩)
      exact ⟨j.cast hno, by simpa [U] using hj⟩
    · rintro ⟨j, rfl⟩ h
      have no := (List.mem_filter.mp (inList_mem no (j.cast hno.symm))).2
      change (!profile (U j)) = true at no
      simp [(norm _).mpr h] at no

/-- For an eight-side, every left vertex misses at most one green
neighbour on the right. -/
theorem Stable14Core.green_left_degree {colour : EdgeColouring n} (S : Stable14Core colour)
    (hsym : ∀ u v, colour u v = colour v u) (shape : S.HasCutShape hsym)
    (hsize : S.rightSize = 8) (i : Fin 6) :
    7 ≤ (colourGraph colour hsym S.green).neighbourCountOn S.right (S.left i) := by
  classical
  let G := colourGraph colour hsym S.green
  have atMostOne (j₀ : Fin S.rightSize) (h : ∀ j, j ≠ j₀ → colour (S.left i) (S.right j) = S.green) :
      7 ≤ G.neighbourCountOn S.right (S.left i) := by
    let t (j : Fin S.rightSize) := G.neighbourProfile S.right (S.left i) j
    have full : ∀ j, j ≠ j₀ → t j = true := fun j hj => by
      simpa [t, Graph.neighbourProfile] using
        (show G.Adj (S.left i) (S.right j) from ⟨S.disjoint _ _, h j hj⟩)
    have hb := List.countP_mono_left (l := List.finRange S.rightSize)
      (p := fun j => j != j₀) (q := t) (fun j _ hj => full j (bne_iff_ne.mp hj))
    have eq : (List.finRange S.rightSize).countP (fun j => j != j₀) +
        (List.finRange S.rightSize).count j₀ = S.rightSize := by
      have equalPred : (fun j : Fin S.rightSize => decide (¬ (j != j₀) = true)) =
          (fun j => j == j₀) := by
        funext j
        by_cases hj : j = j₀ <;> simp [hj]
      simpa only [List.length_finRange, List.count_eq_countP, equalPred] using
        (List.length_eq_countP_add_countP (fun j => j != j₀) (l := List.finRange S.rightSize)).symm
    rw [(List.nodup_finRange S.rightSize).count_of_mem (List.mem_finRange j₀)] at eq
    rw [G.neighbourCountOn_eq_countP]
    change 7 ≤ (List.finRange S.rightSize).countP t
    omega
  rcases shape with h | ⟨_, ⟨i₀, j₀, h⟩ | ⟨j₀, h, _⟩⟩
  · have := h.1
    omega
  · exact atMostOne j₀ (fun j hj => h i j (Or.inr hj))
  · exact atMostOne j₀ (h i)

/-- The ordinary assignment of the exterior vertices to their sides in
answer-5, before orienting the larger part as X. -/
structure Stable14ExteriorGroups {colour : EdgeColouring 33} (S : Stable14Core colour)
    (hsym : ∀ u v, colour u v = colour v u) (red : Fin 3) where
  leftGroup : List (Fin 33)
  rightGroup : List (Fin 33)
  size : leftGroup.length + rightGroup.length = 17
  left_nodup : leftGroup.Nodup
  right_nodup : rightGroup.Nodup
  disjoint : ∀ u ∈ leftGroup, ∀ v ∈ rightGroup, u ≠ v
  outside : ∀ u ∈ leftGroup ++ rightGroup, (∀ i, S.left i ≠ u) ∧ (∀ j, S.right j ≠ u)
  blue_bound : ∀ u ∈ leftGroup ++ rightGroup,
    (colourGraph colour hsym S.blue).neighbourCountOn S.left u ≤ 2 ∧
      (colourGraph colour hsym S.blue).neighbourCountOn S.right u ≤ 2
  left_green : ∀ u ∈ leftGroup, ∀ i, ¬ (colourGraph colour hsym S.green).Adj u (S.left i)
  left_degree : ∀ u ∈ leftGroup, 4 ≤ (colourGraph colour hsym red).neighbourCountOn S.left u
  right_degree : ∀ u ∈ rightGroup,
    S.rightSize ≤ (colourGraph colour hsym red).neighbourCountOn S.right u + 2
  right_common : ∀ u ∈ rightGroup, ∀ v ∈ rightGroup, u ≠ v →
    4 ≤ (colourGraph colour hsym red).commonNeighbourCountOn S.right u v

theorem Stable14ExteriorGroups.right_independent {colour : EdgeColouring 33} {S : Stable14Core colour}
    {hsym : ∀ u v, colour u v = colour v u} {red : Fin 3}
    (groups : Stable14ExteriorGroups S hsym red) (havoid : ¬ MonochromaticC9 colour)
    (hsize : 5 ≤ groups.rightGroup.length) :
    ∀ u ∈ groups.rightGroup, ∀ v ∈ groups.rightGroup, ¬ (colourGraph colour hsym red).Adj u v :=
  (colourGraph colour hsym red).independent_of_list_common_counts
    (fun h => havoid ((monochromatic_iff_colour_graph colour hsym).mpr ⟨red, h⟩))
    S.right S.right_injective groups.rightGroup groups.right_nodup
    (fun u hu j => ((groups.outside u (List.mem_append_right _ hu)).2 j).symm)
    hsize groups.right_common

/-- When X is on the seven- or eight-side, two witnesses in W suffice
to exclude every red edge between X and Y. -/
theorem Stable14ExteriorGroups.no_cross_red_of_two_witnesses {colour : EdgeColouring 33}
    {S : Stable14Core colour} {hsym : ∀ u v, colour u v = colour v u} {red : Fin 3}
    (groups : Stable14ExteriorGroups S hsym red) (havoid : ¬ MonochromaticC9 colour)
    (hrb : red ≠ S.blue) (hrg : red ≠ S.green) (hbg : S.blue ≠ S.green)
    (hxsize : 4 ≤ groups.rightGroup.length)
    (w₁ w₂ : Fin 33) (hw₁ : w₁ ∈ groups.rightGroup) (hw₂ : w₂ ∈ groups.rightGroup)
    (hww : w₁ ≠ w₂)
    (hg₁ : (colourGraph colour hsym S.green).neighbourCountOn S.left w₁ ≤ 1)
    (hg₂ : (colourGraph colour hsym S.green).neighbourCountOn S.left w₂ ≤ 1) :
    ∀ x ∈ groups.rightGroup, ∀ y ∈ groups.leftGroup, ¬ (colourGraph colour hsym red).Adj x y := by
  let R := colourGraph colour hsym red
  let B := colourGraph colour hsym S.blue
  let G := colourGraph colour hsym S.green
  have hno : ¬ R.ContainsC9 :=
    fun h => havoid ((monochromatic_iff_colour_graph colour hsym).mpr ⟨red, h⟩)
  intro x hx y hy
  have leftFresh (w) (hw : w ∈ groups.leftGroup ++ groups.rightGroup) (i) : w ≠ S.left i :=
    ((groups.outside w hw).1 i).symm
  have rightFresh (w) (hw : w ∈ groups.leftGroup ++ groups.rightGroup) (j) : w ≠ S.right j :=
    ((groups.outside w hw).2 j).symm
  have hyall := List.mem_append_left groups.rightGroup hy
  have elim (w : Fin 33) (hw : w ∈ groups.rightGroup) (hne : x ≠ w)
      (hg : G.neighbourCountOn S.left w ≤ 1) : ¬ R.Adj x y := by
    have hwAll := List.mem_append_right groups.leftGroup hw
    have hcount := colour_neighbourCountOn_sum colour hsym S.left w (leftFresh _ hwAll)
      red S.blue S.green hrb hrg hbg
    change R.neighbourCountOn S.left w + B.neighbourCountOn S.left w + G.neighbourCountOn S.left w = 6 at hcount
    have hblue : B.neighbourCountOn S.left w ≤ 2 := (groups.blue_bound w hwAll).1
    have hyred : 4 ≤ R.neighbourCountOn S.left y := groups.left_degree y hy
    have hlower := R.commonNeighbourCountOn_lower S.left w y
    exact R.no_cross_edge_via_group hno S.right S.left S.right_injective
      (fun j i => (S.disjoint i j).symm) groups.rightGroup groups.right_nodup hxsize
      (fun u hu => rightFresh u (List.mem_append_right _ hu))
      (fun u hu => leftFresh u (List.mem_append_right _ hu))
      (fun u hu v hv he => Nat.le_trans (by decide : 3 ≤ 4) (groups.right_common u hu v hv he))
      x w y hx hw hne (fun he => groups.disjoint y hy y he rfl) (rightFresh y hyall) (leftFresh y hyall)
      (by omega)
  by_cases he : x = w₁
  · exact elim w₂ hw₂ (fun h => hww (he.symm.trans h)) hg₂
  · exact elim w₁ hw₁ he hg₁

/-- In the ordinary assignment with the small group on the six-side,
the bound from answer-4 forces the four-vertex red clique and at least
five witnesses in W. -/
theorem Stable14ExteriorGroups.small_left_is_four_clique {colour : EdgeColouring 33}
    {S : Stable14Core colour} {hsym : ∀ u v, colour u v = colour v u} {red : Fin 3}
    (groups : Stable14ExteriorGroups S hsym red) (shape : S.HasCutShape hsym) (havoid : ¬ MonochromaticC9 colour)
    (hrb : red ≠ S.blue) (hrg : red ≠ S.green) (hbg : S.blue ≠ S.green)
    (hno15 : ¬ (colourGraph colour hsym red).HasIndependentSet 15) (hlen : groups.leftGroup.length ≤ 4) :
    groups.leftGroup.length = 4 ∧
      (∀ u ∈ groups.leftGroup, ∀ v ∈ groups.leftGroup, u ≠ v → (colourGraph colour hsym red).Adj u v) ∧
      5 ≤ groups.rightGroup.countP (fun w =>
        decide ((colourGraph colour hsym S.green).neighbourCountOn S.left w ≤ 1)) := by
  classical
  let R := colourGraph colour hsym red
  let B := colourGraph colour hsym S.blue
  let G := colourGraph colour hsym S.green
  let p (w : Fin 33) := decide (G.neighbourCountOn S.left w ≤ 1)
  let W := groups.rightGroup.filter p
  let Z := groups.rightGroup.filter fun w => !p w
  have hsize := groups.size
  have hx := groups.right_independent havoid (by omega)
  have wz : W.length + Z.length = groups.rightGroup.length := by
    simpa [W, Z, List.countP_eq_length_filter] using
      (List.length_eq_countP_add_countP p (l := groups.rightGroup)).symm
  have wm {x} (h : x ∈ W) : x ∈ groups.rightGroup ∧ G.neighbourCountOn S.left x ≤ 1 := by
    exact ⟨(List.mem_filter.mp h).1, of_decide_eq_true (List.mem_filter.mp h).2⟩
  have zm {x} (h : x ∈ Z) : x ∈ groups.rightGroup ∧ 2 ≤ G.neighbourCountOn S.left x := by
    have hz : (!p x) = true := (List.mem_filter.mp h).2
    have hn : ¬ G.neighbourCountOn S.left x ≤ 1 := by
      intro he
      have yes : p x = true := decide_eq_true he
      rw [yes] at hz
      contradiction
    exact ⟨(List.mem_filter.mp h).1, by omega⟩
  have small : Z.length ≤ 8 := by
    by_cases h : 9 ≤ Z.length
    · apply False.elim
      apply havoid
      apply (monochromatic_iff_colour_graph colour hsym).mpr
      refine ⟨S.blue, B.containsC9_of_clique_list Z (List.Pairwise.filter _ groups.right_nodup) h ?_⟩
      intro u hu v hv he
      obtain ⟨uL, uR⟩ := groups.outside u (List.mem_append_right _ (zm hu).1)
      obtain ⟨vL, vR⟩ := groups.outside v (List.mem_append_right _ (zm hv).1)
      exact adj_blue_of_no_red_green hrb hrg hbg he (hx u (zm hu).1 v (zm hv).1)
        (S.no_green_edge_same_side hsym shape havoid u v uL uR vL vR
          (Or.inl ⟨Nat.le_trans (by decide : 1 ≤ 2) (zm hu).2, (zm hv).2⟩))
    · omega
  have hw5 : 5 ≤ W.length := by omega
  have hW : W.Nodup := List.Pairwise.filter _ groups.right_nodup
  obtain ⟨w₁, hw₁, _⟩ := find_outside (used := []) hW (by simp; omega)
  obtain ⟨w₂, hw₂, hne⟩ := find_outside (used := [w₁]) hW (by simp; omega)
  have cross := groups.no_cross_red_of_two_witnesses havoid hrb hrg hbg (by omega) w₁ w₂
    (wm hw₁).1 (wm hw₂).1 (fun h => hne (List.mem_singleton.mpr h.symm)) (wm hw₁).2 (wm hw₂).2
  obtain ⟨hfour, clique⟩ := stable14_second_group_is_clique hno15 groups.rightGroup groups.leftGroup
    groups.right_nodup groups.left_nodup (fun x hx y hy => (groups.disjoint y hy x hx).symm)
    (by omega) hx cross (fun h => False.elim (by omega))
  exact ⟨hfour, clique, by simpa [W, p, G, List.countP_eq_length_filter] using hw5⟩

theorem Stable14Core.partition_eligible {colour : EdgeColouring 33} (S : Stable14Core colour)
    (hsym : ∀ u v, colour u v = colour v u) (shape : S.HasCutShape hsym)
    (havoid : ¬ MonochromaticC9 colour) (red : Fin 3)
    (hrb : red ≠ S.blue) (hrg : red ≠ S.green) (hbg : S.blue ≠ S.green)
    (xs : List (Fin 33)) (hsize : xs.length = 17) (hn : xs.Nodup)
    (hout : ∀ u ∈ xs, (∀ i, S.left i ≠ u) ∧ (∀ j, S.right j ≠ u))
    (hb : ∀ u ∈ xs,
      (colourGraph colour hsym S.blue).neighbourCountOn S.left u ≤ 2 ∧
        (colourGraph colour hsym S.blue).neighbourCountOn S.right u ≤ 2) :
    Nonempty (Stable14ExteriorGroups S hsym red) := by
  classical
  let G := colourGraph colour hsym S.green
  let p (v : Fin 33) := decide (∀ i, ¬ G.Adj v (S.left i))
  let L := xs.filter p
  let R := xs.filter fun v => !p v
  have freshL {u} (hu : u ∈ L) : u ∈ xs ∧ ∀ i, ¬ G.Adj u (S.left i) :=
    ⟨(List.mem_filter.mp hu).1, of_decide_eq_true (List.mem_filter.mp hu).2⟩
  have freshR {u} (hu : u ∈ R) : u ∈ xs ∧ ∀ j, ¬ G.Adj u (S.right j) := by
    have hx := (List.mem_filter.mp hu).1
    rcases S.no_green_on_one_side hsym shape havoid u (hout u hx).1 (hout u hx).2 with hg | hg
    · have h : (!p u) = true := (List.mem_filter.mp hu).2
      have yes : p u = true := decide_eq_true hg
      rw [yes] at h
      contradiction
    · exact ⟨hx, hg⟩
  have hsizes : L.length + R.length = 17 := by
    simpa [L, R, hsize, List.countP_eq_length_filter] using (List.length_eq_countP_add_countP p (l := xs)).symm
  have all {u} (h : u ∈ L ++ R) : u ∈ xs :=
    (List.mem_append.mp h).elim (fun h => (freshL h).1) (fun h => (freshR h).1)
  refine ⟨⟨L, R, hsizes, List.Pairwise.filter _ hn, List.Pairwise.filter _ hn, ?_,
    fun u hu => hout u (all hu), fun u hu => hb u (all hu), fun _ hu => (freshL hu).2, ?_, ?_, ?_⟩⟩
  · intro u hu v hv he
    subst v
    have yes : p u = true := (List.mem_filter.mp hu).2
    have no := (List.mem_filter.mp hv).2
    simp [yes] at no
  · intro u hu
    have hh := red_degree_of_assigned_vertex hsym red S.blue S.green hrb hrg hbg S.left u
      (fun i => ((hout u (freshL hu).1).1 i).symm) (hb u (freshL hu).1).1 (freshL hu).2
    omega
  · intro u hu
    exact red_degree_of_assigned_vertex hsym red S.blue S.green hrb hrg hbg S.right u
      (fun j => ((hout u (freshR hu).1).2 j).symm) (hb u (freshR hu).1).2 (freshR hu).2
  · intro u hu v hv he
    exact red_common_of_assigned_vertices hsym red S.blue S.green hrb hrg hbg S.right
      (shape.elim (fun h => Or.inl h.1) (fun h => Or.inr h.1)) S.right_injective
      (fun h => havoid ((monochromatic_iff_colour_graph colour hsym).mpr ⟨_, h⟩))
      (fun i j h => ⟨fun hf => h (S.right_injective hf), S.right_clique i j h⟩) u v he
      (fun j => ((hout u (freshR hu).1).2 j).symm) (fun j => ((hout v (freshR hv).1).2 j).symm)
      (hb u (freshR hu).1).2 (hb v (freshR hv).1).2 (freshR hu).2 (freshR hv).2

/-- Two exterior vertices sharing a blue pair and a third vertex with a
blue neighbour outside that pair yield a length-eight route through a
six-clique. -/
theorem Graph.no_blue_edge_from_shared_pair {B : Graph n} (hB : ¬ B.ContainsC9)
    (A : Fin 6 → Fin n) (hA : Function.Injective A)
    (clique : ∀ i j, i ≠ j → B.Adj (A i) (A j))
    (w y z : Fin n) (hwy : w ≠ y) (hwz : w ≠ z) (hyz : y ≠ z)
    (hwA : ∀ i, w ≠ A i) (hyA : ∀ i, y ≠ A i) (hzA : ∀ i, z ≠ A i)
    (p q r : Fin 6) (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r)
    (hwp : B.Adj w (A p)) (hzq : B.Adj z (A q)) (hzr : B.Adj z (A r))
    (hyr : B.Adj y (A r)) : ¬ B.Adj w y := by
  intro he
  let all := List.finRange 6
  have nodup : all.Nodup := List.nodup_finRange _
  obtain ⟨i, _, hi⟩ := find_outside (used := [p,q,r]) nodup (by simp [all])
  obtain ⟨j, _, hj⟩ := find_outside (used := [i,p,q,r]) nodup (by simp [all])
  obtain ⟨k, _, hk⟩ := find_outside (used := [j,i,p,q,r]) nodup (by simp [all])
  simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hi hj hk
  apply hB
  refine B.containsC9_of_order [w, A p, A i, A j, A k, A q, z, A r, y] rfl ?_ ?_
  · simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
      List.nodup_nil, and_true, not_false_eq_true]
    refine ⟨⟨hwA _, hwA _, hwA _, hwA _, hwA _, hwz, hwA _, hwy⟩,
      ⟨?_, ?_, ?_, ?_, (hzA _).symm, ?_, (hyA _).symm⟩,
      ⟨?_, ?_, ?_, (hzA _).symm, ?_, (hyA _).symm⟩,
      ⟨?_, ?_, (hzA _).symm, ?_, (hyA _).symm⟩,
      ⟨?_, (hzA _).symm, ?_, (hyA _).symm⟩,
      ⟨(hzA _).symm, ?_, (hyA _).symm⟩,
      ⟨hzA _, hyz.symm⟩, (hyA _).symm⟩
    all_goals
      intro h
      have eq := hA h
      omega
  · intro i
    have cases : ∀ i : Fin 9, i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨
        i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 := by decide
    rcases cases i with h | h | h | h | h | h | h | h | h <;> subst i
    · exact hwp
    · exact clique p _ ((show _ ≠ _ from hi.1).symm)
    · exact clique _ _ ((show _ ≠ _ from hj.1).symm)
    · exact clique _ _ ((show _ ≠ _ from hk.1).symm)
    · exact clique _ q hk.2.2.2.1
    · exact B.symmetric hzq
    · exact hzr
    · exact B.symmetric hyr
    · exact B.symmetric he

/-- On the common blue triple, two exterior vertices with blue
attachments cannot have a blue edge when one sees the entire triple. -/
theorem Stable14Core.no_blue_edge_of_common_triple {colour : EdgeColouring n}
    (S : Stable14Core colour) (hsym : ∀ u v, colour u v = colour v u)
    (havoid : ¬ MonochromaticC9 colour)
    (T : Fin 3 → Fin 6) (hT : Function.Injective T)
    (w y z : Fin n) (hwy : w ≠ y) (hwz : w ≠ z) (hyz : y ≠ z)
    (hw : ∀ i, w ≠ S.left i) (hy : ∀ i, y ≠ S.left i) (hz : ∀ i, z ≠ S.left i)
    (wBlue : 1 ≤ (colourGraph colour hsym S.blue).neighbourCountOn S.left w)
    (yBlue : ∀ i, (colourGraph colour hsym S.blue).Adj y (S.left (T i)))
    (zBlue : ∀ i, (colourGraph colour hsym S.blue).Adj z (S.left (T i))) :
    ¬ (colourGraph colour hsym S.blue).Adj w y := by
  let B := colourGraph colour hsym S.blue
  have hno : ¬ B.ContainsC9 := fun h => havoid ((monochromatic_iff_colour_graph colour hsym).mpr ⟨S.blue, h⟩)
  change 1 ≤ B.neighbourCountOn S.left w at wBlue
  obtain ⟨p, hp, _⟩ := B.exists_neighbourOn_avoiding S.left w [] (by simp; omega)
  let indices := (List.finRange 3).map T
  have hn : indices.Nodup := (List.nodup_finRange 3).map T
    (fun _ _ h eq => h (hT eq))
  have len : indices.length = 3 := by simp [indices]
  obtain ⟨q, hq, hqp⟩ := find_outside (used := [p]) hn (by simp [len])
  obtain ⟨r, hr, hrqp⟩ := find_outside (used := [p,q]) hn (by simp [len])
  obtain ⟨i, _, hi⟩ := List.mem_map.mp hq
  obtain ⟨j, _, hj⟩ := List.mem_map.mp hr
  exact B.no_blue_edge_from_shared_pair hno S.left S.left_injective
    (fun i j hn => ⟨fun he => hn (S.left_injective he), S.left_clique i j hn⟩)
    w y z hwy hwz hyz hw hy hz p q r
    (fun he => hqp (by simp [he]))
    (fun he => hrqp (by simp [he]))
    (fun he => hrqp (by simp [he]))
    hp (hi ▸ zBlue i) (hj ▸ zBlue j) (hj ▸ yBlue j)

/-- Common-triple vertices with two green neighbours on the eight-side
form a red clique and see the complementary triple entirely in red. -/
theorem Stable14Core.red_clique_of_common_triple_of_paths {colour : EdgeColouring 33} (S : Stable14Core colour)
    (hsym : ∀ u v, colour u v = colour v u) (paths : S.HasCutPaths hsym)
    (havoid : ¬ MonochromaticC9 colour) (red : Fin 3)
    (hrb : red ≠ S.blue) (hrg : red ≠ S.green) (hbg : S.blue ≠ S.green)
    (T U : Fin 3 → Fin 6) (hT : Function.Injective T) (hTU : ∀ i j, T i ≠ U j)
    (v : Fin 33)
    (t : ∀ i, (colourGraph colour hsym S.blue).Adj v (S.left i) ↔ ∃ j, T j = i)
    (align : ∀ w, ((∀ i, S.left i ≠ w) ∧ (∀ j, S.right j ≠ w)) →
      3 ≤ (colourGraph colour hsym S.blue).neighbourCountOn S.left w →
        ∀ i, (colourGraph colour hsym S.blue).Adj v (S.left i) ↔
          (colourGraph colour hsym S.blue).Adj w (S.left i))
    (H F : List (Fin 33)) (hH : H.Nodup) (hHlarge : 3 ≤ H.length)
    (hExterior : ∀ w ∈ H ++ F, (∀ i, S.left i ≠ w) ∧ (∀ j, S.right j ≠ w))
    (hBlue : ∀ w ∈ H ++ F, 3 ≤ (colourGraph colour hsym S.blue).neighbourCountOn S.left w)
    (hGreenH : ∀ w ∈ H, 2 ≤ (colourGraph colour hsym S.green).neighbourCountOn S.right w)
    (hGreenF : ∀ w ∈ F, 1 ≤ (colourGraph colour hsym S.green).neighbourCountOn S.right w) :
    let R := colourGraph colour hsym red
    (∀ w ∈ H ++ F, ∀ i, R.Adj w (S.left (U i))) ∧
      (∀ w ∈ H, ∀ y ∈ H ++ F, w ≠ y → R.Adj w y) := by
  dsimp
  let B := colourGraph colour hsym S.blue
  let G := colourGraph colour hsym S.green
  have touch (w) (hw : w ∈ H ++ F) (i : Fin 3) : B.Adj w (S.left (T i)) :=
    (align w (hExterior w hw) (hBlue w hw) (T i)).mp ((t _).mpr ⟨i, rfl⟩)
  refine ⟨?_, ?_⟩
  · intro w hw i
    have fresh := hExterior w hw
    have rightGreen : 1 ≤ G.neighbourCountOn S.right w := by
      rcases List.mem_append.mp hw with hw | hw
      · exact Nat.le_trans (by decide : 1 ≤ 2) (hGreenH w hw)
      · exact hGreenF w hw
    have leftNone : ∀ j, ¬ G.Adj w (S.left j) := by
      rcases S.no_green_on_one_side_of_cut_paths hsym paths havoid w fresh.1 fresh.2 with h | h
      · exact h
      · have zero := (G.neighbourCountOn_eq_zero S.right w).mpr h
        omega
    exact adj_blue_of_no_red_green hrb.symm hbg hrg (fresh.1 _).symm
      (fun h =>
        have hv := (align w fresh (hBlue w hw) (U i)).mpr h
        let ⟨j, he⟩ := (t _).mp hv
        hTU j i he)
      (leftNone (U i))
  · intro w hw y hy distinct
    have wc := List.mem_append_left F hw
    have wf := hExterior w wc
    have yf := hExterior y hy
    obtain ⟨z, hz, hnew⟩ := find_outside (used := [y,w]) hH (by simp; omega)
    have zc := List.mem_append_left F hz
    have zf := hExterior z zc
    have hyGreen : 1 ≤ G.neighbourCountOn S.right y := by
      rcases List.mem_append.mp hy with hy | hy
      · exact Nat.le_trans (by decide : 1 ≤ 2) (hGreenH y hy)
      · exact hGreenF y hy
    have notGreen : ¬ G.Adj w y := fun he =>
      S.no_green_edge_same_side_of_cut_paths hsym paths havoid y w yf.1 yf.2 wf.1 wf.2
        (Or.inr ⟨hyGreen, hGreenH w hw⟩) (G.symmetric he)
    have notBlue := S.no_blue_edge_of_common_triple hsym havoid T hT w y z distinct
      (fun he => hnew (by simp [he])) (fun he => hnew (by simp [he]))
      (fun i => (wf.1 i).symm) (fun i => (yf.1 i).symm) (fun i => (zf.1 i).symm)
      (Nat.le_trans (by decide : 1 ≤ 3) (hBlue w wc)) (touch y hy) (touch z zc)
    exact adj_blue_of_no_red_green hrb.symm hbg hrg distinct notBlue notGreen

theorem Stable14Core.red_clique_of_common_triple {colour : EdgeColouring 33} (S : Stable14Core colour)
    (hsym : ∀ u v, colour u v = colour v u) (shape : S.HasCutShape hsym)
    (havoid : ¬ MonochromaticC9 colour) (red : Fin 3)
    (hrb : red ≠ S.blue) (hrg : red ≠ S.green) (hbg : S.blue ≠ S.green)
    (T U : Fin 3 → Fin 6) (hT : Function.Injective T) (hTU : ∀ i j, T i ≠ U j)
    (v : Fin 33)
    (t : ∀ i, (colourGraph colour hsym S.blue).Adj v (S.left i) ↔ ∃ j, T j = i)
    (align : ∀ w, ((∀ i, S.left i ≠ w) ∧ (∀ j, S.right j ≠ w)) →
      3 ≤ (colourGraph colour hsym S.blue).neighbourCountOn S.left w →
        ∀ i, (colourGraph colour hsym S.blue).Adj v (S.left i) ↔
          (colourGraph colour hsym S.blue).Adj w (S.left i))
    (H F : List (Fin 33)) (hH : H.Nodup) (hHlarge : 3 ≤ H.length)
    (hExterior : ∀ w ∈ H ++ F, (∀ i, S.left i ≠ w) ∧ (∀ j, S.right j ≠ w))
    (hBlue : ∀ w ∈ H ++ F, 3 ≤ (colourGraph colour hsym S.blue).neighbourCountOn S.left w)
    (hGreenH : ∀ w ∈ H, 2 ≤ (colourGraph colour hsym S.green).neighbourCountOn S.right w)
    (hGreenF : ∀ w ∈ F, 1 ≤ (colourGraph colour hsym S.green).neighbourCountOn S.right w) :
    let R := colourGraph colour hsym red
    (∀ w ∈ H ++ F, ∀ i, R.Adj w (S.left (U i))) ∧
      (∀ w ∈ H, ∀ y ∈ H ++ F, w ≠ y → R.Adj w y) :=
  S.red_clique_of_common_triple_of_paths hsym (S.cut_paths hsym shape) havoid red hrb hrg hbg
    T U hT hTU v t align H F hH hHlarge hExterior hBlue hGreenH hGreenF

private def tripleGroupCycle (h : Fin 4) (a b : Fin 9) : Bool :=
  let first (v : Fin 9) := v.val < 3
  let high (v : Fin 9) := v.val ≥ 3 ∧ v.val < h.val + 6
  decide (a ≠ b ∧
    ((first a ∧ ¬ first b) ∨ (first b ∧ ¬ first a) ∨
      (high a ∧ ¬ first b) ∨ (high b ∧ ¬ first a)))

private def tripleGroupWord (h : Fin 4) : List (Fin 9) :=
  match h.val with
  | 0 => [3,0,6,4,1,7,5,2,8]
  | 1 => [3,0,7,1,4,5,2,8,6]
  | 2 => [3,0,8,1,4,5,2,6,7]
  | _ => [3,0,4,1,5,2,6,7,8]

private theorem tripleGroupWord_checks (h : Fin 4) :
    let edge := tripleGroupCycle h
    let word := tripleGroupWord h
    ∃ a b, checksPath edge a b 8 word = true ∧ edge b a = true := by
  revert h
  decide

/-- A red-complete complementary triple together with six exterior
vertices gives a cycle if at least three of the six form a clique
and are complete to the other exterior vertices. -/
theorem Graph.closes_common_triple_group {G : Graph n}
    (U : Fin 3 → Fin n) (hU : Function.Injective U)
    (H F : List (Fin n)) (hHF : (H ++ F).Nodup)
    (h3 : 3 ≤ H.length) (h6 : 6 ≤ H.length + F.length)
    (hdisj : ∀ x ∈ H ++ F, ∀ i, U i ≠ x)
    (cross : ∀ x ∈ H ++ F, ∀ i, G.Adj x (U i))
    (hclique : ∀ x ∈ H, ∀ y ∈ H ++ F, x ≠ y → G.Adj x y) : G.ContainsC9 := by
  let L := (H ++ F).take 6
  have hL : L.length = 6 := by simp [L, Nat.min_eq_left h6]
  let vertex (i : Fin 9) : Fin n :=
    if hi : i.val < 3 then U ⟨i.val, hi⟩ else inList L ⟨i.val - 3, by omega⟩
  have mem (i : Fin L.length) : inList L i ∈ H ++ F :=
    List.mem_of_mem_take (inList_mem L i)
  have hinj : Function.Injective vertex := by
    intro i j he
    by_cases hi : i.val < 3 <;> by_cases hj : j.val < 3
    · simp only [vertex, dite_eq_left hi, dite_eq_left hj] at he
      exact Fin.ext (congrArg (fun i : Fin 3 => i.val) (hU he))
    · simp only [vertex, dite_eq_left hi, dite_eq_right hj] at he
      exact False.elim (hdisj _ (mem ⟨j.val - 3, by omega⟩) _ he)
    · simp only [vertex, dite_eq_right hi, dite_eq_left hj] at he
      exact False.elim (hdisj _ (mem ⟨i.val - 3, by omega⟩) _ he.symm)
    · simp only [vertex, dite_eq_right hi, dite_eq_right hj] at he
      have hv := congrArg (fun i : Fin L.length => i.val) (inList_injective L hHF.take he)
      exact Fin.ext (by change i.val - 3 = j.val - 3 at hv; omega)
  let h : Fin 4 := ⟨min H.length 6 - 3, by omega⟩
  have yesH (i : Fin 9) (hi : ¬ i.val < 3) (hh : i.val < h.val + 6) : vertex i ∈ H := by
    have hb : i.val - 3 < H.length := by dsimp [h] at hh; omega
    simp only [vertex, dite_eq_right hi, inList, L, List.getElem_take]
    rw [List.getElem_append_left hb]
    exact List.getElem_mem hb
  have yesAll (i : Fin 9) (hi : ¬ i.val < 3) : vertex i ∈ H ++ F := by
    simpa only [vertex, dite_eq_right hi] using mem ⟨i.val - 3, by omega⟩
  have lift (a b : Fin 9) (he : tripleGroupCycle h a b = true) : G.Adj (vertex a) (vertex b) := by
    simp only [tripleGroupCycle, decide_eq_true_eq] at he
    obtain ⟨hne, ha | hb | hc | hd⟩ := he
    · simpa only [vertex, dite_eq_left ha.1] using G.symmetric (cross _ (yesAll b ha.2) ⟨a.val, ha.1⟩)
    · simpa only [vertex, dite_eq_left hb.1] using cross _ (yesAll a hb.2) ⟨b.val, hb.1⟩
    · exact hclique _ (yesH a (by omega) hc.1.2) _ (yesAll b hc.2) (fun e => hne (hinj e))
    · exact G.symmetric (hclique _ (yesH b (by omega) hd.1.2) _ (yesAll a hd.2)
        (fun e => hne (hinj e.symm)))
  obtain ⟨a, b, check, finish⟩ := tripleGroupWord_checks h
  obtain ⟨path, _⟩ := lift_checked_path vertex hinj _ lift _ a b 8 check
  exact G.containsC9_of_eight_path path (lift b a finish)

/-- Under the common-triple attachment, two other vertices that each
see two vertices of the complementary triple cannot share a red
neighbour in the blue triple. -/
theorem Graph.no_common_neighbour_across_triples {R : Graph n} (hR : ¬ R.ContainsC9)
    (U : Fin 3 → Fin n) (hU : Function.Injective U) (t : Fin n) (ht : ∀ i, t ≠ U i)
    (H : List (Fin n)) (hn : H.Nodup) (hlen : 3 ≤ H.length)
    (hUfresh : ∀ h ∈ H, ∀ i, h ≠ U i) (htfresh : t ∉ H)
    (hclique : ∀ h ∈ H, ∀ k ∈ H, h ≠ k → R.Adj h k)
    (hlink : ∀ h ∈ H, ∀ i, R.Adj h (U i))
    (x y : Fin n) (hxy : x ≠ y) (hx : x ∉ H) (hy : y ∉ H)
    (hxU : ∀ i, x ≠ U i) (hyU : ∀ i, y ≠ U i) (hxt : x ≠ t) (hyt : y ≠ t)
    (dx : 2 ≤ R.neighbourCountOn U x) (dy : 2 ≤ R.neighbourCountOn U y) :
    ¬ (R.Adj x t ∧ R.Adj y t) := by
  intro hred
  obtain ⟨a, ha, _⟩ := find_outside (used := []) hn (by simp; omega)
  obtain ⟨b, hb, hba⟩ := find_outside (used := [a]) hn (by simp; omega)
  obtain ⟨c, hc, hca⟩ := find_outside (used := [a,b]) hn (by simp; omega)
  have hab : a ≠ b := fun he => hba (by simp [he])
  have hac : a ≠ c := fun he => hca (by simp [he])
  have hbc : b ≠ c := fun he => hca (by simp [he])
  obtain ⟨i, hi, _⟩ := R.exists_neighbourOn_avoiding U x [] (by simp; omega)
  obtain ⟨j, hj, hji⟩ := R.exists_neighbourOn_avoiding U y [i] (by simp; omega)
  obtain ⟨k, _, hki⟩ := find_outside (xs := List.finRange 3) (used := [i,j])
    (List.nodup_finRange _) (by simp)
  have hij : U i ≠ U j := fun he => hji (by simp [hU he])
  have hik : U i ≠ U k := fun he => hki (by simp [hU he])
  have hjk : U j ≠ U k := fun he => hki (by simp [hU he])
  have addFresh {z v} (hz : z ∉ H) (hv : v ∈ H) : z ≠ v := fun he => hz (he.symm ▸ hv)
  apply hR
  refine R.containsC9_of_order [a, U i, x, t, y, U j, b, U k, c] rfl ?_ ?_
  · simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
      List.nodup_nil, and_true, not_false_eq_true]
    exact ⟨⟨hUfresh a ha _, (addFresh hx ha).symm, (addFresh htfresh ha).symm,
      (addFresh hy ha).symm, hUfresh a ha _, hab, hUfresh a ha _, hac⟩,
      ⟨(hxU _).symm, (ht _).symm, (hyU _).symm, hij, (hUfresh b hb _).symm, hik,
        (hUfresh c hc _).symm⟩,
      ⟨hxt, hxy, hxU _, addFresh hx hb, hxU _, addFresh hx hc⟩,
      ⟨hyt.symm, ht _, addFresh htfresh hb, ht _, addFresh htfresh hc⟩,
      ⟨hyU _, addFresh hy hb, hyU _, addFresh hy hc⟩,
      ⟨(hUfresh b hb _).symm, hjk, (hUfresh c hc _).symm⟩,
      ⟨hUfresh b hb _, hbc⟩, (hUfresh c hc _).symm⟩
  · intro i
    have cases : ∀ i : Fin 9, i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨
        i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 := by decide
    rcases cases i with e | e | e | e | e | e | e | e | e <;> subst i
    · exact hlink a ha _
    · exact R.symmetric hi
    · exact hred.1
    · exact R.symmetric hred.2
    · exact hj
    · exact R.symmetric (hlink b hb _)
    · exact hlink b hb _
    · exact R.symmetric (hlink c hc _)
    · exact hclique c hc a ha hac.symm

/-- In the branch with three large green profiles on the eight-side,
at least eleven exterior vertices see that side without green. -/
theorem Stable14Core.common_triple_without_green_count {colour : EdgeColouring 33}
    (S : Stable14Core colour) (hsym : ∀ u v, colour u v = colour v u)
    (paths : S.HasCutPaths hsym)
    (havoid : ¬ MonochromaticC9 colour) (red : Fin 3)
    (hrb : red ≠ S.blue) (hrg : red ≠ S.green) (hbg : S.blue ≠ S.green)
    (v : Fin 33) (degree : (colourGraph colour hsym S.blue).neighbourCountOn S.left v = 3)
    (align : ∀ w, ((∀ i, S.left i ≠ w) ∧ (∀ j, S.right j ≠ w)) →
      3 ≤ (colourGraph colour hsym S.blue).neighbourCountOn S.left w →
        ∀ i, (colourGraph colour hsym S.blue).Adj v (S.left i) ↔
          (colourGraph colour hsym S.blue).Adj w (S.left i))
    (low : ∀ w, ((∀ i, S.left i ≠ w) ∧ (∀ j, S.right j ≠ w)) →
      (colourGraph colour hsym S.blue).neighbourCountOn S.left w = 2 →
        ∀ i, (colourGraph colour hsym S.blue).Adj w (S.left i) →
          (colourGraph colour hsym S.blue).Adj v (S.left i))
    (outer : List (Fin 33)) (outerNodup : outer.Nodup)
    (outside : ∀ w ∈ outer, (∀ i, S.left i ≠ w) ∧ (∀ j, S.right j ≠ w))
    (hlarge : 3 ≤ (outer.filter fun w => decide (
      3 ≤ (colourGraph colour hsym S.blue).neighbourCountOn S.left w ∧
      2 ≤ (colourGraph colour hsym S.green).neighbourCountOn S.right w)).length) :
    outer.length ≤ 8 + (outer.filter fun w => decide
      ((colourGraph colour hsym S.green).neighbourCountOn S.right w = 0)).length := by
  classical
  let R := colourGraph colour hsym red
  let B := colourGraph colour hsym S.blue
  let G := colourGraph colour hsym S.green
  let high (w : Fin 33) := 3 ≤ B.neighbourCountOn S.left w
  let gdeg (w : Fin 33) := G.neighbourCountOn S.right w
  let H := outer.filter fun w => decide (high w ∧ 2 ≤ gdeg w)
  let J := outer.filter fun w => decide (high w ∧ gdeg w = 1)
  let E := outer.filter fun w => decide (¬ high w ∧ 1 ≤ gdeg w)
  let Z := outer.filter fun w => decide (gdeg w = 0)
  change 3 ≤ H.length at hlarge
  change outer.length ≤ 8 + Z.length
  have memH (w : Fin 33) : w ∈ H ↔ w ∈ outer ∧ high w ∧ 2 ≤ gdeg w := by simp [H]
  have memJ (w : Fin 33) : w ∈ J ↔ w ∈ outer ∧ high w ∧ gdeg w = 1 := by simp [J]
  have memE (w : Fin 33) : w ∈ E ↔ w ∈ outer ∧ ¬ high w ∧ 1 ≤ gdeg w := by simp [E]
  have memZ (w : Fin 33) : w ∈ Z ↔ w ∈ outer ∧ gdeg w = 0 := by simp [Z]
  have havoidR : ¬ R.ContainsC9 := fun h => havoid ((monochromatic_iff_colour_graph colour hsym).mpr ⟨red, h⟩)
  obtain ⟨T, U, hT, hU, disj, inT, inU⟩ := B.split_neighbourhood_three S.left v degree
  let A := S.left ∘ U
  let P := S.left ∘ T
  have hinj : Function.Injective A := S.left_injective.comp hU
  have nodupH : H.Nodup := outerNodup.filter _
  have fromHJ {w : Fin 33} (hw : w ∈ H ++ J) : w ∈ outer ∧ high w := by
    rcases List.mem_append.mp hw with hw | hw
    · exact ⟨((memH w).mp hw).1, ((memH w).mp hw).2.1⟩
    · exact ⟨((memJ w).mp hw).1, ((memJ w).mp hw).2.1⟩
  obtain ⟨redU, redH⟩ := S.red_clique_of_common_triple_of_paths hsym paths havoid red hrb hrg hbg T U hT disj
    v inT align H J nodupH hlarge (fun w hw => outside w (fromHJ hw).1)
    (fun w hw => (fromHJ hw).2) (fun w hw => ((memH w).mp hw).2.2) (fun w hw => by
      have hw := ((memJ w).mp hw).2.2
      change 1 ≤ gdeg w
      omega)
  have sum55 : H.length + J.length ≤ 5 := by
    apply Classical.byContradiction
    intro hn
    apply havoidR
    refine R.closes_common_triple_group A hinj H J
      (List.nodup_append.mpr ⟨nodupH, outerNodup.filter _, ?_⟩) hlarge (by omega)
      (fun w hw i => (outside w (fromHJ hw).1).1 (U i)) redU redH
    intro w hw w' hw' he
    subst w'
    have hg := ((memH w).mp hw).2.2
    have hj := ((memJ w).mp hw').2.2
    omega
  have redE {x} (hx : x ∈ E) : 2 ≤ R.neighbourCountOn A x ∧ 1 ≤ R.neighbourCountOn P x := by
    have info := (memE x).mp hx
    obtain ⟨freshA, freshB⟩ := outside x info.1
    have deg : B.neighbourCountOn S.left x ≤ 2 := by
      have hb : ¬ 3 ≤ B.neighbourCountOn S.left x := info.2.1
      omega
    have noGreen : ∀ i, ¬ G.Adj x (S.left i) := by
      rcases S.no_green_on_one_side_of_cut_paths hsym paths havoid x freshA freshB with h | h
      · exact h
      · have zero := (G.neighbourCountOn_eq_zero S.right x).mpr h
        change gdeg x = 0 at zero
        omega
    have blueA : B.neighbourCountOn A x ≤ 1 := by
      apply B.neighbourCountOn_le_one A x
      intro i j hi hj
      by_cases he : i = j
      · exact he
      have countTwo : 2 ≤ B.neighbourCountOn S.left x := by
        have count := List.countP_mono_left (l := List.finRange 6)
          (p := fun z => decide (z = U i ∨ z = U j)) (q := B.neighbourProfile S.left x)
          (by
            intro z _ h
            rcases of_decide_eq_true h with rfl | rfl
            · simpa [Graph.neighbourProfile, A] using hi
            · simpa [Graph.neighbourProfile, A] using hj)
        have exactTwo : ∀ p q : Fin 6, p ≠ q →
            (List.finRange 6).countP (fun z => decide (z = p ∨ z = q)) = 2 := by decide
        rw [exactTwo _ _ (fun eq => he (hU eq))] at count
        exact count
      exact False.elim (((inU (U i)).mpr ⟨i,rfl⟩) (low x ⟨freshA,freshB⟩
        (by change B.neighbourCountOn S.left x = 2; omega) (U i) hi))
    have blueP : B.neighbourCountOn P x ≤ 2 := by
      apply Classical.byContradiction
      intro h
      have prof_size : B.neighbourCountOn P x ≤ 3 := by
        rw [B.neighbourCountOn_eq_countP]
        exact Nat.le_trans List.countP_le_length (by simp)
      have full := (show B.neighbourCountOn P x = 3 by omega)
      rw [B.neighbourCountOn_eq_countP] at full
      have all := List.countP_eq_length.mp (full.trans (List.length_finRange : (List.finRange 3).length = 3).symm)
      have count := List.countP_mono_left (l := List.finRange 6)
        (p := B.neighbourProfile S.left v) (q := B.neighbourProfile S.left x) (by
          intro i _ he
          have hv : B.Adj v (S.left i) := by simpa [Graph.neighbourProfile] using he
          obtain ⟨j, rfl⟩ := (inT i).mp hv
          simpa [Graph.neighbourProfile, P] using all j (List.mem_finRange j))
      rw [← B.neighbourCountOn_eq_countP, ← B.neighbourCountOn_eq_countP] at count
      change B.neighbourCountOn S.left v = 3 at degree
      omega
    have sumA := colour_neighbourCountOn_sum colour hsym A x (fun i => (freshA (U i)).symm)
      red S.blue S.green hrb hrg hbg
    have sumP := colour_neighbourCountOn_sum colour hsym P x (fun i => (freshA (T i)).symm)
      red S.blue S.green hrb hrg hbg
    change R.neighbourCountOn A x + B.neighbourCountOn A x + G.neighbourCountOn A x = 3 at sumA
    change R.neighbourCountOn P x + B.neighbourCountOn P x + G.neighbourCountOn P x = 3 at sumP
    rw [(G.neighbourCountOn_eq_zero A x).mpr (fun i => noGreen (U i))] at sumA
    rw [(G.neighbourCountOn_eq_zero P x).mpr (fun i => noGreen (T i))] at sumP
    exact ⟨by omega, by omega⟩
  have fewE : E.length ≤ 3 := by
    have existsT (x : Fin 33) (hx : x ∈ E) : ∃ i, R.Adj x (P i) := by
      obtain ⟨i, he, _⟩ := R.exists_neighbourOn_avoiding P x [] (by have := (redE hx).2; simp; omega)
      exact ⟨i, he⟩
    let selected (x : Fin E.length) := Classical.choose (existsT (inList E x) (inList_mem E x))
    let labels := (List.finRange E.length).map selected
    have nodupE : E.Nodup := outerNodup.filter _
    have different (x y : Fin E.length) (hne : x ≠ y) : selected x ≠ selected y := by
      intro he
      let xx := inList E x
      let yy := inList E y
      have xmem : xx ∈ E := inList_mem E x
      have ymem : yy ∈ E := inList_mem E y
      have xne : xx ≠ yy := fun e => hne (inList_injective E nodupE e)
      have hx := (memE xx).mp xmem
      have hy := (memE yy).mp ymem
      let i := selected x
      have hxy₁ : R.Adj xx (P i) := Classical.choose_spec (existsT xx xmem)
      have hxy₂ : R.Adj yy (P i) := by
        change R.Adj yy (P (selected x))
        rw [he]
        exact Classical.choose_spec (existsT yy ymem)
      exact R.no_common_neighbour_across_triples havoidR A hinj (P i)
        (fun j h => disj i j (S.left_injective h)) H nodupH hlarge
        (fun h hh j => ((outside h ((memH h).mp hh).1).1 (U j)).symm)
        (fun hm => (outside (P i) ((memH (P i)).mp hm).1).1 (T i) rfl)
        (fun u hu v hv hne => redH u hu v (List.mem_append_left J hv) hne)
        (fun u hu j => redU u (List.mem_append_left J hu) j) xx yy xne
        (fun hm => hx.2.1 ((memH xx).mp hm).2.1)
        (fun hm => hy.2.1 ((memH yy).mp hm).2.1)
        (fun j => ((outside xx hx.1).1 (U j)).symm)
        (fun j => ((outside yy hy.1).1 (U j)).symm)
        (((outside xx hx.1).1 (T i)).symm) (((outside yy hy.1).1 (T i)).symm)
        (redE xmem).1 (redE ymem).1 ⟨hxy₁,hxy₂⟩
    have labelsNodup : labels.Nodup := List.pairwise_map.mpr
      ((List.nodup_finRange E.length).imp (fun hne => different _ _ hne))
    have bound := labelsNodup.length_le_of_subset (show labels ⊆ List.finRange 3 from fun i _ => List.mem_finRange i)
    simpa [labels] using bound
  have cover : outer ⊆ H ++ J ++ E ++ Z := by
    intro x hx
    by_cases h0 : gdeg x = 0
    · exact List.mem_append_right _ ((memZ x).mpr ⟨hx,h0⟩)
    by_cases hb : high x
    · by_cases h1 : gdeg x = 1
      · exact List.mem_append_left _ (List.mem_append_left _
          (List.mem_append_right _ ((memJ x).mpr ⟨hx,hb,h1⟩)))
      · exact List.mem_append_left _ (List.mem_append_left _
          (List.mem_append_left _ ((memH x).mpr ⟨hx,hb,by omega⟩)))
    · exact List.mem_append_left _ (List.mem_append_right _ ((memE x).mpr ⟨hx,hb,by omega⟩))
  have bound := outerNodup.length_le_of_subset cover
  simp only [List.length_append] at bound
  omega

theorem Stable14Core.common_triple_many_without_green {colour : EdgeColouring 33}
    (S : Stable14Core colour) (hsym : ∀ u v, colour u v = colour v u)
    (shape : S.HasCutShape hsym)
    (havoid : ¬ MonochromaticC9 colour) (red : Fin 3)
    (hrb : red ≠ S.blue) (hrg : red ≠ S.green) (hbg : S.blue ≠ S.green)
    (v : Fin 33) (degree : (colourGraph colour hsym S.blue).neighbourCountOn S.left v = 3)
    (align : ∀ w, ((∀ i, S.left i ≠ w) ∧ (∀ j, S.right j ≠ w)) →
      3 ≤ (colourGraph colour hsym S.blue).neighbourCountOn S.left w →
        ∀ i, (colourGraph colour hsym S.blue).Adj v (S.left i) ↔
          (colourGraph colour hsym S.blue).Adj w (S.left i))
    (low : ∀ w, ((∀ i, S.left i ≠ w) ∧ (∀ j, S.right j ≠ w)) →
      (colourGraph colour hsym S.blue).neighbourCountOn S.left w = 2 →
        ∀ i, (colourGraph colour hsym S.blue).Adj w (S.left i) →
          (colourGraph colour hsym S.blue).Adj v (S.left i))
    (outer : List (Fin 33)) (outerSize : 19 ≤ outer.length) (outerNodup : outer.Nodup)
    (outside : ∀ w ∈ outer, (∀ i, S.left i ≠ w) ∧ (∀ j, S.right j ≠ w))
    (hlarge : 3 ≤ (outer.filter fun w => decide (
      3 ≤ (colourGraph colour hsym S.blue).neighbourCountOn S.left w ∧
      2 ≤ (colourGraph colour hsym S.green).neighbourCountOn S.right w)).length) :
    11 ≤ (outer.filter fun w => decide
      ((colourGraph colour hsym S.green).neighbourCountOn S.right w = 0)).length := by
  have h := S.common_triple_without_green_count hsym (S.cut_paths hsym shape) havoid red hrb hrg hbg
    v degree align low outer outerNodup outside hlarge
  omega

/-- Make a simple three-edge path from a list of four vertices. -/
private theorem Graph.three_edge_path {G : Graph n} (a b c d : Fin n)
    (distinct : [a,b,c,d].Nodup) (ab : G.Adj a b) (bc : G.Adj b c) (cd : G.Adj c d) :
    ∃ p : G.SimplePath 3 a d, ∀ i, p.vertex i ∈ [a,b,c,d] := by
  refine ⟨⟨inList [a,b,c,d], inList_injective _ distinct, rfl, rfl, ?_⟩, fun i => inList_mem [a,b,c,d] i⟩
  intro i
  have cases : ∀ j : Fin 3, j = 0 ∨ j = 1 ∨ j = 2 := by decide
  rcases cases i with h | h | h <;> subst i
  · exact ab
  · exact bc
  · exact cd

/-- The three-edge paths in the join of a clique of at least three
vertices with a nonempty disjoint set. -/
private theorem Graph.three_edge_path_of_join {G : Graph n} (H U : List (Fin n))
    (hH : H.Nodup) (hHsize : 3 ≤ H.length) (hUsize : 1 ≤ U.length) (hUn : U.Nodup)
    (hdisj : ∀ h ∈ H, ∀ u ∈ U, h ≠ u)
    (clique : ∀ h ∈ H, ∀ k ∈ H, h ≠ k → G.Adj h k)
    (cross : ∀ h ∈ H, ∀ u ∈ U, G.Adj h u)
    (a b : Fin n) (ha : a ∈ H ++ U) (hb : b ∈ H ++ U) (hab : a ≠ b) :
    ∃ p : G.SimplePath 3 a b, ∀ i, p.vertex i ∈ H ++ U := by
  have fold (x y : Fin n) (hx : x ∈ H ++ U) (hy : y ∈ H ++ U)
      (distinct : [a,x,y,b].Nodup) (ax : G.Adj a x) (xy : G.Adj x y) (yb : G.Adj y b) :
      ∃ p : G.SimplePath 3 a b, ∀ i, p.vertex i ∈ H ++ U := by
    obtain ⟨path, hmem⟩ := G.three_edge_path a x y b distinct ax xy yb
    refine ⟨path, fun i => ?_⟩
    have h := hmem i
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with h | h | h | h
    · exact h.symm ▸ ha
    · exact h.symm ▸ hx
    · exact h.symm ▸ hy
    · exact h.symm ▸ hb
  rcases List.mem_append.mp ha with aH | aU <;> rcases List.mem_append.mp hb with bH | bU
  · obtain ⟨u, hu, _⟩ := find_outside (used := []) hUn (by simp; omega)
    obtain ⟨h, hh, hne⟩ := find_outside (used := [a,b]) hH (by simp; omega)
    have hna : a ≠ h := fun e => hne (by simp [e])
    have hnb : h ≠ b := fun e => hne (by simp [e])
    exact fold u h (List.mem_append_right _ hu) (List.mem_append_left _ hh)
      (by simp [hdisj a aH u hu, hna, hab, (hdisj h hh u hu).symm, (hdisj b bH u hu).symm, hnb])
      (cross a aH u hu) (G.symmetric (cross h hh u hu)) (clique h hh b bH hnb)
  · obtain ⟨h, hh, hne⟩ := find_outside (used := [a]) hH (by simp; omega)
    obtain ⟨k, hk, hk'⟩ := find_outside (used := [h,a]) hH (by simp; omega)
    have hh' : a ≠ h := fun e => hne (by simp [e])
    have hka : a ≠ k := fun e => hk' (by simp [e])
    have hkh : h ≠ k := fun e => hk' (by simp [e])
    exact fold h k (List.mem_append_left _ hh) (List.mem_append_left _ hk)
      (by simp [hab, hh', hka, hkh, hdisj h hh b bU, hdisj k hk b bU])
      (clique a aH h hh hh') (clique h hh k hk hkh) (cross k hk b bU)
  · obtain ⟨h, hh, hne⟩ := find_outside (used := [b]) hH (by simp; omega)
    obtain ⟨k, hk, hk'⟩ := find_outside (used := [h,b]) hH (by simp; omega)
    have hh' : h ≠ b := fun e => hne (by simp [e])
    have hkb : k ≠ b := fun e => hk' (by simp [e])
    have hkh : k ≠ h := fun e => hk' (by simp [e])
    exact fold k h (List.mem_append_left _ hk) (List.mem_append_left _ hh)
      (by simp [hab, hkh, hkb, hh', (hdisj h hh a aU).symm, (hdisj k hk a aU).symm])
      (G.symmetric (cross k hk a aU)) (clique k hk h hh hkh) (clique h hh b bH hh')
  · obtain ⟨h, hh, _⟩ := find_outside (used := []) hH (by simp; omega)
    obtain ⟨k, hk, hk'⟩ := find_outside (used := [h]) hH (by simp; omega)
    have hkh : h ≠ k := fun e => hk' (by simp [e])
    exact fold h k (List.mem_append_left _ hh) (List.mem_append_left _ hk)
      (by simp [hab, hkh, hdisj h hh b bU, hdisj k hk b bU, (hdisj h hh a aU).symm, (hdisj k hk a aU).symm])
      (G.symmetric (cross h hh a aU)) (clique h hh k hk hkh) (cross k hk b bU)

/-- A path of length three within a set of attachments rules out two
distinct representatives there for exterior vertices which can link
back through the opposite side. -/
private theorem Graph.no_distinct_attachments_to_join {R : Graph n} (hR : ¬ R.ContainsC9)
    (B : Fin m → Fin n) (hB : Function.Injective B) (Z F : List (Fin n))
    (hZ : Z.Nodup) (zSize : 3 ≤ Z.length)
    (hZF : ∀ z ∈ Z, ∀ f ∈ F, z ≠ f)
    (hZB : ∀ z ∈ Z, ∀ j, z ≠ B j) (hFB : ∀ f ∈ F, ∀ j, f ≠ B j)
    (hCommon : ∀ x ∈ Z, ∀ y ∈ Z, x ≠ y → 2 ≤ R.commonNeighbourCountOn B x y)
    (paths : ∀ a ∈ F, ∀ b ∈ F, a ≠ b →
      ∃ p : R.SimplePath 3 a b, ∀ i, p.vertex i ∈ F)
    (x y : Fin n) (hx : x ∈ Z) (hy : y ∈ Z) (hxy : x ≠ y)
    (a b : Fin n) (ha : a ∈ F) (hb : b ∈ F) (haa : a ≠ b)
    (edgeA : R.Adj x a) (edgeB : R.Adj y b) : False := by
  obtain ⟨p, hp⟩ := paths a ha b hb haa
  let first := Graph.SimplePath.one edgeA
  have joinCover (u : Fin 2) (v : Fin 4) (h : first.vertex u = p.vertex v) :
      first.vertex u = a := by
    have hcases : ∀ i : Fin 2, i = 0 ∨ i = 1 := by decide
    rcases hcases u with e | e <;> subst u
    · exact False.elim (hZF x hx _ (hp v) h)
    · rfl
  let toX : R.SimplePath 4 x b := first.join p joinCover
  have memP (i : Fin 5) : toX.vertex i = x ∨ toX.vertex i ∈ F := by
    by_cases hi : i.val < 1
    · have eq : toX.vertex i = first.vertex ⟨i.val, by omega⟩ :=
        Graph.SimplePath.join_vertex_left first p joinCover i hi
      have hzero : i.val = 0 := by omega
      exact Or.inl (eq.trans (by simp [first, Graph.SimplePath.one, hzero]))
    · let k : Fin 4 := ⟨i.val - 1, by omega⟩
      have eq : toX.vertex i = p.vertex k :=
        Graph.SimplePath.join_vertex_right first p joinCover i (Nat.le_of_not_gt hi)
      exact Or.inr (eq.symm ▸ hp k)
  let left : R.SimplePath 5 x y := toX.snoc y (fun i he => by
    rcases memP i with hx' | hf
    · exact hxy (hx'.symm.trans he)
    · exact hZF y hy _ hf he.symm) (R.symmetric edgeB)
  obtain ⟨z, hz, hz'⟩ := find_outside (used := [x,y]) hZ (by simp; omega)
  have hxz : x ≠ z := fun e => hz' (by simp [e])
  have hyz : y ≠ z := fun e => hz' (by simp [e])
  let outer : Fin 3 → Fin n := inList [y,z,x]
  have hinj : Function.Injective outer := inList_injective _ (by simp [hyz, hxy.symm, hxz.symm])
  have hh (i : Fin 2) : i.val < R.commonNeighbourCountOn B (outer i.castSucc) (outer i.succ) := by
    have cases : ∀ i : Fin 2, i = 0 ∨ i = 1 := by decide
    rcases cases i with h | h <;> subst i
    · exact Nat.lt_of_lt_of_le (by decide) (hCommon y hy z hz hyz)
    · exact Nat.lt_of_lt_of_le (by decide) (hCommon z hz x hx hxz.symm)
  have fresh (i : Fin 3) (j : Fin m) : outer i ≠ B j := by
    have cases : ∀ i : Fin 3, i = 0 ∨ i = 1 ∨ i = 2 := by decide
    rcases cases i with h | h | h <;> subst i
    · exact hZB y hy j
    · exact hZB z hz j
    · exact hZB x hx j
  obtain ⟨right, hr⟩ := R.alternatingPath_of_common_counts B outer hB hinj fresh hh
  apply hR (R.containsC9_of_two_paths left right (by decide) (by decide) (by decide) ?_)
  intro i j hi hj
  have hl (i : Fin 6) (hi : i.val < 5) : left.vertex i = x ∨ left.vertex i ∈ F := by
    induction i using Fin.lastCases
    · exact False.elim ((by decide : ¬ (Fin.last 5).val < 5) hi)
    · simpa only [left, Graph.SimplePath.snoc, Fin.lastCases_castSucc] using memP _
  have ox : outer (Fin.last 2) = x := rfl
  have rx : right.vertex (Fin.last 4) = x := right.last.trans ox
  have notX (he : right.vertex j = x) : False := by
    have e := congrArg Fin.val (right.injective (he.trans rx.symm))
    change j.val = 4 at e
    change j.val < 4 at hj
    omega
  intro e
  rcases hl i hi with hx' | hf
  · exact notX (e.symm.trans hx')
  · rcases hr j with ⟨k,hk⟩ | ⟨k,hk⟩
    · have cases : ∀ i : Fin 3, i = 0 ∨ i = 1 ∨ i = 2 := by decide
      rcases cases k with h | h | h <;> subst k
      · exact hZF y hy _ hf (e.trans hk).symm
      · exact hZF z hz _ hf (e.trans hk).symm
      · exact hZF x hx _ hf (e.trans hk).symm
    · exact hFB _ hf k (e.trans hk)

/-- Deleting at most one vertex bounds the number of red attachments
from the residual stable to the join formed by the two triples. -/
theorem Stable14Core.common_triple_sparse_red {colour : EdgeColouring 33}
    (S : Stable14Core colour) (hsym : ∀ u v, colour u v = colour v u)
    (havoid : ¬ MonochromaticC9 colour) (red : Fin 3)
    (U : Fin 3 → Fin 6) (hU : Function.Injective U)
    (H Z : List (Fin 33)) (hH : H.Nodup) (hZ : Z.Nodup)
    (hHsize : 3 ≤ H.length) (hZsize : 11 ≤ Z.length)
    (outside : ∀ v ∈ H ++ Z, (∀ i, S.left i ≠ v) ∧ (∀ j, S.right j ≠ v))
    (disjoint : ∀ h ∈ H, ∀ z ∈ Z, h ≠ z)
    (redH : ∀ h ∈ H, ∀ k ∈ H, h ≠ k → (colourGraph colour hsym red).Adj h k)
    (redU : ∀ h ∈ H, ∀ i, (colourGraph colour hsym red).Adj h (S.left (U i)))
    (redZ : ∀ x ∈ Z, ∀ y ∈ Z, x ≠ y →
      4 ≤ (colourGraph colour hsym red).commonNeighbourCountOn S.right x y) :
    let R := colourGraph colour hsym red
    let F := H ++ (List.finRange 3).map (S.left ∘ U)
    ∃ Z₀ : List (Fin 33), Z₀ ⊆ Z ∧ Z₀.Nodup ∧ 10 ≤ Z₀.length ∧
      (∀ x ∈ Z₀, ∀ y ∈ Z₀, ¬ R.Adj x y) ∧
      (∀ x ∈ Z₀, ∀ a ∈ F, ∀ b ∈ F, R.Adj x a → R.Adj x b → a = b) := by
  classical
  dsimp
  let R := colourGraph colour hsym red
  let T := (List.finRange 3).map (S.left ∘ U)
  let F := H ++ T
  have hnR : ¬ R.ContainsC9 := fun h => havoid ((monochromatic_iff_colour_graph colour hsym).mpr ⟨red,h⟩)
  have freshZ (z) (hz : z ∈ Z) (j : Fin S.rightSize) : z ≠ S.right j :=
    ((outside z (List.mem_append_right H hz)).2 j).symm
  have freshH (h) (hh : h ∈ H) (i : Fin 6) : h ≠ S.left i :=
    ((outside h (List.mem_append_left Z hh)).1 i).symm
  have hT : T.Nodup := List.pairwise_map.mpr ((List.nodup_finRange 3).imp
    (fun h he => h (hU (S.left_injective he))))
  have pathF := R.three_edge_path_of_join H T hH hHsize (by simp [T]) hT
    (by
      intro h hh t ht
      obtain ⟨j, _, rfl⟩ := List.mem_map.mp ht
      exact freshH h hh (U j)) redH (by
        intro h hh t ht
        obtain ⟨j, _, rfl⟩ := List.mem_map.mp ht
        exact redU h hh j)
  have conflict (x) (hx : x ∈ Z) (y) (hy : y ∈ Z) (hne : x ≠ y)
      (a) (ha : a ∈ F) (b) (hb : b ∈ F) (hab : a ≠ b)
      (haX : R.Adj x a) (hbY : R.Adj y b) : False :=
    R.no_distinct_attachments_to_join hnR S.right S.right_injective Z F hZ (by omega)
      (by
        intro z hz f hf
        rcases List.mem_append.mp hf with hf | hf
        · exact (disjoint f hf z hz).symm
        · obtain ⟨i, _, rfl⟩ := List.mem_map.mp hf
          exact ((outside z (List.mem_append_right H hz)).1 (U i)).symm)
      freshZ
      (by
        intro f hf j
        rcases List.mem_append.mp hf with hf | hf
        · exact ((outside f (List.mem_append_left Z hf)).2 j).symm
        · obtain ⟨i, _, rfl⟩ := List.mem_map.mp hf
          exact S.disjoint (U i) j)
      (fun x hx y hy he => Nat.le_trans (by decide : 2 ≤ 4) (redZ x hx y hy he)) (fun a ha b hb h => pathF a b ha hb h)
      x y hx hy hne a b ha hb hab haX hbY
  have independent := R.independent_of_list_common_counts hnR S.right S.right_injective Z hZ freshZ (by omega) redZ
  by_cases h : ∃ x ∈ Z, ∃ a ∈ F, ∃ b ∈ F, a ≠ b ∧ R.Adj x a ∧ R.Adj x b
  · obtain ⟨x, hx, a, ha, b, hb, hab, hxa, hxb⟩ := h
    let Z₀ := Z.erase x
    have sub : Z₀ ⊆ Z := fun z hz => ((hZ.mem_erase_iff).mp hz).2
    refine ⟨Z₀, sub, hZ.erase _, by simp [Z₀,hx]; omega,
      fun u hu v hv => independent u (sub hu) v (sub hv), ?_⟩
    intro y hy u hu v hv he _
    have hne : x ≠ y := (((hZ.mem_erase_iff).mp hy).1).symm
    have none (z : Fin 33) (hz : z ∈ F) : ¬ R.Adj y z := by
      intro e
      by_cases eq : a = z
      · exact conflict x hx y (sub hy) hne b hb z hz (fun e => hab (eq.trans e.symm)) hxb e
      · exact conflict x hx y (sub hy) hne a ha z hz eq hxa e
    exact False.elim (none u hu he)
  · exact ⟨Z, fun _ hz => hz, hZ, by omega, independent, fun x hx a ha b hb hxa hxb =>
      Classical.byContradiction fun he => h ⟨x,hx,a,ha,b,hb,he,hxa,hxb⟩⟩

/-- A length-eight alternating path can use two smaller endpoint
intersections if their representatives are chosen first. -/
private theorem Graph.eight_path_of_end_counts (G : Graph n)
    (B : Fin m → Fin n) (hB : Function.Injective B) (outer : Fin 5 → Fin n)
    (houter : Function.Injective outer) (fresh : ∀ i j, outer i ≠ B j)
    (c₀ : 2 ≤ G.commonNeighbourCountOn B (outer 0) (outer 1))
    (c₁ : 4 ≤ G.commonNeighbourCountOn B (outer 1) (outer 2))
    (c₂ : 4 ≤ G.commonNeighbourCountOn B (outer 2) (outer 3))
    (c₃ : 2 ≤ G.commonNeighbourCountOn B (outer 3) (outer 4)) :
    Nonempty (G.SimplePath 8 (outer 0) (outer 4)) := by
  obtain ⟨i, hi, hi', _⟩ := G.exists_commonNeighbourOn_avoiding B (outer 0) (outer 1) [] (by simp; omega)
  obtain ⟨l, hl, hl', hlx⟩ := G.exists_commonNeighbourOn_avoiding B (outer 3) (outer 4) [i] (by simp; omega)
  obtain ⟨j, hj, hj', hjx⟩ := G.exists_commonNeighbourOn_avoiding B (outer 1) (outer 2) [i,l] (by simp; omega)
  obtain ⟨k, hk, hk', hkx⟩ := G.exists_commonNeighbourOn_avoiding B (outer 2) (outer 3) [i,l,j] (by simp; omega)
  have nd : [i,j,k,l].Nodup := by
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
      List.nodup_nil, and_true, not_false_eq_true] at hjx hkx hlx ⊢
    exact ⟨⟨Ne.symm hjx.1, Ne.symm hkx.1, Ne.symm hlx⟩, ⟨Ne.symm hkx.2.2, hjx.2⟩, hkx.2.1⟩
  let labels : Fin 4 → Fin m := inList [i,j,k,l]
  have inj : Function.Injective labels := inList_injective _ nd
  have all : ∀ t : Fin 4, t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 := by decide
  refine ⟨G.alternatingPath outer (B ∘ labels) houter (hB.comp inj) (fun u v => fresh u (labels v)) ?_ ?_⟩
  · intro t
    rcases all t with e | e | e | e <;> subst t
    · exact hi
    · exact hj
    · exact hk
    · exact hl
  · intro t
    rcases all t with e | e | e | e <;> subst t
    · exact G.symmetric hi'
    · exact G.symmetric hj'
    · exact G.symmetric hk'
    · exact G.symmetric hl'

/-- A red clique with many red neighbours on the eight-side at both
endpoints is incompatible with three vertices having at least seven
red neighbours on that side. -/
private theorem Graph.no_dense_pair_over_eight_side {R : Graph n} (hR : ¬ R.ContainsC9)
    (B : Fin m → Fin n) (hB : Function.Injective B) (m8 : m = 8)
    (Z : List (Fin n)) (hZ : Z.Nodup) (hZsize : 3 ≤ Z.length)
    (zenough : ∀ z ∈ Z, 7 ≤ R.neighbourCountOn B z)
    (zFresh : ∀ z ∈ Z, ∀ i, z ≠ B i)
    (u v : Fin n) (hu : u ∉ Z) (hv : v ∉ Z)
    (uFresh : ∀ i, u ≠ B i) (vFresh : ∀ i, v ≠ B i)
    (delenU : 3 ≤ R.neighbourCountOn B u) (delenV : 3 ≤ R.neighbourCountOn B v) :
    ¬ R.Adj u v := by
  intro edge
  have huvn : u ≠ v := fun e => R.loopless v (e ▸ edge)
  obtain ⟨x, hx, _⟩ := find_outside (used := []) hZ (by simp; omega)
  obtain ⟨y, hy, hy'⟩ := find_outside (used := [x]) hZ (by simp; omega)
  obtain ⟨z, hz, hz'⟩ := find_outside (used := [x,y]) hZ (by simp; omega)
  have hxy : x ≠ y := fun e => hy' (by simp [e])
  have hxz : x ≠ z := fun e => hz' (by simp [e])
  have hyz : y ≠ z := fun e => hz' (by simp [e])
  have distinct {a x} (ha : a ∉ Z) (hx : x ∈ Z) : a ≠ x := fun e => ha (e.symm ▸ hx)
  let outer : Fin 5 → Fin n := inList [u,x,y,z,v]
  have inject : Function.Injective outer := inList_injective _ (by
    simp [huvn, hxy, hxz, hyz, distinct hu hx, distinct hu hy, distinct hu hz,
      (distinct hv hx).symm, (distinct hv hy).symm, (distinct hv hz).symm])
  have fresh (i : Fin 5) (j : Fin m) : outer i ≠ B j := by
    have all : ∀ t : Fin 5, t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4 := by decide
    rcases all i with e | e | e | e | e <;> subst i
    · exact uFresh j
    · exact zFresh x hx j
    · exact zFresh y hy j
    · exact zFresh z hz j
    · exact vFresh j
  have c₀ : 2 ≤ R.commonNeighbourCountOn B u x := by
    have := zenough x hx
    have := R.commonNeighbourCountOn_lower B u x
    omega
  have c₁ : 4 ≤ R.commonNeighbourCountOn B x y := by
    have := zenough x hx
    have := zenough y hy
    have := R.commonNeighbourCountOn_lower B x y
    omega
  have c₂ : 4 ≤ R.commonNeighbourCountOn B y z := by
    have := zenough y hy
    have := zenough z hz
    have := R.commonNeighbourCountOn_lower B y z
    omega
  have c₃ : 2 ≤ R.commonNeighbourCountOn B z v := by
    have := zenough z hz
    have := R.commonNeighbourCountOn_lower B z v
    omega
  obtain ⟨path⟩ := R.eight_path_of_end_counts B hB outer inject fresh c₀ c₁ c₂ c₃
  exact hR (R.containsC9_of_eight_path path (R.symmetric edge))

private theorem Graph.six_paths_of_augmented_eight_side {G : Graph n}
    (A : Fin 6 → Fin n) (B : Fin m → Fin n) (m8 : m = 8)
    (hA : Function.Injective A) (hB : Function.Injective B)
    (L : List (Fin n)) (hL : L.Nodup) (hAl : ∀ i, A i ∈ L)
    (fresh : ∀ x ∈ L, ∀ j, x ≠ B j)
    (degreeA : ∀ i, 7 ≤ G.neighbourCountOn B (A i))
    (degreeL : ∀ x ∈ L, 5 ≤ G.neighbourCountOn B x)
    (u v : Fin L.length) (hne : u ≠ v) :
    ∃ path : G.SimplePath 6 (inList L u) (inList L v),
      ∀ k, (∃ i, path.vertex k = inList L i) ∨ ∃ j, path.vertex k = B j := by
  let x := inList L u
  let y := inList L v
  let core := (List.finRange 6).map A
  have len : core.length = 6 := by simp [core]
  have nd : core.Nodup := List.pairwise_map.mpr ((List.nodup_finRange 6).imp
    (fun h he => h (hA he)))
  obtain ⟨a, ha, ha'⟩ := find_outside (used := [x,y]) nd (by simp [len])
  obtain ⟨b, hb, hb'⟩ := find_outside (used := [a,x,y]) nd (by simp [len])
  obtain ⟨i, _, rfl⟩ := List.mem_map.mp ha
  obtain ⟨j, _, rfl⟩ := List.mem_map.mp hb
  have xne : x ≠ y := fun e => hne (inList_injective L hL e)
  have ainl : A i ∈ L := hAl i
  have binl : A j ∈ L := hAl j
  let outer : Fin 4 → Fin n := inList [x,A i,A j,y]
  have inj : Function.Injective outer := inList_injective _ (by
    have xa : x ≠ A i := fun e => ha' (by simp [e])
    have xb : x ≠ A j := fun e => hb' (by simp [e])
    have ab : A i ≠ A j := fun e => hb' (by simp [e])
    have ay : A i ≠ y := fun e => ha' (by simp [e])
    have by' : A j ≠ y := fun e => hb' (by simp [e])
    simp [xa, xb, ab, ay, by', xne])
  have belong (k : Fin 4) : outer k ∈ L := by
    have cases : ∀ k : Fin 4, k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by decide
    rcases cases k with e | e | e | e <;> subst k
    · exact inList_mem L u
    · exact ainl
    · exact binl
    · exact inList_mem L v
  have counts (k : Fin 3) : k.val < G.commonNeighbourCountOn B (outer k.castSucc) (outer k.succ) := by
    have cases : ∀ k : Fin 3, k = 0 ∨ k = 1 ∨ k = 2 := by decide
    have ca := degreeA i
    have cb := degreeA j
    have cx := degreeL x (inList_mem L u)
    have cy := degreeL y (inList_mem L v)
    rcases cases k with e | e | e <;> subst k
    · change 0 < G.commonNeighbourCountOn B x (A i)
      have := G.commonNeighbourCountOn_lower B x (A i)
      omega
    · change 1 < G.commonNeighbourCountOn B (A i) (A j)
      have := G.commonNeighbourCountOn_lower B (A i) (A j)
      omega
    · change 2 < G.commonNeighbourCountOn B (A j) y
      have := G.commonNeighbourCountOn_lower B (A j) y
      omega
  obtain ⟨path, mem⟩ := G.alternatingPath_of_common_counts B outer hB inj (fun k j => fresh _ (belong k) j) counts
  refine ⟨path, fun k => ?_⟩
  rcases mem k with ⟨i, hi⟩ | hb
  · obtain ⟨j, hj⟩ := exists_inList_of_mem (belong i)
    exact Or.inl ⟨j, hi.trans hj.symm⟩
  · exact Or.inr hb

theorem Graph.two_neighbours_of_distinct_attachments (G : Graph n)
    (A : Fin m → Fin n) (x : Fin n) (i j : Fin m) (hne : i ≠ j)
    (hi : G.Adj x (A i)) (hj : G.Adj x (A j)) : 2 ≤ G.neighbourCountOn A x := by
  let pair (k : Fin m) := decide (k = i ∨ k = j)
  have hp : [i,j] ⊆ (List.finRange m).filter pair := by
    intro v hv
    have h := (show v = i ∨ v = j by simpa using hv)
    exact List.mem_filter.mpr ⟨List.mem_finRange _, decide_eq_true h⟩
  have big := (show [i,j].Nodup by simp [hne]).length_le_of_subset hp
  rw [← List.countP_eq_length_filter] at big
  have mono := List.countP_mono_left (l := List.finRange m) (p := pair)
    (q := G.neighbourProfile A x) (by
      intro k _ h
      rcases (show k = i ∨ k = j from of_decide_eq_true h) with rfl | rfl
      · simpa [Graph.neighbourProfile] using hi
      · simpa [Graph.neighbourProfile] using hj)
  exact Nat.le_trans (show 2 ≤ _ from big) mono

/-- Finish the common-triple branch when at least three of the vertices
of that profile have two green neighbours on the eight-side. -/
theorem Stable14Core.no_common_triple_augmented {colour : EdgeColouring 33}
    (S : Stable14Core colour) (hsym : ∀ u v, colour u v = colour v u)
    (havoid : ¬ MonochromaticC9 colour) (red : Fin 3)
    (hrb : red ≠ S.blue) (hrg : red ≠ S.green) (hbg : S.blue ≠ S.green)
    (v : Fin 33) (T U : Fin 3 → Fin 6) (hT : Function.Injective T) (hU : Function.Injective U)
    (inT : ∀ i, (colourGraph colour hsym S.blue).Adj v (S.left i) ↔ ∃ j, T j = i)
    (inU : ∀ i, ¬ (colourGraph colour hsym S.blue).Adj v (S.left i) ↔ ∃ j, U j = i)
    (align : ∀ w, ((∀ i, S.left i ≠ w) ∧ (∀ j, S.right j ≠ w)) →
      3 ≤ (colourGraph colour hsym S.blue).neighbourCountOn S.left w →
        ∀ i, (colourGraph colour hsym S.blue).Adj v (S.left i) ↔
          (colourGraph colour hsym S.blue).Adj w (S.left i))
    (low : ∀ w, ((∀ i, S.left i ≠ w) ∧ (∀ j, S.right j ≠ w)) →
      (colourGraph colour hsym S.blue).neighbourCountOn S.left w = 2 →
        ∀ i, (colourGraph colour hsym S.blue).Adj w (S.left i) →
          (colourGraph colour hsym S.blue).Adj v (S.left i))
    (H H₀ Z₀ : List (Fin 33)) (hH : H.Nodup) (hH₀ : H₀.Nodup) (subH : H₀ ⊆ H)
    (hlarge : 3 ≤ H.length) (boundH₀ : 2 ≤ H₀.length) (nodupZ₀ : Z₀.Nodup) (z₀Size : 9 ≤ Z₀.length)
    (hout : ∀ u ∈ H, (∀ i, S.left i ≠ u) ∧ (∀ j, S.right j ≠ u))
    (zout : ∀ u ∈ Z₀, (∀ i, S.left i ≠ u) ∧ (∀ j, S.right j ≠ u))
    (highH : ∀ u ∈ H, 3 ≤ (colourGraph colour hsym S.blue).neighbourCountOn S.left u)
    (disjoint : ∀ u ∈ H, ∀ z ∈ Z₀, u ≠ z)
    (indepZ₀ : ∀ u ∈ Z₀, ∀ v ∈ Z₀, ¬ (colourGraph colour hsym red).Adj u v)
    (sparse : let R := colourGraph colour hsym red
      let F := H ++ (List.finRange 3).map (S.left ∘ U)
      ∀ x ∈ Z₀, ∀ a ∈ F, ∀ b ∈ F, R.Adj x a → R.Adj x b → a = b)
    (augPaths : let aug := (List.finRange 6).map S.left ++ H₀
      let G := colourGraph colour hsym S.green
      ∀ i j, i ≠ j → ∃ path : G.SimplePath 6 (inList aug i) (inList aug j),
        ∀ k, (∃ u, path.vertex k = inList aug u) ∨ ∃ v, path.vertex k = S.right v) : False := by
  classical
  let R := colourGraph colour hsym red
  let B := colourGraph colour hsym S.blue
  let G := colourGraph colour hsym S.green
  let F := H ++ (List.finRange 3).map (S.left ∘ U)
  have avoid (c : Fin 3) : ¬ (colourGraph colour hsym c).ContainsC9 :=
    fun h => havoid ((monochromatic_iff_colour_graph colour hsym).mpr ⟨c,h⟩)
  let left := (List.finRange 6).map S.left
  let aug := left ++ H₀
  have leftMem (i : Fin 6) : S.left i ∈ aug :=
    List.mem_append_left H₀ (List.mem_map.mpr ⟨i,List.mem_finRange i,rfl⟩)
  let A := S.left ∘ U
  have au (i : Fin 3) : A i ∈ F := List.mem_append_right _ (List.mem_map.mpr ⟨i,List.mem_finRange i,rfl⟩)
  have enough (z : Fin 33) (hz : z ∈ Z₀) : 2 ≤ G.neighbourCountOn (inList aug) z := by
    have zOut := zout z hz
    have add (u v : Fin 33) (mu : u ∈ aug) (mv : v ∈ aug) (ne : u ≠ v)
        (hu : G.Adj z u) (hv : G.Adj z v) : 2 ≤ G.neighbourCountOn (inList aug) z := by
      obtain ⟨i, rfl⟩ := exists_inList_of_mem mu
      obtain ⟨j, rfl⟩ := exists_inList_of_mem mv
      exact G.two_neighbours_of_distinct_attachments (inList aug) z i j
        (fun he => ne (congrArg (inList aug) he)) hu hv
    have fresh (i) : z ≠ A i := (zOut.1 (U i)).symm
    have sum := colour_neighbourCountOn_sum colour hsym A z fresh red S.blue S.green hrb hrg hbg
    change R.neighbourCountOn A z + B.neighbourCountOn A z + G.neighbourCountOn A z = 3 at sum
    have redBound : R.neighbourCountOn A z ≤ 1 :=
      R.neighbourCountOn_le_one A z (fun i j hi hj => hU (S.left_injective (sparse z hz _ (au i) _ (au j) hi hj)))
    have liftU (enough : 2 ≤ G.neighbourCountOn A z) : 2 ≤ G.neighbourCountOn (inList aug) z := by
      obtain ⟨i, hi, _⟩ := G.exists_neighbourOn_avoiding A z [] (by simp; omega)
      obtain ⟨j, hj, hji⟩ := G.exists_neighbourOn_avoiding A z [i] (by simp; omega)
      exact add _ _ (leftMem (U i)) (leftMem (U j))
        (fun e => hji (by simp [hU (S.left_injective e)])) hi hj
    by_cases blue0 : B.neighbourCountOn S.left z = 0
    · have none := (B.neighbourCountOn_eq_zero S.left z).mp blue0
      have zero := (B.neighbourCountOn_eq_zero A z).mpr (fun i => none (U i))
      exact liftU (by omega)
    have noBlueH (h) (hh : h ∈ H) : ¬ B.Adj z h := by
      obtain ⟨w, hw, hw'⟩ := find_outside (used := [h,z]) hH (by simp; omega)
      have touch (u) (hu : u ∈ H) (i : Fin 3) : B.Adj u (S.left (T i)) :=
        (align u (hout u hu) (highH u hu) (T i)).mp ((inT _).mpr ⟨i,rfl⟩)
      exact S.no_blue_edge_of_common_triple hsym havoid T hT z h w
        (disjoint h hh z hz).symm (fun e => hw' (by simp [e])) (fun e => hw' (by simp [e]))
        (fun i => (zOut.1 i).symm) (fun i => ((hout h hh).1 i).symm) (fun i => ((hout w hw).1 i).symm)
        (by change 1 ≤ B.neighbourCountOn S.left z; omega) (touch h hh) (touch w hw)
    have blueBound : B.neighbourCountOn A z ≤ 1 := by
      apply B.neighbourCountOn_le_one
      intro i j hi hj
      by_cases h : i = j
      · exact h
      have atLeast := B.two_neighbours_of_distinct_attachments S.left z (U i) (U j)
        (fun e => h (hU e)) hi hj
      by_cases high : 3 ≤ B.neighbourCountOn S.left z
      · exact False.elim (((inU (U i)).mpr ⟨i,rfl⟩) ((align z zOut high (U i)).mpr hi))
      · exact False.elim (((inU (U i)).mpr ⟨i,rfl⟩) (low z zOut (by
          change B.neighbourCountOn S.left z = 2; omega) (U i) hi))
    by_cases allGreen : ∀ h ∈ H₀, G.Adj z h
    · have hnd : H₀.Nodup := hH₀
      obtain ⟨u, hu, _⟩ := find_outside (used := []) hnd (by simp; omega)
      obtain ⟨w, hw, notEq⟩ := find_outside (used := [u]) hnd (by simp; omega)
      exact add u w (List.mem_append_right _ hu) (List.mem_append_right _ hw)
        (fun e => notEq (by simp [e])) (allGreen u hu) (allGreen w hw)
    · obtain ⟨h, hh, noGreen⟩ : ∃ h ∈ H₀, ¬ G.Adj z h := by
        apply Classical.byContradiction
        intro no
        apply allGreen
        exact fun h hh => Classical.byContradiction (fun edge => no ⟨h,hh,edge⟩)
      have hHmem := subH hh
      have edge := adj_blue_of_no_red_green hrb.symm hbg hrg (disjoint h hHmem z hz).symm
        (noBlueH h hHmem) noGreen
      have redNone (i : Fin 3) : ¬ R.Adj z (A i) := fun e =>
        (hout h hHmem).1 (U i) ((sparse z hz _ (au i) _ (List.mem_append_left _ hHmem) e edge))
      have hr := (R.neighbourCountOn_eq_zero A z).mpr redNone
      exact liftU (by omega)
  have noGreen (u) (hu : u ∈ Z₀) (v) (hv : v ∈ Z₀) : ¬ G.Adj u v :=
    G.no_edge_of_two_external_vertices (avoid S.green) (inList aug) S.right
      augPaths
      u v
      (by
        intro i
        rcases List.mem_append.mp (inList_mem aug i) with h | h
        · obtain ⟨j,_,he⟩ := List.mem_map.mp h
          exact he ▸ (zout u hu).1 j
        · exact disjoint _ (subH h) _ hu)
      ((zout u hu).2)
      (by
        intro i
        rcases List.mem_append.mp (inList_mem aug i) with h | h
        · obtain ⟨j,_,he⟩ := List.mem_map.mp h
          exact he ▸ (zout v hv).1 j
        · exact disjoint _ (subH h) _ hv)
      ((zout v hv).2) (Nat.le_trans (by decide : 1 ≤ 2) (enough u hu)) (enough v hv)
  exact (avoid S.blue) (B.containsC9_of_clique_list Z₀ nodupZ₀ (by omega)
    (fun u hu w hw ne => adj_blue_of_no_red_green hrb hrg hbg ne (indepZ₀ u hu w hw) (noGreen u hu w hw)))

theorem Stable14Core.common_triple_large_contradiction {colour : EdgeColouring 33}
    (S : Stable14Core colour) (hsym : ∀ u v, colour u v = colour v u) (shape : S.HasCutShape hsym)
    (size : S.rightSize = 8) (havoid : ¬ MonochromaticC9 colour) (red : Fin 3)
    (hrb : red ≠ S.blue) (hrg : red ≠ S.green) (hbg : S.blue ≠ S.green)
    (v : Fin 33) (degree : (colourGraph colour hsym S.blue).neighbourCountOn S.left v = 3)
    (align : ∀ w, ((∀ i, S.left i ≠ w) ∧ (∀ j, S.right j ≠ w)) →
      3 ≤ (colourGraph colour hsym S.blue).neighbourCountOn S.left w →
        ∀ i, (colourGraph colour hsym S.blue).Adj v (S.left i) ↔
          (colourGraph colour hsym S.blue).Adj w (S.left i))
    (low : ∀ w, ((∀ i, S.left i ≠ w) ∧ (∀ j, S.right j ≠ w)) →
      (colourGraph colour hsym S.blue).neighbourCountOn S.left w = 2 →
        ∀ i, (colourGraph colour hsym S.blue).Adj w (S.left i) →
          (colourGraph colour hsym S.blue).Adj v (S.left i))
    (outer : List (Fin 33)) (outerSize : 19 ≤ outer.length) (outerNodup : outer.Nodup)
    (outside : ∀ w ∈ outer, (∀ i, S.left i ≠ w) ∧ (∀ j, S.right j ≠ w))
    (hlarge : 3 ≤ (outer.filter fun w => decide (
      3 ≤ (colourGraph colour hsym S.blue).neighbourCountOn S.left w ∧
      2 ≤ (colourGraph colour hsym S.green).neighbourCountOn S.right w)).length) : False := by
  classical
  let R := colourGraph colour hsym red
  let B := colourGraph colour hsym S.blue
  let G := colourGraph colour hsym S.green
  let H := outer.filter fun w => decide (3 ≤ B.neighbourCountOn S.left w ∧
    2 ≤ G.neighbourCountOn S.right w)
  let Z := outer.filter fun w => decide (G.neighbourCountOn S.right w = 0)
  change 3 ≤ H.length at hlarge
  have zSize : 11 ≤ Z.length := S.common_triple_many_without_green hsym shape havoid red hrb hrg hbg
    v degree align low outer outerSize outerNodup outside hlarge
  have hH : H.Nodup := outerNodup.filter _
  have hZ : Z.Nodup := outerNodup.filter _
  have memH (u : Fin 33) : u ∈ H ↔ u ∈ outer ∧
      3 ≤ B.neighbourCountOn S.left u ∧ 2 ≤ G.neighbourCountOn S.right u := by simp [H]
  have memZ (u : Fin 33) : u ∈ Z ↔ u ∈ outer ∧ G.neighbourCountOn S.right u = 0 := by simp [Z]
  have hout {u} (hu : u ∈ H) := outside u (List.mem_filter.mp hu).1
  have zout {u} (hu : u ∈ Z) := outside u (List.mem_filter.mp hu).1
  have disjoint (u) (hu : u ∈ H) (z) (hz : z ∈ Z) : u ≠ z := by
    intro e
    subst z
    have h₂ := ((memH u).mp hu).2.2
    have h₀ := ((memZ u).mp hz).2
    omega
  have avoid (c : Fin 3) : ¬ (colourGraph colour hsym c).ContainsC9 :=
    fun h => havoid ((monochromatic_iff_colour_graph colour hsym).mpr ⟨c,h⟩)
  obtain ⟨T,U,hT,hU,disj,inT,inU⟩ := B.split_neighbourhood_three S.left v degree
  have hdegB (u : Fin 33) (hu : u ∈ outer) : B.neighbourCountOn S.right u ≤ 1 := by
    apply B.neighbourCountOn_le_one
    intro i j ei ej
    by_cases he : i = j
    · exact he
    · exfalso
      obtain ⟨p,hp⟩ := B.clique_paths S.right S.right_injective
        (fun i j h => ⟨fun e => h (S.right_injective e), S.right_clique i j h⟩)
        i j he (by decide : 0 < 7) (by omega)
      exact (avoid S.blue) (B.containsC9_of_seven_path p u (fun k => by
        obtain ⟨j, hj⟩ := hp k
        exact hj ▸ (outside u hu).2 j) ei (B.symmetric ej))
  have hcolSum (u : Fin 33) (hu : u ∈ outer) :
      R.neighbourCountOn S.right u + B.neighbourCountOn S.right u + G.neighbourCountOn S.right u = 8 := by
    have h := colour_neighbourCountOn_sum colour hsym S.right u (fun j => ((outside u hu).2 j).symm)
      red S.blue S.green hrb hrg hbg
    exact h.trans size
  have redZ (z) (hz : z ∈ Z) : 7 ≤ R.neighbourCountOn S.right z := by
    have h := (memZ z).mp hz
    have bound := hdegB z h.1
    have sum := hcolSum z h.1
    omega
  have redZPair (x) (hx : x ∈ Z) (y) (hy : y ∈ Z) (_ : x ≠ y) :
      4 ≤ R.commonNeighbourCountOn S.right x y := by
    have := R.commonNeighbourCountOn_lower S.right x y
    have := redZ x hx
    have := redZ y hy
    omega
  obtain ⟨edgesToU, edgesInH⟩ := S.red_clique_of_common_triple hsym shape havoid red hrb hrg hbg T U
    hT disj v inT align H [] hH hlarge (fun u hu => hout (by simpa using hu))
    (fun u hu => ((memH u).mp (by simpa using hu)).2.1)
    (fun u hu => ((memH u).mp hu).2.2) (by simp)
  have cliqueH (u) (hu : u ∈ H) (v) (hv : v ∈ H) (hne : u ≠ v) : R.Adj u v :=
    edgesInH u hu v (by simpa using hv) hne
  let F := H ++ (List.finRange 3).map (S.left ∘ U)
  obtain ⟨Z₀, subZ, nodupZ₀, z₀Size, indepZ₀, sparse⟩ := S.common_triple_sparse_red hsym havoid
    red U hU H Z hH hZ hlarge zSize (by
      intro z hz
      exact (List.mem_append.mp hz).elim hout zout) disjoint cliqueH
    (fun u hu i => edgesToU u (by simpa using hu) i) redZPair
  let H₀ := H.filter fun h => decide (R.neighbourCountOn S.right h ≤ 2)
  let bigH := H.filter fun h => decide (3 ≤ R.neighbourCountOn S.right h)
  have boundH : bigH.length ≤ 1 := by
    apply Classical.byContradiction
    intro hn
    have hbig : bigH.Nodup := hH.filter _
    obtain ⟨a, ha, _⟩ := find_outside (used := []) hbig (by simp; omega)
    obtain ⟨b, hb, hn⟩ := find_outside (used := [a]) hbig (by simp; omega)
    have neq : a ≠ b := fun e => hn (by simp [e])
    have ha' := List.mem_filter.mp ha
    have hb' := List.mem_filter.mp hb
    exact R.no_dense_pair_over_eight_side (avoid red) S.right S.right_injective size
      Z hZ (by omega) redZ (fun z hz j => ((zout hz).2 j).symm) a b
      (fun h => disjoint a ha'.1 a h rfl) (fun h => disjoint b hb'.1 b h rfl)
      (fun j => ((hout ha'.1).2 j).symm) (fun j => ((hout hb'.1).2 j).symm)
      (of_decide_eq_true ha'.2) (of_decide_eq_true hb'.2) (cliqueH a ha'.1 b hb'.1 neq)
  have boundH₀ : 2 ≤ H₀.length := by
    have sum := List.length_eq_countP_add_countP
      (fun h => decide (R.neighbourCountOn S.right h ≤ 2)) (l := H)
    have p : (fun h : Fin 33 => decide (¬ decide (R.neighbourCountOn S.right h ≤ 2) = true)) =
        fun h => decide (3 ≤ R.neighbourCountOn S.right h) := by
      funext h
      apply Bool.eq_iff_iff.mpr
      simp only [decide_eq_true_eq]
      omega
    simp only [List.countP_eq_length_filter, p] at sum
    change H.length = H₀.length + bigH.length at sum
    omega
  let left := (List.finRange 6).map S.left
  let aug := left ++ H₀
  have leftMem (i : Fin 6) : S.left i ∈ aug :=
    List.mem_append_left H₀ (List.mem_map.mpr ⟨i,List.mem_finRange i,rfl⟩)
  have augNodup : aug.Nodup := List.nodup_append.mpr ⟨List.pairwise_map.mpr
    ((List.nodup_finRange 6).imp (fun h e => h (S.left_injective e))), hH.filter _, by
      intro a ha h hh e
      obtain ⟨i, _, rfl⟩ := List.mem_map.mp ha
      exact (hout (List.mem_filter.mp hh).1).1 i e⟩
  have augFresh (x) (hx : x ∈ aug) (j : Fin S.rightSize) : x ≠ S.right j := by
    rcases List.mem_append.mp hx with ha | hh
    · obtain ⟨i,_,rfl⟩ := List.mem_map.mp ha
      exact S.disjoint i j
    · exact ((hout (List.mem_filter.mp hh).1).2 j).symm
  have augDegree (x) (hx : x ∈ aug) : 5 ≤ G.neighbourCountOn S.right x := by
    rcases List.mem_append.mp hx with ha | hh
    · obtain ⟨i,_,rfl⟩ := List.mem_map.mp ha
      exact Nat.le_trans (by decide : 5 ≤ 7) (S.green_left_degree hsym shape size i)
    · have facts := List.mem_filter.mp hh
      have red := of_decide_eq_true facts.2
      have out := ((memH x).mp facts.1).1
      have blue := hdegB x out
      have sum := hcolSum x out
      omega
  exact S.no_common_triple_augmented hsym havoid red hrb hrg hbg v T U hT hU inT inU align low
    H H₀ Z₀ hH (hH.filter _) (fun _ h => (List.mem_filter.mp h).1) hlarge boundH₀ nodupZ₀
    (by omega) (fun _ h => hout h) (fun _ h => zout (subZ h))
    (fun u hu => ((memH u).mp hu).2.1) (fun u hu z hz => disjoint u hu z (subZ hz)) indepZ₀ sparse
    (G.six_paths_of_augmented_eight_side S.left S.right size S.left_injective S.right_injective
      aug augNodup leftMem augFresh (S.green_left_degree hsym shape size) augDegree)

#print axioms stable14_core_in_colouring
#print axioms Graph.clique6_high_degree_exception
#print axioms Graph.clique6_common_triple
#print axioms Graph.paths_of_six_eight_star
#print axioms Stable14Core.no_green_on_one_side
#print axioms Stable14Core.no_green_edge_same_side
#print axioms Stable14Core.exterior_or_common_triple
#print axioms Stable14Core.exterior_or_common_triple_profiles
#print axioms Stable14Core.common_triple_many_without_green
#print axioms Stable14Core.common_triple_sparse_red
#print axioms Stable14Core.common_triple_large_contradiction
#print axioms Stable14Core.partition_eligible
#print axioms Stable14ExteriorGroups.right_independent
#print axioms Stable14ExteriorGroups.no_cross_red_of_two_witnesses
#print axioms Stable14ExteriorGroups.small_left_is_four_clique

end RamseyC9
