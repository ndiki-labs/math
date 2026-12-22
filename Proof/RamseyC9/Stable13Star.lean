module
import all RamseyC9.Stable15
import all RamseyC9.Stable13Reduction
import all RamseyC9.CliqueAttachments

namespace RamseyC9

/-- Join disjoint paths of lengths three and four with two cross edges. -/
theorem Graph.containsC9_of_cross_paths {G : Graph n}
    {a a' b b' : Fin n} (left : G.SimplePath 3 a a') (right : G.SimplePath 4 b' b)
    (hdisj : ∀ i j, left.vertex i ≠ right.vertex j)
    (ab : G.Adj a b) (a'b' : G.Adj a' b') : G.ContainsC9 := by
  let l := left.snoc b' (fun i => by rw [← right.first]; exact hdisj i _) a'b'
  let r := right.snoc a (fun j => by rw [← left.first]; exact (hdisj _ j).symm) (G.symmetric ab)
  apply G.containsC9_of_two_paths l r (by decide) (by decide) (by decide)
  intro i j hi hj
  induction i using Fin.lastCases with
  | last => exact False.elim ((by decide : ¬ (Fin.last 4).val < 4) hi)
  | cast i =>
    induction j using Fin.lastCases with
    | last => exact False.elim ((by decide : ¬ (Fin.last 5).val < 5) hj)
    | cast j => simpa only [l, r, Graph.SimplePath.snoc, Fin.lastCases_castSucc] using hdisj i j

/-- Disjoint edges between two cliques close paths of lengths three and
four into a 9-cycle. This is the restriction on cross edges in `answer-6`. -/
theorem Graph.incident_cross_edges_of_cliques {G : Graph n} (havoid : ¬ G.ContainsC9)
    (A : Fin a → Fin n) (B : Fin b → Fin n) (ha : 4 ≤ a) (hb : 5 ≤ b)
    (hA : Function.Injective A) (hB : Function.Injective B) (hdisj : ∀ i j, A i ≠ B j)
    (cliqueA : ∀ i j, i ≠ j → G.Adj (A i) (A j))
    (cliqueB : ∀ i j, i ≠ j → G.Adj (B i) (B j))
    (i k j l) (hij : G.Adj (A i) (B j)) (hkl : G.Adj (A k) (B l)) : i = k ∨ j = l := by
  by_cases hik : i = k
  · exact Or.inl hik
  by_cases hjl : j = l
  · exact Or.inr hjl
  exfalso
  obtain ⟨left, hleft⟩ := G.clique_paths A hA cliqueA i k hik (show 0 < 3 by decide) (by omega)
  obtain ⟨right, hright⟩ := G.clique_paths B hB cliqueB l j (fun h => hjl h.symm)
    (show 0 < 4 by decide) (by omega)
  apply havoid
  refine G.containsC9_of_cross_paths left right (fun s t he => ?_) hij hkl
  obtain ⟨v, hv⟩ := hleft s
  obtain ⟨w, hw⟩ := hright t
  exact hdisj v w (hv.symm.trans (he.trans hw))

theorem star_of_incident {edge : Fin a → Fin b → Prop}
    (left : Fin a) (hpair : ∀ i j k l, edge i j → edge k l → i = k ∨ j = l) :
    (∃ p, ∀ i j, edge i j → i = p) ∨ (∃ q, ∀ i j, edge i j → j = q) := by
  classical
  by_cases hex : ∃ p q, edge p q
  · obtain ⟨p, q, hpq⟩ := hex
    by_cases h : ∀ i j, edge i j → i = p
    · exact Or.inl ⟨p, h⟩
    · have hother : ∃ r s, edge r s ∧ r ≠ p := by
        by_cases he : ∃ r s, edge r s ∧ r ≠ p
        · exact he
        · exact False.elim (h fun i j hij => Classical.byContradiction fun hh => he ⟨i, j, hij, hh⟩)
      obtain ⟨r, s, hrs, hrp⟩ := hother
      have hs : s = q := (hpair r s p q hrs hpq).resolve_left hrp
      subst s
      right
      refine ⟨q, fun i j hij => ?_⟩
      by_cases hj : j = q
      · exact hj
      · have hi := (hpair i j p q hij hpq).resolve_right hj
        have hi' := (hpair i j r q hij hrs).resolve_right hj
        exact False.elim (hrp (hi'.symm.trans hi))
  · exact Or.inl ⟨left, fun i j he => False.elim (hex ⟨i, j, he⟩)⟩

/-- A blue cut between cliques of sizes 5 and 8 is a star centred on the
eight-vertex side. This also covers the empty and single-edge cuts. -/
theorem Graph.clique_five_eight_star {G : Graph n} (havoid : ¬ G.ContainsC9)
    (A : Fin 5 → Fin n) (B : Fin 8 → Fin n)
    (hA : Function.Injective A) (hB : Function.Injective B) (hdisj : ∀ i j, A i ≠ B j)
    (cliqueA : ∀ i j, i ≠ j → G.Adj (A i) (A j))
    (cliqueB : ∀ i j, i ≠ j → G.Adj (B i) (B j)) :
    ∃ centre, ∀ i j, G.Adj (A i) (B j) → j = centre := by
  classical
  rcases star_of_incident (0 : Fin 5) (fun i j k l =>
    G.incident_cross_edges_of_cliques havoid A B (by decide) (by decide) hA hB hdisj cliqueA cliqueB i k j l)
      with ⟨left, hleft⟩ | hright
  · by_cases he : ∃ j, G.Adj (A left) (B j)
    · obtain ⟨centre, hc⟩ := he
      refine ⟨centre, fun i j hij => ?_⟩
      rw [hleft i j hij] at hij
      exact G.clique8_attachment_at_most_one havoid B hB cliqueB (A left)
        (fun k => (hdisj left k).symm) j centre hij hc
    · exact ⟨0, fun i j hij => False.elim (he ⟨j, (hleft i j hij) ▸ hij⟩)⟩
  · exact hright

#print axioms Graph.incident_cross_edges_of_cliques
#print axioms Graph.clique_five_eight_star

/-- Relabel a finite list so that the selected indices come first. -/
private theorem selected_prefix (p : Fin n → Bool) :
    ∃ order : Fin n → Fin n, Function.Injective order ∧ Function.Surjective order ∧
      ∀ i, p (order i) = decide (i.val < (List.finRange n).countP p) := by
  let left := (List.finRange n).filter p
  let right := (List.finRange n).filter fun i => !p i
  let joined := left ++ right
  have len : joined.length = n := by
    have h := List.length_eq_countP_add_countP p (l := List.finRange n)
    simpa only [joined, left, right, List.length_append, List.countP_eq_length_filter,
      List.length_finRange, decide_not, Bool.decide_coe] using h.symm
  have hn : joined.Nodup := by
    refine List.nodup_append.mpr
      ⟨List.Pairwise.filter _ (List.nodup_finRange n), List.Pairwise.filter _ (List.nodup_finRange n), ?_⟩
    intro i hi j hj heq
    subst j
    have hp := (List.mem_filter.mp hi).2
    have hnp := (List.mem_filter.mp hj).2
    simp [hp] at hnp
  let order (i : Fin n) := joined[i.val]'(by rw [len]; exact i.isLt)
  refine ⟨order, fun _ _ heq => Fin.ext (hn.eq_of_getElem_eq _ _ heq), ?_, ?_⟩
  · intro i
    have h : i ∈ joined := by
      have hmem := List.mem_finRange i
      cases hp : p i
      · exact List.mem_append_right _ (List.mem_filter.mpr ⟨hmem, by simp [hp]⟩)
      · exact List.mem_append_left _ (List.mem_filter.mpr ⟨hmem, hp⟩)
    obtain ⟨k, hk, hget⟩ := List.mem_iff_getElem.mp h
    exact ⟨⟨k, len ▸ hk⟩, hget⟩
  · intro i
    rw [List.countP_eq_length_filter]
    change p (order i) = decide (i.val < left.length)
    have hiAll : i.val < joined.length := Nat.lt_of_lt_of_eq i.isLt len.symm
    by_cases hi : i.val < left.length
    · rw [decide_eq_true hi]
      change p ((left ++ right)[i.val]'hiAll) = true
      rw [List.getElem_append_left hi]
      exact List.getElem_filter hi
    · rw [decide_eq_false hi]
      change p ((left ++ right)[i.val]'hiAll) = false
      have hb : left.length ≤ i.val := by omega
      have hr : i.val - left.length < right.length := by
        have hlen : left.length + right.length = n := by simpa only [joined, List.length_append] using len
        omega
      rw [List.getElem_append_right hb]
      have hp := List.getElem_filter (p := fun i => !p i) hr
      simpa using hp

private def concatenate (A : Fin a → Fin n) (B : Fin b → Fin n) (i : Fin (a + b)) : Fin n :=
  if h : i.val < a then A ⟨i.val, h⟩ else B ⟨i.val - a, by omega⟩

private theorem concatenate_injective {A : Fin a → Fin n} {B : Fin b → Fin n}
    (hA : Function.Injective A) (hB : Function.Injective B) (hdisj : ∀ i j, A i ≠ B j) :
    Function.Injective (concatenate A B) := by
  intro i j heq
  by_cases hi : i.val < a <;> by_cases hj : j.val < a
  · simp only [concatenate, dite_eq_left hi, dite_eq_left hj] at heq
    exact Fin.ext (congrArg (fun i : Fin a => i.val) (hA heq))
  · simp only [concatenate, dite_eq_left hi, dite_eq_right hj] at heq
    exact False.elim (hdisj _ _ heq)
  · simp only [concatenate, dite_eq_right hi, dite_eq_left hj] at heq
    exact False.elim (hdisj _ _ heq.symm)
  · simp only [concatenate, dite_eq_right hi, dite_eq_right hj] at heq
    have h := congrArg (fun i : Fin b => i.val) (hB heq)
    exact Fin.ext (by change i.val - a = j.val - a at h; omega)

private theorem concatenate_image (A : Fin a → Fin n) (B : Fin b → Fin n) (v : Fin n) :
    (∃ i, concatenate A B i = v) ↔ (∃ j, A j = v) ∨ (∃ j, B j = v) := by
  constructor
  · rintro ⟨i, hi⟩
    by_cases h : i.val < a
    · exact Or.inl ⟨⟨i.val, h⟩, by simpa only [concatenate, dite_eq_left h] using hi⟩
    · exact Or.inr ⟨⟨i.val - a, by omega⟩, by simpa only [concatenate, dite_eq_right h] using hi⟩
  · rintro (⟨j, hj⟩ | ⟨j, hj⟩)
    · exact ⟨Fin.castAdd b j, by
        have h : (Fin.castAdd b j).val < a := j.isLt
        rw [concatenate, dite_eq_left h]
        exact hj⟩
    · exact ⟨Fin.natAdd a j, by
        have h : ¬ (Fin.natAdd a j).val < a := by change ¬ a + j.val < a; omega
        have he : (⟨(Fin.natAdd a j).val - a, by omega⟩ : Fin b) = j :=
          Fin.ext (by change a + j.val - a = j.val; omega)
        simpa only [concatenate, dite_eq_right h, he] using hj⟩

private theorem concatenate_relabel_image (A : Fin a → Fin n) (B : Fin b → Fin n) (v : Fin n)
    (left : Fin a → Fin a) (right : Fin b → Fin b)
    (hl : Function.Surjective left) (hr : Function.Surjective right) :
    (∃ i, concatenate (A ∘ left) (B ∘ right) i = v) ↔
      (∃ i, A i = v) ∨ (∃ j, B j = v) := by
  rw [concatenate_image]
  constructor
  · rintro (⟨i, hi⟩ | ⟨j, hj⟩)
    · exact Or.inl ⟨left i, hi⟩
    · exact Or.inr ⟨right j, hj⟩
  · rintro (⟨i, hi⟩ | ⟨j, hj⟩)
    · obtain ⟨k, rfl⟩ := hl i
      exact Or.inl ⟨k, hi⟩
    · obtain ⟨k, rfl⟩ := hr j
      exact Or.inr ⟨k, hj⟩

/-- The size-5 and size-8 branch in `answer-6` lies in the first six
models, with the model index equal to the degree of the blue star. -/
theorem stable13_model_of_five_eight (colour : EdgeColouring 33)
    (hsym : ∀ u v, colour u v = colour v u) (havoid : ¬ MonochromaticC9 colour)
    (blue green : Fin 3) (A : Fin 5 → Fin 33) (B : Fin 8 → Fin 33)
    (hA : Function.Injective A) (hB : Function.Injective B) (hdisj : ∀ i j, A i ≠ B j)
    (cliqueA : ∀ i j, i ≠ j → colour (A i) (A j) = blue)
    (cliqueB : ∀ i j, i ≠ j → colour (B i) (B j) = blue)
    (hcut : ∀ i j, colour (A i) (B j) = blue ∨ colour (A i) (B j) = green) :
    ∃ M : Stable13Model colour blue green, M.model.val < 6 ∧
      ∀ v, (∃ i, M.vertex i = v) ↔ (∃ i, A i = v) ∨ (∃ j, B j = v) := by
  let G := colourGraph colour hsym blue
  have hno : ¬ G.ContainsC9 := fun hc =>
    havoid ((monochromatic_iff_colour_graph colour hsym).mpr ⟨blue, hc⟩)
  obtain ⟨centre, hcentre⟩ := G.clique_five_eight_star hno A B hA hB hdisj
    (fun i j h => ⟨fun he => h (hA he), cliqueA i j h⟩)
    (fun i j h => ⟨fun he => h (hB he), cliqueB i j h⟩)
  let p (i : Fin 5) := decide (colour (A i) (B centre) = blue)
  let degree := (List.finRange 5).countP p
  have hd : degree ≤ 5 := by simpa only [degree, List.length_finRange] using
    (List.countP_le_length (p := p) (l := List.finRange 5))
  obtain ⟨left, hl, sl, hleft⟩ := selected_prefix p
  let q (i : Fin 8) := decide (i = centre)
  obtain ⟨right, hr, sr, hright⟩ := selected_prefix q
  have checkSingleton : ∀ c : Fin 8, (List.finRange 8).countP (fun i => decide (i = c)) = 1 := by
    decide
  have hsingleton : (List.finRange 8).countP q = 1 := checkSingleton centre
  have hrCentre : right 0 = centre := by
    have he := hright 0
    simp only [hsingleton, Fin.val_zero] at he
    exact of_decide_eq_true (he.trans (by decide))
  let model : Fin 7 := ⟨degree, by omega⟩
  let vertices := concatenate (A ∘ left) (B ∘ right)
  have hL (i : Fin 13) (hi : i.val < 5) : vertices i = A (left ⟨i.val, hi⟩) := dite_eq_left hi
  have hR (i : Fin 13) (hi : ¬ i.val < 5) : vertices i = B (right ⟨i.val - 5, by omega⟩) :=
    dite_eq_right hi
  have hblue (i j : Fin 13) (hij : i.val ≤ j.val)
      (he : stable13PrimaryEdge model i j = true) : colour (vertices i) (vertices j) = blue := by
    have hlt : model.val < 6 := by change degree < 6; omega
    simp only [stable13PrimaryEdge, Nat.min_eq_left hij, Nat.max_eq_right hij, ite_eq_left hlt] at he
    by_cases heq : i.val = j.val
    · simp [heq] at he
    · have hc := of_decide_eq_true (by simpa only [ite_eq_right heq] using he)
      rcases hc with ha | hb | hab
      · rw [hL i (by omega), hL j ha]
        exact cliqueA _ _ (fun h => heq (congrArg (fun j : Fin 5 => j.val) (hl h)))
      · rw [hR i (by omega), hR j (by omega)]
        apply cliqueB
        intro h
        have hm := congrArg (fun u : Fin 8 => u.val) (hr h)
        change i.val - 5 = j.val - 5 at hm
        omega
      · have hdeg : i.val < degree := hab.1
        have hjEq : j.val = 5 := hab.2
        have hi : i.val < 5 := by omega
        have hj : ¬ j.val < 5 := by omega
        rw [hL i hi, hR j hj]
        have hzero : (⟨j.val - 5, by omega⟩ : Fin 8) = 0 := Fin.ext (by
          change j.val - 5 = 0
          omega)
        rw [hzero, hrCentre]
        have h := hleft ⟨i.val, hi⟩
        exact of_decide_eq_true (h.trans (decide_eq_true hdeg))
  have hgreen (i j : Fin 13) (hi : i.val < 5) (hj : 6 ≤ j.val) :
      colour (vertices i) (vertices j) = green := by
    have hj' : ¬ j.val < 5 := by omega
    rw [hL i hi, hR j hj']
    rcases hcut (left ⟨i.val, hi⟩) (right ⟨j.val - 5, by omega⟩) with hc | hc
    · have hs := hcentre _ _ ⟨hdisj _ _, hc⟩
      have h := hr (hs.trans hrCentre.symm)
      have hz := congrArg (fun i : Fin 8 => i.val) h
      change j.val - 5 = 0 at hz
      omega
    · exact hc
  refine ⟨⟨model, vertices, concatenate_injective
    (fun _ _ h => hl (hA h)) (fun _ _ h => hr (hB h)) (fun _ _ => hdisj _ _), ?_, ?_⟩,
    by change degree < 6; omega, ?_⟩
  · intro i j he
    by_cases hij : i.val ≤ j.val
    · exact hblue i j hij he
    · rw [hsym]
      exact hblue j i (by omega) (by
        simpa [stable13PrimaryEdge, Nat.min_comm, Nat.max_comm] using he)
  · intro i j he
    have hlt : model.val < 6 := by change degree < 6; omega
    have hc : (i.val < 5 ∧ 6 ≤ j.val) ∨ (j.val < 5 ∧ 6 ≤ i.val) := by
      simpa [stable13CrossEdge, hlt] using he
    rcases hc with ⟨hi, hj⟩ | ⟨hj, hi⟩
    · exact hgreen i j hi hj
    · exact (hsym _ _).trans (hgreen j i hj hi)
  · exact fun v => concatenate_relabel_image A B v left right sl sr

/-- The size-6 and size-7 branch in `answer-6` is the last model once
the centre on the six-vertex side has six blue neighbours across. -/
theorem stable13_model_of_six_seven (colour : EdgeColouring 33)
    (hsym : ∀ u v, colour u v = colour v u)
    (blue green : Fin 3) (A : Fin 6 → Fin 33) (B : Fin 7 → Fin 33)
    (hA : Function.Injective A) (hB : Function.Injective B) (hdisj : ∀ i j, A i ≠ B j)
    (cliqueA : ∀ i j, i ≠ j → colour (A i) (A j) = blue)
    (cliqueB : ∀ i j, i ≠ j → colour (B i) (B j) = blue)
    (centre : Fin 6) (exception : Fin 7)
    (hcut : ∀ i j, colour (A i) (B j) = if i = centre ∧ j ≠ exception then blue else green) :
    ∃ M : Stable13Model colour blue green, M.model = 6 ∧
      ∀ v, (∃ i, M.vertex i = v) ↔ (∃ i, A i = v) ∨ (∃ j, B j = v) := by
  let p (i : Fin 6) := decide (i = centre)
  let q (i : Fin 7) := decide (i ≠ exception)
  obtain ⟨left, hl, sl, hleft⟩ := selected_prefix p
  obtain ⟨right, hr, sr, hright⟩ := selected_prefix q
  have checkLeft : ∀ c : Fin 6, (List.finRange 6).countP (fun i => decide (i = c)) = 1 := by decide
  have checkRight : ∀ c : Fin 7, (List.finRange 7).countP (fun i => decide (i ≠ c)) = 6 := by decide
  have hleftCount : (List.finRange 6).countP p = 1 := checkLeft centre
  have hrightCount : (List.finRange 7).countP q = 6 := checkRight exception
  have hlCentre : left 0 = centre := by
    have he := hleft 0
    simp only [hleftCount, Fin.val_zero] at he
    exact of_decide_eq_true (he.trans (by decide))
  let vertices := concatenate (A ∘ left) (B ∘ right)
  have hL (i : Fin 13) (hi : i.val < 6) : vertices i = A (left ⟨i.val, hi⟩) := dite_eq_left hi
  have hR (i : Fin 13) (hi : ¬ i.val < 6) : vertices i = B (right ⟨i.val - 6, by omega⟩) :=
    dite_eq_right hi
  have hblue (i j : Fin 13) (hij : i.val ≤ j.val)
      (he : stable13PrimaryEdge 6 i j = true) : colour (vertices i) (vertices j) = blue := by
    have hlt : ¬ (6 : Fin 7).val < 6 := by decide
    simp only [stable13PrimaryEdge, Nat.min_eq_left hij, Nat.max_eq_right hij, ite_eq_right hlt] at he
    by_cases heq : i.val = j.val
    · simp [heq] at he
    · have hc := of_decide_eq_true (by simpa only [ite_eq_right heq] using he)
      rcases hc with ha | hb | ⟨hi₀, hj₀, hj₁⟩
      · rw [hL i (by omega), hL j ha]
        exact cliqueA _ _ (fun h => heq (congrArg (fun j : Fin 6 => j.val) (hl h)))
      · rw [hR i (by omega), hR j (by omega)]
        apply cliqueB
        intro h
        have hm := congrArg (fun u : Fin 7 => u.val) (hr h)
        change i.val - 6 = j.val - 6 at hm
        omega
      · have hi : i.val < 6 := by omega
        have hj : ¬ j.val < 6 := by omega
        rw [hL i hi, hR j hj]
        have hz : (⟨i.val, hi⟩ : Fin 6) = 0 := Fin.ext hi₀
        rw [hz, hlCentre, hcut]
        have he := hright ⟨j.val - 6, by omega⟩
        rw [hrightCount] at he
        have hb : j.val - 6 < 6 := by omega
        have hne : right ⟨j.val - 6, by omega⟩ ≠ exception := of_decide_eq_true
          (he.trans (decide_eq_true hb))
        simp [hne]
  have hgreen (i j : Fin 13) (hi : 0 < i.val ∧ i.val < 6) (hj : 6 ≤ j.val) :
      colour (vertices i) (vertices j) = green := by
    rw [hL i hi.2, hR j (by omega), hcut]
    have hne : left ⟨i.val, hi.2⟩ ≠ centre := fun he =>
      (by omega : i.val ≠ 0) (congrArg (fun k : Fin 6 => k.val) (hl (he.trans hlCentre.symm)))
    exact ite_eq_right (fun hp => hne hp.1)
  refine ⟨⟨6, vertices, concatenate_injective (fun _ _ h => hl (hA h))
    (fun _ _ h => hr (hB h)) (fun _ _ => hdisj _ _), ?_, ?_⟩, rfl, ?_⟩
  · intro i j he
    by_cases hij : i.val ≤ j.val
    · exact hblue i j hij he
    · rw [hsym]
      exact hblue j i (by omega) (by
        simpa [stable13PrimaryEdge, Nat.min_comm, Nat.max_comm] using he)
  · intro i j he
    have hlt : ¬ (6 : Fin 7).val < 6 := by decide
    have hc : ((0 < i.val ∧ i.val < 6) ∧ 6 ≤ j.val) ∨
        ((0 < j.val ∧ j.val < 6) ∧ 6 ≤ i.val) := by
      simpa [stable13CrossEdge, hlt] using he
    rcases hc with ⟨hi, hj⟩ | ⟨hj, hi⟩
    · exact hgreen i j hi hj
    · exact (hsym _ _).trans (hgreen j i hj hi)
  · exact fun v => concatenate_relabel_image A B v left right sl sr

/-- Move a centre that is blue-complete to the seven-side to that side,
and use the already verified five-by-eight classification. -/
private theorem stable13_move_centre_to_eight_side (colour : EdgeColouring 33)
    (hsym : ∀ u v, colour u v = colour v u) (havoid : ¬ MonochromaticC9 colour)
    (blue green : Fin 3) (A : Fin 6 → Fin 33) (D : Fin 7 → Fin 33)
    (hA : Function.Injective A) (hD : Function.Injective D) (hAD : ∀ i j, A i ≠ D j)
    (acl : ∀ i j, i ≠ j → colour (A i) (A j) = blue)
    (dcl : ∀ i j, i ≠ j → colour (D i) (D j) = blue)
    (cut : ∀ i j, colour (A i) (D j) = blue ∨ colour (A i) (D j) = green)
    (q : Fin 6) (full : ∀ j, colour (A q) (D j) = blue) :
    ∃ M : Stable13Model colour blue green,
      ∀ v, (∃ i, M.vertex i = v) ↔ (∃ i, A i = v) ∨ (∃ j, D j = v) := by
  let p (i : Fin 6) := decide (i ≠ q)
  obtain ⟨order,ho,so,hp⟩ := selected_prefix p
  have count : ∀ e : Fin 6, (List.finRange 6).countP (fun i => decide (i ≠ e)) = 5 := by decide
  have hz (i : Fin 6) : p (order i) = decide (i.val < 5) := (hp i).trans (congrArg (fun n => decide (i.val < n)) (count q))
  have qlast : order (Fin.last 5) = q := by
    have h := hz (Fin.last 5)
    change decide (order (Fin.last 5) ≠ q) = false at h
    exact Classical.byContradiction (fun e => (of_decide_eq_false h) e)
  let L (i : Fin 5) := A (order i.castSucc)
  let P : Fin 8 → Fin 33 := Fin.lastCases (A q) D
  have hi : Function.Injective L := fun _ _ he => Fin.ext
    (congrArg (fun i : Fin 6 => i.val) (ho (hA he)))
  have hj : Function.Injective P := injective_lastCases _ hD (fun j => (hAD q j).symm)
  have qFresh (i : Fin 5) : order i.castSucc ≠ q := by
    have h := hz i.castSucc
    rw [decide_eq_true (show i.castSucc.val < 5 from i.isLt)] at h
    exact of_decide_eq_true h
  have sep (i j) : L i ≠ P j := by
    induction j using Fin.lastCases
    · simpa only [P,Fin.lastCases_last] using fun h => qFresh i (hA h)
    · simpa only [P,Fin.lastCases_castSucc] using hAD (order i.castSucc) _
  have lc (i j) (hne : i ≠ j) : colour (L i) (L j) = blue :=
    acl _ _ (fun he => hne (Fin.ext (congrArg (fun i : Fin 6 => i.val) (ho he))))
  have pc (i j) (hne : i ≠ j) : colour (P i) (P j) = blue := by
    induction i using Fin.lastCases <;> induction j using Fin.lastCases
    · exact False.elim (hne rfl)
    · simpa only [P,Fin.lastCases_last,Fin.lastCases_castSucc] using full _
    · simpa only [P,Fin.lastCases_last,Fin.lastCases_castSucc,hsym] using full _
    · simp only [P,Fin.lastCases_castSucc]
      exact dcl _ _ (fun he => hne (congrArg Fin.castSucc he))
  have pcut (i j) : colour (L i) (P j) = blue ∨ colour (L i) (P j) = green := by
    induction j using Fin.lastCases
    · exact Or.inl (by simpa only [P,Fin.lastCases_last] using acl _ q (qFresh i))
    · simpa only [P,Fin.lastCases_castSucc] using cut (order i.castSucc) _
  obtain ⟨M,_,cover⟩ := stable13_model_of_five_eight colour hsym havoid blue green L P hi hj sep lc pc pcut
  refine ⟨M, fun v => (cover v).trans ⟨?_,?_⟩⟩
  · rintro (⟨i,h⟩ | ⟨j,h⟩)
    · exact Or.inl ⟨order i.castSucc,h⟩
    · induction j using Fin.lastCases
      · exact Or.inl ⟨q, by simpa only [P,Fin.lastCases_last] using h⟩
      · exact Or.inr ⟨_,by simpa only [P,Fin.lastCases_castSucc] using h⟩
  · rintro (⟨i,h⟩ | ⟨j,h⟩)
    · obtain ⟨k,rfl⟩ := so i
      induction k using Fin.lastCases
      · exact Or.inr ⟨Fin.last 7, by simpa only [P,Fin.lastCases_last,qlast] using h⟩
      · exact Or.inl ⟨_,h⟩
    · exact Or.inr ⟨j.castSucc,by simpa only [P,Fin.lastCases_castSucc] using h⟩

/-- A six-by-seven partition is either already one of the seven models
or leaves a blue star centred on the seven-side or a centre on the
six-side with at least two green neighbours. -/
theorem stable13_model_or_residual_star (colour : EdgeColouring 33)
    (hsym : ∀ u v, colour u v = colour v u) (havoid : ¬ MonochromaticC9 colour)
    (blue green : Fin 3)
    (A : Fin 6 → Fin 33) (D : Fin 7 → Fin 33)
    (hA : Function.Injective A) (hD : Function.Injective D) (hAD : ∀ i j, A i ≠ D j)
    (acl : ∀ i j, i ≠ j → colour (A i) (A j) = blue)
    (dcl : ∀ i j, i ≠ j → colour (D i) (D j) = blue)
    (cut : ∀ i j, colour (A i) (D j) = blue ∨ colour (A i) (D j) = green) :
    (∃ M : Stable13Model colour blue green, ∀ v, (∃ i, M.vertex i = v) ↔
      (∃ i, A i = v) ∨ (∃ j, D j = v)) ∨
    (∃ j₀, ∀ i j, j ≠ j₀ → colour (A i) (D j) = green) ∨
    (∃ i₀, (∀ i j, i ≠ i₀ → colour (A i) (D j) = green) ∧
      ∃ j k, j ≠ k ∧ colour (A i₀) (D j) = green ∧ colour (A i₀) (D k) = green) := by
  classical
  let B := colourGraph colour hsym blue
  have avoid : ¬ B.ContainsC9 :=
    fun h => havoid ((monochromatic_iff_colour_graph colour hsym).mpr ⟨blue,h⟩)
  have incident := B.incident_cross_edges_of_cliques avoid A D (by decide) (by decide) hA hD hAD
    (fun i j h => ⟨fun e => h (hA e), acl i j h⟩) (fun i j h => ⟨fun e => h (hD e), dcl i j h⟩)
  have cases := star_of_incident (edge := fun i j => B.Adj (A i) (D j)) 0 (fun i j k l e f => incident i k j l e f)
  rcases cases with ⟨i₀, centred⟩ | ⟨j₀, centred⟩
  · have outside (i j) (hn : i ≠ i₀) : colour (A i) (D j) = green :=
      (cut i j).resolve_left (fun h => hn (centred i j ⟨hAD i j,h⟩))
    by_cases any : ∃ j, colour (A i₀) (D j) = green
    · obtain ⟨j₀, hj₀⟩ := any
      by_cases again : ∃ k, k ≠ j₀ ∧ colour (A i₀) (D k) = green
      · obtain ⟨k, hk, hk'⟩ := again
        exact Or.inr (Or.inr ⟨i₀,outside,j₀,k,hk.symm,hj₀,hk'⟩)
      · have expected (i j) : colour (A i) (D j) = if i = i₀ ∧ j ≠ j₀ then blue else green := by
          by_cases hi : i = i₀
          · subst i
            by_cases hj : j = j₀
            · subst j
              simpa using hj₀
            · simpa [hj] using (cut i₀ j).resolve_right (fun h => again ⟨j,hj,h⟩)
          · simpa [hi] using outside i j hi
        obtain ⟨M,_,hM⟩ := stable13_model_of_six_seven colour hsym blue green A D hA hD hAD
          acl dcl i₀ j₀ expected
        exact Or.inl ⟨M,hM⟩
    · exact Or.inl (stable13_move_centre_to_eight_side colour hsym havoid blue green A D hA hD hAD
        acl dcl cut i₀ (fun j => (cut i₀ j).resolve_right (fun h => any ⟨j,h⟩)))
  · exact Or.inr (Or.inl ⟨j₀, fun i j h => (cut i j).resolve_left (fun e => h (centred i j ⟨hAD i j,e⟩))⟩)

/-- All eligible two-blue profiles on a seven-clique share a pair.
Deleting one label from that pair gives a six-side on which every
eligible exterior vertex has at least four red neighbours. -/
theorem trim_seven_clique_red_side {colour : EdgeColouring n}
    (hsym : ∀ u v, colour u v = colour v u) (havoid : ¬ MonochromaticC9 colour)
    (red blue green : Fin 3) (hrb : red ≠ blue) (hrg : red ≠ green) (hbg : blue ≠ green)
    (D : Fin 7 → Fin n) (hD : Function.Injective D)
    (clique : ∀ i j, i ≠ j → colour (D i) (D j) = blue)
    (outer : List (Fin n)) (outside : ∀ x ∈ outer, ∀ j, x ≠ D j)
    (blueDegree : ∀ x ∈ outer, (colourGraph colour hsym blue).neighbourCountOn D x ≤ 2)
    (greenDegree : ∀ x ∈ outer, (colourGraph colour hsym green).neighbourCountOn D x ≤ 1) :
    ∃ f : Fin 6 → Fin 7, Function.Injective f ∧
      ∀ x ∈ outer, 4 ≤ (colourGraph colour hsym red).neighbourCountOn (D ∘ f) x := by
  classical
  let B := colourGraph colour hsym blue
  let R := colourGraph colour hsym red
  let G := colourGraph colour hsym green
  have noB : ¬ B.ContainsC9 := fun h => havoid ((monochromatic_iff_colour_graph colour hsym).mpr ⟨blue,h⟩)
  have cl (i j) (ne : i ≠ j) : B.Adj (D i) (D j) :=
    ⟨fun e => ne (hD e),clique i j ne⟩
  obtain ⟨q, protects⟩ : ∃ q : Fin 7, ∀ x ∈ outer,
      B.neighbourCountOn D x = 2 → B.Adj x (D q) := by
    by_cases h : ∃ x ∈ outer, B.neighbourCountOn D x = 2
    · obtain ⟨w,hw,degree⟩ := h
      obtain ⟨q,hq,_⟩ := B.exists_neighbourOn_avoiding D w [] (by simp; omega)
      refine ⟨q,fun x hx bound => ?_⟩
      by_cases he : w = x
      · exact he ▸ hq
      · exact ((B.clique7_two_attachments noB D hD cl w x he
          (fun i => (outside w hw i).symm) (fun i => (outside x hx i).symm)
          (Nat.le_of_eq degree.symm) (Nat.le_of_eq bound.symm)).2 q).mp hq
    · exact ⟨0,fun x hx he => False.elim (h ⟨x,hx,he⟩)⟩
  obtain ⟨f,hf,hfresh⟩ := choose_indices (s := 6) [q] (by simp)
  let keep := (List.finRange 6).map f
  have hn : (q :: keep).Nodup := List.nodup_cons.mpr ⟨by
    intro h
    obtain ⟨i,_,he⟩ := List.mem_map.mp h
    exact hfresh i (List.mem_singleton.mpr he), List.pairwise_map.mpr
      ((List.nodup_finRange 6).imp (fun h he => h (hf he)))⟩
  have cover (u : Fin 7) : u ∈ q :: keep := by
    apply Classical.byContradiction
    intro h
    have sub : q :: keep ⊆ (List.finRange 7).erase u := fun v hv =>
      (List.nodup_finRange 7).mem_erase_iff.mpr
        ⟨fun e => h (e ▸ hv), List.mem_finRange v⟩
    have sz := hn.length_le_of_subset sub
    simp [keep] at sz
  refine ⟨f,hf,fun x hx => ?_⟩
  change 4 ≤ R.neighbourCountOn (D ∘ f) x
  let p := R.neighbourProfile D x
  have drop : R.neighbourCountOn D x ≤
      (if p q then 1 else 0) + R.neighbourCountOn (D ∘ f) x := by
    have nh : ((List.finRange 7).filter p).Nodup := (List.nodup_finRange 7).filter p
    have sub : (List.finRange 7).filter p ⊆ (q :: keep).filter p :=
      fun u hu => List.mem_filter.mpr ⟨cover u,(List.mem_filter.mp hu).2⟩
    have bound := nh.length_le_of_subset sub
    rw [← List.countP_eq_length_filter, ← List.countP_eq_length_filter, List.countP_cons] at bound
    change R.neighbourCountOn D x ≤ keep.countP p + (if p q then 1 else 0) at bound
    rw [R.neighbourCountOn_eq_countP (D ∘ f) x]
    have countEq : keep.countP p = (List.finRange 6).countP (R.neighbourProfile (D ∘ f) x) := by
      rw [show keep = (List.finRange 6).map f from rfl, List.countP_map]
      apply List.countP_congr
      intro i _
      simp [p, Graph.neighbourProfile, Function.comp_apply]
    rw [countEq] at bound
    simpa only [Nat.add_comm] using bound
  have degree := colour_neighbourCountOn_sum colour hsym D x (outside x hx) red blue green hrb hrg hbg
  change R.neighbourCountOn D x + B.neighbourCountOn D x + G.neighbourCountOn D x = 7 at degree
  have hg : G.neighbourCountOn D x ≤ 1 := greenDegree x hx
  have hb : B.neighbourCountOn D x ≤ 2 := blueDegree x hx
  by_cases hb2 : B.neighbourCountOn D x = 2
  · have blue := protects x hx hb2
    have noRed : ¬ R.Adj x (D q) := fun h => hrb (h.2.symm.trans blue.2)
    have falseBit : p q = false := by simp [p,Graph.neighbourProfile,noRed]
    simp [falseBit] at drop
    omega
  · have hi : (if p q then (1 : Nat) else 0) ≤ 1 := by split <;> omega
    omega

#print axioms stable13_model_of_five_eight
#print axioms stable13_model_of_six_seven
#print axioms stable13_model_or_residual_star
#print axioms trim_seven_clique_red_side

end RamseyC9
