module
import all RamseyC9.CliqueAttachmentChecks
import all RamseyC9.Stable15

namespace RamseyC9

/-- Sort the clique vertices by their attachment masks. The numerical
profile counts and the absence of a certified cycle carry over to the
sorted instance. -/
private theorem sorted_attachment_realisation {G : Graph n} (havoid : ¬ G.ContainsC9)
    (A : Fin k → Fin n) (outside : Fin s → Fin n) (hks : k + s = 9)
    (hA : Function.Injective A) (hOutside : Function.Injective outside)
    (hfresh : ∀ i j, A i ≠ outside j)
    (hclique : ∀ i j, i ≠ j → G.Adj (A i) (A j))
    (mask : Fin k → Nat) (bound : Nat) (hbound : ∀ i, mask i < bound)
    (hinc : ∀ i j, (mask i).testBit j.val = true → G.Adj (A i) (outside j)) :
    ∃ masks ∈ sortedMasks bound k 0,
      (∀ p : Nat → Bool, masks.countP p = (List.finRange k).countP (p ∘ mask)) ∧
      (∀ m, m ∈ masks ↔ ∃ i, mask i = m) ∧ attachmentCycleChecked k masks ≠ true := by
  let cmp (i j : Fin k) := decide (mask i ≤ mask j)
  let order := (List.finRange k).mergeSort cmp
  let masks := order.map mask
  have hp := List.mergeSort_perm (List.finRange k) cmp
  have len : order.length = k := hp.length_eq.trans List.length_finRange
  have hmasks : masks.length = k := by simp [masks, len]
  have hn : order.Nodup := hp.nodup_iff.mpr (List.nodup_finRange k)
  let index (i : Fin k) := order[i.val]'(by rw [len]; exact i.isLt)
  have hinj : Function.Injective index := fun _ _ he => Fin.ext (hn.eq_of_getElem_eq _ _ he)
  have hmem (m : Nat) : m ∈ masks ↔ ∃ i, mask i = m := by
    constructor
    · intro h
      obtain ⟨i, _, hi⟩ := List.mem_map.mp h
      exact ⟨i, hi⟩
    · rintro ⟨i, rfl⟩
      exact List.mem_map.mpr ⟨i, hp.mem_iff.mpr (List.mem_finRange _), rfl⟩
  have hsorted : masks.Pairwise (· ≤ ·) :=
    (List.pairwise_mergeSort (le := cmp)
      (fun i j l hij hjl => decide_eq_true (Nat.le_trans (of_decide_eq_true hij) (of_decide_eq_true hjl)))
      (fun i j => by simpa [cmp] using Nat.le_total (mask i) (mask j)) (List.finRange k)).map mask
      (fun _ _ h => of_decide_eq_true h)
  have hm := mem_sortedMasks masks 0 bound hsorted (by
    intro m hm
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp hm
    exact ⟨Nat.zero_le _, hbound i⟩)
  rw [hmasks] at hm
  refine ⟨masks, hm, fun p => ?_, hmem, ?_⟩
  · simp only [masks, List.countP_map]
    exact hp.countP_eq _
  · intro hc
    apply havoid
    let vertices (v : Fin 9) := if hv : v.val < k then A (index ⟨v.val, hv⟩)
      else outside ⟨v.val - k, by omega⟩
    have hleft (v : Fin 9) (h : v.val < k) : vertices v = A (index ⟨v.val, h⟩) := dite_eq_left h
    have hright (v : Fin 9) (h : ¬ v.val < k) : vertices v = outside ⟨v.val - k, by omega⟩ := dite_eq_right h
    have hmask (i : Fin k) : masks[i.val]?.getD 0 = mask (index i) := by
      rw [List.getElem?_eq_getElem (by rw [hmasks]; exact i.isLt), Option.getD_some]
      exact List.getElem_map mask
    apply attachmentCycleChecked_sound k masks vertices ?_ ?_ hc
    · intro u v he
      by_cases hu : u.val < k <;> by_cases hv : v.val < k
      · rw [hleft u hu, hleft v hv] at he
        exact Fin.ext (congrArg (fun i : Fin k => i.val) (hinj (hA he)))
      · rw [hleft u hu, hright v hv] at he
        exact False.elim (hfresh _ _ he)
      · rw [hright u hu, hleft v hv] at he
        exact False.elim (hfresh _ _ he.symm)
      · rw [hright u hu, hright v hv] at he
        have heq := congrArg (fun i : Fin s => i.val) (hOutside he)
        exact Fin.ext (by change u.val - k = v.val - k at heq; omega)
    · intro u v he
      by_cases hu : u.val < k <;> by_cases hv : v.val < k
      · simp [attachmentEdge, hu, hv] at he
        rw [hleft u hu, hleft v hv]
        apply hclique
        intro heq
        exact he (Fin.ext (congrArg (fun i : Fin k => i.val) (hinj heq)))
      · simp only [attachmentEdge, ite_eq_left hu, ite_eq_right hv] at he
        rw [hleft u hu, hright v hv]
        have hbit := hmask ⟨u.val, hu⟩
        rw [hbit] at he
        exact hinc _ _ he
      · simp only [attachmentEdge, ite_eq_right hu, ite_eq_left hv] at he
        rw [hright u hu, hleft v hv]
        have hbit := hmask ⟨v.val, hv⟩
        rw [hbit] at he
        exact G.symmetric (hinc _ _ he)
      · simp [attachmentEdge, hu, hv] at he

private def pack (a b c : Bool) : Nat :=
  (if a then 1 else 0) + (if b then 2 else 0) + (if c then 4 else 0)

private theorem pack_bits : ∀ a b c : Bool,
    (pack a b c).testBit 0 = a ∧ (pack a b c).testBit 1 = b ∧ (pack a b c).testBit 2 = c := by decide

private theorem pack_lt8 : ∀ a b c : Bool, pack a b c < 8 := by decide
private theorem pack_pair_lt4 : ∀ a b : Bool, pack a b false < 4 := by decide

/-- Two exterior vertices with at least two neighbours in a clique of
size seven have the same two neighbours in a graph without a 9-cycle.
This lifts the finite check of `answer-4` into the ambient graph. -/
theorem Graph.clique7_two_attachments {G : Graph n} (havoid : ¬ G.ContainsC9)
    (A : Fin 7 → Fin n) (hA : Function.Injective A)
    (hclique : ∀ i j, i ≠ j → G.Adj (A i) (A j))
    (u v : Fin n) (hne : u ≠ v) (hu : ∀ i, A i ≠ u) (hv : ∀ i, A i ≠ v)
    (huCount : 2 ≤ G.neighbourCountOn A u) (hvCount : 2 ≤ G.neighbourCountOn A v) :
    G.neighbourCountOn A u = 2 ∧ (∀ i, G.Adj u (A i) ↔ G.Adj v (A i)) := by
  classical
  let outside : Fin 2 → Fin n := Fin.lastCases v (fun _ => u)
  have hlast : outside (Fin.last 1) = v := Fin.lastCases_last ..
  have hinj : Function.Injective outside := injective_lastCases v
    (fun i j _ => Fin.ext (by have := i.isLt; have := j.isLt; omega)) (fun _ => hne)
  let mask (i : Fin 7) := pack (G.neighbourProfile A u i) (G.neighbourProfile A v i) false
  have hbits (i : Fin 7) : (mask i).testBit 0 = G.neighbourProfile A u i ∧
      (mask i).testBit 1 = G.neighbourProfile A v i :=
    ⟨(pack_bits _ _ _).1, (pack_bits _ _ _).2.1⟩
  obtain ⟨masks, hm, hcount, hmem, hc⟩ := sorted_attachment_realisation havoid A outside
    (by decide) hA hinj (by
      intro i j
      induction j using Fin.lastCases with
      | last => rw [hlast]; exact hv i
      | cast j => simpa [outside] using hu i) hclique mask 4 (fun i => pack_pair_lt4 _ _) (by
        intro i j h
        induction j using Fin.lastCases with
        | last =>
          change (mask i).testBit 1 = true at h
          rw [(hbits i).2] at h
          rw [hlast]
          exact G.symmetric (by simpa [Graph.neighbourProfile] using h)
        | cast j =>
          have hz : j.val = 0 := by have := j.isLt; omega
          change (mask i).testBit j.val = true at h
          rw [hz, (hbits i).1] at h
          exact G.symmetric (by simpa [Graph.neighbourProfile, outside] using h))
  have countU : attachmentDegree masks 0 = G.neighbourCountOn A u := by
    have he : (fun a : Nat => a.testBit 0) ∘ mask = G.neighbourProfile A u :=
      funext (fun i => (hbits i).1)
    simpa only [attachmentDegree, Graph.neighbourCountOn_eq_countP, he] using hcount (fun a => a.testBit 0)
  have countV : attachmentDegree masks 1 = G.neighbourCountOn A v := by
    have he : (fun a : Nat => a.testBit 1) ∘ mask = G.neighbourProfile A v :=
      funext (fun i => (hbits i).2)
    simpa only [attachmentDegree, Graph.neighbourCountOn_eq_countP, he] using hcount (fun a => a.testBit 1)
  obtain ⟨hsize, heq⟩ := seven_attachment_profiles hm (countU.symm ▸ huCount) (countV.symm ▸ hvCount) hc
  exact ⟨countU.symm.trans hsize, fun i => by
    have h := heq (mask i) ((hmem _).mpr ⟨i, rfl⟩)
    rw [(hbits i).1, (hbits i).2] at h
    simpa [Graph.neighbourProfile] using Iff.of_eq (congrArg (· = true) h)⟩

/-- If a vertex outside the seven-clique has three neighbours there,
every other exterior vertex has at most one. -/
theorem Graph.clique7_other_attachment_le_one {G : Graph n} (havoid : ¬ G.ContainsC9)
    (A : Fin 7 → Fin n) (hA : Function.Injective A)
    (hclique : ∀ i j, i ≠ j → G.Adj (A i) (A j))
    (u v : Fin n) (hne : u ≠ v) (hu : ∀ i, A i ≠ u) (hv : ∀ i, A i ≠ v)
    (huCount : 3 ≤ G.neighbourCountOn A u) : G.neighbourCountOn A v ≤ 1 := by
  by_cases h : G.neighbourCountOn A v ≤ 1
  · exact h
  · have hsize := (G.clique7_two_attachments havoid A hA hclique u v hne hu hv
      (by omega) (by omega)).1
    omega

#print axioms Graph.clique7_two_attachments
#print axioms Graph.clique7_other_attachment_le_one

private theorem indices_three : ∀ j : Fin 3, j = 0 ∨ j = 1 ∨ j = 2 := by decide

private theorem clique6_attachment_model {G : Graph n} (havoid : ¬ G.ContainsC9)
    (A : Fin 6 → Fin n) (outside : Fin 3 → Fin n)
    (hA : Function.Injective A) (hOutside : Function.Injective outside)
    (hfresh : ∀ i j, A i ≠ outside j)
    (hclique : ∀ i j, i ≠ j → G.Adj (A i) (A j)) :
    ∃ masks ∈ sortedMasks 8 6 0, attachmentCycleChecked 6 masks ≠ true ∧
      (∀ j : Fin 3, attachmentDegree masks j.val = G.neighbourCountOn A (outside j)) ∧
      (∀ i : Fin 6, ∃ m ∈ masks, ∀ j : Fin 3,
        m.testBit j.val = G.neighbourProfile A (outside j) i) ∧
      (∀ m ∈ masks, ∃ i : Fin 6, ∀ j : Fin 3,
        m.testBit j.val = G.neighbourProfile A (outside j) i) := by
  let mask (i : Fin 6) := pack (G.neighbourProfile A (outside 0) i)
    (G.neighbourProfile A (outside 1) i) (G.neighbourProfile A (outside 2) i)
  have bits (i j) : (mask i).testBit j.val = G.neighbourProfile A (outside j) i := by
    have h := pack_bits (G.neighbourProfile A (outside 0) i)
      (G.neighbourProfile A (outside 1) i) (G.neighbourProfile A (outside 2) i)
    rcases indices_three j with rfl | rfl | rfl
    · exact h.1
    · exact h.2.1
    · exact h.2.2
  obtain ⟨masks, hm, hcount, hmem, hno⟩ := sorted_attachment_realisation havoid A outside
    (by decide) hA hOutside hfresh hclique mask 8 (fun _ => pack_lt8 _ _ _) (by
      intro i j hj
      rw [bits i j] at hj
      exact G.symmetric (by simpa [Graph.neighbourProfile] using hj))
  refine ⟨masks, hm, hno, ?_, ?_, ?_⟩
  · intro j
    have h : (fun m : Nat => m.testBit j.val) ∘ mask = G.neighbourProfile A (outside j) :=
      funext (fun i => bits i j)
    simpa only [attachmentDegree, Graph.neighbourCountOn_eq_countP, h] using hcount (fun m => m.testBit j.val)
  · exact fun i => ⟨mask i, (hmem _).mpr ⟨i, rfl⟩, bits i⟩
  · intro m h
    obtain ⟨i, rfl⟩ := (hmem m).mp h
    exact ⟨i, bits i⟩

/-- The large-profile clause in `answer-5`, lifted from the finite
certificate to actual vertices of a clique of order six. -/
theorem Graph.clique6_large_attachments {G : Graph n} (havoid : ¬ G.ContainsC9)
    (A : Fin 6 → Fin n) (outside : Fin 3 → Fin n)
    (hA : Function.Injective A) (hOutside : Function.Injective outside)
    (hfresh : ∀ i j, A i ≠ outside j)
    (hclique : ∀ i j, i ≠ j → G.Adj (A i) (A j))
    (hsize : ∀ i, 3 ≤ G.neighbourCountOn A (outside i)) :
    G.neighbourCountOn A (outside 0) = 3 ∧
      ∀ j i, G.Adj (outside 0) (A i) ↔ G.Adj (outside j) (A i) := by
  obtain ⟨masks, hm, hno, hcount, hrows, _⟩ :=
    clique6_attachment_model havoid A outside hA hOutside hfresh hclique
  have hmin (i : Fin 3) : 3 ≤ attachmentDegree masks i.val := hcount i ▸ hsize i
  obtain ⟨hsize', h₁, h₂⟩ := six_large_attachment_profiles hm (hmin 0) (hmin 1) (hmin 2) hno
  refine ⟨(hcount 0).symm.trans hsize', fun j i => ?_⟩
  obtain ⟨m, hm, hbits⟩ := hrows i
  have hbit : m.testBit 0 = m.testBit j.val := by
    rcases indices_three j with rfl | rfl | rfl
    · rfl
    · exact h₁ m hm
    · exact h₂ m hm
  have heq := (hbits 0).symm.trans (hbit.trans (hbits j))
  simpa [Graph.neighbourProfile] using Iff.of_eq (congrArg (· = true) heq)

private theorem eq_bool_of_true_iff (p q : Bool) (h : p = true ↔ q = true) : p = q := by
  cases p <;> cases q <;> simp_all

/-- Three different vertices with at least three attachments to a
six-clique have the same triple of neighbours. -/
theorem Graph.clique6_three_attachments {G : Graph n} (havoid : ¬ G.ContainsC9)
    (A : Fin 6 → Fin n) (hA : Function.Injective A)
    (hclique : ∀ i j, i ≠ j → G.Adj (A i) (A j))
    (x y z : Fin n) (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z)
    (hx : ∀ i, A i ≠ x) (hy : ∀ i, A i ≠ y) (hz : ∀ i, A i ≠ z)
    (dx : 3 ≤ G.neighbourCountOn A x) (dy : 3 ≤ G.neighbourCountOn A y)
    (dz : 3 ≤ G.neighbourCountOn A z) :
    G.neighbourCountOn A x = 3 ∧
      (∀ i, G.Adj x (A i) ↔ G.Adj y (A i)) ∧
      (∀ i, G.Adj x (A i) ↔ G.Adj z (A i)) := by
  let U : Fin 3 → Fin n := Fin.cases x (Fin.cases y (fun _ => z))
  have hU : Function.Injective U := by
    intro i j h
    rcases indices_three i with rfl | rfl | rfl <;>
      rcases indices_three j with rfl | rfl | rfl <;>
      first | rfl | exact False.elim (hxy h) | exact False.elim (hxy h.symm) |
        exact False.elim (hxz h) | exact False.elim (hxz h.symm) |
        exact False.elim (hyz h) | exact False.elim (hyz h.symm)
  have hf (i : Fin 6) (j : Fin 3) : A i ≠ U j := by
    rcases indices_three j with rfl | rfl | rfl
    · exact hx i
    · exact hy i
    · exact hz i
  have hc (i : Fin 3) : 3 ≤ G.neighbourCountOn A (U i) := by
    rcases indices_three i with rfl | rfl | rfl
    · exact dx
    · exact dy
    · exact dz
  obtain ⟨h, hsame⟩ := G.clique6_large_attachments havoid A U hA hU hf hclique hc
  exact ⟨h, hsame 1, hsame 2⟩

/-- The second clause in `answer-5`. A size-two attachment is contained
in the common triple of two other exterior vertices. -/
theorem Graph.clique6_two_attachment_inside_triple {G : Graph n} (havoid : ¬ G.ContainsC9)
    (A : Fin 6 → Fin n) (outside : Fin 3 → Fin n)
    (hA : Function.Injective A) (hOutside : Function.Injective outside)
    (hfresh : ∀ i j, A i ≠ outside j)
    (hclique : ∀ i j, i ≠ j → G.Adj (A i) (A j))
    (hpair : G.neighbourCountOn A (outside 0) = 2)
    (htriple : G.neighbourCountOn A (outside 1) = 3)
    (hsame : ∀ i, G.Adj (outside 1) (A i) ↔ G.Adj (outside 2) (A i)) :
    ∀ i, G.Adj (outside 0) (A i) → G.Adj (outside 1) (A i) := by
  obtain ⟨masks, hm, hno, hcount, hrows, hrowInv⟩ :=
    clique6_attachment_model havoid A outside hA hOutside hfresh hclique
  have hsameBits (m) (hm : m ∈ masks) : m.testBit 1 = m.testBit 2 := by
    obtain ⟨i, hi⟩ := hrowInv m hm
    have he := eq_bool_of_true_iff (G.neighbourProfile A (outside 1) i)
      (G.neighbourProfile A (outside 2) i) (by simpa [Graph.neighbourProfile] using hsame i)
    exact (hi 1).trans (he.trans (hi 2).symm)
  have htest := six_two_attachment_profile hm ((hcount 0).trans hpair)
    ((hcount 1).trans htriple) hsameBits hno
  intro i hi
  obtain ⟨m, hm, hbits⟩ := hrows i
  have hbit : m.testBit 0 = true := (hbits 0).trans (by simpa [Graph.neighbourProfile] using hi)
  have h := (hbits 1).symm.trans (htest m hm hbit)
  simpa [Graph.neighbourProfile] using h

#print axioms Graph.clique6_large_attachments
#print axioms Graph.clique6_two_attachment_inside_triple

end RamseyC9
