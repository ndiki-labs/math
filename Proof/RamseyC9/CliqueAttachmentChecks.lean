module
import all RamseyC9.K5EarKernels
import all RamseyC9.Stable13Models

namespace RamseyC9

/-- A clique whose vertices are labelled first, with an attachment mask
for each clique vertex. Edges among the exterior vertices are unused. -/
def attachmentEdge (core : Nat) (masks : List Nat) (u v : Fin 9) : Bool :=
  if u.val < core then
    if v.val < core then u != v else (masks[u.val]?.getD 0).testBit (v.val - core)
  else if v.val < core then (masks[v.val]?.getD 0).testBit (u.val - core)
  else false

def attachmentDegree (masks : List Nat) (i : Nat) : Nat :=
  masks.countP (fun mask => mask.testBit i)

private def attachmentCycle (core : Nat) (masks : List Nat) : List (Fin 9) :=
  let edge := attachmentEdge core masks
  let start : Fin 9 := Fin.ofNat 9 core
  let available := ((List.finRange 9).reverse).filter fun v => v != start
  ((searchFinitePath edge start 8 start available).getD []).take 9

def attachmentCycleChecked (core : Nat) (masks : List Nat) : Bool :=
  let word := attachmentCycle core masks
  decide (word.length = 9) && decide word.Nodup &&
    (List.finRange 9).all fun i =>
      attachmentEdge core masks (word[i.val]?.getD 0) (word[(next i).val]?.getD 0)

/-- The executable cycle check produces a simple 9-cycle that lifts along
any injective realisation of the prescribed edges. -/
theorem attachmentCycleChecked_sound {G : Graph n} (core : Nat) (masks : List Nat)
    (vertices : Fin 9 → Fin n) (hinj : Function.Injective vertices)
    (hedge : ∀ u v, attachmentEdge core masks u v = true → G.Adj (vertices u) (vertices v))
    (hcycle : attachmentCycleChecked core masks = true) : G.ContainsC9 := by
  simp only [attachmentCycleChecked, Bool.and_eq_true_iff, decide_eq_true_eq] at hcycle
  obtain ⟨⟨hlen, hn⟩, hadj⟩ := hcycle
  let word := attachmentCycle core masks
  let labels (i : Fin 9) := word[i.val]'(by change i.val < (attachmentCycle core masks).length; omega)
  refine ⟨vertices ∘ labels, fun _ _ h => Fin.ext (hn.eq_of_getElem_eq _ _ (hinj h)), ?_⟩
  intro i
  apply hedge
  have h := List.all_eq_true.mp hadj i (List.mem_finRange i)
  have hi : i.val < (attachmentCycle core masks).length := by omega
  have hn' : (next i).val < (attachmentCycle core masks).length := by omega
  simpa only [List.getElem?_eq_getElem hi, List.getElem?_eq_getElem hn', Option.getD_some] using h

private def sameAttachments (masks : List Nat) (i j : Nat) : Bool :=
  masks.all (fun mask => mask.testBit i == mask.testBit j)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 10000000 in
private theorem seven_checks :
    (sortedMasks 4 7 0).all (fun masks =>
      if 2 ≤ attachmentDegree masks 0 ∧ 2 ≤ attachmentDegree masks 1 then
        (attachmentDegree masks 0 == 2 && sameAttachments masks 0 1) ||
          attachmentCycleChecked 7 masks
      else true) = true := by decide

/-- The two-vertex gap-insertion certificate for the clique of order seven
in `answer-4`. -/
theorem seven_attachment_profiles {masks : List Nat}
    (hm : masks ∈ sortedMasks 4 7 0) (h₀ : 2 ≤ attachmentDegree masks 0)
    (h₁ : 2 ≤ attachmentDegree masks 1) (havoid : attachmentCycleChecked 7 masks ≠ true) :
    attachmentDegree masks 0 = 2 ∧ ∀ m ∈ masks, m.testBit 0 = m.testBit 1 := by
  have h := List.all_eq_true.mp seven_checks masks hm
  have hab : 2 ≤ attachmentDegree masks 0 ∧ 2 ≤ attachmentDegree masks 1 := ⟨h₀, h₁⟩
  simp only [ite_eq_left hab, Bool.or_eq_true_iff, Bool.and_eq_true_iff, beq_iff_eq,
    sameAttachments, List.all_eq_true] at h
  exact h.resolve_right havoid

set_option maxRecDepth 8192 in
set_option maxHeartbeats 30000000 in
private theorem six_checks :
    (sortedMasks 8 6 0).all (fun masks =>
      if 3 ≤ attachmentDegree masks 0 ∧ 3 ≤ attachmentDegree masks 1 ∧
          3 ≤ attachmentDegree masks 2 then
        ((attachmentDegree masks 0 == 3) && sameAttachments masks 0 1 &&
          sameAttachments masks 0 2) || attachmentCycleChecked 6 masks
      else if attachmentDegree masks 0 = 2 ∧ attachmentDegree masks 1 = 3 ∧
          sameAttachments masks 1 2 = true then
        masks.all (fun m => !m.testBit 0 || m.testBit 1) || attachmentCycleChecked 6 masks
      else true) = true := by decide

/-- Three large profiles on the clique of size six must coincide on a
single triple. Otherwise the `answer-5` verifier supplies a 9-cycle. -/
theorem six_large_attachment_profiles {masks : List Nat} (hm : masks ∈ sortedMasks 8 6 0)
    (h₀ : 3 ≤ attachmentDegree masks 0) (h₁ : 3 ≤ attachmentDegree masks 1)
    (h₂ : 3 ≤ attachmentDegree masks 2) (havoid : attachmentCycleChecked 6 masks ≠ true) :
    attachmentDegree masks 0 = 3 ∧
      (∀ m ∈ masks, m.testBit 0 = m.testBit 1) ∧
      (∀ m ∈ masks, m.testBit 0 = m.testBit 2) := by
  have h := List.all_eq_true.mp six_checks masks hm
  have habc : 3 ≤ attachmentDegree masks 0 ∧ 3 ≤ attachmentDegree masks 1 ∧
      3 ≤ attachmentDegree masks 2 := ⟨h₀, h₁, h₂⟩
  simp only [ite_eq_left habc, Bool.or_eq_true_iff, Bool.and_eq_true_iff, beq_iff_eq,
    sameAttachments, List.all_eq_true] at h
  obtain ⟨⟨hsize, h₁'⟩, h₂'⟩ := h.resolve_right havoid
  exact ⟨hsize, h₁', h₂'⟩

/-- A two-element profile alongside two equal triples must be contained in
the triple when the clique and its attachments avoid a 9-cycle. -/
theorem six_two_attachment_profile {masks : List Nat} (hm : masks ∈ sortedMasks 8 6 0)
    (h₀ : attachmentDegree masks 0 = 2) (h₁ : attachmentDegree masks 1 = 3)
    (h₂ : ∀ m ∈ masks, m.testBit 1 = m.testBit 2)
    (havoid : attachmentCycleChecked 6 masks ≠ true) :
    ∀ m ∈ masks, m.testBit 0 = true → m.testBit 1 = true := by
  have hsame : sameAttachments masks 1 2 = true := by simpa [sameAttachments, List.all_eq_true] using h₂
  have hlo : ¬ (3 ≤ attachmentDegree masks 0 ∧ 3 ≤ attachmentDegree masks 1 ∧
      3 ≤ attachmentDegree masks 2) := by omega
  have h := List.all_eq_true.mp six_checks masks hm
  have ha : attachmentDegree masks 0 = 2 ∧ attachmentDegree masks 1 = 3 ∧
      sameAttachments masks 1 2 = true := ⟨h₀, h₁, hsame⟩
  simp only [ite_eq_right hlo, ite_eq_left ha, Bool.or_eq_true_iff, List.all_eq_true] at h
  intro m hmem hbit
  have hb := h.resolve_right havoid m hmem
  simpa [hbit] using hb

#print axioms attachmentCycleChecked_sound
#print axioms seven_attachment_profiles
#print axioms six_large_attachment_profiles
#print axioms six_two_attachment_profile

end RamseyC9
