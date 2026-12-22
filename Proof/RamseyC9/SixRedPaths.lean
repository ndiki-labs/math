module
import all RamseyC9.Stable14
import all RamseyC9.KopylovNine
import all RamseyC9.Stable13Closure

namespace RamseyC9

private def redPathEdge (d : Nat) (masks : List Nat) (u v : Fin (7 + d)) : Bool :=
  if u.val < 6 then
    if v.val < 6 then false else !(masks[u.val]?.getD 0).testBit (v.val - 6)
  else
    if v.val < 6 then !(masks[v.val]?.getD 0).testBit (u.val - 6) else false

private def redPathStart (d : Nat) : Fin (7 + d) := ⟨6, by omega⟩
private def redPathFinish (d : Nat) : Fin (7 + d) := ⟨6 + d, by omega⟩

private def redPathOrder (masks : List Nat) (unused : List Nat) :
    Nat → List Nat → Option (List Nat)
  | u, [] => some [u + 6]
  | u, v :: rest =>
    unused.findSome? fun i =>
      let mask := masks[i]?.getD 0
      if mask.testBit u || mask.testBit v then none
      else (redPathOrder masks (unused.erase i) v rest).map (fun tail => (u + 6) :: i :: tail)

private def redPathOrders (d : Nat) : List (List Nat) :=
  if d = 3 then [[1,2,3], [2,1,3]]
  else [[1,2,3,4], [1,3,2,4], [2,1,3,4], [2,3,1,4], [3,1,2,4], [3,2,1,4]]

private def redPathWord (d : Nat) (masks : List Nat) : List (Fin (7 + d)) :=
  (((redPathOrders d).findSome? (redPathOrder masks (List.range 6) 0)).getD []).map
    (fun i => ⟨i % (7 + d), Nat.mod_lt _ (by omega)⟩)

private def redPathCheck (d : Nat) (masks : List Nat) : Bool :=
  checksPath (redPathEdge d masks) (redPathStart d) (redPathFinish d) (2 * d) (redPathWord d masks)

private def columnCapacity (first j : Nat) : Nat := if j = 0 then first else 2

private def consumeRow (mask : Nat) : List Nat → Option (List Nat)
  | [] => some []
  | cap :: rest =>
    let used := if mask.testBit 0 then 1 else 0
    if used ≤ cap then (consumeRow (mask / 2) rest).map ((cap - used) :: ·)
    else none

private theorem consumeRow_of_fits (mask : Nat) (remaining : List Nat)
    (fits : ∀ j (hj : j < remaining.length), (if mask.testBit j then 1 else 0) ≤ remaining[j]) :
    ∃ next : List Nat, consumeRow mask remaining = some next ∧
      ∃ len : next.length = remaining.length,
        ∀ j (hj : j < remaining.length), next[j]'(len ▸ hj) =
          remaining[j] - (if mask.testBit j then 1 else 0) := by
  induction remaining generalizing mask with
  | nil => exact ⟨[], rfl, rfl, fun j h => False.elim (Nat.not_lt_zero j h)⟩
  | cons cap rest ih =>
    have cap₀ := fits 0 (by simp)
    change (if mask.testBit 0 then 1 else 0) ≤ cap at cap₀
    have capTail (j : Nat) (hj : j < rest.length) :
        (if (mask / 2).testBit j then 1 else 0) ≤ rest[j] := by
      rw [Nat.testBit_div_two]
      exact fits (j + 1) (by simp; omega)
    obtain ⟨next, hnext, hlen, hrep⟩ := ih (mask / 2) capTail
    refine ⟨(cap - if mask.testBit 0 then 1 else 0) :: next, ?_, by simp [hlen], ?_⟩
    · simp only [consumeRow, ite_eq_left cap₀, hnext, Option.map_some]
    · intro j hj
      cases j with
      | zero => rfl
      | succ j =>
        change next[j]'(by simp at hj; omega) = rest[j]'(by simp at hj; omega) -
          (if mask.testBit (j + 1) then 1 else 0)
        rw [← Nat.testBit_div_two]
        exact hrep j (by simp at hj; omega)

private def checkRedPathMasksFrom (width : Nat) (check : List Nat → Bool) :
    Nat → Nat → List Nat → List Nat → Bool
  | 0, _, acc, remaining => if remaining.all (· == 0) then check acc.reverse else true
  | count + 1, lower, acc, remaining =>
    if remaining.any (fun cap => decide (count + 1 < cap)) then true
    else (List.range' lower (2 ^ width - lower)).all fun mask =>
      match consumeRow mask remaining with
      | none => true
      | some next => checkRedPathMasksFrom width check count mask (mask :: acc) next

private theorem checkRedPathMasksFrom_sound (width : Nat) (check : List Nat → Bool)
    (lower : Nat) (acc remaining masks : List Nat)
    (verified : checkRedPathMasksFrom width check masks.length lower acc remaining = true)
    (hsort : masks.Pairwise (· ≤ ·)) (hbound : ∀ mask ∈ masks, lower ≤ mask ∧ mask < 2 ^ width)
    (hrem : ∀ j (hj : j < remaining.length), remaining[j] = attachmentDegree masks j) :
    check (acc.reverse ++ masks) = true := by
  induction masks generalizing lower acc remaining with
  | nil =>
    have zero : remaining.all (· == 0) = true := by
      apply List.all_eq_true.mpr
      intro v hv
      obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hv
      simp [hrem j hj, attachmentDegree]
    simpa [checkRedPathMasksFrom, zero] using verified
  | cons head tail ih =>
    have noPrune : remaining.any (fun cap => decide (tail.length + 1 < cap)) = false := by
      simp only [List.any_eq_false]
      intro v hv
      obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hv
      rw [hrem j hj]
      intro h
      exact Nat.not_lt_of_ge (List.countP_le_length (l := head :: tail)) (of_decide_eq_true h)
    have canUse (j : Nat) (hj : j < remaining.length) :
        (if head.testBit j then 1 else 0) ≤ remaining[j] := by
      rw [hrem j hj]
      unfold attachmentDegree
      rw [List.countP_cons]
      split <;> omega
    obtain ⟨next, hnext, hlen, hrep⟩ := consumeRow_of_fits head remaining canUse
    have nextRem (j : Nat) (hj : j < next.length) : next[j] = attachmentDegree tail j := by
      have hj' : j < remaining.length := by omega
      rw [hrep j hj', hrem j hj', attachmentDegree, List.countP_cons]
      unfold attachmentDegree
      split <;> omega
    obtain ⟨hmin, hmax⟩ := hbound head (by simp)
    have memRange : head ∈ List.range' lower (2 ^ width - lower) := by
      exact List.mem_range'_1.mpr ⟨hmin, by omega⟩
    simp only [List.length_cons, checkRedPathMasksFrom, noPrune, Bool.false_eq_true, ite_false] at verified
    have htail : checkRedPathMasksFrom width check tail.length head (head :: acc) next = true := by
      simpa [hnext] using List.all_eq_true.mp verified head memRange
    have hh := List.pairwise_cons.mp hsort
    simpa [List.reverse_cons, List.append_assoc] using ih head (head :: acc) next htail hh.2
      (fun mask hm => ⟨hh.1 _ hm, (hbound _ (List.mem_cons_of_mem _ hm)).2⟩) nextRem

private def initialCapacities (first width : Nat) : List Nat := (List.range width).map (columnCapacity first)

private theorem checkRedPathMasks_sound (first width lower : Nat) (check : List Nat → Bool)
    (masks : List Nat) (verified : checkRedPathMasksFrom width check masks.length lower [] (initialCapacities first width) = true)
    (hsort : masks.Pairwise (· ≤ ·)) (hbound : ∀ mask ∈ masks, lower ≤ mask ∧ mask < 2 ^ width)
    (hcol : ∀ j < width, attachmentDegree masks j = columnCapacity first j) :
    check masks = true := by
  simpa using checkRedPathMasksFrom_sound width check lower [] (initialCapacities first width) masks
    verified hsort hbound (by
      intro j hj
      have hi : j < width := by simpa [initialCapacities] using hj
      simp [initialCapacities, ← hcol j hi])

private def maskOnSix (mask : Fin 64) (i : Fin 6) : Bool := mask.val.testBit i.val

private def maskCardinality (mask : Fin 64) : Nat :=
  (List.finRange 6).countP (maskOnSix mask)

set_option maxRecDepth 8192 in
private theorem extend_six_mask : ∀ (mask : Fin 64) (cap : Fin 4),
    maskCardinality mask ≤ cap.val →
    ∃ new : Fin 64, maskCardinality new = cap.val ∧
      ∀ i : Fin 6, maskOnSix mask i = true → maskOnSix new i = true := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 150000000 in
private theorem four_row_checks :
    checkRedPathMasksFrom 4 (redPathCheck 3) 6 0 [] (initialCapacities 3 4) = true := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 500000000 in
private theorem five_row_checks :
    checkRedPathMasksFrom 5 (redPathCheck 4) 6 0 [] (initialCapacities 3 5) = true := by decide +kernel

private def overlapWithStart (width : Nat) (masks : List Nat) : Bool :=
  (List.range' 1 (width - 1)).all fun j => masks.any fun row => !row.testBit 0 && !row.testBit j

private def guardedPathCheck (first d : Nat) (masks : List Nat) : Bool :=
  if first = 4 ∧ overlapWithStart (d + 1) masks = false then true else redPathCheck d masks

set_option maxRecDepth 32768 in
set_option maxHeartbeats 500000000 in
private theorem special_row_checks :
    checkRedPathMasksFrom 5 (guardedPathCheck 4 4) 6 0 [] (initialCapacities 4 5) = true := by decide +kernel

/-- Lift a checked path from filled attachment profiles whose red edges
are present in the original graph. The exceptional two-neighbour
endpoint is permitted when every other vertex shares one of its neighbours. -/
private theorem Graph.six_side_red_path_of_filled (R : Graph n) {d first : Nat}
    (config : (first = 3 ∧ (d = 3 ∨ d = 4)) ∨ (first = 4 ∧ d = 4))
    (A : Fin 6 → Fin n) (outer : Fin (d + 1) → Fin n)
    (hA : Function.Injective A) (hO : Function.Injective outer) (hfresh : ∀ i j, A i ≠ outer j)
    (bits : Fin 6 → Fin (d + 1) → Bool)
    (hred : ∀ i j, bits i j = false → R.Adj (outer j) (A i))
    (hcol : ∀ j, (List.finRange 6).countP (fun i => bits i j) = columnCapacity first j.val)
    (sharing : first = 4 → ∀ j : Fin (d + 1), j ≠ 0 →
      ∃ i, bits i 0 = false ∧ bits i j = false) :
    ∃ path : R.SimplePath (2 * d) (outer 0) (outer (Fin.last d)),
      ∀ i, (∃ j, path.vertex i = A j) ∨ ∃ j, path.vertex i = outer j := by
  let mask (i : Fin 6) := packMask (bits i)
  let cmp (i j : Fin 6) := decide (mask i ≤ mask j)
  let order := (List.finRange 6).mergeSort cmp
  let masks := order.map mask
  have hp := List.mergeSort_perm (List.finRange 6) cmp
  have len : order.length = 6 := hp.length_eq.trans List.length_finRange
  have hmasks : masks.length = 6 := by simp [masks, len]
  have hn : order.Nodup := hp.nodup_iff.mpr (List.nodup_finRange 6)
  let index (i : Fin 6) := order[i.val]'(by rw [len]; exact i.isLt)
  have hinj : Function.Injective index := fun _ _ he => Fin.ext (hn.eq_of_getElem_eq _ _ he)
  have hsorted : masks.Pairwise (· ≤ ·) :=
    (List.pairwise_mergeSort (le := cmp)
      (fun i j l hij hjl => decide_eq_true (Nat.le_trans (of_decide_eq_true hij) (of_decide_eq_true hjl)))
      (fun i j => by simpa [cmp] using Nat.le_total (mask i) (mask j)) (List.finRange 6)).map mask
      (fun _ _ h => of_decide_eq_true h)
  have hbit (i : Fin 6) (j : Fin (d + 1)) : (mask i).testBit j.val = bits i j := packMask_bits (bits i) j
  have hcount (j : Fin (d + 1)) : attachmentDegree masks j.val = columnCapacity first j.val := by
    rw [attachmentDegree, show masks = order.map mask from rfl, List.countP_map, hp.countP_eq]
    rw [show (fun m : Nat => m.testBit j.val) ∘ mask = (fun i => bits i j) from
      funext (fun i => hbit i j)]
    exact hcol j
  have hbound : ∀ m ∈ masks, m < 2 ^ (d + 1) := by
    intro m hm
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp hm
    exact packMask_bound _
  have verified : guardedPathCheck first d masks = true := by
    apply checkRedPathMasks_sound first (d + 1) 0 (guardedPathCheck first d) masks _ hsorted
      (fun m hm => ⟨Nat.zero_le _, hbound m hm⟩) (fun j hj => hcount ⟨j, hj⟩)
    rw [hmasks]
    rcases config with ⟨rfl, rfl | rfl⟩ | ⟨rfl, rfl⟩
    · exact four_row_checks
    · exact five_row_checks
    · exact special_row_checks
  have hcheck : redPathCheck d masks = true := by
    by_cases h : first = 4
    · have shared : overlapWithStart (d + 1) masks = true := by
        apply List.all_eq_true.mpr
        intro v hv
        have hr := List.mem_range'_1.mp hv
        let j : Fin (d + 1) := ⟨v, by omega⟩
        have jn : j ≠ 0 := fun e => by have hv := congrArg Fin.val e; change v = 0 at hv; omega
        obtain ⟨i, hi, hj⟩ := sharing h j jn
        apply List.any_eq_true.mpr
        refine ⟨mask i, List.mem_map.mpr ⟨i, hp.mem_iff.mpr (List.mem_finRange i), rfl⟩, ?_⟩
        have lift0 := hbit i (0 : Fin (d + 1))
        have liftj := hbit i j
        change (mask i).testBit 0 = bits i 0 at lift0
        change (mask i).testBit v = bits i j at liftj
        simp [lift0, liftj, hi, hj]
      simpa [guardedPathCheck, h, shared] using verified
    · simpa [guardedPathCheck, h] using verified
  let vertices (v : Fin (7 + d)) := if hv : v.val < 6 then A (index ⟨v.val, hv⟩)
    else outer ⟨v.val - 6, by omega⟩
  have hleft (v) (h : (v : Fin (7 + d)).val < 6) : vertices v = A (index ⟨v.val, h⟩) := dite_eq_left h
  have hright (v) (h : ¬ (v : Fin (7 + d)).val < 6) :
      vertices v = outer ⟨v.val - 6, by omega⟩ := dite_eq_right h
  have hmask (i : Fin 6) : masks[i.val]?.getD 0 = mask (index i) := by
    rw [List.getElem?_eq_getElem (by rw [hmasks]; exact i.isLt), Option.getD_some]
    exact List.getElem_map mask
  have hvInj : Function.Injective vertices := by
    intro u v he
    by_cases hu : u.val < 6 <;> by_cases hv : v.val < 6
    · rw [hleft u hu, hleft v hv] at he
      exact Fin.ext (congrArg (fun i : Fin 6 => i.val) (hinj (hA he)))
    · rw [hleft u hu, hright v hv] at he
      exact False.elim (hfresh _ _ he)
    · rw [hright u hu, hleft v hv] at he
      exact False.elim (hfresh _ _ he.symm)
    · rw [hright u hu, hright v hv] at he
      have hc := congrArg (fun i : Fin (d + 1) => i.val) (hO he)
      exact Fin.ext (by change u.val - 6 = v.val - 6 at hc; omega)
  have rel (i : Fin 6) (j : Fin (d + 1)) (hr : (!(masks[i.val]?.getD 0).testBit j.val) = true) :
      R.Adj (outer j) (A (index i)) := by
    rw [hmask, hbit] at hr
    exact hred (index i) j (by simpa using hr)
  have hvEdge (u v) (he : redPathEdge d masks u v = true) : R.Adj (vertices u) (vertices v) := by
    by_cases hu : u.val < 6 <;> by_cases hv : v.val < 6
    · simp [redPathEdge, hu, hv] at he
    · rw [hleft u hu, hright v hv]
      simp only [redPathEdge, ite_eq_left hu, ite_eq_right hv] at he
      exact R.symmetric (rel ⟨u.val, hu⟩ ⟨v.val - 6, by omega⟩ he)
    · rw [hright u hu, hleft v hv]
      simp only [redPathEdge, ite_eq_right hu, ite_eq_left hv] at he
      exact rel ⟨v.val, hv⟩ ⟨u.val - 6, by omega⟩ he
    · simp [redPathEdge, hu, hv] at he
  obtain ⟨path, hmem⟩ := lift_checked_path vertices hvInj _ hvEdge _ _ _ _ hcheck
  have hstart : vertices (redPathStart d) = outer 0 := rfl
  have hfinish : vertices (redPathFinish d) = outer (Fin.last d) := by
    rw [hright _ (by simp [redPathFinish])]
    apply congrArg outer
    apply Fin.ext
    simp [redPathFinish]
  have hend (a b : Fin n) (ha : a = outer 0) (hb : b = outer (Fin.last d)) :
      (∃ path : R.SimplePath (2 * d) a b, ∀ i, (∃ j, path.vertex i = A j) ∨ ∃ j, path.vertex i = outer j) →
      ∃ path : R.SimplePath (2 * d) (outer 0) (outer (Fin.last d)),
        ∀ i, (∃ j, path.vertex i = A j) ∨ ∃ j, path.vertex i = outer j := fun h => ha ▸ hb ▸ h
  refine hend _ _ hstart hfinish ⟨path, fun i => ?_⟩
  obtain ⟨j, hj⟩ := hmem i
  by_cases h : j.val < 6
  · exact Or.inl ⟨index ⟨j.val, h⟩, hj.trans (hleft j h)⟩
  · exact Or.inr ⟨⟨j.val - 6, by omega⟩, hj.trans (hright j h)⟩

/-- Find a red alternating path on the six-side with given endpoints
and either four or five exterior vertices. Positions other than the
start miss at most two neighbours. The start may miss three. -/
private theorem Graph.six_side_red_path_of_length (R : Graph n) {d : Nat} (hd : d = 3 ∨ d = 4)
    (A : Fin 6 → Fin n) (outer : Fin (d + 1) → Fin n)
    (hA : Function.Injective A) (hO : Function.Injective outer) (hfresh : ∀ i j, A i ≠ outer j)
    (hdegree : ∀ j, 6 ≤ R.neighbourCountOn A (outer j) + (if j.val = 0 then 3 else 2)) :
    ∃ path : R.SimplePath (2 * d) (outer 0) (outer (Fin.last d)),
      ∀ i, (∃ j, path.vertex i = A j) ∨ ∃ j, path.vertex i = outer j := by
  classical
  let missing (j : Fin (d + 1)) (i : Fin 6) := !R.neighbourProfile A (outer j) i
  let fixed (j : Fin (d + 1)) : Fin 64 := ⟨packMask (missing j), packMask_bound _⟩
  have hfixed (j : Fin (d + 1)) (i : Fin 6) : maskOnSix (fixed j) i = missing j i :=
    packMask_bits _ _
  have extended (j : Fin (d + 1)) :
      ∃ new : Fin 64, maskCardinality new = columnCapacity 3 j.val ∧
        ∀ i : Fin 6, missing j i = true → maskOnSix new i = true := by
    let cap : Fin 4 := ⟨columnCapacity 3 j.val, by unfold columnCapacity; split <;> decide⟩
    have count : maskCardinality (fixed j) ≤ cap.val := by
      unfold maskCardinality
      rw [show maskOnSix (fixed j) = missing j from funext (hfixed j)]
      have h := List.length_eq_countP_add_countP (R.neighbourProfile A (outer j)) (l := List.finRange 6)
      simp only [List.length_finRange, decide_not, Bool.decide_coe] at h
      have degree := hdegree j
      rw [R.neighbourCountOn_eq_countP] at degree
      change _ ≤ columnCapacity 3 j.val
      unfold columnCapacity missing
      omega
    obtain ⟨new, hnew, hv⟩ := extend_six_mask (fixed j) cap count
    exact ⟨new, hnew, fun i hi => hv i ((hfixed j i).trans hi)⟩
  let padded (j : Fin (d + 1)) := Classical.choose (extended j)
  let bits (i : Fin 6) (j : Fin (d + 1)) := maskOnSix (padded j) i
  apply R.six_side_red_path_of_filled (Or.inl ⟨rfl, hd⟩) A outer hA hO hfresh bits ?_
    (fun j => (Classical.choose_spec (extended j)).1) (by intro h; contradiction)
  intro i j edge
  apply Classical.byContradiction
  intro hn
  have hm : missing j i = true := by simp [missing, Graph.neighbourProfile, hn]
  have yes := (Classical.choose_spec (extended j)).2 i hm
  change bits i j = true at yes
  simp [yes] at edge


theorem Graph.six_side_red_path (R : Graph n) {d : Nat} (hd : d = 3)
    (A : Fin 6 → Fin n) (outer : Fin (d + 1) → Fin n)
    (hA : Function.Injective A) (hO : Function.Injective outer) (hfresh : ∀ i j, A i ≠ outer j)
    (hdegree : ∀ j, 6 ≤ R.neighbourCountOn A (outer j) + (if j.val = 0 then 3 else 2)) :
    ∃ path : R.SimplePath (2 * d) (outer 0) (outer (Fin.last d)),
      ∀ i, (∃ j, path.vertex i = A j) ∨ ∃ j, path.vertex i = outer j :=
  R.six_side_red_path_of_length (Or.inl hd) A outer hA hO hfresh hdegree

/-- Order the chosen vertices with the exceptional endpoint first. -/
theorem Graph.six_side_path_from_endpoint (R : Graph n) {d : Nat} (hd : d = 3 ∨ d = 4)
    (A : Fin 6 → Fin n) (hA : Function.Injective A) (xs : List (Fin n)) (hxs : xs.Nodup)
    (hfresh : ∀ u ∈ xs, ∀ i, u ≠ A i) (hsize : d + 1 ≤ xs.length)
    (u v : Fin n) (hu : u ∈ xs) (hv : v ∈ xs) (huv : u ≠ v)
    (hstart : 3 ≤ R.neighbourCountOn A u)
    (hdegree : ∀ w ∈ xs, w ≠ u → 4 ≤ R.neighbourCountOn A w) :
    ∃ path : R.SimplePath (2 * d) u v, ∀ i, path.vertex i ∈ xs ∨ ∃ j, path.vertex i = A j := by
  obtain ⟨i, hi⟩ := exists_inList_of_mem hu
  obtain ⟨j, hj⟩ := exists_inList_of_mem hv
  let complete : Graph xs.length :=
    { Adj := (· ≠ ·), symmetric := Ne.symm, loopless := fun _ h => h rfl }
  have positive : 0 < d := by rcases hd with h | h <;> omega
  obtain ⟨order, _⟩ := complete.clique_paths id (fun _ _ h => h) (fun _ _ h => h)
    i j (fun h => huv (hi.symm.trans (h ▸ hj))) positive (by omega)
  let outer := inList xs ∘ order.vertex
  have houter : Function.Injective outer := fun _ _ he =>
    order.injective (inList_injective xs hxs he)
  have hfirst : outer 0 = u := (congrArg (inList xs) order.first).trans hi
  have hlast : outer (Fin.last d) = v := (congrArg (inList xs) order.last).trans hj
  obtain ⟨path, hmem⟩ := R.six_side_red_path_of_length hd A outer hA houter
    (fun i j => (hfresh _ (inList_mem xs (order.vertex j)) i).symm) (by
      intro j
      split
      · rename_i he
        have hj : j = 0 := Fin.ext he
        simpa [hj, hfirst] using (show 6 ≤ R.neighbourCountOn A u + 3 by omega)
      · rename_i he
        have distinct : outer j ≠ u := fun h => he (congrArg Fin.val (houter (h.trans hfirst.symm)))
        have bound := hdegree (outer j) (inList_mem xs (order.vertex j)) distinct
        omega)
  have hends (a b : Fin n) (ha : a = u) (hb : b = v) :
      (∃ path : R.SimplePath (2 * d) a b, ∀ i, path.vertex i ∈ xs ∨ ∃ j, path.vertex i = A j) →
      ∃ path : R.SimplePath (2 * d) u v, ∀ i, path.vertex i ∈ xs ∨ ∃ j, path.vertex i = A j :=
    fun h => ha ▸ hb ▸ h
  refine hends _ _ hfirst hlast ⟨path, fun t => ?_⟩
  rcases hmem t with h | ⟨s, hs⟩
  · exact Or.inr h
  · exact Or.inl (hs ▸ inList_mem xs (order.vertex s))

theorem Graph.six_side_red_path_in_list (R : Graph n) {d : Nat} (hd : d = 3)
    (A : Fin 6 → Fin n) (hA : Function.Injective A) (xs : List (Fin n)) (hxs : xs.Nodup)
    (hfresh : ∀ u ∈ xs, ∀ i, u ≠ A i) (hsize : d + 1 ≤ xs.length)
    (hdegree : ∀ u ∈ xs, 4 ≤ R.neighbourCountOn A u)
    (u v : Fin n) (hu : u ∈ xs) (hv : v ∈ xs) (huv : u ≠ v) :
    ∃ path : R.SimplePath (2 * d) u v, ∀ i, path.vertex i ∈ xs ∨ ∃ j, path.vertex i = A j :=
  R.six_side_path_from_endpoint (Or.inl hd) A hA xs hxs hfresh hsize u v hu hv huv
    (by have := hdegree u hu; omega) (fun w hw _ => hdegree w hw)

theorem Graph.independent_of_six_side_degree {R : Graph n} (havoid : ¬ R.ContainsC9)
    (A : Fin 6 → Fin n) (hA : Function.Injective A) (xs : List (Fin n)) (hxs : xs.Nodup)
    (hfresh : ∀ u ∈ xs, ∀ i, u ≠ A i) (hsize : 5 ≤ xs.length)
    (hdegree : ∀ u ∈ xs, 4 ≤ R.neighbourCountOn A u) :
    ∀ u ∈ xs, ∀ v ∈ xs, ¬ R.Adj u v := by
  intro u hu v hv edge
  have distinct : u ≠ v := fun h => R.loopless v (h ▸ edge)
  obtain ⟨path, _⟩ := R.six_side_path_from_endpoint (Or.inr rfl) A hA xs hxs hfresh hsize u v hu hv distinct
    (by have := hdegree u hu; omega) (fun w hw _ => hdegree w hw)
  exact havoid (R.containsC9_of_eight_path path (R.symmetric edge))

theorem Graph.no_cross_edge_via_six_side {R : Graph n} (havoid : ¬ R.ContainsC9)
    (C : Fin 6 → Fin n) (D : Fin r → Fin n)
    (hC : Function.Injective C) (hCD : ∀ i j, C i ≠ D j)
    (X : List (Fin n)) (hX : X.Nodup) (hlen : 4 ≤ X.length)
    (hXC : ∀ x ∈ X, ∀ i, x ≠ C i) (hXD : ∀ x ∈ X, ∀ j, x ≠ D j)
    (hdegree : ∀ u ∈ X, 4 ≤ R.neighbourCountOn C u)
    (x w y : Fin n) (hx : x ∈ X) (hw : w ∈ X) (hneq : x ≠ w)
    (hy : y ∉ X) (hyC : ∀ i, y ≠ C i) (hyD : ∀ j, y ≠ D j)
    (hwy : 1 ≤ R.commonNeighbourCountOn D w y) : ¬ R.Adj x y := by
  obtain ⟨path, hmem⟩ := R.six_side_red_path_in_list rfl C hC X hX hXC hlen hdegree x w hx hw hneq
  exact R.no_cross_edge_with_six_path havoid C D hCD X hXD x w y path hmem hy hyC hyD hwy

/-- The other orientation of the argument with two witnesses in W.
Here the longer red path uses representatives in the six-side. -/
theorem Stable14ExteriorGroups.no_cross_red_of_two_witnesses_on_left {colour : EdgeColouring 33}
    {S : Stable14Core colour} {hsym : ∀ u v, colour u v = colour v u} {red : Fin 3}
    (groups : Stable14ExteriorGroups S hsym red) (havoid : ¬ MonochromaticC9 colour)
    (hrb : red ≠ S.blue) (hrg : red ≠ S.green) (hbg : S.blue ≠ S.green)
    (hside : 7 ≤ S.rightSize) (hxsize : 4 ≤ groups.leftGroup.length)
    (w₁ w₂ : Fin 33) (hw₁ : w₁ ∈ groups.leftGroup) (hw₂ : w₂ ∈ groups.leftGroup)
    (hww : w₁ ≠ w₂)
    (hg₁ : (colourGraph colour hsym S.green).neighbourCountOn S.right w₁ ≤ 1)
    (hg₂ : (colourGraph colour hsym S.green).neighbourCountOn S.right w₂ ≤ 1) :
    ∀ x ∈ groups.leftGroup, ∀ y ∈ groups.rightGroup, ¬ (colourGraph colour hsym red).Adj x y := by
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
  have hyall := List.mem_append_right groups.leftGroup hy
  have elim (w : Fin 33) (hw : w ∈ groups.leftGroup) (hne : x ≠ w)
      (hg : G.neighbourCountOn S.right w ≤ 1) : ¬ R.Adj x y := by
    have hwAll := List.mem_append_left groups.rightGroup hw
    have hcount := colour_neighbourCountOn_sum colour hsym S.right w (rightFresh _ hwAll)
      red S.blue S.green hrb hrg hbg
    change R.neighbourCountOn S.right w + B.neighbourCountOn S.right w + G.neighbourCountOn S.right w =
      S.rightSize at hcount
    have hblue : B.neighbourCountOn S.right w ≤ 2 := (groups.blue_bound w hwAll).2
    have hyred : S.rightSize ≤ R.neighbourCountOn S.right y + 2 := groups.right_degree y hy
    have hlower := R.commonNeighbourCountOn_lower S.right w y
    exact R.no_cross_edge_via_six_side hno S.left S.right S.left_injective
      S.disjoint groups.leftGroup groups.left_nodup hxsize
      (fun u hu => leftFresh u (List.mem_append_left _ hu))
      (fun u hu => rightFresh u (List.mem_append_left _ hu))
      groups.left_degree x w y hx hw hne (fun he => groups.disjoint y he y hy rfl)
      (leftFresh y hyall) (rightFresh y hyall) (by omega)
  by_cases he : x = w₁
  · exact elim w₂ hw₂ (fun h => hww (he.symm.trans h)) hg₂
  · exact elim w₁ hw₁ he hg₁

/-- With seventeen eligible exterior vertices, the smaller group has four
vertices, forms a red clique, and lies on the six-side. -/
theorem Stable14ExteriorGroups.ordinary_reduction {colour : EdgeColouring 33}
    {S : Stable14Core colour} {hsym : ∀ u v, colour u v = colour v u} {red : Fin 3}
    (groups : Stable14ExteriorGroups S hsym red) (shape : S.HasCutShape hsym)
    (havoid : ¬ MonochromaticC9 colour)
    (hrb : red ≠ S.blue) (hrg : red ≠ S.green) (hbg : S.blue ≠ S.green)
    (hno15 : ¬ (colourGraph colour hsym red).HasIndependentSet 15) :
    let R := colourGraph colour hsym red
    let G := colourGraph colour hsym S.green
    groups.leftGroup.length = 4 ∧
      (∀ y ∈ groups.leftGroup, ∀ z ∈ groups.leftGroup, y ≠ z → R.Adj y z) ∧
      5 ≤ (groups.rightGroup.filter fun w => decide (G.neighbourCountOn S.left w ≤ 1)).length ∧
      (∀ x ∈ groups.rightGroup, ∀ y ∈ groups.leftGroup, ¬ R.Adj x y) := by
  dsimp
  let R := colourGraph colour hsym red
  let B := colourGraph colour hsym S.blue
  let G := colourGraph colour hsym S.green
  have hR : ¬ R.ContainsC9 := fun h => havoid ((monochromatic_iff_colour_graph colour hsym).mpr ⟨red, h⟩)
  have hB : ¬ B.ContainsC9 := fun h => havoid ((monochromatic_iff_colour_graph colour hsym).mpr ⟨S.blue, h⟩)
  let L := groups.leftGroup
  let P := groups.rightGroup
  have total : L.length + P.length = 17 := groups.size
  have order : 7 ≤ S.rightSize := by rcases shape with h | h <;> omega
  have ln : L.Nodup := groups.left_nodup
  have pn : P.Nodup := groups.right_nodup
  have disj : ∀ u ∈ L, ∀ v ∈ P, u ≠ v := groups.disjoint
  have fresh {u} (hu : u ∈ L ++ P) : (∀ i, u ≠ S.left i) ∧ (∀ j, u ≠ S.right j) := by
    obtain ⟨hl, hr⟩ := groups.outside u hu
    exact ⟨fun i => (hl i).symm, fun j => (hr j).symm⟩
  have li (h : 5 ≤ L.length) : ∀ u ∈ L, ∀ v ∈ L, ¬ R.Adj u v :=
    R.independent_of_six_side_degree hR S.left S.left_injective L ln
      (fun u hu => (fresh (List.mem_append_left P hu)).1) h groups.left_degree
  have pi (h : 5 ≤ P.length) : ∀ u ∈ P, ∀ v ∈ P, ¬ R.Adj u v :=
    groups.right_independent havoid h
  have six_count {w} (hw : w ∈ P) (hg : G.neighbourCountOn S.left w ≤ 1) :
      3 ≤ R.neighbourCountOn S.left w := by
    have ha := List.mem_append_right L hw
    have hc := colour_neighbourCountOn_sum colour hsym S.left w (fresh ha).1 red S.blue S.green hrb hrg hbg
    change R.neighbourCountOn S.left w + B.neighbourCountOn S.left w +
      G.neighbourCountOn S.left w = 6 at hc
    have hb := (groups.blue_bound w ha).1
    change B.neighbourCountOn S.left w ≤ 2 at hb
    omega
  have right_count {w} (hw : w ∈ L) (hg : G.neighbourCountOn S.right w ≤ 1) :
      S.rightSize ≤ R.neighbourCountOn S.right w + 3 := by
    have ha := List.mem_append_left P hw
    have hc := colour_neighbourCountOn_sum colour hsym S.right w (fresh ha).2 red S.blue S.green hrb hrg hbg
    change R.neighbourCountOn S.right w + B.neighbourCountOn S.right w +
      G.neighbourCountOn S.right w = S.rightSize at hc
    have hb := (groups.blue_bound w ha).2
    change B.neighbourCountOn S.right w ≤ 2 at hb
    omega
  by_cases large : 9 ≤ P.length
  · let p (v : Fin 33) := decide (G.neighbourCountOn S.left v ≤ 1)
    have hZi (x) (hx : x ∈ P) (y) (hy : y ∈ P) (hne : x ≠ y)
        (hxz : p x = false) (hyz : p y = false) : B.Adj x y := by
      obtain ⟨xL, xR⟩ := groups.outside x (List.mem_append_right L hx)
      obtain ⟨yL, yR⟩ := groups.outside y (List.mem_append_right L hy)
      have hxg : ¬ G.neighbourCountOn S.left x ≤ 1 := of_decide_eq_false hxz
      have hyg : ¬ G.neighbourCountOn S.left y ≤ 1 := of_decide_eq_false hyz
      exact adj_blue_of_no_red_green hrb hrg hbg hne (pi (by omega) x hx y hy)
        (S.no_green_edge_same_side hsym shape havoid x y xL xR yL yR (Or.inl ⟨by change 1 ≤ G.neighbourCountOn S.left x; omega,
          by change 2 ≤ G.neighbourCountOn S.left y; omega⟩))
    have cross (x) (hx : x ∈ P) (y) (hy : y ∈ L) (w) (hw : w ∈ P)
        (hp : p w = true) (hne : x ≠ w) : ¬ R.Adj x y := by
      have hwy := R.commonNeighbourCountOn_lower S.left w y
      have hwdeg := six_count hw (of_decide_eq_true hp)
      have hydeg := groups.left_degree y hy
      change 4 ≤ R.neighbourCountOn S.left y at hydeg
      exact R.no_cross_edge_via_group hR S.right S.left S.right_injective
        (fun j i => (S.disjoint i j).symm) P pn (by omega)
        (fun u hu => (fresh (List.mem_append_right L hu)).2)
        (fun u hu => (fresh (List.mem_append_right L hu)).1)
        (fun u hu v hv h => Nat.le_trans (by decide : 3 ≤ 4) (groups.right_common u hu v hv h))
        x w y hx hw hne (fun hm => disj y hy y hm rfl)
        (fresh (List.mem_append_left P hy)).2 (fresh (List.mem_append_left P hy)).1 (by omega)
    have special (len : 8 ≤ L.length) (w) (hw : w ∈ P) (hp : p w = true)
        (y) (hy : y ∈ L) : ¬ R.Adj w y := by
      intro edge
      have nodup : (w :: L).Nodup := List.nodup_cons.mpr ⟨fun hm => disj w hm w hw rfl, ln⟩
      obtain ⟨path, _⟩ := R.six_side_path_from_endpoint (Or.inr rfl) S.left S.left_injective
        (w :: L) nodup (by
          intro v hv
          rcases List.mem_cons.mp hv with rfl | h
          · exact (fresh (List.mem_append_right L hw)).1
          · exact (fresh (List.mem_append_left P h)).1) (by simp; omega)
        w y (by simp) (List.mem_cons_of_mem _ hy) (disj y hy w hw).symm
        (six_count hw (of_decide_eq_true hp)) (by
          intro v hv hne
          exact groups.left_degree v ((List.mem_cons.mp hv).resolve_left hne))
      exact hR (R.containsC9_of_eight_path path (R.symmetric edge))
    exact stable14_groups_reduce hB hno15 P L pn ln
      (fun x hx y hy => (disj y hy x hx).symm) (by omega) large (pi (by omega)) li p hZi cross special
  · have largeL : 9 ≤ L.length := by omega
    let p (v : Fin 33) := decide (G.neighbourCountOn S.right v ≤ 1)
    have hZi (x) (hx : x ∈ L) (y) (hy : y ∈ L) (hne : x ≠ y)
        (hxz : p x = false) (hyz : p y = false) : B.Adj x y := by
      obtain ⟨xL, xR⟩ := groups.outside x (List.mem_append_left P hx)
      obtain ⟨yL, yR⟩ := groups.outside y (List.mem_append_left P hy)
      have hxg : ¬ G.neighbourCountOn S.right x ≤ 1 := of_decide_eq_false hxz
      have hyg : ¬ G.neighbourCountOn S.right y ≤ 1 := of_decide_eq_false hyz
      exact adj_blue_of_no_red_green hrb hrg hbg hne (li (by omega) x hx y hy)
        (S.no_green_edge_same_side hsym shape havoid x y xL xR yL yR (Or.inr ⟨by change 1 ≤ G.neighbourCountOn S.right x; omega,
          by change 2 ≤ G.neighbourCountOn S.right y; omega⟩))
    have common {w y} (hw : w ∈ L) (hy : y ∈ P) (hp : p w = true) :
        2 ≤ R.commonNeighbourCountOn S.right w y := by
      have ha := R.commonNeighbourCountOn_lower S.right w y
      have hb := right_count hw (of_decide_eq_true hp)
      have hc := groups.right_degree y hy
      change S.rightSize ≤ R.neighbourCountOn S.right y + 2 at hc
      omega
    have cross (x) (hx : x ∈ L) (y) (hy : y ∈ P) (w) (hw : w ∈ L)
        (hp : p w = true) (hne : x ≠ w) : ¬ R.Adj x y :=
      R.no_cross_edge_via_six_side hR S.left S.right S.left_injective S.disjoint L ln (by omega)
        (fun v hv => (fresh (List.mem_append_left P hv)).1)
        (fun v hv => (fresh (List.mem_append_left P hv)).2)
        groups.left_degree x w y hx hw hne (fun hm => disj y hm y hy rfl)
        (fresh (List.mem_append_right L hy)).1 (fresh (List.mem_append_right L hy)).2
        (by have := common hw hy hp; omega)
    have special (len : 8 ≤ P.length) (w) (hw : w ∈ L) (hp : p w = true)
        (y) (hy : y ∈ P) : ¬ R.Adj w y :=
      R.no_edge_from_special hR S.right S.right_injective P pn (by omega)
        (fun v hv => (fresh (List.mem_append_right L hv)).2) groups.right_common
        w y (fun hm => disj w hw w hm rfl) (fresh (List.mem_append_left P hw)).2 hy
        (fun v hv => by have := common hw hv hp; omega)
    obtain ⟨hfour, clique, hW, _⟩ :=
      stable14_groups_reduce hB hno15 L P ln pn disj total largeL (li (by omega)) pi p hZi cross special
    let W := L.filter p
    change 5 ≤ W.length at hW
    have wn : W.Nodup := ln.filter _
    obtain ⟨w₁, hw₁, _⟩ := find_outside (used := []) wn (by simp; omega)
    obtain ⟨w₂, hw₂, hww⟩ := find_outside (used := [w₁]) wn (by simp; omega)
    obtain ⟨y₁, hy₁, _⟩ := find_outside (used := []) pn (by simp; omega)
    obtain ⟨y₂, hy₂, hyy⟩ := find_outside (used := [y₁]) pn (by simp; omega)
    have hl₁ : w₁ ∈ L ∧ p w₁ = true := List.mem_filter.mp hw₁
    have hl₂ : w₂ ∈ L ∧ p w₂ = true := List.mem_filter.mp hw₂
    have hn : y₁ ≠ y₂ := fun h => hyy (List.mem_singleton.mpr h.symm)
    have nonedge := R.no_edge_in_second_group hR S.left S.right S.left_injective S.right_injective
      S.disjoint L ln (by omega)
      (fun v hv => (fresh (List.mem_append_left P hv)).1)
      (fun v hv => (fresh (List.mem_append_left P hv)).2)
      (by
        intro u hu v hv _
        have h := R.commonNeighbourCountOn_lower S.left u v
        have h₁ := groups.left_degree u hu
        have h₂ := groups.left_degree v hv
        change 4 ≤ R.neighbourCountOn S.left u at h₁
        change 4 ≤ R.neighbourCountOn S.left v at h₂
        omega)
      w₁ w₂ y₁ y₂ hl₁.1 hl₂.1 (fun h => hww (List.mem_singleton.mpr h.symm))
      (fun h => disj y₁ h y₁ hy₁ rfl) (fun h => disj y₂ h y₂ hy₂ rfl)
      (fresh (List.mem_append_right L hy₁)).1 (fresh (List.mem_append_right L hy₂)).1
      (fresh (List.mem_append_right L hy₁)).2 (fresh (List.mem_append_right L hy₂)).2
      (by have := common hl₁.1 hy₁ hl₁.2; omega) (common hl₂.1 hy₂ hl₂.2)
    exact False.elim (nonedge (clique y₁ hy₁ y₂ hy₂ hn))

/-- For the red four-clique, any red representatives between W and Y
are the same label on the six-side. -/
private theorem Stable14Core.uniform_representative {colour : EdgeColouring 33} (S : Stable14Core colour)
    (hsym : ∀ u v, colour u v = colour v u) (red : Fin 3)
    (hR : ¬ (colourGraph colour hsym red).ContainsC9)
    (X Y W : List (Fin 33)) (hX : X.Nodup) (hY : Y.Nodup) (hW : W.Nodup)
    (sizeX : 3 ≤ X.length) (sizeY : 3 ≤ Y.length) (sizeW : 3 ≤ W.length)
    (hWX : W ⊆ X) (disj : ∀ y ∈ Y, ∀ x ∈ X, y ≠ x)
    (freshL : ∀ u ∈ Y ++ X, ∀ i, u ≠ S.left i)
    (freshR : ∀ u ∈ Y ++ X, ∀ i, u ≠ S.right i)
    (commonX : ∀ u ∈ X, ∀ v ∈ X, u ≠ v →
      2 ≤ (colourGraph colour hsym red).commonNeighbourCountOn S.right u v)
    (commonWY : ∀ w ∈ W, ∀ y ∈ Y,
      1 ≤ (colourGraph colour hsym red).commonNeighbourCountOn S.left w y)
    (redY : ∀ y ∈ Y, ∀ z ∈ Y, y ≠ z → (colourGraph colour hsym red).Adj y z) :
    let R := colourGraph colour hsym red
    ∃ d : Fin 6, ∀ w ∈ W, ∀ y ∈ Y, ∀ i,
      (R.Adj w (S.left i) ∧ R.Adj y (S.left i)) ↔ i = d := by
  let R := colourGraph colour hsym red
  have existsRep {w y} (hw : w ∈ W) (hy : y ∈ Y) :
      ∃ i, R.Adj w (S.left i) ∧ R.Adj y (S.left i) := by
    obtain ⟨i,hi,hj,_⟩ := R.exists_commonNeighbourOn_avoiding S.left w y []
      (Nat.lt_of_lt_of_le (by decide : 0 < 1) (commonWY w hw y hy))
    exact ⟨i,hi,hj⟩
  have sameRep {w w' y y'} (hw : w ∈ W) (hw' : w' ∈ W) (hne : w ≠ w')
      (hy : y ∈ Y) (hy' : y' ∈ Y) (hyy : y ≠ y') (i j : Fin 6)
      (hiw : R.Adj w (S.left i)) (hiy : R.Adj y (S.left i))
      (hjw : R.Adj w' (S.left j)) (hjy : R.Adj y' (S.left j)) : i = j := by
    apply Classical.byContradiction
    intro ne
    exact R.no_edge_in_second_group_of_representatives hR S.right S.left S.right_injective
      S.left_injective (fun a b => (S.disjoint b a).symm) X hX sizeX
      (fun u hu => freshR u (List.mem_append_right Y hu)) (fun u hu => freshL u (List.mem_append_right Y hu))
      commonX w w' y y' (hWX hw) (hWX hw') hne (fun hm => disj y hy y hm rfl)
      (fun hm => disj y' hy' y' hm rfl) (freshR y (List.mem_append_left X hy))
      (freshR y' (List.mem_append_left X hy')) (freshL y (List.mem_append_left X hy))
      (freshL y' (List.mem_append_left X hy')) i j ne hiw hiy hjw hjy (redY y hy y' hy' hyy)
  obtain ⟨w₀, hw₀, _⟩ := find_outside (used := []) hW (by simp; omega)
  obtain ⟨y₀, hy₀, _⟩ := find_outside (used := []) hY (by simp; omega)
  obtain ⟨d, hdw, hdy⟩ := existsRep hw₀ hy₀
  refine ⟨d, fun w hw y hy i => ?_⟩
  have same (j : Fin 6) (hj : R.Adj w (S.left j) ∧ R.Adj y (S.left j)) : j = d := by
    obtain ⟨w', hw', hww'⟩ := find_outside (used := [w,w₀]) hW (by simp; omega)
    obtain ⟨y', hy', hyy'⟩ := find_outside (used := [y,y₀]) hY (by simp; omega)
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hww' hyy'
    obtain ⟨k, hkw, hky⟩ := existsRep hw' hy'
    exact (sameRep hw hw' (Ne.symm hww'.1) hy hy' (Ne.symm hyy'.1) j k hj.1 hj.2 hkw hky).trans
      (sameRep hw₀ hw' (Ne.symm hww'.2) hy₀ hy' (Ne.symm hyy'.2) d k hdw hdy hkw hky).symm
  refine ⟨same i, fun hi => ?_⟩
  obtain ⟨j, hjw, hjy⟩ := existsRep hw hy
  exact ((same j ⟨hjw,hjy⟩).trans hi.symm) ▸ ⟨hjw,hjy⟩

/-- Green edges across W and Y make W independent in green. All
vertices of X then form a blue clique. -/
private theorem Stable14Core.contradiction_of_green_witnesses {colour : EdgeColouring 33} (S : Stable14Core colour)
    (hsym : ∀ u v, colour u v = colour v u) (shape : S.HasCutShape hsym)
    (havoid : ¬ MonochromaticC9 colour) (red : Fin 3)
    (hrb : red ≠ S.blue) (hrg : red ≠ S.green) (hbg : S.blue ≠ S.green)
    (X Y : List (Fin 33)) (hX : X.Nodup) (hY : Y.Nodup)
    (sizeX : 9 ≤ X.length) (sizeY : 4 ≤ Y.length)
    (outside : ∀ u ∈ X, (∀ i, S.left i ≠ u) ∧ (∀ j, S.right j ≠ u))
    (disj : ∀ y ∈ Y, ∀ u ∈ X, y ≠ u)
    (hXi : ∀ u ∈ X, ∀ v ∈ X, ¬ (colourGraph colour hsym red).Adj u v)
    (hW : 5 ≤ (X.filter fun w => decide
      ((colourGraph colour hsym S.green).neighbourCountOn S.left w ≤ 1)).length)
    (hWpositive : ∀ w ∈ X, (colourGraph colour hsym S.green).neighbourCountOn S.left w ≤ 1 →
      1 ≤ (colourGraph colour hsym S.green).neighbourCountOn S.left w)
    (crossWY : ∀ w ∈ X, (colourGraph colour hsym S.green).neighbourCountOn S.left w ≤ 1 →
      ∀ y ∈ Y, (colourGraph colour hsym S.green).Adj w y) : False := by
  let G := colourGraph colour hsym S.green
  let B := colourGraph colour hsym S.blue
  let W := X.filter fun w => decide (G.neighbourCountOn S.left w ≤ 1)
  have wsize : 5 ≤ W.length := hW
  have wmem {w} (hw : w ∈ W) : w ∈ X ∧ G.neighbourCountOn S.left w ≤ 1 :=
    ⟨(List.mem_filter.mp hw).1, of_decide_eq_true (List.mem_filter.mp hw).2⟩
  have nodupW : W.Nodup := hX.filter _
  have avoid (c : Fin 3) : ¬ (colourGraph colour hsym c).ContainsC9 :=
    fun h => havoid ((monochromatic_iff_colour_graph colour hsym).mpr ⟨c,h⟩)
  have greenSmall {w z} (hw : w ∈ W) (hz : z ∈ W) : ¬ G.Adj w z := by
    intro he
    have hne : w ≠ z := fun e => G.loopless z (e ▸ he)
    let y := inList Y
    have hc (u) (hu : u ∈ W) (v) (hv : v ∈ W) (_ : u ≠ v) :
        4 ≤ G.commonNeighbourCountOn y u v := by
      have full : ∀ x ∈ W, G.neighbourCountOn y x = Y.length := by
        intro x hx
        rw [G.neighbourCountOn_eq_countP]
        refine Eq.trans (List.countP_eq_length.mpr ?_) List.length_finRange
        intro i _
        simpa [Graph.neighbourProfile, y] using crossWY x (wmem hx).1 (wmem hx).2 _ (inList_mem Y i)
      have hsum := G.commonNeighbourCountOn_lower y u v
      change G.neighbourCountOn y u + G.neighbourCountOn y v ≤
        Y.length + G.commonNeighbourCountOn y u v at hsum
      rw [full u hu, full v hv] at hsum
      omega
    obtain ⟨p, _⟩ := G.alternating_path_in_list y (inList_injective Y hY) W nodupW
      (fun x hx i => (disj _ (inList_mem Y i) x (wmem hx).1).symm)
      wsize hc w z hw hz hne (by decide : 0 < 4)
    exact (avoid S.green) (G.containsC9_of_eight_path p (G.symmetric he))
  have notInW {v} (hv : v ∈ X) (hn : v ∉ W) : 2 ≤ G.neighbourCountOn S.left v := by
    have hn' : ¬ G.neighbourCountOn S.left v ≤ 1 := fun h =>
      hn (List.mem_filter.mpr ⟨hv, decide_eq_true h⟩)
    omega
  have atLeastOne {v} (hv : v ∈ X) : 1 ≤ G.neighbourCountOn S.left v := by
    by_cases h : v ∈ W
    · exact hWpositive v hv (wmem h).2
    · exact Nat.le_trans (by decide : 1 ≤ 2) (notInW hv h)
  have greenLarge {u v} (hu : u ∈ X) (hv : v ∈ X) : ¬ G.Adj u v := by
    have up := outside u hu
    have vp := outside v hv
    by_cases h : v ∈ W
    · by_cases h' : u ∈ W
      · exact greenSmall h' h
      · exact fun edge => S.no_green_edge_same_side hsym shape havoid v u vp.1 vp.2 up.1 up.2
          (Or.inl ⟨atLeastOne hv, notInW hu h'⟩) (G.symmetric edge)
    · exact S.no_green_edge_same_side hsym shape havoid u v up.1 up.2 vp.1 vp.2
        (Or.inl ⟨atLeastOne hu, notInW hv h⟩)
  exact (avoid S.blue) (B.containsC9_of_clique_list X hX sizeX
    (fun u hu v hv he => adj_blue_of_no_red_green hrb hrg hbg he (hXi u hu v hv) (greenLarge hu hv)))

private theorem Stable14Core.finishes_ordinary_witnesses {colour : EdgeColouring 33} (S : Stable14Core colour)
    (hsym : ∀ u v, colour u v = colour v u) (shape : S.HasCutShape hsym)
    (havoid : ¬ MonochromaticC9 colour) (red : Fin 3)
    (hrb : red ≠ S.blue) (hrg : red ≠ S.green) (hbg : S.blue ≠ S.green)
    (X Y : List (Fin 33)) (nodupX : X.Nodup) (nodupY : Y.Nodup)
    (hX : X.length = 13) (hY : Y.length = 4)
    (outside : ∀ u ∈ Y ++ X, (∀ i, S.left i ≠ u) ∧ (∀ j, S.right j ≠ u))
    (disjoint : ∀ y ∈ Y, ∀ x ∈ X, y ≠ x)
    (leftGreen : ∀ y ∈ Y, ∀ i, ¬ (colourGraph colour hsym S.green).Adj y (S.left i))
    (leftDegree : ∀ y ∈ Y, 4 ≤ (colourGraph colour hsym red).neighbourCountOn S.left y)
    (rightCommon : ∀ u ∈ X, ∀ v ∈ X, u ≠ v →
      4 ≤ (colourGraph colour hsym red).commonNeighbourCountOn S.right u v)
    (redX : ∀ u ∈ X, ∀ v ∈ X, ¬ (colourGraph colour hsym red).Adj u v)
    (redY : ∀ u ∈ Y, ∀ v ∈ Y, u ≠ v → (colourGraph colour hsym red).Adj u v)
    (cross : ∀ x ∈ X, ∀ y ∈ Y, ¬ (colourGraph colour hsym red).Adj x y)
    (wsize : 5 ≤ (X.filter fun w => decide
      ((colourGraph colour hsym S.green).neighbourCountOn S.left w ≤ 1)).length)
    (blueW : ∀ w ∈ X, (colourGraph colour hsym S.green).neighbourCountOn S.left w ≤ 1 →
      (colourGraph colour hsym S.blue).neighbourCountOn S.left w ≤ 2) : False := by
  classical
  let R := colourGraph colour hsym red
  let B := colourGraph colour hsym S.blue
  let G := colourGraph colour hsym S.green
  let W := X.filter fun w => decide (G.neighbourCountOn S.left w ≤ 1)
  have hW : 5 ≤ W.length := wsize
  have nodupW : W.Nodup := nodupX.filter _
  have memW {w} (hw : w ∈ W) : w ∈ X ∧ G.neighbourCountOn S.left w ≤ 1 := by
    simpa [W] using List.mem_filter.mp hw
  have avoid (c : Fin 3) : ¬ (colourGraph colour hsym c).ContainsC9 :=
    fun h => havoid ((monochromatic_iff_colour_graph colour hsym).mpr ⟨c, h⟩)
  have fresh {z} (hm : z ∈ Y ++ X) :
      (∀ i, z ≠ S.left i) ∧ (∀ j, z ≠ S.right j) := by
    obtain ⟨l, r⟩ := outside z hm
    exact ⟨fun i => (l i).symm, fun j => (r j).symm⟩
  have degreeSum {u} (hu : u ∈ Y ++ X) : R.neighbourCountOn S.left u +
      B.neighbourCountOn S.left u + G.neighbourCountOn S.left u = 6 :=
    colour_neighbourCountOn_sum colour hsym S.left u (fresh hu).1 red S.blue S.green hrb hrg hbg
  have redCountW {w} (hw : w ∈ W) : 3 ≤ R.neighbourCountOn S.left w := by
    have hg := (memW hw).2
    have ha := List.mem_append_right Y (memW hw).1
    have hc := degreeSum ha
    have hb : B.neighbourCountOn S.left w ≤ 2 := blueW w (memW hw).1 (memW hw).2
    omega
  have commonWY (w) (hw : w ∈ W) (y) (hy : y ∈ Y) :
      1 ≤ R.commonNeighbourCountOn S.left w y := by
    have hdw := redCountW hw
    have hdy := leftDegree y hy
    change 4 ≤ R.neighbourCountOn S.left y at hdy
    have hh := R.commonNeighbourCountOn_lower S.left w y
    omega
  obtain ⟨d, allRep⟩ := S.uniform_representative hsym red (avoid red) X Y W
    nodupX nodupY nodupW (by omega) (by omega) (by omega)
    (fun _ h => (memW h).1) disjoint (fun _ h => (fresh h).1) (fun _ h => (fresh h).2)
    (fun u hu v hv h => Nat.le_trans (by decide : 2 ≤ 4) (rightCommon u hu v hv h))
    commonWY redY
  obtain ⟨w₀, hw₀, _⟩ := find_outside (used := []) nodupW (by simp; omega)
  obtain ⟨y₀, hy₀, _⟩ := find_outside (used := []) nodupY (by simp; omega)
  have attained {w y} (hw : w ∈ W) (hy : y ∈ Y) :=
    R.neighbour_of_singleton_overlap S.left w y d (by
      have h₁ := redCountW hw
      have h₂ := leftDegree y hy
      change 4 ≤ R.neighbourCountOn S.left y at h₂
      omega) (allRep w hw y hy)
  have tightW {w} (hw : w ∈ W) : B.neighbourCountOn S.left w = 2 ∧ G.neighbourCountOn S.left w = 1 := by
    have p := (memW hw).2
    have ha := List.mem_append_right Y (memW hw).1
    have hs := degreeSum ha
    have hB : B.neighbourCountOn S.left w ≤ 2 := blueW w (memW hw).1 (memW hw).2
    have hr := (attained hw hy₀).1
    have hy := leftDegree y₀ hy₀
    change 4 ≤ R.neighbourCountOn S.left y₀ at hy
    omega
  have tightY {y} (hy : y ∈ Y) : B.neighbourCountOn S.left y = 2 := by
    have hs := degreeSum (List.mem_append_left X hy)
    rw [(G.neighbourCountOn_eq_zero S.left y).mpr (leftGreen y hy)] at hs
    have hr := (attained hw₀ hy).1
    have hw := redCountW hw₀
    have hydeg := leftDegree y hy
    change 4 ≤ R.neighbourCountOn S.left y at hydeg
    omega
  have redForY {y z} (hy : y ∈ Y) (hz : z ∈ Y) (i : Fin 6) :
      R.Adj y (S.left i) ↔ R.Adj z (S.left i) :=
    ((attained hw₀ hy).2 i).trans ((attained hw₀ hz).2 i).symm
  have blueForY {y z} (hy : y ∈ Y) (hz : z ∈ Y) (i : Fin 6) :
      B.Adj y (S.left i) → B.Adj z (S.left i) := fun he =>
    adj_blue_of_no_red_green hrb hrg hbg ((fresh (List.mem_append_left X hz)).1 i)
      (fun hzRed => hrb (((redForY hy hz i).mpr hzRed).2.symm.trans he.2))
      (leftGreen z hz i)
  have greenCross {w y} (hw : w ∈ W) (hy : y ∈ Y) : G.Adj w y := by
    have wf := fresh (List.mem_append_right Y (memW hw).1)
    have yf := fresh (List.mem_append_left X hy)
    have hwyn : w ≠ y := (disjoint y hy w (memW hw).1).symm
    obtain ⟨z, hz, hzy⟩ := find_outside (used := [y]) nodupY (by simp; omega)
    have zf := fresh (List.mem_append_left X hz)
    have hyzn : y ≠ z := fun h => hzy (List.mem_singleton.mpr h.symm)
    obtain ⟨q, hq, _⟩ := B.exists_neighbourOn_avoiding S.left y [] (by simp; rw [tightY hy]; decide)
    obtain ⟨r, hr, hrq⟩ := B.exists_neighbourOn_avoiding S.left y [q] (by simp; rw [tightY hy]; decide)
    obtain ⟨p, hp, _⟩ := B.exists_neighbourOn_avoiding S.left w [] (by simp; rw [(tightW hw).1]; decide)
    have distinct (i : Fin 6) (hb : B.Adj y (S.left i)) : p ≠ i := by
      intro he
      subst i
      have hyRed : R.Adj y (S.left p) :=
        ((attained hw hy).2 p).mpr (Or.inl (fun e => hrb (e.2.symm.trans hp.2)))
      exact hrb (hyRed.2.symm.trans hb.2)
    have hnB := B.no_blue_edge_from_shared_pair (avoid S.blue) S.left S.left_injective
      (fun i j hij => ⟨fun he => hij (S.left_injective he), S.left_clique i j hij⟩)
      w y z hwyn (disjoint z hz w (memW hw).1).symm hyzn wf.1 yf.1 zf.1 p q r
      (distinct q hq) (distinct r hr) (fun he => hrq (List.mem_singleton.mpr he.symm))
      hp (blueForY hy hz q hq) (blueForY hy hz r hr) hr
    exact adj_blue_of_no_red_green hrg hrb hbg.symm hwyn (cross w (memW hw).1 y hy) hnB
  exact S.contradiction_of_green_witnesses hsym shape havoid red hrb hrg hbg X Y nodupX
    nodupY (by omega) (by omega) (fun u hu => outside u (List.mem_append_right Y hu))
    disjoint redX wsize
    (fun w hw hg => by
      have hw' : w ∈ W := List.mem_filter.mpr ⟨hw,decide_eq_true hg⟩
      have eq := (tightW hw').2
      change 1 ≤ G.neighbourCountOn S.left w
      rw [eq]
      exact Nat.le_refl 1)
    (fun w hw hg y hy => greenCross (List.mem_filter.mpr ⟨hw,decide_eq_true hg⟩) hy)

theorem Stable14ExteriorGroups.ordinary_contradiction {colour : EdgeColouring 33}
    {S : Stable14Core colour} {hsym : ∀ u v, colour u v = colour v u} {red : Fin 3}
    (groups : Stable14ExteriorGroups S hsym red) (shape : S.HasCutShape hsym)
    (havoid : ¬ MonochromaticC9 colour)
    (hrb : red ≠ S.blue) (hrg : red ≠ S.green) (hbg : S.blue ≠ S.green)
    (hno15 : ¬ (colourGraph colour hsym red).HasIndependentSet 15) : False := by
  obtain ⟨hY, redY, hW, cross⟩ := groups.ordinary_reduction shape havoid hrb hrg hbg hno15
  have total := groups.size
  have hX : groups.rightGroup.length = 13 := by omega
  exact S.finishes_ordinary_witnesses hsym shape havoid red hrb hrg hbg groups.rightGroup groups.leftGroup
    groups.right_nodup groups.left_nodup hX hY groups.outside groups.disjoint groups.left_green
    groups.left_degree groups.right_common (groups.right_independent havoid (by omega))
    redY cross hW (fun w hw _ => (groups.blue_bound w (List.mem_append_right _ hw)).1)

set_option maxRecDepth 8192 in
private theorem extend_six_mask_protecting : ∀ (mask : Fin 64) (i : Fin 6),
    maskCardinality mask ≤ 2 → maskOnSix mask i = false →
    ∃ new : Fin 64, maskCardinality new = 2 ∧ maskOnSix new i = false ∧
      ∀ j : Fin 6, maskOnSix mask j = true → maskOnSix new j = true := by decide +kernel

/-- The distinguished start has two neighbours and shares at least one
with each of the four other vertices. Every other vertex has at least
four neighbours. -/
theorem Graph.six_side_path_with_two_at_start (R : Graph n)
    (A : Fin 6 → Fin n) (outer : Fin 5 → Fin n)
    (hA : Function.Injective A) (hO : Function.Injective outer) (fresh : ∀ i j, A i ≠ outer j)
    (degree : R.neighbourCountOn A (outer 0) = 2)
    (others : ∀ j, j ≠ 0 → 4 ≤ R.neighbourCountOn A (outer j))
    (common : ∀ j, j ≠ 0 → 1 ≤ R.commonNeighbourCountOn A (outer 0) (outer j)) :
    Nonempty (R.SimplePath 8 (outer 0) (outer 4)) := by
  classical
  let missing (j : Fin 5) (i : Fin 6) := !R.neighbourProfile A (outer j) i
  let fixed (j : Fin 5) : Fin 64 := ⟨packMask (missing j), packMask_bound _⟩
  have hfixed (j : Fin 5) (i : Fin 6) : maskOnSix (fixed j) i = missing j i := packMask_bits _ _
  have counts (j : Fin 5) : R.neighbourCountOn A (outer j) + maskCardinality (fixed j) = 6 := by
    unfold maskCardinality
    rw [show maskOnSix (fixed j) = missing j from funext (hfixed j), R.neighbourCountOn_eq_countP]
    simpa [missing] using
      (List.length_eq_countP_add_countP (R.neighbourProfile A (outer j)) (l := List.finRange 6)).symm
  have choices (j : Fin 5) : ∃ new : Fin 64, maskCardinality new = columnCapacity 4 j.val ∧
      (∀ i : Fin 6, missing j i = true → maskOnSix new i = true) ∧
      (j = 0 → new = fixed 0) ∧
      (j ≠ 0 → ∃ i, maskOnSix (fixed 0) i = false ∧ maskOnSix new i = false) := by
    by_cases he : j = 0
    · subst j
      refine ⟨fixed 0, ?_, fun i h => (hfixed 0 i).trans h, fun _ => rfl, fun h => False.elim (h rfl)⟩
      have h := counts 0
      have count : maskCardinality (fixed 0) = 4 := by omega
      exact count
    · have hn : j.val ≠ 0 := fun h => he (Fin.ext h)
      have h := counts j
      have hl := others j he
      obtain ⟨i, a, b, _⟩ := R.exists_commonNeighbourOn_avoiding A (outer 0) (outer j) [] (by
        simp
        exact common j he)
      have av : maskOnSix (fixed 0) i = false := by
        simp [hfixed, missing, Graph.neighbourProfile, a]
      have bv : maskOnSix (fixed j) i = false := by
        simp [hfixed, missing, Graph.neighbourProfile, b]
      obtain ⟨new, hc, hi, hsub⟩ := extend_six_mask_protecting (fixed j) i (by omega) bv
      exact ⟨new, by simpa [columnCapacity, hn] using hc,
        fun k hk => hsub k ((hfixed j k).trans hk), fun hn => False.elim (he hn), fun _ => ⟨i,av,hi⟩⟩
  let new (j : Fin 5) := Classical.choose (choices j)
  let bits (i : Fin 6) (j : Fin 5) := maskOnSix (new j) i
  have coeff (j : Fin 5) : (List.finRange 6).countP (fun i => bits i j) = columnCapacity 4 j.val :=
    (Classical.choose_spec (choices j)).1
  have inclusion (i : Fin 6) (j : Fin 5) (h : bits i j = false) : R.Adj (outer j) (A i) := by
    apply Classical.byContradiction
    intro ha
    have neg : missing j i = true := by simp [missing, Graph.neighbourProfile, ha]
    have yes := (Classical.choose_spec (choices j)).2.1 i neg
    change bits i j = true at yes
    exact Bool.noConfusion (h.symm.trans yes)
  have shares (_ : (4 : Nat) = 4) (j : Fin 5) (hj : j ≠ 0) :
      ∃ i, bits i 0 = false ∧ bits i j = false := by
    obtain ⟨i, hi, hj⟩ := (Classical.choose_spec (choices j)).2.2.2 hj
    have same : new 0 = fixed 0 := (Classical.choose_spec (choices 0)).2.2.1 rfl
    exact ⟨i, by simpa [bits, same] using hi, hj⟩
  obtain ⟨path, _⟩ := R.six_side_red_path_of_filled (Or.inr ⟨rfl, rfl⟩) A outer hA hO fresh
    bits inclusion coeff shares
  exact ⟨path⟩

theorem Graph.six_side_path_with_aligned_endpoint (R : Graph n) (A : Fin 6 → Fin n)
    (hA : Function.Injective A) (Y : List (Fin n)) (hY : Y.Nodup) (hlen : 4 ≤ Y.length)
    (w y : Fin n) (hw : w ∉ Y) (hy : y ∈ Y)
    (freshW : ∀ i, w ≠ A i) (freshY : ∀ v ∈ Y, ∀ i, v ≠ A i)
    (degree : R.neighbourCountOn A w = 2) (degreeY : ∀ v ∈ Y, 4 ≤ R.neighbourCountOn A v)
    (common : ∀ v ∈ Y, 1 ≤ R.commonNeighbourCountOn A w v) :
    Nonempty (R.SimplePath 8 w y) := by
  obtain ⟨j, hj⟩ := exists_inList_of_mem hy
  obtain ⟨rest, hinj, hrest⟩ := choose_indices (s := 3) [j] (by simp; omega)
  let ids : Fin 4 → Fin Y.length := Fin.lastCases j rest
  have injectIds : Function.Injective ids := injective_lastCases j hinj (by simpa using hrest)
  let tail := inList Y ∘ ids
  let outer : Fin 5 → Fin n := Fin.cases w tail
  have ends : outer 4 = y := by
    change inList Y (ids (Fin.last 3)) = y
    simpa only [ids, Fin.lastCases_last] using hj
  have inject : Function.Injective outer := by
    intro i j he
    induction i using Fin.cases <;> induction j using Fin.cases
    · rfl
    · have h := he
      change w = inList Y (ids _) at h
      exact False.elim (hw (h.symm ▸ inList_mem Y (ids _)))
    · have h := he
      change inList Y (ids _) = w at h
      exact False.elim (hw (h ▸ inList_mem Y (ids _)))
    · exact congrArg Fin.succ (injectIds (inList_injective Y hY he))
  have other (u : Fin 5) (hu : u ≠ 0) : outer u ∈ Y := by
    induction u using Fin.cases
    · exact False.elim (hu rfl)
    · exact inList_mem Y (ids _)
  have fresh (i : Fin 6) (j : Fin 5) : A i ≠ outer j := by
    by_cases he : j = 0
    · exact he ▸ (freshW i).symm
    · exact (freshY _ (other j he) i).symm
  obtain ⟨p⟩ := R.six_side_path_with_two_at_start A outer hA inject fresh degree
    (fun j hj => degreeY _ (other j hj)) (fun j hj => common _ (other j hj))
  exact ⟨ends ▸ p⟩

/-- With at most two excluded high profiles, keep seventeen vertices and
assign every other high profile to the eight-side. -/
theorem Stable14Core.common_triple_small_contradiction {colour : EdgeColouring 33}
    (S : Stable14Core colour) (hsym : ∀ u v, colour u v = colour v u) (shape : S.HasCutShape hsym)
    (size : S.rightSize = 8) (havoid : ¬ MonochromaticC9 colour) (red : Fin 3)
    (hrb : red ≠ S.blue) (hrg : red ≠ S.green) (hbg : S.blue ≠ S.green)
    (no15 : ¬ (colourGraph colour hsym red).HasIndependentSet 15)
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
    (small : (outer.filter fun w => decide (
      3 ≤ (colourGraph colour hsym S.blue).neighbourCountOn S.left w ∧
      2 ≤ (colourGraph colour hsym S.green).neighbourCountOn S.right w)).length ≤ 2) : False := by
  classical
  let R := colourGraph colour hsym red
  let B := colourGraph colour hsym S.blue
  let G := colourGraph colour hsym S.green
  have avoid (c : Fin 3) : ¬ (colourGraph colour hsym c).ContainsC9 :=
    fun h => havoid ((monochromatic_iff_colour_graph colour hsym).mpr ⟨c,h⟩)
  obtain ⟨T,U,hT,_,_,inT,_⟩ := B.split_neighbourhood_three S.left v degree
  let bad (w : Fin 33) := decide (3 ≤ B.neighbourCountOn S.left w ∧ 2 ≤ G.neighbourCountOn S.right w)
  let good := outer.filter fun w => !bad w
  let chosen := good.take 17
  have d : 17 ≤ good.length := by
    have h := List.length_eq_countP_add_countP bad (l := outer)
    simp only [List.countP_eq_length_filter, Bool.decide_coe, decide_not] at h
    change (outer.filter bad).length ≤ 2 at small
    change outer.length = (outer.filter bad).length + good.length at h
    omega
  have len : chosen.length = 17 := by simp [chosen, Nat.min_eq_left d]
  have hn : chosen.Nodup := (outerNodup.filter _).take
  have goodMem {w} (hw : w ∈ chosen) : w ∈ outer ∧ bad w = false := by
    simpa only [Bool.not_eq_true'] using List.mem_filter.mp (List.mem_of_mem_take hw)
  let left (w : Fin 33) := decide (B.neighbourCountOn S.left w ≤ 2 ∧ ∀ i, ¬G.Adj w (S.left i))
  let L := chosen.filter left
  let P := chosen.filter fun w => !left w
  have total : L.length + P.length = 17 := by
    simpa [L,P,len,List.countP_eq_length_filter] using (List.length_eq_countP_add_countP left (l := chosen)).symm
  have ln : L.Nodup := hn.filter _
  have pn : P.Nodup := hn.filter _
  have lm {u} (hu : u ∈ L) : u ∈ chosen ∧ B.neighbourCountOn S.left u ≤ 2 ∧
      ∀ i, ¬ G.Adj u (S.left i) := by
    exact ⟨(List.mem_filter.mp hu).1, of_decide_eq_true (List.mem_filter.mp hu).2⟩
  have pm {u} (hu : u ∈ P) : u ∈ chosen ∧ left u = false := by
    simpa only [Bool.not_eq_true'] using List.mem_filter.mp hu
  have disj (x) (hx : x ∈ L) (y) (hy : y ∈ P) : x ≠ y := by
    intro e
    subst y
    have he : left x = true := (List.mem_filter.mp hx).2
    rw [(pm hy).2] at he
    contradiction
  have out (u) (hu : u ∈ L ++ P) :=
    outside u (goodMem ((List.mem_append.mp hu).elim (fun h => (lm h).1) (fun h => (pm h).1))).1
  have freshL (u) (hu : u ∈ L ++ P) (i) : u ≠ S.left i := ((out u hu).1 i).symm
  have freshR (u) (hu : u ∈ L ++ P) (i) : u ≠ S.right i := ((out u hu).2 i).symm
  have blueRight (u) (hu : u ∈ L ++ P) : B.neighbourCountOn S.right u ≤ 1 := by
    apply B.neighbourCountOn_le_one
    intro i j hi hj
    by_cases he : i = j
    · exact he
    · exfalso
      obtain ⟨p,hp⟩ := B.clique_paths S.right S.right_injective
        (fun i j h => ⟨fun e => h (S.right_injective e), S.right_clique i j h⟩)
        i j he (by decide : 0 < 7) (by omega)
      exact (avoid S.blue) (B.containsC9_of_seven_path p u (fun k => by
        obtain ⟨l, hl⟩ := hp k
        exact hl ▸ (out u hu).2 l) hi (B.symmetric hj))
  have greenRightP (u) (hu : u ∈ P) : G.neighbourCountOn S.right u ≤ 1 := by
    by_cases hlow : B.neighbourCountOn S.left u ≤ 2
    · have f := out u (List.mem_append_right L hu)
      rcases S.no_green_on_one_side hsym shape havoid u f.1 f.2 with he | he
      · have yes : left u = true := decide_eq_true ⟨hlow,he⟩
        rw [(pm hu).2] at yes
        contradiction
      · rw [(G.neighbourCountOn_eq_zero S.right u).mpr he]
        decide
    · have hb := of_decide_eq_false (goodMem (pm hu).1).2
      change ¬ (3 ≤ B.neighbourCountOn S.left u ∧ 2 ≤ G.neighbourCountOn S.right u) at hb
      omega
  have redL (u) (hu : u ∈ L) : 4 ≤ R.neighbourCountOn S.left u := by
    have h := red_degree_of_assigned_vertex hsym red S.blue S.green hrb hrg hbg S.left u
      (freshL u (List.mem_append_left P hu)) (lm hu).2.1 (lm hu).2.2
    change 6 ≤ R.neighbourCountOn S.left u + 2 at h
    omega
  have redRight (u) (hu : u ∈ L ++ P) (hg : G.neighbourCountOn S.right u ≤ 1) :
      6 ≤ R.neighbourCountOn S.right u := by
    have h := colour_neighbourCountOn_sum colour hsym S.right u (freshR u hu)
      red S.blue S.green hrb hrg hbg
    change R.neighbourCountOn S.right u + B.neighbourCountOn S.right u +
      G.neighbourCountOn S.right u = S.rightSize at h
    have := blueRight u hu
    omega
  have commonP (u) (hu : u ∈ P) (w) (hw : w ∈ P) (_ : u ≠ w) :
      4 ≤ R.commonNeighbourCountOn S.right u w := by
    have := redRight u (List.mem_append_right L hu) (greenRightP u hu)
    have := redRight w (List.mem_append_right L hw) (greenRightP w hw)
    have := R.commonNeighbourCountOn_lower S.right u w
    omega
  have li (h : 5 ≤ L.length) :=
    R.independent_of_six_side_degree (avoid red) S.left S.left_injective L ln
      (fun u hu => freshL u (List.mem_append_left P hu)) h redL
  have pi (h : 5 ≤ P.length) :=
    R.independent_of_list_common_counts (avoid red) S.right S.right_injective P pn
      (fun u hu => freshR u (List.mem_append_right L hu)) h commonP
  have rightBig : 9 ≤ P.length := by
    apply Classical.byContradiction
    intro h
    have hl : 9 ≤ L.length := by omega
    let p (w : Fin 33) := decide (G.neighbourCountOn S.right w ≤ 1)
    have common (w) (hw : w ∈ L) (hp : p w = true) (y) (hy : y ∈ P) :
        4 ≤ R.commonNeighbourCountOn S.right w y := by
      have := redRight w (List.mem_append_left P hw) (of_decide_eq_true hp)
      have := redRight y (List.mem_append_right L hy) (greenRightP y hy)
      have := R.commonNeighbourCountOn_lower S.right w y
      omega
    have blues (u) (hu : u ∈ L) (w) (hw : w ∈ L) (hne : u ≠ w) (h₁ : p u = false) (h₂ : p w = false) :
        B.Adj u w := by
      have du : ¬ G.neighbourCountOn S.right u ≤ 1 := of_decide_eq_false h₁
      have dw : ¬ G.neighbourCountOn S.right w ≤ 1 := of_decide_eq_false h₂
      have fu := out u (List.mem_append_left P hu)
      have fw := out w (List.mem_append_left P hw)
      exact adj_blue_of_no_red_green hrb hrg hbg hne (li (by omega) u hu w hw)
        (S.no_green_edge_same_side hsym shape havoid u w fu.1 fu.2 fw.1 fw.2 (Or.inr ⟨
          show 1 ≤ G.neighbourCountOn S.right u by omega, show 2 ≤ G.neighbourCountOn S.right w by omega⟩))
    obtain ⟨pr, clique, ws, _⟩ := stable14_groups_reduce (avoid S.blue) no15 L P ln pn disj total hl
      (li (by omega)) pi p blues
      (fun x hx y hy w hw hp hne =>
        R.no_cross_edge_via_six_side (avoid red) S.left S.right S.left_injective S.disjoint L ln
          (by omega) (fun u hu => freshL u (List.mem_append_left P hu))
          (fun u hu => freshR u (List.mem_append_left P hu)) redL x w y hx hw hne
          (fun hm => disj y hm y hy rfl) (freshL y (List.mem_append_right L hy))
          (freshR y (List.mem_append_right L hy)) (Nat.le_trans (by decide : 1 ≤ 4) (common w hw hp y hy)))
      (fun len w hw hp y hy =>
        R.no_edge_from_special (avoid red) S.right S.right_injective P pn (by omega)
          (fun u hu => freshR u (List.mem_append_right L hu)) commonP w y (fun h => disj w hw w h rfl)
          (freshR w (List.mem_append_left P hw)) hy
          (fun u hu => Nat.le_trans (by decide : 1 ≤ 4) (common w hw hp u hu)))
    let W := L.filter p
    change 5 ≤ W.length at ws
    have wn : W.Nodup := ln.filter _
    obtain ⟨w₁, hw₁, _⟩ := find_outside (used := []) wn (by simp; omega)
    obtain ⟨w₂, hw₂, neqW⟩ := find_outside (used := [w₁]) wn (by simp; omega)
    obtain ⟨y₁, hy₁, _⟩ := find_outside (used := []) pn (by simp; omega)
    obtain ⟨y₂, hy₂, neqY⟩ := find_outside (used := [y₁]) pn (by simp; omega)
    have xw₁ := List.mem_filter.mp hw₁
    have xw₂ := List.mem_filter.mp hw₂
    have lower (u) (hu : u ∈ L) (w) (hw : w ∈ L) (_ : u ≠ w) :
        2 ≤ R.commonNeighbourCountOn S.left u w := by
      have := redL u hu
      have := redL w hw
      have := R.commonNeighbourCountOn_lower S.left u w
      omega
    exact R.no_edge_in_second_group (avoid red) S.left S.right S.left_injective S.right_injective S.disjoint
      L ln (by omega) (fun u hu => freshL u (List.mem_append_left P hu))
      (fun u hu => freshR u (List.mem_append_left P hu)) lower w₁ w₂ y₁ y₂ xw₁.1 xw₂.1
      (fun e => neqW (by simp [e])) (fun h => disj y₁ h y₁ hy₁ rfl) (fun h => disj y₂ h y₂ hy₂ rfl)
      (freshL y₁ (List.mem_append_right L hy₁)) (freshL y₂ (List.mem_append_right L hy₂))
      (freshR y₁ (List.mem_append_right L hy₁)) (freshR y₂ (List.mem_append_right L hy₂))
      (Nat.le_trans (by decide : 1 ≤ 4) (common w₁ xw₁.1 xw₁.2 y₁ hy₁))
      (Nat.le_trans (by decide : 2 ≤ 4) (common w₂ xw₂.1 xw₂.2 y₂ hy₂))
      (clique y₁ hy₁ y₂ hy₂ (fun e => neqY (by simp [e])))
  let p (w : Fin 33) := decide (G.neighbourCountOn S.left w ≤ 1)
  let W := P.filter p
  have wmem {w} (hw : w ∈ W) : w ∈ P ∧ G.neighbourCountOn S.left w ≤ 1 :=
    ⟨(List.mem_filter.mp hw).1, of_decide_eq_true (List.mem_filter.mp hw).2⟩
  have redSum (u) (hu : u ∈ L ++ P) :
      R.neighbourCountOn S.left u + B.neighbourCountOn S.left u + G.neighbourCountOn S.left u = 6 :=
    colour_neighbourCountOn_sum colour hsym S.left u (freshL u hu) red S.blue S.green hrb hrg hbg
  have highBlue {w} (hw : w ∈ P) (h : 3 ≤ B.neighbourCountOn S.left w) :
      B.neighbourCountOn S.left w = 3 := by
    have f := out w (List.mem_append_right L hw)
    have eq : B.neighbourCountOn S.left v = B.neighbourCountOn S.left w := by
      simp only [Graph.neighbourCountOn_eq_countP]
      apply List.countP_congr
      intro i _
      simpa [Graph.neighbourProfile] using align w f h i
    change B.neighbourCountOn S.left v = 3 at degree
    omega
  have redW (w) (hw : w ∈ W) : 2 ≤ R.neighbourCountOn S.left w := by
    have fact := wmem hw
    have sum := redSum w (List.mem_append_right L fact.1)
    by_cases h : 3 ≤ B.neighbourCountOn S.left w
    · have := highBlue fact.1 h
      omega
    · omega
  have outsideTriple {w} (hw : w ∈ P) (high : 3 ≤ B.neighbourCountOn S.left w)
      {i : Fin 6} (h : R.Adj w (S.left i)) : ¬ B.Adj v (S.left i) := fun he =>
    hrb (h.2.symm.trans ((align w (out w (List.mem_append_right L hw)) high i).mp he).2)
  have blueIfNotRed {y} (hy : y ∈ L) (i : Fin 6) (h : ¬ R.Adj y (S.left i)) :
      B.Adj y (S.left i) :=
    adj_blue_of_no_red_green hrb hrg hbg (freshL y (List.mem_append_left P hy) i) h ((lm hy).2.2 i)
  have ifOneOutside {y} (hy : y ∈ L) (i : Fin 6) (blue : B.Adj y (S.left i))
      (h : ¬ B.Adj v (S.left i)) : B.neighbourCountOn S.left y ≤ 1 := by
    have bound := (lm hy).2.1
    apply Classical.byContradiction
    intro he
    exact h (low y (out y (List.mem_append_left P hy)) (by change B.neighbourCountOn S.left y = 2; omega) i blue)
  have commonWY (w) (hw : w ∈ W) (y) (hy : y ∈ L) :
      1 ≤ R.commonNeighbourCountOn S.left w y := by
    have one : 0 < R.commonNeighbourCountOn S.left w y := by
      apply Classical.byContradiction
      intro any
      have absent (i : Fin 6) (hw : R.Adj w (S.left i)) : ¬ R.Adj y (S.left i) := by
        intro hy'
        have zero : R.commonNeighbourCountOn S.left w y = 0 := by omega
        have existsCommon : ∃ j, R.Adj w (S.left j) ∧ R.Adj y (S.left j) := ⟨i,hw,hy'⟩
        rw [R.commonNeighbourCountOn_eq_zero] at zero
        exact zero existsCommon
      by_cases high : 3 ≤ B.neighbourCountOn S.left w
      · obtain ⟨i,hi,_⟩ := R.exists_neighbourOn_avoiding S.left w [] (by have := redW w hw; simp; omega)
        obtain ⟨j,hj,hji⟩ := R.exists_neighbourOn_avoiding S.left w [i] (by have := redW w hw; simp; omega)
        have yBlue := blueIfNotRed hy i (absent i hi)
        have one := ifOneOutside hy i yBlue (outsideTriple (wmem hw).1 high hi)
        have two := B.two_neighbours_of_distinct_attachments S.left y i j
          (fun e => hji (by simp [e])) yBlue (blueIfNotRed hy j (absent j hj))
        omega
      · have sum := redSum w (List.mem_append_right L (wmem hw).1)
        have wg := (wmem hw).2
        have yd := redL y hy
        have hh := R.commonNeighbourCountOn_lower S.left w y
        omega
    exact one
  have blueZ (u) (hu : u ∈ P) (w) (hw : w ∈ P) (hne : u ≠ w) (h₁ : p u = false) (h₂ : p w = false) :
      B.Adj u w := by
    have du : ¬ G.neighbourCountOn S.left u ≤ 1 := of_decide_eq_false h₁
    have dw : ¬ G.neighbourCountOn S.left w ≤ 1 := of_decide_eq_false h₂
    have fu := out u (List.mem_append_right L hu)
    have fw := out w (List.mem_append_right L hw)
    exact adj_blue_of_no_red_green hrb hrg hbg hne (pi (by omega) u hu w hw)
      (S.no_green_edge_same_side hsym shape havoid u w fu.1 fu.2 fw.1 fw.2 (Or.inl ⟨
        show 1 ≤ G.neighbourCountOn S.left u by omega, show 2 ≤ G.neighbourCountOn S.left w by omega⟩))
  have special (len : 8 ≤ L.length) (w) (hw : w ∈ P) (hp : p w = true) (y) (hy : y ∈ L) :
      ¬ R.Adj w y := by
    intro he
    have hwW : w ∈ W := List.mem_filter.mpr ⟨hw,hp⟩
    have that : w ∉ L := fun h => disj w h w hw rfl
    have fw := freshL w (List.mem_append_right L hw)
    have lf : ∀ u ∈ L, ∀ i, u ≠ S.left i := fun u hu => freshL u (List.mem_append_left P hu)
    by_cases degree : 3 ≤ R.neighbourCountOn S.left w
    · obtain ⟨p,_⟩ := R.six_side_path_from_endpoint (Or.inr rfl) S.left S.left_injective
        (w :: L) (List.nodup_cons.mpr ⟨that,ln⟩) (by
          intro u hu
          rcases List.mem_cons.mp hu with rfl | h
          · exact fw
          · exact lf u h) (by simp; omega) w y (by simp) (List.mem_cons_of_mem _ hy)
        (disj y hy w hw).symm degree (fun u hu hn => redL u ((List.mem_cons.mp hu).resolve_left hn))
      exact (avoid red) (R.containsC9_of_eight_path p (R.symmetric he))
    · obtain ⟨p⟩ := R.six_side_path_with_aligned_endpoint S.left S.left_injective L ln (by omega)
        w y that hy fw lf (by have := redW w hwW; omega) redL (commonWY w hwW)
      exact (avoid red) (R.containsC9_of_eight_path p (R.symmetric he))
  obtain ⟨four, clique, wsize, cross⟩ := stable14_groups_reduce (avoid S.blue) no15 P L pn ln
    (fun x hx y hy => (disj y hy x hx).symm) (by omega) rightBig (pi (by omega)) li p blueZ
    (fun x hx y hy w hw hp hne => R.no_cross_edge_via_group (avoid red) S.right S.left S.right_injective
      (fun j i => (S.disjoint i j).symm) P pn (by omega)
      (fun u hu => freshR u (List.mem_append_right L hu)) (fun u hu => freshL u (List.mem_append_right L hu))
      (fun u hu w hw h => Nat.le_trans (by decide : 3 ≤ 4) (commonP u hu w hw h)) x w y hx hw hne
      (fun hm => disj y hy y hm rfl) (freshR y (List.mem_append_left P hy))
      (freshL y (List.mem_append_left P hy)) (commonWY w (List.mem_filter.mpr ⟨hw,hp⟩) y hy)) special
  change 5 ≤ W.length at wsize
  have wn : W.Nodup := pn.filter _
  by_cases ordinary : ∀ w ∈ W, B.neighbourCountOn S.left w ≤ 2
  · exact S.finishes_ordinary_witnesses hsym shape havoid red hrb hrg hbg P L pn ln
      (by omega) four out disj (fun y hy => (lm hy).2.2) redL commonP
      (pi (by omega)) clique cross wsize (fun w hw hg => ordinary w (List.mem_filter.mpr ⟨hw,decide_eq_true hg⟩))
  obtain ⟨w₀, hw₀, high₀⟩ : ∃ w ∈ W, 3 ≤ B.neighbourCountOn S.left w := by
    apply Classical.byContradiction
    intro absent
    apply ordinary
    intro w hw
    apply Classical.byContradiction
    intro h
    exact absent ⟨w,hw,by omega⟩
  obtain ⟨d, same⟩ := S.uniform_representative hsym red (avoid red) P L W pn ln wn
    (by omega) (by omega) (by omega) (fun _ h => (wmem h).1) disj freshL freshR
    (fun u hu w hw he => Nat.le_trans (by decide : 2 ≤ 4) (commonP u hu w hw he)) commonWY clique
  have blueY (y) (hy : y ∈ L) :
      ∃ i, B.Adj y (S.left i) ∧ ¬ B.Adj v (S.left i) := by
    obtain ⟨i,hi,ne⟩ := R.exists_neighbourOn_avoiding S.left w₀ [d] (by have := redW w₀ hw₀; simp; omega)
    have ny : ¬ R.Adj y (S.left i) := fun e => ne (by simp [(same w₀ hw₀ y hy i).mp ⟨hi,e⟩])
    exact ⟨i,blueIfNotRed hy i ny,outsideTriple (wmem hw₀).1 high₀ hi⟩
  have redY5 (y) (hy : y ∈ L) : 5 ≤ R.neighbourCountOn S.left y := by
    obtain ⟨i,hi,no⟩ := blueY y hy
    have small := ifOneOutside hy i hi no
    have sum := redSum y (List.mem_append_left P hy)
    rw [(G.neighbourCountOn_eq_zero S.left y).mpr ((lm hy).2.2)] at sum
    omega
  have wTwo (w) (hw : w ∈ W) : R.neighbourCountOn S.left w = 2 := by
    obtain ⟨y,hy,_⟩ := find_outside (used := []) ln (by simp; omega)
    have lower := R.commonNeighbourCountOn_lower S.left w y
    have reds := redY5 y hy
    have above := redW w hw
    have one := R.commonNeighbourCountOn_eq_one_of_representative S.left w y d (same w hw y hy)
    omega
  have wGreen (w) (hw : w ∈ W) : G.neighbourCountOn S.left w = 1 ∧ 3 ≤ B.neighbourCountOn S.left w := by
    have wh := wmem hw
    have sum := redSum w (List.mem_append_right L wh.1)
    rw [wTwo w hw] at sum
    have hp : 3 ≤ B.neighbourCountOn S.left w := by have := wh.2; omega
    have rwBlue := highBlue wh.1 hp
    exact ⟨by omega,hp⟩
  have greenWY (w) (hw : w ∈ W) (y) (hy : y ∈ L) : G.Adj w y := by
    obtain ⟨z,hz,hne⟩ := find_outside (used := [w]) wn (by simp; omega)
    have touch (u) (hu : u ∈ W) (i : Fin 3) : B.Adj u (S.left (T i)) :=
      (align u (out u (List.mem_append_right L (wmem hu).1)) (wGreen u hu).2 (T i)).mp
        ((inT _).mpr ⟨i,rfl⟩)
    obtain ⟨i,hi,_⟩ := blueY y hy
    have dY : 1 ≤ B.neighbourCountOn S.left y := by
      apply Classical.byContradiction
      intro h
      exact (B.neighbourCountOn_eq_zero S.left y).mp (by omega) i hi
    have noBlue : ¬ B.Adj y w := S.no_blue_edge_of_common_triple hsym havoid T hT y w z
      (disj y hy w (wmem hw).1) (disj y hy z (wmem hz).1) (fun e => hne (by simp [e]))
      (freshL y (List.mem_append_left P hy)) (freshL w (List.mem_append_right L (wmem hw).1))
      (freshL z (List.mem_append_right L (wmem hz).1)) dY (touch w hw) (touch z hz)
    exact adj_blue_of_no_red_green hrg hrb hbg.symm (disj y hy w (wmem hw).1).symm
      (cross w (wmem hw).1 y hy) (fun he => noBlue (B.symmetric he))
  exact S.contradiction_of_green_witnesses hsym shape havoid red hrb hrg hbg P L pn ln rightBig
    (by omega) (fun u hu => out u (List.mem_append_right L hu)) disj (pi (by omega)) wsize
    (fun w hw hg => by
      have e := (wGreen w (List.mem_filter.mpr ⟨hw,decide_eq_true hg⟩)).1
      change 1 ≤ G.neighbourCountOn S.left w
      rw [e]
      exact Nat.le_refl 1)
    (fun w hw hg y hy => greenWY w (List.mem_filter.mpr ⟨hw,decide_eq_true hg⟩) y hy)

private theorem Stable14Core.exterior_count {colour : EdgeColouring 33}
    (S : Stable14Core colour) :
    33 ≤ 6 + S.rightSize + ((List.finRange 33).filter fun u =>
      decide ((∀ i, S.left i ≠ u) ∧ (∀ j, S.right j ≠ u))).length := by
  let out (u : Fin 33) := (∀ i, S.left i ≠ u) ∧ (∀ j, S.right j ≠ u)
  let outer := (List.finRange 33).filter fun u => decide (out u)
  let left := (List.finRange 6).map S.left
  let right := (List.finRange S.rightSize).map S.right
  have covered : (List.finRange 33) ⊆ left ++ right ++ outer := by
    intro u hu
    by_cases hl : ∃ i, S.left i = u
    · obtain ⟨i,hi⟩ := hl
      exact List.mem_append_left _ (List.mem_append_left _
        (List.mem_map.mpr ⟨i,List.mem_finRange i,hi⟩))
    by_cases hr : ∃ j, S.right j = u
    · obtain ⟨j,hj⟩ := hr
      exact List.mem_append_left _ (List.mem_append_right _
        (List.mem_map.mpr ⟨j,List.mem_finRange j,hj⟩))
    · exact List.mem_append_right _ (List.mem_filter.mpr
        ⟨hu,decide_eq_true ⟨fun i e => hl ⟨i,e⟩, fun j e => hr ⟨j,e⟩⟩⟩)
  have enough := (List.nodup_finRange 33).length_le_of_subset covered
  simp only [left,right,List.length_append,List.length_map,List.length_finRange] at enough
  exact enough

/-- The bound of answer-5, including the two ways the common triple
can meet the eight-side. -/
theorem no_independent_fourteen (colour : EdgeColouring 33)
    (hsym : ∀ u v, colour u v = colour v u) (havoid : ¬ MonochromaticC9 colour)
    (red : Fin 3) : ¬ (colourGraph colour hsym red).HasIndependentSet 14 := by
  classical
  intro hstable
  have no15 := no_independent_fifteen colour hsym havoid red
  obtain ⟨S,hb,hg,hbg,shape⟩ := stable14_core_in_colouring
    (stable_split14_of_cycle10_ramsey13 cycle10_ramsey13) colour hsym havoid red hstable
  rcases S.exterior_or_common_triple_profiles hsym shape havoid with ordinary | common
  · obtain ⟨xs,hlen,hn,good⟩ := ordinary
    obtain ⟨groups⟩ := S.partition_eligible hsym shape havoid red hb.symm hg.symm hbg xs hlen hn
      (fun u hu => (good u hu).1) (fun u hu => (good u hu).2)
    exact groups.ordinary_contradiction shape havoid hb.symm hg.symm hbg no15
  · obtain ⟨size,v,_,degree,align,low,_⟩ := common
    let out (u : Fin 33) := (∀ i, S.left i ≠ u) ∧ (∀ j, S.right j ≠ u)
    let outer := (List.finRange 33).filter fun u => decide (out u)
    have enough : 19 ≤ outer.length := by
      have h : 33 ≤ 6 + S.rightSize + outer.length := S.exterior_count
      omega
    have mem (u) (hu : u ∈ outer) : out u := of_decide_eq_true (List.mem_filter.mp hu).2
    let H := outer.filter fun w => decide (
      3 ≤ (colourGraph colour hsym S.blue).neighbourCountOn S.left w ∧
      2 ≤ (colourGraph colour hsym S.green).neighbourCountOn S.right w)
    by_cases large : 3 ≤ H.length
    · exact S.common_triple_large_contradiction hsym shape size havoid red hb.symm hg.symm hbg
        v degree align low outer enough ((List.nodup_finRange _).filter _) mem large
    · exact S.common_triple_small_contradiction hsym shape size havoid red hb.symm hg.symm hbg no15
        v degree align low outer enough ((List.nodup_finRange _).filter _) mem
        (show H.length ≤ 2 by omega)

private theorem no_large_six_side_exterior_groups {R B : Graph n}
    (noR : ¬ R.ContainsC9) (noB : ¬ B.ContainsC9) (no14 : ¬ R.HasIndependentSet 14)
    (no15 : ¬ R.HasIndependentSet 15)
    (C E : Fin 6 → Fin n) (cInj : Function.Injective C) (eInj : Function.Injective E)
    (cSep : ∀ i j, C i ≠ E j)
    (X Y : List (Fin n)) (xnd : X.Nodup) (ynd : Y.Nodup)
    (total : X.length + Y.length = 17) (xSize : 9 ≤ X.length)
    (disj : ∀ x ∈ X, ∀ y ∈ Y, x ≠ y)
    (fresh : ∀ x ∈ X ++ Y, (∀ i, x ≠ C i) ∧ (∀ j, x ≠ E j))
    (redX : ∀ x ∈ X, 4 ≤ R.neighbourCountOn C x) (redY : ∀ y ∈ Y, 4 ≤ R.neighbourCountOn E y)
    (p : Fin n → Bool)
    (blue : ∀ u ∈ X, ∀ v ∈ X, u ≠ v → p u = false → p v = false → ¬ R.Adj u v → B.Adj u v)
    (wRed : ∀ w ∈ X, p w = true → 2 ≤ R.neighbourCountOn E w)
    (common : ∀ w ∈ X, p w = true → ∀ y ∈ Y, 1 ≤ R.commonNeighbourCountOn E w y) : False := by
  have xInd := R.independent_of_six_side_degree noR C cInj X xnd
    (fun u hu => (fresh u (List.mem_append_left Y hu)).1) (by omega) redX
  have yInd (hy : 5 ≤ Y.length) := R.independent_of_six_side_degree noR E eInj Y ynd
    (fun u hu => (fresh u (List.mem_append_right X hu)).2) hy redY
  obtain ⟨y4,_,_,xc⟩ := stable14_groups_reduce noB no15 X Y xnd ynd disj total xSize xInd yInd p
    (fun u hu v hv neq hp hq => blue u hu v hv neq hp hq (xInd u hu v hv))
    (fun x hx y hy w hw hp ne => R.no_cross_edge_via_six_side noR C E cInj cSep X xnd (by omega)
      (fun u hu => (fresh u (List.mem_append_left Y hu)).1)
      (fun u hu => (fresh u (List.mem_append_left Y hu)).2)
      redX x w y hx hw ne (fun hm => disj y hm y hy rfl)
      (fresh y (List.mem_append_right X hy)).1 (fresh y (List.mem_append_right X hy)).2 (common w hw hp y hy))
    (fun len w hw hp y hy => by
      intro edge
      have dis : w ∉ Y := fun h => disj w hw w h rfl
      have wf := (fresh w (List.mem_append_left Y hw)).2
      have yf (u) (hu : u ∈ Y) := (fresh u (List.mem_append_right X hu)).2
      by_cases deg : 3 ≤ R.neighbourCountOn E w
      · obtain ⟨path,_⟩ := R.six_side_path_from_endpoint (Or.inr rfl) E eInj
          (w :: Y) (List.nodup_cons.mpr ⟨dis,ynd⟩) (by
            intro u hu
            rcases List.mem_cons.mp hu with rfl | hu
            · exact wf
            · exact yf u hu) (by simp; omega)
          w y (by simp) (List.mem_cons_of_mem _ hy) (disj w hw y hy) deg
          (fun u hu ne => redY u ((List.mem_cons.mp hu).resolve_left ne))
        exact noR (R.containsC9_of_eight_path path (R.symmetric edge))
      · obtain ⟨path⟩ := R.six_side_path_with_aligned_endpoint E eInj Y ynd (by omega)
          w y dis hy wf yf (by have := wRed w hw hp; omega) redY (common w hw hp)
        exact noR (R.containsC9_of_eight_path path (R.symmetric edge)))
  obtain ⟨y,hy,_⟩ := find_outside (used := []) ynd (by simp; omega)
  apply no14
  refine R.hasIndependentSet_of_disjoint_lists X [y] xnd (by simp) (by simp; omega) xInd ?_ ?_ ?_
  · intro u hu v hv
    rw [List.mem_singleton.mp hu,List.mem_singleton.mp hv]
    exact R.loopless y
  · intro u hu v hv
    rw [List.mem_singleton.mp hv]
    exact disj u hu y hy
  · intro u hu v hv
    rw [List.mem_singleton.mp hv]
    exact xc u hu y hy

/-- Removing a centre with four blue attachments to each six-clique
leaves too many eligible vertices for the bound of answer-5. -/
theorem no_six_six_cut_with_double_high {colour : EdgeColouring 33}
    (hsym : ∀ u v, colour u v = colour v u) (havoid : ¬ MonochromaticC9 colour)
    (A D : Fin 6 → Fin 33) (hA : Function.Injective A) (hD : Function.Injective D)
    (sep : ∀ i j, A i ≠ D j) (red blue green : Fin 3)
    (hrb : red ≠ blue) (hrg : red ≠ green) (hbg : blue ≠ green)
    (clA : ∀ i j, i ≠ j → colour (A i) (A j) = blue)
    (clD : ∀ i j, i ≠ j → colour (D i) (D j) = blue)
    (cross : ∀ i j, colour (A i) (D j) = green)
    (q : Fin 33) (qL : ∀ i, A i ≠ q) (qR : ∀ i, D i ≠ q)
    (qA : 4 ≤ (colourGraph colour hsym blue).neighbourCountOn A q)
    (qD : 4 ≤ (colourGraph colour hsym blue).neighbourCountOn D q) : False := by
  classical
  let B := colourGraph colour hsym blue
  let G := colourGraph colour hsym green
  let R := colourGraph colour hsym red
  have h14 := no_independent_fourteen colour hsym havoid red
  have h15 := no_independent_fifteen colour hsym havoid red
  have avoid (c : Fin 3) : ¬ (colourGraph colour hsym c).ContainsC9 :=
    fun h => havoid ((monochromatic_iff_colour_graph colour hsym).mpr ⟨c,h⟩)
  let ext (v : Fin 33) := (∀ i, A i ≠ v) ∧ (∀ j, D j ≠ v)
  let V := List.finRange 33
  let bad (C : Fin 6 → Fin 33) := V.filter fun v => decide (ext v ∧ 3 ≤ B.neighbourCountOn C v)
  have bad_mem (C) {v} (hv : v ∈ bad C) : ext v ∧ 3 ≤ B.neighbourCountOn C v :=
    of_decide_eq_true (List.mem_filter.mp hv).2
  have q_mem (C) (hq : 4 ≤ B.neighbourCountOn C q) : q ∈ bad C :=
    List.mem_filter.mpr ⟨List.mem_finRange _, decide_eq_true ⟨⟨qL,qR⟩,by omega⟩⟩
  have bad_size (C) (hC : Function.Injective C) (f : ∀ x, ext x → ∀ i, C i ≠ x)
      (clique : ∀ i j, i ≠ j → B.Adj (C i) (C j)) (hq : 4 ≤ B.neighbourCountOn C q) :
      (bad C).length ≤ 2 := by
    apply Classical.byContradiction
    intro h
    have nd : (bad C).Nodup := (List.nodup_finRange _).filter _
    obtain ⟨u,hu,hu'⟩ := find_outside (used := [q]) nd (by simp; omega)
    obtain ⟨v,hv,hv'⟩ := find_outside (used := [q,u]) nd (by simp; omega)
    have eq := B.clique6_high_degree_exception (avoid blue) C hC clique q (f q ⟨qL,qR⟩) hq
      u v (f u (bad_mem C hu).1) (f v (bad_mem C hv).1)
      (fun e => hu' (by simp [e])) (fun e => hv' (by simp [e]))
      (bad_mem C hu).2 (bad_mem C hv).2
    exact hv' (by simp [eq])
  have badA := bad_size A hA (fun _ h => h.1)
    (fun i j ne => ⟨fun h => ne (hA h),clA i j ne⟩) qA
  have badD := bad_size D hD (fun _ h => h.2)
    (fun i j ne => ⟨fun h => ne (hD h),clD i j ne⟩) qD
  let X := V.filter fun v => decide (ext v ∧ B.neighbourCountOn A v ≤ 2 ∧ B.neighbourCountOn D v ≤ 2)
  let C := (List.finRange 6).map A
  let E := (List.finRange 6).map D
  have cover : V ⊆ C ++ E ++ bad A ++ (bad D).erase q ++ X := by
    intro u hu
    by_cases al : ∃ i, A i = u
    · obtain ⟨i,hi⟩ := al
      exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
        (List.mem_append_left _ (List.mem_map.mpr ⟨i,List.mem_finRange i,hi⟩))))
    by_cases dl : ∃ j, D j = u
    · obtain ⟨j,hj⟩ := dl
      exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
        (List.mem_append_right _ (List.mem_map.mpr ⟨j,List.mem_finRange j,hj⟩))))
    have hExt : ext u := ⟨fun i h => al ⟨i,h⟩,fun j h => dl ⟨j,h⟩⟩
    by_cases huA : 3 ≤ B.neighbourCountOn A u
    · exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _
        (List.mem_filter.mpr ⟨hu,decide_eq_true ⟨hExt,huA⟩⟩)))
    by_cases huD : 3 ≤ B.neighbourCountOn D u
    · have ne : u ≠ q := by
        intro e
        subst u
        exact huA (by change 4 ≤ B.neighbourCountOn A q at qA; omega)
      have nd : (bad D).Nodup := (List.nodup_finRange 33).filter _
      exact List.mem_append_left _ (List.mem_append_right _
        (nd.mem_erase_iff.mpr ⟨ne,List.mem_filter.mpr ⟨hu,decide_eq_true ⟨hExt,huD⟩⟩⟩))
    · exact List.mem_append_right _ (List.mem_filter.mpr ⟨hu,decide_eq_true
        ⟨hExt,by omega,by omega⟩⟩)
  have enough : 17 ≤ X.length := by
    have sz := (List.nodup_finRange 33).length_le_of_subset cover
    simp only [C,E,List.length_append,List.length_map,List.length_finRange] at sz
    rw [List.length_erase, ite_eq_left (q_mem D qD)] at sz
    omega
  let chosen := X.take 17
  have hchosen : chosen.Nodup := ((List.nodup_finRange 33).filter _).take
  have len : chosen.length = 17 := by simp [chosen, Nat.min_eq_left enough]
  have eligible {v} (hv : v ∈ chosen) : ext v ∧ B.neighbourCountOn A v ≤ 2 ∧ B.neighbourCountOn D v ≤ 2 :=
    of_decide_eq_true (List.mem_filter.mp (List.mem_of_mem_take hv)).2
  let S : Stable14Core colour := ⟨6,blue,green,A,D,hA,hD,sep,clA,clD⟩
  have ge (i j : Fin 6) : G.Adj (A i) (D j) := ⟨sep i j,cross i j⟩
  have paths : S.HasCutPaths hsym := by
    refine ⟨G.seven_path_of_cut A D (by decide) (by decide) hA hD sep 0 0 (fun i j _ => ge i j),
      G.six_path_of_cut A D (by decide) (by decide) hA hD sep 0 0 (fun i j _ => ge i j), ?_⟩
    intro i j ne
    obtain ⟨path,hp⟩ := G.six_path_of_cut D A (by decide) (by decide) hD hA
      (fun j i => (sep i j).symm) 0 0 (fun i j _ => G.symmetric (ge j i)) i j ne
    exact ⟨path,fun t => (hp t).elim Or.inr Or.inl⟩
  let left (u : Fin 33) := decide (∀ i, ¬ G.Adj u (A i))
  let L := chosen.filter left
  let P := chosen.filter fun x => !left x
  have total : L.length + P.length = 17 := by
    simpa [L,P,len,List.countP_eq_length_filter] using (List.length_eq_countP_add_countP left (l := chosen)).symm
  have hL : L.Nodup := hchosen.filter _
  have hP : P.Nodup := hchosen.filter _
  have fromL {u} (hu : u ∈ L) : u ∈ chosen ∧ ∀ i, ¬ G.Adj u (A i) :=
    ⟨(List.mem_filter.mp hu).1, of_decide_eq_true (List.mem_filter.mp hu).2⟩
  have fromP {u} (hu : u ∈ P) : u ∈ chosen ∧ ∀ i, ¬ G.Adj u (D i) := by
    have hc := (List.mem_filter.mp hu).1
    have h := eligible hc
    rcases S.no_green_on_one_side_of_cut_paths hsym paths havoid u h.1.1 h.1.2 with ha | hd
    · have yes : left u = true := decide_eq_true ha
      have nope := (List.mem_filter.mp hu).2
      rw [yes] at nope
      contradiction
    · exact ⟨hc,hd⟩
  have disjoint (u) (hu : u ∈ L) (v) (hv : v ∈ P) : u ≠ v := by
    intro he
    subst v
    have l := (List.mem_filter.mp hu).2
    have p := (List.mem_filter.mp hv).2
    rw [l] at p
    contradiction
  have assigned (C : Fin 6 → Fin 33) (u)
      (fresh : ∀ i, u ≠ C i) (hblue : B.neighbourCountOn C u ≤ 2)
      (none : ∀ i, ¬ G.Adj u (C i)) : 4 ≤ R.neighbourCountOn C u := by
    have h := red_degree_of_assigned_vertex hsym red blue green hrb hrg hbg C u fresh hblue none
    change 6 ≤ R.neighbourCountOn C u + 2 at h
    omega
  have close (C E : Fin 6 → Fin 33) (cInj : Function.Injective C) (eInj : Function.Injective E)
      (cSep : ∀ i j, C i ≠ E j) (greenCut : ∀ i j, G.Adj (C i) (E j))
      (X Y : List (Fin 33)) (xnd : X.Nodup) (ynd : Y.Nodup)
      (total : X.length + Y.length = 17) (xSize : 9 ≤ X.length)
      (disj : ∀ x ∈ X, ∀ y ∈ Y, x ≠ y)
      (fresh : ∀ x ∈ X ++ Y, (∀ i, x ≠ C i) ∧ (∀ j, x ≠ E j))
      (redX : ∀ x ∈ X, 4 ≤ R.neighbourCountOn C x) (redY : ∀ y ∈ Y, 4 ≤ R.neighbourCountOn E y)
      (blueX : ∀ x ∈ X, B.neighbourCountOn E x ≤ 2) : False := by
    let p (w : Fin 33) := decide (G.neighbourCountOn E w ≤ 1)
    have wRed (w) (hw : w ∈ X) (hp : p w = true) : 3 ≤ R.neighbourCountOn E w := by
      have hg : G.neighbourCountOn E w ≤ 1 := of_decide_eq_true hp
      have h := colour_neighbourCountOn_sum colour hsym E w
        (fresh w (List.mem_append_left Y hw)).2 red blue green hrb hrg hbg
      change R.neighbourCountOn E w + B.neighbourCountOn E w + G.neighbourCountOn E w = 6 at h
      have := blueX w hw
      omega
    have common (w) (hw : w ∈ X) (hp : p w = true) (y) (hy : y ∈ Y) :
        1 ≤ R.commonNeighbourCountOn E w y := by
      have := wRed w hw hp
      have := redY y hy
      have := R.commonNeighbourCountOn_lower E w y
      omega
    refine no_large_six_side_exterior_groups (avoid red) (avoid blue) h14 h15 C E cInj eInj cSep
      X Y xnd ynd total xSize disj fresh redX redY p ?_
      (fun w hw hp => Nat.le_trans (by decide : 2 ≤ 3) (wRed w hw hp)) common
    intro u hu v hv neq hpu hpv noRed
    have gu : ¬ G.neighbourCountOn E u ≤ 1 := of_decide_eq_false hpu
    have gv : ¬ G.neighbourCountOn E v ≤ 1 := of_decide_eq_false hpv
    have fu := fresh u (List.mem_append_left Y hu)
    have fv := fresh v (List.mem_append_left Y hv)
    exact adj_blue_of_no_red_green hrb hrg hbg neq noRed
      (G.no_edge_of_two_external_vertices (avoid green) E C
        (G.six_path_of_cut E C (by decide) (by decide) eInj cInj
          (fun j i => (cSep i j).symm) 0 0 (fun j i _ => G.symmetric (greenCut i j)))
        u v (fun t => (fu.2 t).symm) (fun t => (fu.1 t).symm)
        (fun t => (fv.2 t).symm) (fun t => (fv.1 t).symm) (by omega) (by omega))
  have ld (u) (hu : u ∈ L) : 4 ≤ R.neighbourCountOn A u :=
    assigned A u (fun i => ((eligible (fromL hu).1).1.1 i).symm) (eligible (fromL hu).1).2.1 (fromL hu).2
  have pd (u) (hu : u ∈ P) : 4 ≤ R.neighbourCountOn D u :=
    assigned D u (fun i => ((eligible (fromP hu).1).1.2 i).symm) (eligible (fromP hu).1).2.2 (fromP hu).2
  have extFresh (u) (h : u ∈ chosen) : (∀ i, u ≠ A i) ∧ (∀ i, u ≠ D i) :=
    ⟨fun i => ((eligible h).1.1 i).symm,fun i => ((eligible h).1.2 i).symm⟩
  by_cases hl : 9 ≤ L.length
  · exact close A D hA hD sep ge L P hL hP total hl disjoint
      (fun u h => extFresh u ((List.mem_append.mp h).elim (fun h => (fromL h).1) (fun h => (fromP h).1)))
      ld pd (fun u hu => (eligible (fromL hu).1).2.2)
  · exact close D A hD hA (fun j i => (sep i j).symm) (fun j i => G.symmetric (ge i j))
      P L hP hL (by omega) (by omega) (fun u hu v hv => (disjoint v hv u hu).symm)
      (fun u h => (extFresh u ((List.mem_append.mp h).elim (fun h => (fromP h).1) (fun h => (fromL h).1))).symm)
      pd ld (fun u hu => (eligible (fromP hu).1).2.1)

/-- Update the residual stars of answer-6 using the bound on the stable
of size fourteen. A centre on the seven-side must keep at least three
green neighbours. -/
theorem stable13_model_or_green_star {colour : EdgeColouring 33}
    (hsym : ∀ u v, colour u v = colour v u) (havoid : ¬ MonochromaticC9 colour)
    (red blue green : Fin 3) (hrb : red ≠ blue) (hrg : red ≠ green) (hbg : blue ≠ green)
    (A : Fin 6 → Fin 33) (D : Fin 7 → Fin 33)
    (hA : Function.Injective A) (hD : Function.Injective D) (sep : ∀ i j, A i ≠ D j)
    (clA : ∀ i j, i ≠ j → colour (A i) (A j) = blue)
    (clD : ∀ i j, i ≠ j → colour (D i) (D j) = blue)
    (cut : ∀ i j, colour (A i) (D j) = blue ∨ colour (A i) (D j) = green) :
    (∃ M : Stable13Model colour blue green, ∀ v, (∃ i, M.vertex i = v) ↔
      (∃ i, A i = v) ∨ (∃ j, D j = v)) ∨
    (∃ j₀, (∀ i j, j ≠ j₀ → colour (A i) (D j) = green) ∧
      3 ≤ (colourGraph colour hsym green).neighbourCountOn A (D j₀)) ∨
    (∃ i₀, (∀ i j, i ≠ i₀ → colour (A i) (D j) = green) ∧
      ∃ j k, j ≠ k ∧ colour (A i₀) (D j) = green ∧ colour (A i₀) (D k) = green) := by
  rcases stable13_model_or_residual_star colour hsym havoid blue green A D hA hD sep clA clD cut
    with model | ⟨q,star⟩ | left
  · exact Or.inl model
  · apply Or.inr
    apply Or.inl
    refine ⟨q,star,?_⟩
    let B := colourGraph colour hsym blue
    let R := colourGraph colour hsym red
    let G := colourGraph colour hsym green
    have noHigh : B.neighbourCountOn A (D q) ≤ 3 := by
      apply Classical.byContradiction
      intro h
      obtain ⟨idx, hi, hn⟩ := choose_indices (s := 6) [q] (by simp)
      let P := D ∘ idx
      have noQ (j : Fin 6) : idx j ≠ q := by simpa using hn j
      have full : B.neighbourCountOn P (D q) = 6 := by
        rw [B.neighbourCountOn_eq_countP]
        refine Eq.trans (List.countP_eq_length.mpr ?_) List.length_finRange
        intro i _
        have edge : B.Adj (D q) (P i) :=
          ⟨fun h => noQ i (hD h).symm, clD q (idx i) (noQ i).symm⟩
        simpa [Graph.neighbourProfile] using edge
      exact no_six_six_cut_with_double_high hsym havoid A P hA (hD.comp hi)
        (fun i j => sep i (idx j)) red blue green hrb hrg hbg clA
        (fun i j ne => clD _ _ (fun h => ne (hi h))) (fun i j => star i (idx j) (noQ j))
        (D q) (fun i => sep i q) (fun j he => noQ j (hD he))
        (show 4 ≤ B.neighbourCountOn A (D q) by omega)
        (show 4 ≤ B.neighbourCountOn P (D q) by omega)
    have noRed : ∀ i, ¬ R.Adj (D q) (A i) := by
      intro i he
      have eq := (hsym _ _).trans he.2
      rcases cut i q with hc | hc
      · exact hrb (eq.symm.trans hc)
      · exact hrg (eq.symm.trans hc)
    have hsum := colour_neighbourCountOn_sum colour hsym A (D q) (fun i => (sep i q).symm)
      red blue green hrb hrg hbg
    change R.neighbourCountOn A (D q) + B.neighbourCountOn A (D q) + G.neighbourCountOn A (D q) = 6 at hsum
    rw [(R.neighbourCountOn_eq_zero A (D q)).mpr noRed] at hsum
    change 3 ≤ G.neighbourCountOn A (D q)
    omega
  · exact Or.inr (Or.inr left)

/-- The remaining six-by-seven cases in answer-6. The blue cross edges
are incident to one vertex and that vertex keeps the indicated green
neighbours. -/
def Stable13CutExclusion (colour : EdgeColouring 33) (hsym : ∀ u v, colour u v = colour v u) : Prop :=
  ∀ (red blue green : Fin 3), red ≠ blue → red ≠ green → blue ≠ green →
    ∀ (A : Fin 6 → Fin 33) (D : Fin 7 → Fin 33), Function.Injective A → Function.Injective D →
      (∀ i j, A i ≠ D j) →
      (∀ i j, i ≠ j → colour (A i) (A j) = blue) →
      (∀ i j, i ≠ j → colour (D i) (D j) = blue) →
      (∀ i j, colour (A i) (D j) = blue ∨ colour (A i) (D j) = green) →
      ((∃ j₀, (∀ i j, j ≠ j₀ → colour (A i) (D j) = green) ∧
        3 ≤ (colourGraph colour hsym green).neighbourCountOn A (D j₀)) ∨
       (∃ i₀, (∀ i j, i ≠ i₀ → colour (A i) (D j) = green) ∧
        ∃ j k, j ≠ k ∧ colour (A i₀) (D j) = green ∧ colour (A i₀) (D k) = green)) → False

def Stable14Core.HasSixSevenStar {colour : EdgeColouring n} (S : Stable14Core colour)
    (hsym : ∀ u v, colour u v = colour v u) : Prop :=
  (∃ j₀, (∀ i j, j ≠ j₀ → colour (S.left i) (S.right j) = S.green) ∧
    3 ≤ (colourGraph colour hsym S.green).neighbourCountOn S.left (S.right j₀)) ∨
  (∃ i₀, (∀ i j, i ≠ i₀ → colour (S.left i) (S.right j) = S.green) ∧
    ∃ j k, j ≠ k ∧ colour (S.left i₀) (S.right j) = S.green ∧
      colour (S.left i₀) (S.right k) = S.green)

theorem Stable14Core.cut_paths_six_seven {colour : EdgeColouring n}
    (S : Stable14Core colour) (hsym : ∀ u v, colour u v = colour v u)
    (size : S.rightSize = 7)
    (star : S.HasSixSevenStar hsym) : S.HasCutPaths hsym := by
  cases S with
  | mk m blue green A D hA hD sep clA clD =>
    change m = 7 at size
    subst m
    let G := colourGraph colour hsym green
    rcases star with ⟨j₀, full, deg⟩ | ⟨i₀,full,j,k,ne,hj,hk⟩
    · exact G.paths_of_star_cut A D (Or.inl ⟨rfl,Or.inl rfl⟩) hA hD sep j₀
        (fun i j h => ⟨sep i j,full i j h⟩) (Nat.le_trans (by decide : 2 ≤ 3) deg)
    · have hc (j i) (h : i ≠ i₀) : G.Adj (D j) (A i) :=
        G.symmetric ⟨sep i j,full i j h⟩
      have hd := G.two_neighbours_of_distinct_attachments D (A i₀) j k ne
        ⟨sep i₀ j,hj⟩ ⟨sep i₀ k,hk⟩
      obtain ⟨cross, right, left⟩ := G.paths_of_star_cut D A (Or.inr ⟨rfl,rfl⟩)
        hD hA (fun j i => (sep i j).symm) i₀ hc hd
      refine ⟨?_,?_,?_⟩
      · intro i j
        obtain ⟨p,h⟩ := cross j i
        exact ⟨p.reverse,fun k => (h k.rev).elim Or.inr Or.inl⟩
      · intro i j ne
        obtain ⟨p,h⟩ := left i j ne
        exact ⟨p,fun k => (h k).elim Or.inr Or.inl⟩
      · intro i j ne
        obtain ⟨p,h⟩ := right i j ne
        exact ⟨p,fun k => (h k).elim Or.inr Or.inl⟩

private theorem Stable14Core.six_seven_star_left_attachments {colour : EdgeColouring n}
    (S : Stable14Core colour) (hsym : ∀ u v, colour u v = colour v u)
    (size : S.rightSize = 7) (star : S.HasSixSevenStar hsym) :
    let G := colourGraph colour hsym S.green
    (∀ i, 2 ≤ G.neighbourCountOn S.right (S.left i)) ∧
    ∃ full : List (Fin 6), full.Nodup ∧ 3 ≤ full.length ∧
      ∀ i ∈ full, ∀ j, G.Adj (S.left i) (S.right j) := by
  classical
  let G := colourGraph colour hsym S.green
  have fullDegree (i : Fin 6) (p : Fin S.rightSize) (h : ∀ j, j ≠ p → G.Adj (S.left i) (S.right j)) :
      2 ≤ G.neighbourCountOn S.right (S.left i) := by
    obtain ⟨f,fi,fn⟩ := choose_indices (s := 2) [p] (by simp; omega)
    exact G.two_neighbours_of_distinct_attachments S.right (S.left i) (f 0) (f 1)
      (fun e => (by decide : (0 : Fin 2) ≠ 1) (fi e))
      (h _ (by simpa using fn 0)) (h _ (by simpa using fn 1))
  rcases star with ⟨p,cross,deg⟩ | ⟨a,cross,j,k,ne,hj,hk⟩
  · refine ⟨fun i => fullDegree i p (fun j ne => ⟨S.disjoint i j,cross i j ne⟩),?_⟩
    let full := (List.finRange 6).filter (G.neighbourProfile S.left (S.right p))
    refine ⟨full,(List.nodup_finRange 6).filter _,?_,?_⟩
    · simpa only [full,← List.countP_eq_length_filter,← G.neighbourCountOn_eq_countP] using deg
    · intro i hi j
      by_cases e : j = p
      · subst j
        exact G.symmetric (by simpa [Graph.neighbourProfile] using (List.mem_filter.mp hi).2)
      · exact ⟨S.disjoint i j,cross i j e⟩
  · have full (i j) (h : i ≠ a) : G.Adj (S.left i) (S.right j) := ⟨S.disjoint i j,cross i j h⟩
    refine ⟨?_, (List.finRange 6).erase a, (List.nodup_finRange 6).erase _, ?_, ?_⟩
    · intro i
      by_cases e : i = a
      · subst i
        exact G.two_neighbours_of_distinct_attachments S.right (S.left a) j k ne ⟨S.disjoint a j,hj⟩ ⟨S.disjoint a k,hk⟩
      · exact fullDegree i j (fun l _ => full i l e)
    · simp [List.mem_finRange]
    · exact fun i hi j => full i j ((List.nodup_finRange 6).mem_erase_iff.mp hi).1

private theorem Stable14Core.six_paths_of_augmented_star {colour : EdgeColouring n}
    (S : Stable14Core colour) (hsym : ∀ u v, colour u v = colour v u)
    (size : S.rightSize = 7) (star : S.HasSixSevenStar hsym)
    (H : List (Fin n)) (hH : H.Nodup)
    (outside : ∀ u ∈ H, (∀ i, S.left i ≠ u) ∧ (∀ j, S.right j ≠ u))
    (hdegree : ∀ u ∈ H, 2 ≤ (colourGraph colour hsym S.green).neighbourCountOn S.right u) :
    let aug := (List.finRange 6).map S.left ++ H
    let G := colourGraph colour hsym S.green
    ∀ i j, i ≠ j → ∃ path : G.SimplePath 6 (inList aug i) (inList aug j),
      ∀ k, (∃ i, path.vertex k = inList aug i) ∨ ∃ j, path.vertex k = S.right j := by
  classical
  dsimp only
  let G := colourGraph colour hsym S.green
  let left := (List.finRange 6).map S.left
  let aug := left ++ H
  obtain ⟨leftDegree,full,fullNodup,fullLen,fullEdges⟩ := S.six_seven_star_left_attachments hsym size star
  have leftMem (i : Fin 6) : S.left i ∈ aug := List.mem_append_left _ (List.mem_map.mpr ⟨i,List.mem_finRange i,rfl⟩)
  have augNodup : aug.Nodup := List.nodup_append.mpr ⟨List.pairwise_map.mpr
    ((List.nodup_finRange 6).imp (fun h e => h (S.left_injective e))), hH, by
      intro u hu v hv he
      obtain ⟨j,_,rfl⟩ := List.mem_map.mp hu
      exact (outside v hv).1 j he⟩
  have belongs (u : Fin n) (hu : u ∈ aug) : (∃ i, S.left i = u) ∨ u ∈ H := by
    rcases List.mem_append.mp hu with hl | hh
    · obtain ⟨i,_,hi⟩ := List.mem_map.mp hl
      exact Or.inl ⟨i,hi⟩
    · exact Or.inr hh
  have degree (u : Fin n) (hu : u ∈ aug) : 2 ≤ G.neighbourCountOn S.right u := by
    rcases belongs u hu with ⟨i,rfl⟩ | hh
    · exact leftDegree i
    · exact hdegree u hh
  have fresh (u : Fin n) (hu : u ∈ aug) (j) : u ≠ S.right j := by
    rcases belongs u hu with ⟨i,rfl⟩ | hh
    · exact S.disjoint i j
    · exact ((outside u hh).2 j).symm
  intro i j ne
  let x := inList aug i
  let y := inList aug j
  have hx : x ∈ aug := inList_mem aug i
  have hy : y ∈ aug := inList_mem aug j
  have xy : x ≠ y := fun h => ne (inList_injective aug augNodup h)
  let core := full.map S.left
  have coreNd : core.Nodup := List.pairwise_map.mpr (fullNodup.imp (fun h e => h (S.left_injective e)))
  have coreLen : 3 ≤ core.length := by simpa [core] using fullLen
  by_cases onLeft : (∃ a, S.left a = x) ∧ (∃ b, S.left b = y)
  · obtain ⟨⟨a,ax⟩,⟨b,by'⟩⟩ := onLeft
    obtain ⟨p,hp⟩ := (S.cut_paths_six_seven hsym size star).2.1 a b
      (fun e => xy (ax.symm.trans ((congrArg S.left e).trans by')))
    have lift (x' y' : Fin n) (ex : S.left a = x') (ey : S.left b = y') :
        ∃ path : G.SimplePath 6 x' y', ∀ k,
          (∃ l, path.vertex k = inList aug l) ∨ ∃ r, path.vertex k = S.right r := by
      subst x'
      subst y'
      refine ⟨p, fun k => ?_⟩
      rcases hp k with ⟨u,hu⟩ | ⟨v,hv⟩
      · obtain ⟨l,hl⟩ := exists_inList_of_mem (leftMem u)
        exact Or.inl ⟨l,hu.trans hl.symm⟩
      · exact Or.inr ⟨v,hv⟩
    exact lift x y ax by'
  have choose : ∃ u v, u ∈ core ∧ v ∈ core ∧ u ≠ v ∧ u ≠ x ∧ u ≠ y ∧ v ≠ x ∧ v ≠ y := by
    have fromH (w) (hw : w ∈ H) (u) (hu : u ∈ core) : u ≠ w := by
      obtain ⟨a,_,rfl⟩ := List.mem_map.mp hu
      exact (outside w hw).1 a
    by_cases xH : x ∈ H
    · obtain ⟨u,hu,uy⟩ := find_outside (used := [y]) coreNd (by simp; omega)
      obtain ⟨v,hv,vu⟩ := find_outside (used := [u,y]) coreNd (by simp; omega)
      exact ⟨u,v,hu,hv,fun e => vu (by simp [e]),fromH x xH u hu,fun e => uy (by simp [e]),
        fromH x xH v hv,fun e => vu (by simp [e])⟩
    by_cases yH : y ∈ H
    · obtain ⟨u,hu,ux⟩ := find_outside (used := [x]) coreNd (by simp; omega)
      obtain ⟨v,hv,vu⟩ := find_outside (used := [u,x]) coreNd (by simp; omega)
      exact ⟨u,v,hu,hv,fun e => vu (by simp [e]),fun e => ux (by simp [e]),fromH y yH u hu,
        fun e => vu (by simp [e]),fromH y yH v hv⟩
    · exact False.elim (onLeft ⟨(belongs x hx).resolve_right xH,(belongs y hy).resolve_right yH⟩)
  obtain ⟨u,v,hu,hv,uv,ux,uy,vx,vy⟩ := choose
  obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hu
  obtain ⟨b,hb,rfl⟩ := List.mem_map.mp hv
  obtain ⟨p,hp,_⟩ := G.exists_neighbourOn_avoiding S.right x [] (by have := degree x hx; simp; omega)
  obtain ⟨r,hr,rp⟩ := G.exists_neighbourOn_avoiding S.right y [p] (by have := degree y hy; simp; omega)
  obtain ⟨q,_,hqp⟩ := find_outside (used := [p,r]) (List.nodup_finRange S.rightSize) (by simp; omega)
  let outer : Fin 4 → Fin n := inList [x,S.left a,S.left b,y]
  let inner : Fin 3 → Fin S.rightSize := inList [p,q,r]
  have outerInj : Function.Injective outer := inList_injective _
    (by simp [ux.symm,vx.symm,uy,vy,uv,xy])
  have innerInj : Function.Injective inner := inList_injective _ (by
    have pq : p ≠ q := fun e => hqp (by simp [e])
    have pr : p ≠ r := fun e => rp (by simp [e])
    have qr : q ≠ r := fun e => hqp (by simp [e])
    simp [pq,pr,qr])
  have belong (k : Fin 4) : outer k ∈ aug := by
    have cases : ∀ k : Fin 4, k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by decide
    rcases cases k with e | e | e | e <;> subst k
    · exact hx
    · exact leftMem a
    · exact leftMem b
    · exact hy
  have edges (k : Fin 3) : G.commonProfile S.right (outer k.castSucc) (outer k.succ) (inner k) = true := by
    have cases : ∀ k : Fin 3, k = 0 ∨ k = 1 ∨ k = 2 := by decide
    rcases cases k with e | e | e <;> subst k <;>
      simp only [Graph.commonProfile, Graph.neighbourProfile, Bool.and_eq_true, decide_eq_true_eq]
    · exact ⟨hp,fullEdges a ha p⟩
    · exact ⟨fullEdges a ha q,fullEdges b hb q⟩
    · exact ⟨fullEdges b hb r,hr⟩
  obtain ⟨path,mem⟩ := G.alternatingPath_of_representatives S.right outer S.right_injective outerInj
    (fun k j => fresh _ (belong k) j) inner innerInj edges
  refine ⟨path, fun k => ?_⟩
  rcases mem k with ⟨i, hi⟩ | hb
  · obtain ⟨j,hj⟩ := exists_inList_of_mem (belong i)
    exact Or.inl ⟨j,hi.trans hj.symm⟩
  · exact Or.inr hb

private theorem Stable14Core.no_six_seven_with_seventeen_eligible {colour : EdgeColouring 33}
    (S : Stable14Core colour) (hsym : ∀ u v, colour u v = colour v u)
    (size : S.rightSize = 7) (paths : S.HasCutPaths hsym) (havoid : ¬ MonochromaticC9 colour)
    (red : Fin 3) (hrb : red ≠ S.blue) (hrg : red ≠ S.green) (hbg : S.blue ≠ S.green)
    (chosen : List (Fin 33)) (len : chosen.length = 17) (nd : chosen.Nodup)
    (out : ∀ u ∈ chosen, (∀ i, S.left i ≠ u) ∧ (∀ j, S.right j ≠ u))
    (rightBlue : ∀ u ∈ chosen, (colourGraph colour hsym S.blue).neighbourCountOn S.right u ≤ 2)
    (greenForHigh : ∀ u ∈ chosen, 3 ≤ (colourGraph colour hsym S.blue).neighbourCountOn S.left u →
      (colourGraph colour hsym S.green).neighbourCountOn S.right u ≤ 1)
    (highDegree : ∀ u ∈ chosen, 3 ≤ (colourGraph colour hsym S.blue).neighbourCountOn S.left u →
      (colourGraph colour hsym S.blue).neighbourCountOn S.left u = 3)
    (lowInHigh : ∀ u ∈ chosen, ∀ v ∈ chosen,
      3 ≤ (colourGraph colour hsym S.blue).neighbourCountOn S.left u →
      (colourGraph colour hsym S.blue).neighbourCountOn S.left v = 2 →
      ∀ i, (colourGraph colour hsym S.blue).Adj v (S.left i) →
        (colourGraph colour hsym S.blue).Adj u (S.left i)) : False := by
  classical
  let R := colourGraph colour hsym red
  let B := colourGraph colour hsym S.blue
  let G := colourGraph colour hsym S.green
  have avoid (c : Fin 3) : ¬ (colourGraph colour hsym c).ContainsC9 :=
    fun h => havoid ((monochromatic_iff_colour_graph colour hsym).mpr ⟨c,h⟩)
  let left (u : Fin 33) := decide (B.neighbourCountOn S.left u ≤ 2 ∧ ∀ i, ¬ G.Adj u (S.left i))
  let L := chosen.filter left
  let P := chosen.filter fun u => !left u
  have total : L.length + P.length = 17 := by
    simpa [L,P,len,List.countP_eq_length_filter] using (List.length_eq_countP_add_countP left (l := chosen)).symm
  have ln : L.Nodup := nd.filter _
  have pn : P.Nodup := nd.filter _
  have lm {u} (hu : u ∈ L) : u ∈ chosen ∧ B.neighbourCountOn S.left u ≤ 2 ∧
      ∀ i, ¬ G.Adj u (S.left i) :=
    ⟨(List.mem_filter.mp hu).1, of_decide_eq_true (List.mem_filter.mp hu).2⟩
  have pm {u} (hu : u ∈ P) : u ∈ chosen ∧ left u = false := by
    simpa only [Bool.not_eq_true'] using List.mem_filter.mp hu
  have disj (u) (hu : u ∈ L) (v) (hv : v ∈ P) : u ≠ v := by
    intro h
    subst v
    have he : left u = true := (List.mem_filter.mp hu).2
    rw [(pm hv).2] at he
    contradiction
  have freshL (u) (hu : u ∈ chosen) (i) : u ≠ S.left i := ((out u hu).1 i).symm
  have freshR (u) (hu : u ∈ chosen) (i) : u ≠ S.right i := ((out u hu).2 i).symm
  have greenP (u) (hu : u ∈ P) : G.neighbourCountOn S.right u ≤ 1 := by
    by_cases h : B.neighbourCountOn S.left u ≤ 2
    · rcases S.no_green_on_one_side_of_cut_paths hsym paths havoid u (out u (pm hu).1).1 (out u (pm hu).1).2 with he | he
      · have yes : left u = true := decide_eq_true ⟨h,he⟩
        rw [(pm hu).2] at yes
        contradiction
      · rw [(G.neighbourCountOn_eq_zero S.right u).mpr he]
        decide
    · exact greenForHigh u (pm hu).1 (show 3 ≤ B.neighbourCountOn S.left u by omega)
  let pR (u : Fin 33) := decide (G.neighbourCountOn S.right u ≤ 1)
  let pL (u : Fin 33) := decide (G.neighbourCountOn S.left u ≤ 1)
  let usable := chosen.filter pR
  have good {u} (h : u ∈ usable) : u ∈ chosen ∧ G.neighbourCountOn S.right u ≤ 1 :=
    ⟨(List.mem_filter.mp h).1, of_decide_eq_true (List.mem_filter.mp h).2⟩
  have trim : ∃ E : Fin 6 → Fin S.rightSize, Function.Injective E ∧
      ∀ u ∈ usable, 4 ≤ R.neighbourCountOn (S.right ∘ E) u := by
    cases S with
    | mk m blue green A D hA hD sep clA clD =>
      change m = 7 at size
      subst m
      exact trim_seven_clique_red_side hsym havoid red blue green hrb hrg hbg D hD clD
        usable (fun u hu => freshR u (good hu).1) (fun u hu => rightBlue u (good hu).1)
        (fun u hu => (good hu).2)
  obtain ⟨E,eInj,redRight⟩ := trim
  let D := S.right ∘ E
  have di : Function.Injective D := S.right_injective.comp eInj
  have sep (i j) : S.left i ≠ D j := S.disjoint i (E j)
  have redL (u) (hu : u ∈ L) : 4 ≤ R.neighbourCountOn S.left u := by
    have h := red_degree_of_assigned_vertex hsym red S.blue S.green hrb hrg hbg S.left u
      (freshL u (lm hu).1) (lm hu).2.1 (lm hu).2.2
    change 6 ≤ R.neighbourCountOn S.left u + 2 at h
    omega
  have redP (u) (hu : u ∈ P) : 4 ≤ R.neighbourCountOn D u :=
    redRight u (List.mem_filter.mpr ⟨(pm hu).1,decide_eq_true (greenP u hu)⟩)
  by_cases big : 9 ≤ L.length
  · have wdeg (w) (hw : w ∈ L) (hp : pR w = true) : 4 ≤ R.neighbourCountOn D w :=
      redRight w (List.mem_filter.mpr ⟨(lm hw).1,hp⟩)
    refine no_large_six_side_exterior_groups (avoid red) (avoid S.blue)
      (no_independent_fourteen colour hsym havoid red) (no_independent_fifteen colour hsym havoid red)
      S.left D S.left_injective di sep L P ln pn total big disj ?_ redL redP pR ?_ ?_ ?_
    · intro u hu
      have h : u ∈ chosen := (List.mem_append.mp hu).elim (fun h => (lm h).1) (fun h => (pm h).1)
      exact ⟨freshL u h,fun i => freshR u h (E i)⟩
    · intro u hu v hv ne hp hq noRed
      have ug : ¬ G.neighbourCountOn S.right u ≤ 1 := of_decide_eq_false hp
      have vg : ¬ G.neighbourCountOn S.right v ≤ 1 := of_decide_eq_false hq
      have fu := out u (lm hu).1
      have fv := out v (lm hv).1
      exact adj_blue_of_no_red_green hrb hrg hbg ne noRed
        (S.no_green_edge_same_side_of_cut_paths hsym paths havoid u v fu.1 fu.2 fv.1 fv.2
          (Or.inr ⟨show 1 ≤ G.neighbourCountOn S.right u by omega,
            show 2 ≤ G.neighbourCountOn S.right v by omega⟩))
    · intro w hw hp
      exact Nat.le_trans (by decide : 2 ≤ 4) (wdeg w hw hp)
    · intro w hw hp y hy
      have := wdeg w hw hp
      have := redP y hy
      have := R.commonNeighbourCountOn_lower D w y
      change 1 ≤ R.commonNeighbourCountOn D w y
      omega
  · have sum (w) (hw : w ∈ chosen) :
        R.neighbourCountOn S.left w + B.neighbourCountOn S.left w + G.neighbourCountOn S.left w = 6 :=
      colour_neighbourCountOn_sum colour hsym S.left w (freshL w hw) red S.blue S.green hrb hrg hbg
    have wBound (w) (hw : w ∈ P) (hp : pL w = true) : 2 ≤ R.neighbourCountOn S.left w := by
      have h := sum w (pm hw).1
      have hg : G.neighbourCountOn S.left w ≤ 1 := of_decide_eq_true hp
      by_cases hb : 3 ≤ B.neighbourCountOn S.left w
      · have he : B.neighbourCountOn S.left w = 3 := highDegree w (pm hw).1 hb
        omega
      · omega
    refine no_large_six_side_exterior_groups (avoid red) (avoid S.blue)
      (no_independent_fourteen colour hsym havoid red) (no_independent_fifteen colour hsym havoid red)
      D S.left di S.left_injective (fun j i => (sep i j).symm) P L pn ln
      (by omega) (by omega) (fun u hu v hv => (disj v hv u hu).symm) ?_ redP redL pL ?_ wBound ?_
    · intro u hu
      have h : u ∈ chosen := (List.mem_append.mp hu).elim (fun h => (pm h).1) (fun h => (lm h).1)
      exact ⟨fun i => freshR u h (E i),freshL u h⟩
    · intro u hu v hv ne hp hq noRed
      have ug : ¬ G.neighbourCountOn S.left u ≤ 1 := of_decide_eq_false hp
      have vg : ¬ G.neighbourCountOn S.left v ≤ 1 := of_decide_eq_false hq
      have fu := out u (pm hu).1
      have fv := out v (pm hv).1
      exact adj_blue_of_no_red_green hrb hrg hbg ne noRed
        (S.no_green_edge_same_side_of_cut_paths hsym paths havoid u v fu.1 fu.2 fv.1 fv.2
          (Or.inl ⟨show 1 ≤ G.neighbourCountOn S.left u by omega,
            show 2 ≤ G.neighbourCountOn S.left v by omega⟩))
    · intro w hw hp y hy
      have hg : G.neighbourCountOn S.left w ≤ 1 := of_decide_eq_true hp
      have sumW := sum w (pm hw).1
      have yw := redL y hy
      by_cases high : 3 ≤ B.neighbourCountOn S.left w
      · apply Classical.byContradiction
        intro h
        change ¬ 1 ≤ R.commonNeighbourCountOn S.left w y at h
        have zero : R.commonNeighbourCountOn S.left w y = 0 := by omega
        rw [R.commonNeighbourCountOn_eq_zero] at zero
        have toBlue (i) (hi : R.Adj w (S.left i)) : B.Adj y (S.left i) :=
          adj_blue_of_no_red_green hrb hrg hbg (freshL y (lm hy).1 i)
            (fun h => zero ⟨i,hi,h⟩) ((lm hy).2.2 i)
        obtain ⟨i,hi,_⟩ := R.exists_neighbourOn_avoiding S.left w []
          (by have := wBound w hw hp; simp; omega)
        obtain ⟨j,hj,hn⟩ := R.exists_neighbourOn_avoiding S.left w [i]
          (by have := wBound w hw hp; simp; omega)
        have two := B.two_neighbours_of_distinct_attachments S.left y i j
          (fun e => hn (by simp [e])) (toBlue i hi) (toBlue j hj)
        have eq : B.neighbourCountOn S.left y = 2 := by have := (lm hy).2.1; omega
        exact hrb (hi.2.symm.trans (lowInHigh w (pm hw).1 y (lm hy).1 high eq i (toBlue i hi)).2)
      · have := R.commonNeighbourCountOn_lower S.left w y
        change 1 ≤ R.commonNeighbourCountOn S.left w y
        omega

private theorem Stable14Core.no_six_seven_with_large_triplet {colour : EdgeColouring 33}
    (S : Stable14Core colour) (hsym : ∀ u v, colour u v = colour v u)
    (size : S.rightSize = 7) (star : S.HasSixSevenStar hsym) (paths : S.HasCutPaths hsym)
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
    (outer : List (Fin 33)) (nd : outer.Nodup) (len : 20 ≤ outer.length)
    (outside : ∀ u ∈ outer, (∀ i, S.left i ≠ u) ∧ (∀ j, S.right j ≠ u))
    (rightBound : (outer.filter fun w => decide
      (3 ≤ (colourGraph colour hsym S.blue).neighbourCountOn S.right w)).length ≤ 1)
    (large : 3 ≤ (outer.filter fun w => decide (
      3 ≤ (colourGraph colour hsym S.blue).neighbourCountOn S.left w ∧
      2 ≤ (colourGraph colour hsym S.green).neighbourCountOn S.right w)).length) : False := by
  classical
  let B := colourGraph colour hsym S.blue
  let G := colourGraph colour hsym S.green
  let R := colourGraph colour hsym red
  let H := outer.filter fun w => decide (3 ≤ B.neighbourCountOn S.left w ∧
    2 ≤ G.neighbourCountOn S.right w)
  let Zall := outer.filter fun w => decide (G.neighbourCountOn S.right w = 0)
  let Z := Zall.filter fun w => decide (B.neighbourCountOn S.right w ≤ 2)
  let badRight := outer.filter fun w => decide (3 ≤ B.neighbourCountOn S.right w)
  have hH : H.Nodup := nd.filter _
  have hZ : Z.Nodup := (nd.filter _).filter _
  change 3 ≤ H.length at large
  change badRight.length ≤ 1 at rightBound
  have cover : Zall ⊆ badRight ++ Z := by
    intro w hw
    by_cases h : 3 ≤ B.neighbourCountOn S.right w
    · exact List.mem_append_left _ (List.mem_filter.mpr ⟨(List.mem_filter.mp hw).1,decide_eq_true h⟩)
    · exact List.mem_append_right _ (List.mem_filter.mpr ⟨hw,decide_eq_true (show B.neighbourCountOn S.right w ≤ 2 by omega)⟩)
  have zLen : 11 ≤ Z.length := by
    have bound : outer.length ≤ 8 + Zall.length := S.common_triple_without_green_count hsym paths
      havoid red hrb hrg hbg v degree align low outer nd outside large
    have ndZall : Zall.Nodup := nd.filter _
    have boundZ := ndZall.length_le_of_subset cover
    rw [List.length_append] at boundZ
    omega
  have hm (u) (hu : u ∈ H) : u ∈ outer ∧ 3 ≤ B.neighbourCountOn S.left u ∧ 2 ≤ G.neighbourCountOn S.right u :=
    ⟨(List.mem_filter.mp hu).1,of_decide_eq_true (List.mem_filter.mp hu).2⟩
  have zm (u) (hu : u ∈ Z) : u ∈ outer ∧ B.neighbourCountOn S.right u ≤ 2 ∧
      G.neighbourCountOn S.right u = 0 :=
    ⟨(List.mem_filter.mp (List.mem_filter.mp hu).1).1,of_decide_eq_true (List.mem_filter.mp hu).2,
      of_decide_eq_true (List.mem_filter.mp (List.mem_filter.mp hu).1).2⟩
  have disjoint (u) (hu : u ∈ H) (z) (hz : z ∈ Z) : u ≠ z := by
    intro e
    subst z
    have hg := (hm u hu).2.2
    have hz' := (zm u hz).2.2
    omega
  have noB : ¬ B.ContainsC9 := fun h => havoid ((monochromatic_iff_colour_graph colour hsym).mpr ⟨S.blue,h⟩)
  have redZPair (x) (hx : x ∈ Z) (y) (hy : y ∈ Z) (ne : x ≠ y) :
      4 ≤ R.commonNeighbourCountOn S.right x y :=
    red_common_of_assigned_vertices hsym red S.blue S.green hrb hrg hbg S.right (Or.inl size)
      S.right_injective noB (fun i j h => ⟨fun e => h (S.right_injective e),S.right_clique i j h⟩)
      x y ne (fun j => ((outside x (zm x hx).1).2 j).symm) (fun j => ((outside y (zm y hy).1).2 j).symm)
      (zm x hx).2.1 (zm y hy).2.1
      ((G.neighbourCountOn_eq_zero S.right x).mp (zm x hx).2.2)
      ((G.neighbourCountOn_eq_zero S.right y).mp (zm y hy).2.2)
  obtain ⟨T,U,hT,hU,sep,inT,inU⟩ := B.split_neighbourhood_three S.left v degree
  obtain ⟨redU, redH⟩ := S.red_clique_of_common_triple_of_paths hsym paths havoid red hrb hrg hbg T U
    hT sep v inT align H [] hH large
    (fun u hu => outside u (hm u (by simpa using hu)).1)
    (fun u hu => (hm u (by simpa using hu)).2.1)
    (fun u hu => (hm u hu).2.2) (by simp)
  obtain ⟨Z₀, subZ, ndZ₀, lenZ₀, indepZ₀, sparse⟩ := S.common_triple_sparse_red hsym havoid
    red U hU H Z hH hZ large zLen (by
      intro z hz
      exact (List.mem_append.mp hz).elim (fun h => outside z (hm z h).1) (fun h => outside z (zm z h).1))
    disjoint (fun u hu y hy ne => redH u hu y (by simpa using hy) ne)
    (fun u hu i => redU u (by simpa using hu) i) redZPair
  exact S.no_common_triple_augmented hsym havoid red hrb hrg hbg v T U hT hU inT inU align low
    H H Z₀ hH hH (fun _ h => h) large (by omega) ndZ₀ (by omega)
    (fun u hu => outside u (hm u hu).1) (fun z hz => outside z (zm z (subZ hz)).1)
    (fun u hu => (hm u hu).2.1) (fun u hu z hz => disjoint u hu z (subZ hz)) indepZ₀ sparse
    (S.six_paths_of_augmented_star hsym size star H hH
      (fun u hu => outside u (hm u hu).1) (fun u hu => (hm u hu).2.2))

private theorem Stable14Core.no_six_seven_cut {colour : EdgeColouring 33}
    (S : Stable14Core colour) (hsym : ∀ u v, colour u v = colour v u)
    (size : S.rightSize = 7) (star : S.HasSixSevenStar hsym) (paths : S.HasCutPaths hsym) (havoid : ¬ MonochromaticC9 colour)
    (red : Fin 3) (hrb : red ≠ S.blue) (hrg : red ≠ S.green) (hbg : S.blue ≠ S.green)
 : False := by
  classical
  let B := colourGraph colour hsym S.blue
  let G := colourGraph colour hsym S.green
  rcases S.exterior_or_common_triple_profiles_of_size hsym (Or.inl size) havoid with good | common
  · obtain ⟨chosen,len,nd,facts⟩ := good
    refine S.no_six_seven_with_seventeen_eligible hsym size paths havoid red hrb hrg hbg
      chosen len nd (fun u hu => (facts u hu).1) (fun u hu => (facts u hu).2.2) ?_ ?_ ?_
    · intro u hu high
      exact False.elim (Nat.not_lt_of_ge (facts u hu).2.1 high)
    · intro u hu high
      exact False.elim (Nat.not_lt_of_ge (facts u hu).2.1 high)
    · intro u hu _ _ high
      exact False.elim (Nat.not_lt_of_ge (facts u hu).2.1 high)
  obtain ⟨v,_,degree,align,low,_⟩ := common
  let out (u : Fin 33) := (∀ i, S.left i ≠ u) ∧ (∀ j, S.right j ≠ u)
  let outer := (List.finRange 33).filter fun u => decide (out u)
  have outside (u) (hu : u ∈ outer) : out u := of_decide_eq_true (List.mem_filter.mp hu).2
  have nd : outer.Nodup := (List.nodup_finRange 33).filter _
  have enough : 20 ≤ outer.length := by
    have h : 33 ≤ 6 + S.rightSize + outer.length := S.exterior_count
    omega
  let bad (w : Fin 33) := decide (3 ≤ B.neighbourCountOn S.left w ∧ 2 ≤ G.neighbourCountOn S.right w)
  let badRight (w : Fin 33) := decide (3 ≤ B.neighbourCountOn S.right w)
  have rightBound : (outer.filter badRight).length ≤ 1 := by
    have noB : ¬ B.ContainsC9 := fun h => havoid ((monochromatic_iff_colour_graph colour hsym).mpr ⟨S.blue,h⟩)
    have bound := B.clique_attachment_bad_list_bound noB S.right (Or.inl size) S.right_injective
      (fun i j ne => ⟨fun h => ne (S.right_injective h), S.right_clique i j ne⟩)
      (outer.filter badRight) (nd.filter _) (fun u hu =>
        ⟨(outside u (List.mem_filter.mp hu).1).2, of_decide_eq_true (List.mem_filter.mp hu).2⟩)
    omega
  by_cases h : 3 ≤ (outer.filter bad).length
  · exact S.no_six_seven_with_large_triplet hsym size star paths havoid red hrb hrg hbg
      v degree align low outer nd enough outside rightBound h
  let unusable (u : Fin 33) := bad u || badRight u
  let good := outer.filter fun u => !unusable u
  have count : 17 ≤ good.length := by
    have cover : outer ⊆ outer.filter bad ++ outer.filter badRight ++ good := by
      intro u hu
      by_cases hl : bad u = true
      · exact List.mem_append_left _ (List.mem_append_left _ (List.mem_filter.mpr ⟨hu,hl⟩))
      by_cases hr : badRight u = true
      · exact List.mem_append_left _ (List.mem_append_right _ (List.mem_filter.mpr ⟨hu,hr⟩))
      · exact List.mem_append_right _ (List.mem_filter.mpr ⟨hu,by simp [unusable,hl,hr]⟩)
    have bound := nd.length_le_of_subset cover
    simp only [List.length_append] at bound
    omega
  let chosen := good.take 17
  have len : chosen.length = 17 := by simp [chosen,Nat.min_eq_left count]
  have ndChosen : chosen.Nodup := (nd.filter _).take
  have valid {u} (hu : u ∈ chosen) : u ∈ outer ∧ bad u = false ∧ badRight u = false := by
    simpa only [unusable,Bool.not_eq_true',Bool.or_eq_false_iff]
      using List.mem_filter.mp (List.mem_of_mem_take hu)
  refine S.no_six_seven_with_seventeen_eligible hsym size paths havoid red hrb hrg hbg
    chosen len ndChosen (fun u hu => outside u (valid hu).1) ?_ ?_ ?_ ?_
  · intro u hu
    have hb : ¬ 3 ≤ B.neighbourCountOn S.right u := of_decide_eq_false (valid hu).2.2
    change B.neighbourCountOn S.right u ≤ 2
    omega
  · intro u hu high
    have hb : ¬ (3 ≤ B.neighbourCountOn S.left u ∧ 2 ≤ G.neighbourCountOn S.right u) :=
      of_decide_eq_false (valid hu).2.1
    change 3 ≤ B.neighbourCountOn S.left u at high
    change G.neighbourCountOn S.right u ≤ 1
    omega
  · intro u hu high
    have eq : B.neighbourCountOn S.left v = B.neighbourCountOn S.left u := by
      simp only [Graph.neighbourCountOn_eq_countP]
      apply List.countP_congr
      intro i _
      simpa [Graph.neighbourProfile] using align u (outside u (valid hu).1) high i
    exact eq.symm.trans degree
  · intro u hu w hw high two i e
    exact (align u (outside u (valid hu).1) high i).mp (low w (outside w (valid hw).1) two i e)

theorem stable13_six_seven_cut_exclusion (colour : EdgeColouring 33)
    (hsym : ∀ u v, colour u v = colour v u) (havoid : ¬ MonochromaticC9 colour)
    : Stable13CutExclusion colour hsym := by
  intro red blue green hrb hrg hbg A D hA hD sep clA clD _cut residual
  let S : Stable14Core colour := ⟨7,blue,green,A,D,hA,hD,sep,clA,clD⟩
  exact S.no_six_seven_cut hsym rfl residual (S.cut_paths_six_seven hsym rfl residual)
    havoid red hrb hrg hbg

/-- Every red stable of order thirteen in a counterexample admits one
of the seven models of answer-6 with exactly the given vertices. -/
theorem stable13_models_cover (colour : EdgeColouring 33)
    (hsym : ∀ u v, colour u v = colour v u) (havoid : ¬ MonochromaticC9 colour) :
    Stable13ModelsCover colour hsym := by
  intro c vertices inj hind
  obtain ⟨b,g,hb,hg,hbg,cases⟩ := stable13_model_or_six_seven_of_cycle10_ramsey13
    cycle10_ramsey13 colour hsym havoid c vertices inj hind
  refine ⟨b,g,hb,hg,hbg,?_⟩
  rcases cases with ⟨M,_,covered⟩ | ⟨A,D,hA,hD,sep,clA,clD,cut,covered⟩
  · exact ⟨M,covered⟩
  · rcases stable13_model_or_green_star hsym havoid c b g hb.symm hg.symm hbg A D hA hD sep clA clD cut
      with ⟨M,hM⟩ | residual
    · exact ⟨M,fun v => (hM v).trans (covered v)⟩
    · exact False.elim (stable13_six_seven_cut_exclusion colour hsym havoid c b g hb.symm hg.symm hbg
        A D hA hD sep clA clD cut residual)

/-- The independence bound of answer-33, with both upstream reductions
proved in Lean. -/
theorem no_independent_thirteen (colour : EdgeColouring 33)
    (hsym : ∀ u v, colour u v = colour v u) (havoid : ¬ MonochromaticC9 colour)
    (red : Fin 3) : ¬ (colourGraph colour hsym red).HasIndependentSet 13 :=
  no_independent_thirteen_of_models colour hsym havoid
    (no_independent_fourteen colour hsym havoid) (stable13_models_cover colour hsym havoid) red

#print axioms Graph.six_side_red_path
#print axioms Graph.six_side_path_from_endpoint
#print axioms Graph.independent_of_six_side_degree
#print axioms Stable14ExteriorGroups.ordinary_contradiction
#print axioms Stable14Core.common_triple_small_contradiction
#print axioms no_independent_fourteen
#print axioms no_six_six_cut_with_double_high
#print axioms stable13_model_or_green_star
#print axioms Stable14Core.cut_paths_six_seven
#print axioms stable13_six_seven_cut_exclusion
#print axioms stable13_models_cover
#print axioms no_independent_thirteen
#print axioms Graph.no_cross_edge_via_six_side
#print axioms Stable14ExteriorGroups.no_cross_red_of_two_witnesses_on_left

end RamseyC9
