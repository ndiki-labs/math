module
import all RamseyC9.ColourGraphs

namespace RamseyC9

/-- The witnesses in the multipartite table of `answer-33`. A pair labels a
part and the index of one chosen vertex within it. -/
private def multipartiteWitnesses : List (List Nat × List (Nat × Nat)) := [
  ([1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1], [(3, 0), (4, 0), (5, 0), (6, 0), (7, 0), (8, 0), (9, 0), (10, 0), (11, 0)]),
  ([1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2], [(3, 0), (4, 0), (5, 0), (6, 0), (7, 0), (8, 0), (10, 0), (9, 0), (10, 1)]),
  ([1, 1, 1, 1, 1, 1, 1, 1, 1, 3], [(3, 0), (4, 0), (5, 0), (6, 0), (9, 0), (7, 0), (9, 1), (8, 0), (9, 2)]),
  ([1, 1, 1, 1, 1, 1, 1, 1, 2, 2], [(3, 0), (4, 0), (5, 0), (6, 0), (7, 0), (8, 0), (9, 0), (8, 1), (9, 1)]),
  ([1, 1, 1, 1, 1, 1, 1, 1, 4], [(3, 0), (4, 0), (8, 0), (5, 0), (8, 1), (6, 0), (8, 2), (7, 0), (8, 3)]),
  ([1, 1, 1, 1, 1, 1, 1, 2, 3], [(3, 0), (4, 0), (5, 0), (6, 0), (8, 0), (7, 0), (8, 1), (7, 1), (8, 2)]),
  ([1, 1, 1, 1, 1, 1, 1, 5], [(2, 0), (3, 0), (7, 0), (4, 0), (7, 1), (5, 0), (7, 2), (6, 0), (7, 3)]),
  ([1, 1, 1, 1, 1, 1, 2, 2, 2], [(3, 0), (4, 0), (5, 0), (6, 0), (7, 0), (6, 1), (8, 0), (7, 1), (8, 1)]),
  ([1, 1, 1, 1, 1, 1, 2, 4], [(3, 0), (4, 0), (7, 0), (5, 0), (7, 1), (6, 0), (7, 2), (6, 1), (7, 3)]),
  ([1, 1, 1, 1, 1, 1, 3, 3], [(3, 0), (4, 0), (5, 0), (6, 0), (7, 0), (6, 1), (7, 1), (6, 2), (7, 2)]),
  ([1, 1, 1, 1, 1, 1, 6], [(1, 0), (2, 0), (6, 0), (3, 0), (6, 1), (4, 0), (6, 2), (5, 0), (6, 3)]),
  ([1, 1, 1, 1, 1, 2, 2, 3], [(3, 0), (4, 0), (5, 0), (6, 0), (7, 0), (5, 1), (7, 1), (6, 1), (7, 2)]),
  ([1, 1, 1, 1, 1, 2, 5], [(2, 0), (3, 0), (6, 0), (4, 0), (6, 1), (5, 0), (6, 2), (5, 1), (6, 3)]),
  ([1, 1, 1, 1, 1, 3, 4], [(3, 0), (4, 0), (6, 0), (5, 0), (6, 1), (5, 1), (6, 2), (5, 2), (6, 3)]),
  ([1, 1, 1, 1, 1, 7], [(0, 0), (1, 0), (5, 0), (2, 0), (5, 1), (3, 0), (5, 2), (4, 0), (5, 3)]),
  ([1, 1, 1, 1, 2, 2, 2, 2], [(3, 0), (4, 0), (5, 0), (4, 1), (5, 1), (6, 0), (7, 0), (6, 1), (7, 1)]),
  ([1, 1, 1, 1, 2, 2, 4], [(3, 0), (4, 0), (6, 0), (4, 1), (6, 1), (5, 0), (6, 2), (5, 1), (6, 3)]),
  ([1, 1, 1, 1, 2, 3, 3], [(3, 0), (4, 0), (5, 0), (4, 1), (6, 0), (5, 1), (6, 1), (5, 2), (6, 2)]),
  ([1, 1, 1, 1, 2, 6], [(1, 0), (2, 0), (5, 0), (3, 0), (5, 1), (4, 0), (5, 2), (4, 1), (5, 3)]),
  ([1, 1, 1, 1, 3, 5], [(2, 0), (3, 0), (5, 0), (4, 0), (5, 1), (4, 1), (5, 2), (4, 2), (5, 3)]),
  ([1, 1, 1, 1, 4, 4], [(3, 0), (4, 0), (5, 0), (4, 1), (5, 1), (4, 2), (5, 2), (4, 3), (5, 3)]),
  ([1, 1, 1, 2, 2, 2, 3], [(3, 0), (4, 0), (3, 1), (4, 1), (6, 0), (5, 0), (6, 1), (5, 1), (6, 2)]),
  ([1, 1, 1, 2, 2, 5], [(2, 0), (3, 0), (5, 0), (3, 1), (5, 1), (4, 0), (5, 2), (4, 1), (5, 3)]),
  ([1, 1, 1, 2, 3, 4], [(3, 0), (4, 0), (5, 0), (3, 1), (5, 1), (4, 1), (5, 2), (4, 2), (5, 3)]),
  ([1, 1, 1, 2, 7], [(0, 0), (1, 0), (4, 0), (2, 0), (4, 1), (3, 0), (4, 2), (3, 1), (4, 3)]),
  ([1, 1, 1, 3, 3, 3], [(3, 0), (4, 0), (3, 1), (4, 1), (5, 0), (3, 2), (5, 1), (4, 2), (5, 2)]),
  ([1, 1, 1, 3, 6], [(1, 0), (2, 0), (4, 0), (3, 0), (4, 1), (3, 1), (4, 2), (3, 2), (4, 3)]),
  ([1, 1, 1, 4, 5], [(2, 0), (3, 0), (4, 0), (3, 1), (4, 1), (3, 2), (4, 2), (3, 3), (4, 3)]),
  ([1, 1, 2, 2, 2, 2, 2], [(2, 0), (3, 0), (4, 0), (3, 1), (4, 1), (5, 0), (6, 0), (5, 1), (6, 1)]),
  ([1, 1, 2, 2, 2, 4], [(2, 0), (3, 0), (5, 0), (3, 1), (5, 1), (4, 0), (5, 2), (4, 1), (5, 3)]),
  ([1, 1, 2, 2, 3, 3], [(2, 0), (3, 0), (4, 0), (3, 1), (5, 0), (4, 1), (5, 1), (4, 2), (5, 2)]),
  ([1, 1, 2, 2, 6], [(1, 0), (2, 0), (4, 0), (2, 1), (4, 1), (3, 0), (4, 2), (3, 1), (4, 3)]),
  ([1, 1, 2, 3, 5], [(2, 0), (3, 0), (4, 0), (2, 1), (4, 1), (3, 1), (4, 2), (3, 2), (4, 3)]),
  ([1, 1, 2, 4, 4], [(2, 0), (3, 0), (4, 0), (3, 1), (4, 1), (3, 2), (4, 2), (3, 3), (4, 3)]),
  ([1, 1, 3, 3, 4], [(2, 0), (3, 0), (4, 0), (2, 1), (4, 1), (3, 1), (4, 2), (3, 2), (4, 3)]),
  ([1, 2, 2, 2, 2, 3], [(2, 0), (3, 0), (2, 1), (3, 1), (5, 0), (4, 0), (5, 1), (4, 1), (5, 2)]),
  ([1, 2, 2, 2, 5], [(1, 0), (2, 0), (4, 0), (2, 1), (4, 1), (3, 0), (4, 2), (3, 1), (4, 3)]),
  ([1, 2, 2, 3, 4], [(2, 0), (3, 0), (4, 0), (2, 1), (4, 1), (3, 1), (4, 2), (3, 2), (4, 3)]),
  ([1, 2, 3, 3, 3], [(2, 0), (3, 0), (2, 1), (3, 1), (4, 0), (2, 2), (4, 1), (3, 2), (4, 2)]),
  ([2, 2, 2, 2, 2, 2], [(1, 0), (2, 0), (3, 0), (2, 1), (3, 1), (4, 0), (5, 0), (4, 1), (5, 1)]),
  ([2, 2, 2, 2, 4], [(1, 0), (2, 0), (4, 0), (2, 1), (4, 1), (3, 0), (4, 2), (3, 1), (4, 3)]),
  ([2, 2, 2, 3, 3], [(1, 0), (2, 0), (3, 0), (2, 1), (4, 0), (3, 1), (4, 1), (3, 2), (4, 2)])
]

private def partitions : Nat → Nat → Nat → List (List Nat)
  | 0, total, _ => if total = 0 then [[]] else []
  | fuel + 1, total, lower =>
    if total = 0 then [[]] else
      ((List.range (total + 1)).filter fun a => decide (lower ≤ a)).flatMap
        fun a => (partitions fuel (total - a) a).map (List.cons a)

private theorem mem_partitions (parts : List Nat) (fuel lower : Nat)
    (hlen : parts.length ≤ fuel) (hpos : 0 < lower)
    (hbound : ∀ a ∈ parts, lower ≤ a) (hsorted : parts.Pairwise (· ≤ ·)) :
    parts ∈ partitions fuel parts.sum lower := by
  induction parts generalizing fuel lower with
  | nil => cases fuel <;> simp [partitions]
  | cons a rest ih =>
    cases fuel with
    | zero => simp at hlen
    | succ fuel =>
      obtain ⟨horder, hrest⟩ := List.pairwise_cons.mp hsorted
      have ha := hbound a (by simp)
      have hsum : a + rest.sum ≠ 0 := by omega
      have hlen' : rest.length ≤ fuel := by simpa using hlen
      have htail := ih fuel a hlen' (by omega) horder hrest
      simp only [partitions, List.sum_cons, hsum, ite_false]
      exact List.mem_flatMap.mpr ⟨a, by simp [ha]; omega,
        List.mem_map.mpr ⟨rest, by simpa using htail, rfl⟩⟩

private def candidateParts : List (List Nat) :=
  (partitions 12 12 1).filter fun parts => decide (5 ≤ parts.length) &&
    parts.all (fun size => decide (size ≤ 7))

private theorem partition_length_le_sum (parts : List Nat) (hpos : ∀ a ∈ parts, 1 ≤ a) :
    parts.length ≤ parts.sum := by
  induction parts with
  | nil => simp
  | cons a rest ih =>
    have ha := hpos a (by simp)
    have hrest := ih (fun x hx => hpos x (List.mem_cons_of_mem _ hx))
    simp only [List.length_cons, List.sum_cons]
    omega

private theorem mem_candidateParts (parts : List Nat)
    (htotal : parts.sum = 12) (hparts : 5 ≤ parts.length)
    (hsize : ∀ size ∈ parts, 1 ≤ size ∧ size ≤ 7)
    (hsorted : parts.Pairwise (· ≤ ·)) : parts ∈ candidateParts := by
  have hlen := partition_length_le_sum parts (fun x hx => (hsize x hx).1)
  have hm := mem_partitions parts 12 1 (by omega) (by decide)
    (fun a ha => (hsize a ha).1) hsorted
  rw [htotal] at hm
  exact List.mem_filter.mpr ⟨hm, by
    simp [hparts, List.all_eq_true]
    exact fun x hx => (hsize x hx).2⟩

private def validWord (parts : List Nat) (word : List (Nat × Nat)) : Bool :=
  decide (word.length = 9) && decide word.Nodup &&
    word.all (fun x => decide (x.1 < parts.length ∧ x.2 < parts[x.1]?.getD 0)) &&
    (List.finRange 9).all fun i =>
      (word[i.val]?.getD (0, 0)).1 != (word[(next i).val]?.getD (0, 0)).1

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem multipartiteWitnesses_cover :
    candidateParts.all (fun parts =>
      multipartiteWitnesses.any (fun entry => entry.1 == parts && validWord parts entry.2)) = true := by
  decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem independentMultipartite_count : candidateParts.length = 42 := by decide

/-- The 42 certified part-size profiles in `answer-33` force a 9-cycle
when their distinct parts are joined by all cross edges. -/
theorem Graph.containsC9_of_twelve_multipartite (G : Graph n) (parts : List Nat)
    (htotal : parts.sum = 12) (hparts : 5 ≤ parts.length)
    (hsize : ∀ size ∈ parts, 1 ≤ size ∧ size ≤ 7)
    (hsorted : parts.Pairwise (· ≤ ·))
    (vertices : (p : Fin parts.length) → Fin parts[p.val] → Fin n)
    (hinj : ∀ p q i j, vertices p i = vertices q j → p.val = q.val ∧ i.val = j.val)
    (hcross : ∀ p q i j, p ≠ q → G.Adj (vertices p i) (vertices q j)) : G.ContainsC9 := by
  have hm := mem_candidateParts parts htotal hparts hsize hsorted
  have hfound := List.all_eq_true.mp multipartiteWitnesses_cover parts hm
  obtain ⟨⟨sizes, word⟩, _, hword⟩ := List.any_eq_true.mp hfound
  have hchecks := (Bool.and_eq_true_iff.mp hword).2
  simp only [validWord, Bool.and_eq_true_iff] at hchecks
  obtain ⟨⟨⟨hwordlen, hnodup⟩, hbounds⟩, hedges⟩ := hchecks
  have hlen : word.length = 9 := of_decide_eq_true hwordlen
  have hnodup' : word.Nodup := of_decide_eq_true hnodup
  let labels (i : Fin 9) := word[i.val]'(by rw [hlen]; exact i.isLt)
  have hlabel (i : Fin 9) : (labels i).1 < parts.length ∧ (labels i).2 < parts[(labels i).1]?.getD 0 :=
    of_decide_eq_true (List.all_eq_true.mp hbounds _ (List.getElem_mem _))
  let part (i : Fin 9) : Fin parts.length := ⟨(labels i).1, (hlabel i).1⟩
  let index (i : Fin 9) : Fin parts[(part i).val] :=
    ⟨(labels i).2, by simpa [part, List.getElem?_eq_getElem (hlabel i).1] using (hlabel i).2⟩
  let cycle (i : Fin 9) := vertices (part i) (index i)
  refine ⟨cycle, ?_, ?_⟩
  · intro i j heq
    obtain ⟨hp, hi⟩ := hinj _ _ _ _ heq
    have hl : labels i = labels j := Prod.ext hp hi
    exact Fin.ext (hnodup'.eq_of_getElem_eq _ _ hl)
  · intro i
    apply hcross
    intro heq
    have hne := List.all_eq_true.mp hedges i (List.mem_finRange i)
    have hival : i.val < word.length := by rw [hlen]; exact i.isLt
    have hnval : (next i).val < word.length := by rw [hlen]; exact (next i).isLt
    have hpartsEq : (labels i).1 = (labels (next i)).1 := congrArg Fin.val heq
    simp [List.getElem?_eq_getElem hival, List.getElem?_eq_getElem hnval] at hne
    exact hne hpartsEq

#print axioms independentMultipartite_count
#print axioms Graph.containsC9_of_twelve_multipartite

/-- The vertices with a given part label, listed without repetitions. -/
def partVertices (label : Fin n → Fin k) (a : Fin k) : List (Fin n) :=
  (List.finRange n).filter fun v => label v == a

theorem mem_partVertices (label : Fin n → Fin k) (a : Fin k) (v : Fin n) :
    v ∈ partVertices label a ↔ label v = a := by simp [partVertices]

theorem partVertices_nodup (label : Fin n → Fin k) (a : Fin k) :
    (partVertices label a).Nodup := List.Pairwise.filter _ (List.nodup_finRange n)

private theorem parts_flat_nodup (label : Fin n → Fin k) (ids : List (Fin k))
    (hids : ids.Nodup) : (ids.flatMap (partVertices label)).Nodup := by
  induction ids with
  | nil => simp
  | cons a ids ih =>
    obtain ⟨ha, ht⟩ := List.nodup_cons.mp hids
    exact List.nodup_append.mpr ⟨partVertices_nodup label a, ih ht, fun u hu v hv heq => by
      subst v
      obtain ⟨b, hb, hv⟩ := List.mem_flatMap.mp hv
      exact ha (((mem_partVertices label a u).mp hu).symm.trans
        ((mem_partVertices label b u).mp hv) ▸ hb)⟩

/-- Apply the multipartite certificate directly to a labelled set of twelve
vertices. The parts are recovered from the label map and sorted by size. -/
theorem Graph.containsC9_of_part_labels (G : Graph n)
    (vertices : Fin 12 → Fin n) (label : Fin 12 → Fin k)
    (hinj : Function.Injective vertices)
    (hsize : ∀ a, (partVertices label a).length ≤ 7)
    (representatives : Fin 5 → Fin 12) (hrep : Function.Injective (label ∘ representatives))
    (hcross : ∀ i j, label i ≠ label j → G.Adj (vertices i) (vertices j)) : G.ContainsC9 := by
  let count := fun a => (partVertices label a).length
  let used := (List.finRange k).filter fun a => decide (0 < count a)
  let le := fun a b => decide (count a ≤ count b)
  let order := used.mergeSort le
  let sizes := order.map count
  have hperm := List.mergeSort_perm used le
  have hn : order.Nodup := hperm.nodup_iff.mpr (List.Pairwise.filter _ (List.nodup_finRange k))
  have hpositive {a} (ha : a ∈ order) : 0 < count a :=
    of_decide_eq_true (List.mem_filter.mp (hperm.mem_iff.mp ha)).2
  have hcovered (v : Fin 12) : label v ∈ order := hperm.mem_iff.mpr
    (List.mem_filter.mpr ⟨List.mem_finRange _, decide_eq_true (List.length_pos_iff_exists_mem.mpr
      ⟨v, (mem_partVertices label _ _).mpr rfl⟩)⟩)
  have hlen : sizes.length = order.length := by simp [sizes]
  have htotal : sizes.sum = 12 := by
    let allVertices := order.flatMap (partVertices label)
    have hnodup : allVertices.Nodup := parts_flat_nodup label order hn
    have hc : List.finRange 12 ⊆ allVertices := fun v _ =>
      List.mem_flatMap.mpr ⟨label v, hcovered v, (mem_partVertices label _ _).mpr rfl⟩
    have hsub : allVertices ⊆ List.finRange 12 := fun v _ => List.mem_finRange v
    have hall : allVertices.length = (List.finRange 12).length := Nat.le_antisymm
      (hnodup.length_le_of_subset hsub) ((List.nodup_finRange 12).length_le_of_subset hc)
    simpa only [allVertices, List.length_flatMap, sizes, count, List.length_finRange] using hall
  have hfive : 5 ≤ sizes.length := by
    let reps := (List.finRange 5).map (label ∘ representatives)
    have hnreps : reps.Nodup := (List.nodup_finRange 5).map _ (fun _ _ h heq => h (hrep heq))
    have hsub : reps ⊆ order := by
      intro e he
      obtain ⟨i, _, rfl⟩ := List.mem_map.mp he
      exact hcovered (representatives i)
    simpa only [reps, List.length_map, List.length_finRange, hlen] using hnreps.length_le_of_subset hsub
  have hbound : ∀ a ∈ sizes, 1 ≤ a ∧ a ≤ 7 := by
    intro a ha
    obtain ⟨b, hb, rfl⟩ := List.mem_map.mp ha
    exact ⟨hpositive hb, hsize b⟩
  have hsorted : sizes.Pairwise (· ≤ ·) := by
    have h := List.pairwise_mergeSort (le := le)
      (fun a b c hab hbc => decide_eq_true (Nat.le_trans (of_decide_eq_true hab) (of_decide_eq_true hbc)))
      (fun a b => by simpa [le] using Nat.le_total (count a) (count b)) used
    exact h.map count (fun a b hab => of_decide_eq_true hab)
  let tag (p : Fin sizes.length) := order[p.val]'(hlen ▸ p.isLt)
  have htag : Function.Injective tag := fun _ _ heq => Fin.ext (hn.eq_of_getElem_eq _ _ heq)
  have hpart (p : Fin sizes.length) : sizes[p.val] = (partVertices label (tag p)).length :=
    List.getElem_map count
  let vertex (p : Fin sizes.length) (i : Fin sizes[p.val]) :=
    (partVertices label (tag p))[i.val]'(by rw [← hpart p]; exact i.isLt)
  have hlabel (p : Fin sizes.length) (i : Fin sizes[p.val]) : label (vertex p i) = tag p :=
    (mem_partVertices label _ _).mp (List.getElem_mem _)
  refine G.containsC9_of_twelve_multipartite sizes htotal hfive hbound hsorted
    (fun p i => vertices (vertex p i)) ?_ ?_
  · intro p q i j heq
    have heq' := hinj heq
    have htag' : tag p = tag q := (hlabel p i).symm.trans ((congrArg label heq').trans (hlabel q j))
    have hpq := htag htag'
    subst q
    exact ⟨rfl, (partVertices_nodup label (tag p)).eq_of_getElem_eq _ _ heq'⟩
  · intro p q i j hne
    apply hcross
    rw [hlabel, hlabel]
    exact fun h => hne (htag h)

#print axioms Graph.containsC9_of_part_labels

end RamseyC9
