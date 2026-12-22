module
import Std

/-! Private #556, Christian Hissibini.
Source r85 reserve verifier: count actual r-subsets by their number of
marked vertices, then exclude the union of bad events by a strict count.
This enumerates subsets of a vertex list, never graphs or colourings.
The executable definitions have structural counting proofs below.
-/
namespace Erdos556.FiniteReserves

def chooseLists : List V → Nat → List (List V)
  | _, 0 => [[]]
  | [], _+1 => []
  | x::xs, r+1 => chooseLists xs (r+1) ++ (chooseLists xs r).map (x::·)

def chooseCount : Nat → Nat → Nat
  | _, 0 => 1
  | 0, _+1 => 0
  | n+1, r+1 => chooseCount n (r+1) + chooseCount n r

def exactCount : List Bool → Nat → Nat → Nat
  | [], r, j => if r=0 ∧ j=0 then 1 else 0
  | _::bs, 0, j => exactCount bs 0 j
  | false::bs, r+1, j => exactCount bs (r+1) j + exactCount bs r j
  | true::bs, r+1, 0 => exactCount bs (r+1) 0
  | true::bs, r+1, j+1 => exactCount bs (r+1) (j+1) + exactCount bs r j

theorem chooseLists_length (vertices : List V) (r : Nat) :
    (chooseLists vertices r).length = chooseCount vertices.length r := by
  induction vertices generalizing r with
  | nil => cases r <;> simp [chooseLists, chooseCount]
  | cons x xs ih => cases r <;> simp [chooseLists, chooseCount, ih]

theorem chooseLists_sound (vertices selected : List V) (r : Nat)
    (member : selected ∈ chooseLists vertices r) :
    selected.Sublist vertices ∧ selected.length=r := by
  induction vertices generalizing r selected with
  | nil =>
    cases r with
    | zero => simp [chooseLists] at member; subst selected; exact ⟨.slnil, rfl⟩
    | succ r => simp [chooseLists] at member
  | cons x xs ih =>
    cases r with
    | zero =>
      simp [chooseLists] at member
      subst selected
      exact ⟨List.nil_sublist _, rfl⟩
    | succ r =>
      rcases List.mem_append.mp member with absent | present
      · obtain ⟨sub, size⟩ := ih selected (r+1) absent
        exact ⟨sub.cons x, size⟩
      · obtain ⟨tail, tailMember, rfl⟩ := List.mem_map.mp present
        obtain ⟨sub, size⟩ := ih tail r tailMember
        exact ⟨sub.cons_cons x, by simp [size]⟩

theorem chooseLists_nodup_selected (vertices selected : List V) (r : Nat)
    (distinct : vertices.Nodup) (member : selected ∈ chooseLists vertices r) :
    selected.Nodup := (chooseLists_sound vertices selected r member).1.nodup distinct

theorem chooseLists_complete (vertices selected : List V) (sub : selected.Sublist vertices) :
    selected ∈ chooseLists vertices selected.length := by
  induction sub with
  | slnil => simp [chooseLists]
  | @cons selected vertices x sub ih =>
    cases selected with
    | nil => simp [chooseLists]
    | cons y ys =>
      apply List.mem_append_left
      exact ih
  | cons_cons x sub ih =>
    apply List.mem_append_right
    exact List.mem_map.mpr ⟨_, ih, rfl⟩

/-- Every reserve is counted once in its canonical universe order. -/
theorem chooseLists_distinct (vertices : List V) (r : Nat) (distinct : vertices.Nodup) :
    (chooseLists vertices r).Nodup := by
  induction vertices generalizing r with
  | nil => cases r <;> simp [chooseLists]
  | cons x xs ih =>
    cases r with
    | zero => simp [chooseLists]
    | succ r =>
      have tailDistinct := (List.nodup_cons.mp distinct).2
      have mapped : ((chooseLists xs r).map (x::·)).Nodup := by
        apply List.Pairwise.map _ _ (ih r tailDistinct)
        intro a b different equal
        exact different (List.cons.inj equal).2
      apply List.nodup_append.mpr
      refine ⟨ih (r+1) tailDistinct, mapped, ?_⟩
      intro a ha b hb equal
      obtain ⟨tail, _, eq⟩ := List.mem_map.mp hb
      have xIn : x ∈ a := by rw [equal, ← eq]; simp
      exact (List.nodup_cons.mp distinct).1
        ((chooseLists_sound xs a (r+1) ha).1.subset xIn)

theorem canonicalSubset_perm (vertices selected : List V)
    (distinct : vertices.Nodup) (selectedDistinct : selected.Nodup)
    (subset : selected ⊆ vertices) :
    ∃ canonical : List V, canonical.Sublist vertices ∧ canonical.Perm selected := by
  classical
  let canonical := vertices.filter (fun x => decide (x ∈ selected))
  refine ⟨canonical, List.filter_sublist, ?_⟩
  apply (List.perm_ext_iff_of_nodup (distinct.filter _) selectedDistinct).mpr
  intro x
  simp only [List.mem_filter, decide_eq_true_eq]
  exact ⟨fun h => h.2, fun h => ⟨subset h, h⟩⟩

/-- Completeness for arbitrary physical subsets, independently of their
input ordering. The canonical representative is in the actual reserve list.
-/
theorem chooseLists_coverage (vertices selected : List V) (r : Nat)
    (distinct : vertices.Nodup) (selectedDistinct : selected.Nodup)
    (subset : selected ⊆ vertices) (size : selected.length=r) :
    ∃ canonical ∈ chooseLists vertices r, canonical.Perm selected := by
  obtain ⟨canonical, sub, perm⟩ := canonicalSubset_perm vertices selected distinct selectedDistinct subset
  have member := chooseLists_complete vertices canonical sub
  have length : canonical.length=r := perm.length_eq.trans size
  exact ⟨canonical, by simpa [length] using member, perm⟩

theorem exactCount_zero (marks : List Bool) (j : Nat) :
    exactCount marks 0 j = if j=0 then 1 else 0 := by
  induction marks with
  | nil => simp [exactCount]
  | cons b bs ih => simpa [exactCount] using ih

/-- Exact count of the actual selected subsets with j marked vertices.
No independence or probabilistic hypothesis is used.
-/
theorem exactCount_faithful (vertices : List V) (marked : V → Bool) (r j : Nat) :
    ((chooseLists vertices r).filter (fun selected =>
      (selected.filter marked).length == j)).length =
      exactCount (vertices.map marked) r j := by
  induction vertices generalizing r j with
  | nil => cases r <;> cases j <;> simp [chooseLists, exactCount]
  | cons x xs ih =>
    cases r with
    | zero => cases j <;> simp [chooseLists, exactCount_zero]
    | succ r =>
      cases hx : marked x with
      | false =>
        simp [chooseLists, List.filter_map, Function.comp_def, hx, exactCount, ih]
      | true =>
        cases j with
        | zero =>
          simp [chooseLists, List.filter_map, Function.comp_def, hx, exactCount, ih]
        | succ j =>
          simp [chooseLists, List.filter_map, Function.comp_def, hx, exactCount, ih]

theorem exactCount_perm {left right : List Bool} (perm : left.Perm right) (r j : Nat) :
    exactCount left r j = exactCount right r j := by
  induction perm generalizing r j with
  | nil => rfl
  | cons b _ ih => cases b <;> cases r <;> cases j <;> simp [exactCount, ih]
  | swap a b bs =>
    cases a <;> cases b <;> cases r with
    | zero => simp [exactCount_zero]
    | succ r =>
      cases r <;> cases j <;>
        simp [exactCount, exactCount_zero, Nat.add_comm, Nat.add_left_comm, Nat.add_assoc]
  | trans _ _ ih1 ih2 => exact (ih1 r j).trans (ih2 r j)

theorem exactCount_false (n r j : Nat) :
    exactCount (List.replicate n false) r j =
      if j=0 then chooseCount n r else 0 := by
  induction n generalizing r j with
  | zero => cases r <;> cases j <;> simp [exactCount, chooseCount]
  | succ n ih =>
    cases r with
    | zero => simp [exactCount_zero, chooseCount]
    | succ r => cases j <;> simp [List.replicate_succ, exactCount, chooseCount, ih]

/-- Hypergeometric coefficient for a grouped marked/unmarked universe.
The guard prevents natural subtraction from creating spurious j>r terms.
-/
theorem exactCount_grouped (c b r j : Nat) :
    exactCount (List.replicate c true ++ List.replicate b false) r j =
      if j ≤ r then chooseCount c j * chooseCount b (r-j) else 0 := by
  induction c generalizing r j with
  | zero =>
    cases j with
    | zero => simp [exactCount_false, chooseCount]
    | succ j => simp [exactCount_false, chooseCount]
  | succ c ih =>
    cases r with
    | zero => cases j <;> simp [exactCount_zero, chooseCount]
    | succ r =>
      cases j with
      | zero => simpa [List.replicate_succ, exactCount, chooseCount] using ih (r+1) 0
      | succ j =>
        by_cases bound : j ≤ r
        · simp [List.replicate_succ, exactCount, ih, chooseCount, bound, Nat.add_mul]
        · simp [List.replicate_succ, exactCount, ih, bound]

theorem exactCount_formula (marks : List Bool) (r j : Nat) :
    exactCount marks r j =
      if j ≤ r then chooseCount (marks.filter id).length j *
        chooseCount (marks.length-(marks.filter id).length) (r-j) else 0 := by
  have trueEq : marks.filter id = List.replicate (marks.filter id).length true := by
    apply List.eq_replicate_of_mem
    intro b hb
    exact (List.mem_filter.mp hb).2
  have falseEq : marks.filter (! ·) =
      List.replicate (marks.filter (! ·)).length false := by
    apply List.eq_replicate_of_mem
    intro b hb
    have h := (List.mem_filter.mp hb).2
    cases b <;> simp_all
  have grouped : marks.Perm (marks.filter id ++ marks.filter (! ·)) :=
    (List.filter_append_perm id marks).symm
  have total := grouped.length_eq
  rw [trueEq, falseEq] at grouped
  have count := exactCount_perm grouped r j
  rw [exactCount_grouped] at count
  have size : (marks.filter (! ·)).length = marks.length-(marks.filter id).length := by
    simp only [List.length_append] at total
    omega
  simpa [size] using count

theorem hypergeometric_exact (vertices : List V) (marked : V → Bool) (r j : Nat) :
    ((chooseLists vertices r).filter (fun selected =>
      (selected.filter marked).length == j)).length =
      if j ≤ r then chooseCount (vertices.filter marked).length j *
        chooseCount (vertices.length-(vertices.filter marked).length) (r-j) else 0 := by
  rw [exactCount_faithful, exactCount_formula]
  simp [List.filter_map, Function.comp_def]

theorem filter_lt_succ (options : List A) (rank : A → Nat) (t : Nat) :
    (options.filter (fun x => decide (rank x < t+1))).length =
      (options.filter (fun x => decide (rank x < t))).length +
      (options.filter (fun x => rank x == t)).length := by
  induction options with
  | nil => simp
  | cons x xs ih =>
    by_cases low : rank x < t
    · have ne : rank x ≠ t := by omega
      have lt : rank x < t+1 := by omega
      simp [low, ne, lt, ih] <;> omega
    · by_cases eq : rank x=t
      · simp [eq, ih, Nat.add_assoc]
      · have notLt : ¬ rank x<t+1 := by omega
        simp [low, eq, notLt, ih]

theorem filter_lt_sum_exact (options : List A) (rank : A → Nat) (t : Nat) :
    (options.filter (fun x => decide (rank x < t))).length =
      ((List.range t).map (fun j => (options.filter (fun x => rank x == j)).length)).sum := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [filter_lt_succ, ih]
    simp [List.range_succ]

def badCount (order reserve marked cutoff : Nat) : Nat :=
  ((List.range cutoff).map (fun j => if j ≤ reserve then
    chooseCount marked j * chooseCount (order-marked) (reserve-j) else 0)).sum

/-- The verifier's truncated hypergeometric sum counts exactly the actual
reserves containing fewer than cutoff marked vertices. The guarded version
also handles j>reserve without invalid subtraction.
-/
theorem badCount_faithful (vertices : List V) (marked : V → Bool) (r cutoff : Nat) :
    ((chooseLists vertices r).filter (fun selected =>
      decide ((selected.filter marked).length < cutoff))).length =
      badCount vertices.length r (vertices.filter marked).length cutoff := by
  rw [filter_lt_sum_exact]
  simp only [hypergeometric_exact, badCount]

theorem badCount_unguarded (order reserve marked cutoff : Nat) (guard : cutoff ≤ reserve+1) :
    badCount order reserve marked cutoff =
      ((List.range cutoff).map (fun j =>
        chooseCount marked j * chooseCount (order-marked) (reserve-j))).sum := by
  unfold badCount
  congr 1
  apply List.map_congr_left
  intro j hj
  have bound : j ≤ reserve := by have := List.mem_range.mp hj; omega
  simp [bound]

theorem filter_or_bound (options : List A) (p q : A → Bool) :
    (options.filter (fun x => p x || q x)).length ≤
      (options.filter p).length + (options.filter q).length := by
  induction options with
  | nil => simp
  | cons x xs ih =>
    cases hp : p x <;> cases hq : q x <;> simp [hp, hq] at * <;> omega

theorem union_bound (options : List A) (events : List (A → Bool)) :
    (options.filter (fun x => events.any (fun bad => bad x))).length ≤
      (events.map (fun bad => (options.filter bad).length)).sum := by
  induction events with
  | nil => simp
  | cons bad rest ih =>
    have bound := filter_or_bound options bad (fun x => rest.any (fun p => p x))
    simp only [List.any_cons, List.map_cons, List.sum_cons]
    exact Nat.le_trans bound (Nat.add_le_add_left ih _)

/-- A strict union count constructs an actual candidate avoiding every bad
event. Neither independence of events nor distinctness of candidates is used.
-/
theorem avoid_events (options : List A) (events : List (A → Bool))
    (strict : (events.map (fun bad => (options.filter bad).length)).sum < options.length) :
    ∃ x, x ∈ options ∧ ∀ bad ∈ events, bad x=false := by
  apply Classical.byContradiction
  intro absent
  have allBad : ∀ x ∈ options, events.any (fun bad => bad x)=true := by
    intro x hx
    cases h : events.any (fun bad => bad x) with
    | true => rfl
    | false =>
      apply False.elim
      apply absent
      refine ⟨x, hx, ?_⟩
      intro bad hb
      exact Bool.eq_false_of_ne_true ((List.any_eq_false.mp h) bad hb)
  have full : options.filter (fun x => events.any (fun bad => bad x)) = options :=
    List.filter_eq_self.mpr allBad
  have bound := union_bound options events
  rw [full] at bound
  omega

structure ReserveEvent (V : Type u) where
  marked : V → Bool
  cutoff : Nat

/-- The verifier's strict sum, now proved faithful, produces a real reserve
of r DISTINCT vertices in the given universe satisfying every mark quota.
Only the numerical strict inequality remains to be certified for a profile.
-/
theorem reserve_exists (vertices : List V) (distinct : vertices.Nodup) (r : Nat)
    (events : List (ReserveEvent V))
    (strict : (events.map (fun event => badCount vertices.length r
      (vertices.filter event.marked).length event.cutoff)).sum < chooseCount vertices.length r) :
    ∃ reserve : List V, reserve.Nodup ∧ reserve ⊆ vertices ∧ reserve.length=r ∧
      ∀ event ∈ events, event.cutoff ≤ (reserve.filter event.marked).length := by
  let options := chooseLists vertices r
  let badEvents : List (List V → Bool) := events.map (fun event selected =>
    decide ((selected.filter event.marked).length < event.cutoff))
  have bound : (badEvents.map (fun bad => (options.filter bad).length)).sum < options.length := by
    simpa [options, badEvents, List.map_map, Function.comp_def,
      badCount_faithful, chooseLists_length] using strict
  obtain ⟨reserve, member, clean⟩ := avoid_events options badEvents bound
  have sound := chooseLists_sound vertices reserve r member
  refine ⟨reserve, sound.1.nodup distinct, sound.1.subset, sound.2, ?_⟩
  intro event he
  have h := clean (fun selected => decide ((selected.filter event.marked).length < event.cutoff))
    (List.mem_map.mpr ⟨event, he, rfl⟩)
  have notLt : ¬ (reserve.filter event.marked).length < event.cutoff := by simpa using h
  omega

end Erdos556.FiniteReserves
