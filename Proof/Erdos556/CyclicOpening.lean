module
import all Erdos556.IndexedPaths
import all Erdos556.ThreeTransitions

/-! Private #556 proof work under Christian Hissibini.
Source r85, odd uniform closure / coupled threshold 798: cut the actual
cyclic witness order at the two prescribed ends, then move an interior pivot.
The lemmas below extract the path pieces from the actual cycle rather than
asking for them as independent premises.
-/
namespace Erdos556.CyclicOpening

open Erdos556Splices

theorem chain_tail {edge : V → V → Prop} {x : V} {xs : List V}
    (chain : Chain edge (x :: xs)) : Chain edge xs := by
  cases chain with
  | single => exact .nil
  | cons _ tail => exact tail

theorem chain_take {edge : V → V → Prop} {xs : List V}
    (chain : Chain edge xs) (n : Nat) : Chain edge (xs.take n) := by
  induction n generalizing xs with
  | zero => exact .nil
  | succ n ih =>
    cases chain with
    | nil => exact .nil
    | single x => cases n <;> exact .single x
    | @cons x y tail xy rest =>
      cases n with
      | zero => exact .single x
      | succ n => exact .cons xy (ih rest)

theorem chain_drop {edge : V → V → Prop} {xs : List V}
    (chain : Chain edge xs) (n : Nat) : Chain edge (xs.drop n) := by
  induction n generalizing xs with
  | zero => exact chain
  | succ n ih =>
    cases xs with
    | nil => exact .nil
    | cons x xs => exact ih (chain_tail chain)

theorem chain_split {edge : V → V → Prop} (left right : List V)
    (chain : Chain edge (left ++ right)) : Chain edge left ∧ Chain edge right := by
  constructor
  · simpa using chain_take chain left.length
  · simpa using chain_drop chain left.length

theorem chain_boundary {edge : V → V → Prop} (left right : List V) (a b : V)
    (chain : Chain edge (left ++ right))
    (last : left.getLast? = some a) (first : right.head? = some b) : edge a b := by
  obtain ⟨tail, rfl⟩ := List.head?_eq_some_iff.mp first
  induction left with
  | nil => simp at last
  | cons x xs ih =>
    cases xs with
    | nil =>
      have same : x=a := by simpa using last
      cases chain with
      | cons xb _ => simpa [same] using xb
    | cons y ys =>
      exact ih (by simpa using last) (chain_tail chain)

theorem simple_split {edge : V → V → Prop} (left right : List V)
    (simple : Simple edge (left ++ right)) : Simple edge left ∧ Simple edge right := by
  have distinct := List.nodup_append.mp simple.1
  have chains := chain_split left right simple.2
  exact ⟨⟨distinct.1, chains.1⟩, ⟨distinct.2.1, chains.2⟩⟩

theorem chain_map_relation {old edge : V → V → Prop}
    (preserve : ∀ {x y}, old x y → edge x y)
    {xs : List V} (chain : Chain old xs) : Chain edge xs := by
  induction chain with
  | nil => exact .nil
  | single x => exact .single x
  | cons xy _ ih => exact .cons (preserve xy) ih

/-- Rotate the actual simple closed order to a prescribed member. All old
steps and the old closing edge are used. The rotated closing edge is proved.
-/
theorem rotateAt {edge : V → V → Prop} (vertices : List V) (first last u : V)
    (simple : Simple edge vertices) (start : vertices.head? = some first)
    (finish : vertices.getLast? = some last) (closed : edge last first)
    (member : u ∈ vertices) :
    ∃ rotated last', Simple edge rotated ∧ rotated.head? = some u ∧
      rotated.getLast? = some last' ∧ edge last' u ∧ rotated.Perm vertices := by
  obtain ⟨pre, post, eq⟩ := List.mem_iff_append.mp member
  subst vertices
  cases pre with
  | nil =>
    have same : u=first := by simpa using start
    exact ⟨u::post, last, simple, rfl, finish, by simpa [same] using closed,
      List.Perm.refl _⟩
  | cons x xs =>
    let left := x::xs
    let right := u::post
    have pieces := simple_split left right simple
    have same : x=first := by simpa [left] using start
    let before := left.getLast (by simp [left])
    have leftEnd : left.getLast? = some before := List.getLast?_eq_some_getLast _
    have rightEnd : right.getLast? = some last := by
      have h : (left ++ right).getLast? = some last := finish
      have endRight := List.getLast?_eq_some_getLast (l := right) (by simp [right])
      rw [List.getLast?_append, endRight] at h
      exact endRight.trans h
    have seam : edge before u := chain_boundary left right before u simple.2 leftEnd rfl
    have perm : (right ++ left).Perm (left ++ right) := List.perm_append_comm
    refine ⟨right ++ left, before, ⟨perm.symm.nodup simple.1, ?_⟩, ?_, ?_, seam, perm⟩
    · exact joinChain pieces.2.2 pieces.1.2 rightEnd rfl (by simpa [same] using closed)
    · simp [right]
    · simp [List.getLast?_append, leftEnd]

/-- Cutting just before v in an actual order beginning at u yields the two
real disjoint path pieces, both nonempty, with the original family unchanged.
-/
theorem cutAt {edge : V → V → Prop} (vertices : List V) (u v : V)
    (simple : Simple edge vertices) (start : vertices.head? = some u)
    (different : u ≠ v) (member : v ∈ vertices) :
    ∃ left right a b, vertices=left++right ∧ Simple edge left ∧ Simple edge right ∧
      left.head?=some u ∧ left.getLast?=some a ∧
      right.head?=some v ∧ right.getLast?=some b := by
  obtain ⟨left, tail, eq⟩ := List.mem_iff_append.mp member
  have nonempty : left ≠ [] := by
    intro empty
    subst left
    have same : v=u := by simpa [eq] using start
    exact different same.symm
  let right := v::tail
  have pieces := simple_split left right (by simpa [eq, right] using simple)
  let a := left.getLast nonempty
  let b := right.getLast (by simp [right])
  refine ⟨left, right, a, b, eq, pieces.1, pieces.2, ?_,
    List.getLast?_eq_some_getLast _, rfl, List.getLast?_eq_some_getLast _⟩
  cases left with
  | nil => exact False.elim (nonempty rfl)
  | cons x xs => simpa [eq] using start

/-- Extract the actual neighbours and the two pieces around an interior
member of a simple path. The bypass edge is not a premise of this extraction.
-/
theorem splitInterior {edge : V → V → Prop} (vertices : List V) (first last z : V)
    (simple : Simple edge vertices) (start : vertices.head?=some first)
    (finish : vertices.getLast?=some last) (member : z ∈ vertices)
    (notFirst : z ≠ first) (notLast : z ≠ last) :
    ∃ pre post before after, vertices=pre++[z]++post ∧
      Simple edge pre ∧ Simple edge post ∧
      pre.head?=some first ∧ pre.getLast?=some before ∧
      post.head?=some after ∧ post.getLast?=some last ∧
      edge before z ∧ edge z after ∧ before ≠ after := by
  obtain ⟨pre, post, eq⟩ := List.mem_iff_append.mp member
  have preNe : pre ≠ [] := by
    intro empty
    subst pre
    exact notFirst (by simpa [eq] using start)
  have postNe : post ≠ [] := by
    intro empty
    subst post
    exact notLast (by simpa [eq] using finish)
  let before := pre.getLast preNe
  let after := post.head postNe
  have preEnd : pre.getLast?=some before := List.getLast?_eq_some_getLast _
  have postStart : post.head?=some after := List.head?_eq_some_head _
  have original : Simple edge (pre ++ (z::post)) := by simpa [eq] using simple
  have pieces := simple_split pre (z::post) original
  have postOk : Simple edge post := ⟨(List.nodup_cons.mp pieces.2.1).2,
    chain_tail pieces.2.2⟩
  have leftStep := chain_boundary pre (z::post) before z original.2 preEnd rfl
  have rightStep := chain_boundary [z] post z after pieces.2.2 rfl postStart
  have different : before ≠ after := by
    exact (List.nodup_append.mp original.1).2.2 before (List.getLast_mem preNe)
      after (List.mem_cons_of_mem z (List.head_mem postNe))
  refine ⟨pre, post, before, after, by simpa using eq, pieces.1, postOk,
    ?_, preEnd, postStart, ?_, leftStep, rightStep, different⟩
  · cases pre with
    | nil => exact False.elim (preNe rfl)
    | cons x xs => simpa [eq] using start
  · have tailEnd : (z::post).getLast?=post.getLast? := by
      cases post with
      | nil => exact False.elim (postNe rfl)
      | cons x xs => simp
    rw [eq, List.getLast?_append, tailEnd,
      List.getLast?_eq_some_getLast postNe] at finish
    exact (List.getLast?_eq_some_getLast postNe).trans finish

/-- An interior pivot in the first cut path produces the opened order.
`bypass` is about its actual old neighbours. Universal pivot links are only
used to the two opposite path ends. No cut decomposition is postulated here.
-/
theorem openLeftPivot {old edge : V → V → Prop}
    (symmetric : ∀ {x y}, edge x y → edge y x)
    (preserve : ∀ {x y}, old x y → edge x y)
    (left right : List V) (u v a b z : V)
    (distinct : (left++right).Nodup) (leftOk : Simple old left) (rightOk : Simple old right)
    (leftStart : left.head?=some u) (leftEnd : left.getLast?=some a)
    (rightStart : right.head?=some v) (rightEnd : right.getLast?=some b)
    (member : z ∈ left) (notU : z ≠ u) (notA : z ≠ a)
    (into : edge a z) (out : edge z b)
    (bypass : ∀ x y, old x z → old z y → x ≠ y → edge x y) :
    ∃ opened, Simple edge opened ∧ opened.head?=some u ∧
      opened.getLast?=some v ∧ opened.Perm (left++right) := by
  obtain ⟨pre, post, before, after, eq, preOk, postOk, start, preEnd,
    postStart, postEnd, beforeZ, zAfter, different⟩ :=
    splitInterior left u a z leftOk leftStart leftEnd member notU notA
  have originalDistinct : (pre++[z]++post++right).Nodup := by simpa [← eq] using distinct
  have preGood : Simple edge pre := ⟨preOk.1, chain_map_relation preserve preOk.2⟩
  have postGood : Simple edge post := ⟨postOk.1, chain_map_relation preserve postOk.2⟩
  have rightGood : Simple edge right := ⟨rightOk.1, chain_map_relation preserve rightOk.2⟩
  obtain ⟨simple, first, last, perm, _⟩ :=
    PivotOpening.openAtInteriorPivot symmetric pre post right u v before after a b z
      originalDistinct preGood postGood rightGood start preEnd postStart postEnd
      rightStart rightEnd (bypass before after beforeZ zAfter different) into out
  refine ⟨pre++post++[z]++right.reverse, simple, first, last, ?_⟩
  simpa [← eq] using perm

/-- Five distinct flexible interior-pivot candidates avoid the four cut
ends. The actual membership and splitting are constructed in either path.
-/
theorem openTwoPaths {old edge : V → V → Prop}
    (symmetric : ∀ {x y}, edge x y → edge y x)
    (preserve : ∀ {x y}, old x y → edge x y)
    (left right candidates : List V) (u v a b : V)
    (distinct : (left++right).Nodup) (leftOk : Simple old left) (rightOk : Simple old right)
    (leftStart : left.head?=some u) (leftEnd : left.getLast?=some a)
    (rightStart : right.head?=some v) (rightEnd : right.getLast?=some b)
    (candidateDistinct : candidates.Nodup) (many : 5 ≤ candidates.length)
    (candidateMember : candidates ⊆ left++right)
    (pivotLink : ∀ z ∈ candidates, ∀ x ∈ left++right, z ≠ x → edge z x)
    (bypass : ∀ z ∈ candidates, ∀ x y, old x z → old z y → x ≠ y → edge x y) :
    ∃ opened, Simple edge opened ∧ opened.head?=some u ∧
      opened.getLast?=some v ∧ opened.Perm (left++right) := by
  obtain ⟨z, chosen, fresh⟩ := ThreeTransitions.chooseFresh candidates [u,v,a,b]
    candidateDistinct (by simp; omega)
  have notU : z ≠ u := by intro equal; exact fresh (by simp [equal])
  have notV : z ≠ v := by intro equal; exact fresh (by simp [equal])
  have notA : z ≠ a := by intro equal; exact fresh (by simp [equal])
  have notB : z ≠ b := by intro equal; exact fresh (by simp [equal])
  have memberA : a ∈ left++right := List.mem_append_left _
    (List.mem_of_getLast? leftEnd)
  have memberB : b ∈ left++right := List.mem_append_right _
    (List.mem_of_getLast? rightEnd)
  rcases List.mem_append.mp (candidateMember chosen) with inLeft | inRight
  · exact openLeftPivot symmetric preserve left right u v a b z distinct leftOk rightOk
      leftStart leftEnd rightStart rightEnd inLeft notU notA
      (symmetric (pivotLink z chosen a memberA notA))
      (pivotLink z chosen b memberB notB) (bypass z chosen)
  · have swapped : (right++left).Perm (left++right) := List.perm_append_comm
    obtain ⟨opened, good, first, last, perm⟩ := openLeftPivot symmetric preserve
      right left v u b a z (swapped.symm.nodup distinct) rightOk leftOk
      rightStart rightEnd leftStart leftEnd inRight notV notB
      (symmetric (pivotLink z chosen b memberB notB))
      (pivotLink z chosen a memberA notA) (bypass z chosen)
    exact ⟨opened.reverse, ⟨(List.reverse_perm opened).symm.nodup good.1,
      PivotOpening.reverseChain symmetric good.2⟩,
      by simpa using last, by simpa using first,
      (List.reverse_perm opened).trans (perm.trans swapped)⟩

/-- The actual closed witness order is opened at arbitrary distinct members.
The caller supplies flexible pivots, not a cut-path decomposition. -/
theorem openCycle {old edge : V → V → Prop}
    (symmetric : ∀ {x y}, edge x y → edge y x)
    (preserve : ∀ {x y}, old x y → edge x y)
    (vertices candidates : List V) (first last u v : V)
    (simple : Simple old vertices) (start : vertices.head?=some first)
    (finish : vertices.getLast?=some last) (closed : old last first)
    (memberU : u ∈ vertices) (memberV : v ∈ vertices) (different : u ≠ v)
    (candidateDistinct : candidates.Nodup) (many : 5 ≤ candidates.length)
    (candidateMember : candidates ⊆ vertices)
    (pivotLink : ∀ z ∈ candidates, ∀ x ∈ vertices, z ≠ x → edge z x)
    (bypass : ∀ z ∈ candidates, ∀ x y, old x z → old z y → x ≠ y → edge x y) :
    ∃ opened, Simple edge opened ∧ opened.head?=some u ∧
      opened.getLast?=some v ∧ opened.Perm vertices := by
  obtain ⟨rotated, last', good, first', end', closed', perm⟩ :=
    rotateAt vertices first last u simple start finish closed memberU
  have vIn : v ∈ rotated := perm.mem_iff.mpr memberV
  obtain ⟨left, right, a, b, eq, leftOk, rightOk, leftStart, leftEnd,
    rightStart, rightEnd⟩ := cutAt rotated u v good first' different vIn
  have distinct : (left++right).Nodup := by simpa [← eq] using good.1
  have candidatesIn : candidates ⊆ left++right := by
    intro z hz
    rw [← eq]
    exact perm.mem_iff.mpr (candidateMember hz)
  have links : ∀ z ∈ candidates, ∀ x ∈ left++right, z ≠ x → edge z x := by
    intro z hz x hx ne
    apply pivotLink z hz x _ ne
    apply perm.mem_iff.mp
    simpa [eq] using hx
  obtain ⟨opened, simple', start', finish', perm'⟩ := openTwoPaths symmetric preserve
    left right candidates u v a b distinct leftOk rightOk leftStart leftEnd
    rightStart rightEnd candidateDistinct many candidatesIn links bypass
  refine ⟨opened, simple', start', finish', ?_⟩
  exact perm'.trans (by simpa [eq] using perm)

/-- Open the two actual cut paths using one pivot already proved to avoid
their four ends. This version does not spend a five-candidate reserve budget.
-/
theorem openTwoPathsAtPivot {old edge : V → V → Prop}
    (symmetric : ∀ {x y}, edge x y → edge y x)
    (preserve : ∀ {x y}, old x y → edge x y)
    (left right : List V) (u v a b z : V)
    (distinct : (left++right).Nodup) (leftOk : Simple old left) (rightOk : Simple old right)
    (leftStart : left.head?=some u) (leftEnd : left.getLast?=some a)
    (rightStart : right.head?=some v) (rightEnd : right.getLast?=some b)
    (member : z ∈ left++right) (notU : z ≠ u) (notV : z ≠ v)
    (notA : z ≠ a) (notB : z ≠ b) (into : edge a z) (out : edge z b)
    (bypass : ∀ x y, old x z → old z y → x ≠ y → edge x y) :
    ∃ opened, Simple edge opened ∧ opened.head?=some u ∧
      opened.getLast?=some v ∧ opened.Perm (left++right) := by
  rcases List.mem_append.mp member with inLeft | inRight
  · exact openLeftPivot symmetric preserve left right u v a b z distinct leftOk rightOk
      leftStart leftEnd rightStart rightEnd inLeft notU notA into out bypass
  · have swapped : (right++left).Perm (left++right) := List.perm_append_comm
    obtain ⟨opened, good, first, last, perm⟩ := openLeftPivot symmetric preserve
      right left v u b a z (swapped.symm.nodup distinct) rightOk leftOk
      rightStart rightEnd leftStart leftEnd inRight notV notB
      (symmetric out) (symmetric into) bypass
    exact ⟨opened.reverse, ⟨(List.reverse_perm opened).symm.nodup good.1,
      PivotOpening.reverseChain symmetric good.2⟩,
      by simpa using last, by simpa using first,
      (List.reverse_perm opened).trans (perm.trans swapped)⟩

/-- Cut the real cycle and use a pivot that avoids the incoming neighbours
of both prescribed ends. This is the interface for THREE spaced candidates.
-/
theorem openCycleAtPivot {old edge : V → V → Prop}
    (symmetric : ∀ {x y}, edge x y → edge y x)
    (preserve : ∀ {x y}, old x y → edge x y)
    (vertices : List V) (first last u v z : V)
    (simple : Simple old vertices) (start : vertices.head?=some first)
    (finish : vertices.getLast?=some last) (closed : old last first)
    (memberU : u ∈ vertices) (memberV : v ∈ vertices) (different : u ≠ v)
    (memberZ : z ∈ vertices) (notU : z ≠ u) (notV : z ≠ v)
    (notBeforeU : ∀ x, old x u → z ≠ x) (notBeforeV : ∀ x, old x v → z ≠ x)
    (pivotLink : ∀ x ∈ vertices, z ≠ x → edge z x)
    (bypass : ∀ x y, old x z → old z y → x ≠ y → edge x y) :
    ∃ opened, Simple edge opened ∧ opened.head?=some u ∧
      opened.getLast?=some v ∧ opened.Perm vertices := by
  obtain ⟨rotated, last', good, first', end', closed', perm⟩ :=
    rotateAt vertices first last u simple start finish closed memberU
  obtain ⟨left, right, a, b, eq, leftOk, rightOk, leftStart, leftEnd,
    rightStart, rightEnd⟩ := cutAt rotated u v good first' different (perm.mem_iff.mpr memberV)
  have distinct : (left++right).Nodup := by simpa [← eq] using good.1
  have incomingV : old a v := chain_boundary left right a v (by simpa [← eq] using good.2)
    leftEnd rightStart
  have endB : rotated.getLast?=some b := by
    rw [eq, List.getLast?_append, rightEnd]
    rfl
  have bEq : b=last' := Option.some.inj (endB.symm.trans end')
  have incomingU : old b u := by simpa [bEq] using closed'
  have notA := notBeforeV a incomingV
  have notB := notBeforeU b incomingU
  have zIn : z ∈ left++right := by simpa [← eq] using perm.mem_iff.mpr memberZ
  have aIn : a ∈ vertices := perm.mem_iff.mp (by
    rw [eq]
    exact List.mem_append_left _ (List.mem_of_getLast? leftEnd))
  have bIn : b ∈ vertices := perm.mem_iff.mp (by
    rw [eq]
    exact List.mem_append_right _ (List.mem_of_getLast? rightEnd))
  obtain ⟨opened, simple', start', finish', perm'⟩ := openTwoPathsAtPivot symmetric preserve
    left right u v a b z distinct leftOk rightOk leftStart leftEnd rightStart rightEnd
    zIn notU notV notA notB (symmetric (pivotLink a aIn notA))
    (pivotLink b bIn notB) bypass
  exact ⟨opened, simple', start', finish', perm'.trans (by simpa [eq] using perm)⟩

end Erdos556.CyclicOpening
