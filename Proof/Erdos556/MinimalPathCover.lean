module
import all Erdos556.CyclicOpening

/-! Private #556, Christian Hissibini.
Source r85, uniform odd return / threshold798: an independence bound64 for
the strong graph gives a cover by at most64 vertex-disjoint strong paths.
This common structural step is proved for an arbitrary symmetric relation;
the numerical codegree proof of independence64 remains a separate premise.
-/
namespace Erdos556.MinimalPathCover

open Erdos556Splices

def Cover (edge : V → V → Prop) (vertices : List V) (paths : List (List V)) : Prop :=
  paths.flatten.Perm vertices ∧ ∀ p ∈ paths, p ≠ [] ∧ Chain edge p

theorem exists_least (P : Nat → Prop) (inhabited : ∃ n, P n) :
    ∃ n, P n ∧ ∀ k, k<n → ¬ P k := by
  classical
  have reduce : ∀ n, P n → ∃ k, P k ∧ ∀ j, j<k → ¬ P j := by
    intro n
    induction n using Nat.strongRecOn with
    | ind n ih =>
      intro hn
      by_cases lower : ∃ j, j<n ∧ P j
      · obtain ⟨j, lt, hj⟩ := lower
        exact ih j lt hj
      · exact ⟨n, hn, fun j lt hj => lower ⟨j, lt, hj⟩⟩
  obtain ⟨n, hn⟩ := inhabited
  exact reduce n hn

theorem singleton_cover (edge : V → V → Prop) (vertices : List V) :
    Cover edge vertices (vertices.map (fun x => [x])) := by
  constructor
  · have equal : (vertices.map (fun x => [x])).flatten=vertices := by
      induction vertices with
      | nil => rfl
      | cons x xs ih => simpa using congrArg (List.cons x) ih
    rw [equal]
  · intro p hp
    obtain ⟨x, _, rfl⟩ := List.mem_map.mp hp
    exact ⟨by simp, .single x⟩

theorem minimal_cover (edge : V → V → Prop) (vertices : List V) :
    ∃ paths, Cover edge vertices paths ∧
      ∀ other, Cover edge vertices other → paths.length ≤ other.length := by
  obtain ⟨n, ⟨paths, covered, size⟩, minimal⟩ := exists_least
    (fun n => ∃ paths, Cover edge vertices paths ∧ paths.length=n)
    ⟨_, _, singleton_cover edge vertices, rfl⟩
  refine ⟨paths, covered, ?_⟩
  intro other good
  apply Nat.le_of_not_lt
  intro smaller
  exact minimal other.length (by omega) ⟨other, good, rfl⟩

/-- Two component heads of a minimum cover cannot be adjacent: reverse the
first path, join its head to the second, and decrease the component count.
-/
theorem minimal_heads_nonadjacent {V : Type u} {edge : V → V → Prop}
    (symmetric : ∀ {x y}, edge x y → edge y x)
    (vertices : List V) (paths : List (List V)) (cover : Cover edge vertices paths)
    (minimal : ∀ other, Cover edge vertices other → paths.length ≤ other.length)
    (p q : List V) (pIn : p ∈ paths) (qIn : q ∈ paths) (different : p ≠ q)
    (a b : V) (firstP : p.head?=some a) (firstQ : q.head?=some b) : ¬ edge a b := by
  classical
  intro adjacent
  have qRemains : q ∈ paths.erase p := (List.mem_erase_of_ne different.symm).mpr qIn
  let rest := (paths.erase p).erase q
  have perm : paths.Perm (p::q::rest) :=
    (List.perm_cons_erase pIn).trans ((List.perm_cons_erase qRemains).cons p)
  have flattened : (p++q++rest.flatten).Perm vertices := by
    simpa using perm.flatten.symm.trans cover.1
  have pOk := cover.2 p pIn
  have qOk := cover.2 q qIn
  have reverseEnd : p.reverse.getLast?=some a := by simpa using firstP
  have joined : Chain edge (p.reverse++q) := joinChain
    (PivotOpening.reverseChain symmetric pOk.2) qOk.2 reverseEnd firstQ adjacent
  have newCover : Cover edge vertices ((p.reverse++q)::rest) := by
    constructor
    · have change : (p.reverse++q++rest.flatten).Perm (p++q++rest.flatten) :=
        ((List.reverse_perm p).append (List.Perm.refl q)).append (List.Perm.refl _)
      simpa using change.trans flattened
    · intro component member
      rcases List.mem_cons.mp member with rfl | inRest
      · exact ⟨by intro empty; have h := List.append_eq_nil_iff.mp empty; exact qOk.1 h.2, joined⟩
      · apply cover.2 component
        apply perm.mem_iff.mpr
        simp [inRest]
  have oldSize := perm.length_eq
  have smaller := minimal ((p.reverse++q)::rest) newCover
  simp only [List.length_cons] at oldSize smaller
  omega

def heads (paths : List (List V)) : List V := paths.filterMap List.head?

theorem heads_subset (paths : List (List V)) : heads paths ⊆ paths.flatten := by
  intro x hx
  obtain ⟨p, hp, first⟩ := List.mem_filterMap.mp hx
  exact List.mem_flatten.mpr ⟨p, hp, List.mem_of_head? first⟩

theorem heads_length (paths : List (List V)) (nonempty : ∀ p ∈ paths, p ≠ []) :
    (heads paths).length=paths.length := by
  induction paths with
  | nil => rfl
  | cons p ps ih =>
    cases p with
    | nil => exact False.elim (nonempty [] (by simp) rfl)
    | cons x xs =>
      have tail := ih (fun p hp => nonempty p (List.mem_cons_of_mem _ hp))
      simpa [heads] using congrArg Nat.succ tail

theorem heads_nodup (paths : List (List V)) (distinct : paths.flatten.Nodup) :
    (heads paths).Nodup := by
  induction paths with
  | nil => exact .nil
  | cons p ps ih =>
    cases p with
    | nil =>
      change (heads ps).Nodup
      exact ih distinct
    | cons x xs =>
      have apart := List.nodup_append.mp distinct
      have notTail : x ∉ heads ps := by
        intro member
        exact apart.2.2 x (by simp) x (heads_subset ps member) rfl
      simpa [heads] using List.nodup_cons.mpr ⟨notTail, ih apart.2.1⟩

/-- A vertex-disjoint path cover with at most the independence number.
The finite graph is never enumerated. -/
theorem cover_of_independence_bound {V : Type u} {edge : V → V → Prop}
    (symmetric : ∀ {x y}, edge x y → edge y x)
    (vertices : List V) (distinct : vertices.Nodup) (bound : Nat)
    (independence : ∀ xs : List V, xs ⊆ vertices → xs.Nodup →
      (∀ a ∈ xs, ∀ b ∈ xs, a ≠ b → ¬ edge a b) → xs.length ≤ bound) :
    ∃ paths, Cover edge vertices paths ∧ paths.length ≤ bound := by
  obtain ⟨paths, cover, minimal⟩ := minimal_cover edge vertices
  have allDistinct : paths.flatten.Nodup := cover.1.symm.nodup distinct
  have headSubset : heads paths ⊆ vertices := by
    intro x hx
    exact cover.1.mem_iff.mp (heads_subset paths hx)
  have independent : ∀ a ∈ heads paths, ∀ b ∈ heads paths, a ≠ b → ¬ edge a b := by
    intro a ha b hb different
    obtain ⟨p, pIn, firstP⟩ := List.mem_filterMap.mp ha
    obtain ⟨q, qIn, firstQ⟩ := List.mem_filterMap.mp hb
    have pq : p ≠ q := by
      intro equal
      subst q
      exact different (Option.some.inj (firstP.symm.trans firstQ))
    exact minimal_heads_nonadjacent symmetric vertices paths cover minimal p q pIn qIn pq a b firstP firstQ
  have size := independence (heads paths) headSubset (heads_nodup paths allDistinct) independent
  have length := heads_length paths (fun p hp => (cover.2 p hp).1)
  exact ⟨paths, cover, by omega⟩

end Erdos556.MinimalPathCover
