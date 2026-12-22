module
import all Erdos556.ChunkBoundaries

/-! Private #556, Christian Hissibini.
Source r85, threshold798: insert70 pivots around at most64 disjoint strong
paths. Reserve seven consecutive pivots first, then weave paths before the
remaining pivots. At most one final path is permitted. There are exactly
70+r nonempty chunks and every seam is incident to a high pivot.
-/
namespace Erdos556.PivotInterleaving

open Erdos556Splices

def weave : List V → List (List V) → List (List V)
  | [], paths => paths
  | pivots, [] => pivots.map (fun p => [p])
  | p::ps, q::qs => q::[p]::weave ps qs

def Seam (high : V → Prop) (p q : List V) : Prop :=
  ∀ x y, p.getLast?=some x → q.head?=some y → high x ∨ high y

theorem flatten_singletons (vertices : List V) :
    (vertices.map (fun x => [x])).flatten=vertices := by
  induction vertices with
  | nil => rfl
  | cons x xs ih => simpa using congrArg (List.cons x) ih

theorem weave_length (pivots : List V) (paths : List (List V)) :
    (weave pivots paths).length=pivots.length+paths.length := by
  induction pivots generalizing paths with
  | nil => simp [weave]
  | cons p ps ih =>
    cases paths with
    | nil => simp [weave]
    | cons q qs => simp [weave, ih]; omega

theorem weave_family (pivots : List V) (paths : List (List V)) :
    (weave pivots paths).flatten.Perm (pivots++paths.flatten) := by
  induction pivots generalizing paths with
  | nil => simp [weave]
  | cons p ps ih =>
    cases paths with
    | nil =>
      simp [weave, flatten_singletons]
    | cons q qs =>
      have tail := ih qs
      have extend := tail.append_left (q++[p])
      have swap : (q++[p]++(ps++qs.flatten)).Perm ((p::ps)++(q++qs.flatten)) := by
        have comm := List.perm_append_comm (l₁ := q) (l₂ := p::ps)
        simpa [List.append_assoc] using comm.append_right qs.flatten
      have extended : (weave (p::ps) (q::qs)).flatten.Perm (q++[p]++(ps++qs.flatten)) := by
        simpa [weave, List.append_assoc] using extend
      exact extended.trans swap

theorem weave_nonempty (pivots : List V) (paths : List (List V))
    (nonempty : ∀ q ∈ paths, q ≠ []) : ∀ q ∈ weave pivots paths, q ≠ [] := by
  induction pivots generalizing paths with
  | nil => simpa [weave] using nonempty
  | cons p ps ih =>
    cases paths with
    | nil =>
      intro q hq
      obtain ⟨x, _, rfl⟩ := List.mem_map.mp hq
      simp
    | cons q qs =>
      intro r hr
      rcases List.mem_cons.mp hr with rfl | hr
      · exact nonempty r (by simp)
      · rcases List.mem_cons.mp hr with rfl | hr
        · simp
        · exact ih qs (fun r hr => nonempty r (List.mem_cons_of_mem q hr)) r hr

theorem weave_chains {V : Type u} {edge : V → V → Prop}
    (pivots : List V) (paths : List (List V)) (chains : ∀ q ∈ paths, Chain edge q) :
    ∀ q ∈ weave pivots paths, Chain edge q := by
  induction pivots generalizing paths with
  | nil => simpa [weave] using chains
  | cons p ps ih =>
    cases paths with
    | nil =>
      intro q hq
      obtain ⟨x, _, rfl⟩ := List.mem_map.mp hq
      exact .single x
    | cons q qs =>
      intro r hr
      rcases List.mem_cons.mp hr with rfl | hr
      · exact chains r (by simp)
      · rcases List.mem_cons.mp hr with rfl | hr
        · exact .single p
        · exact ih qs (fun r hr => chains r (List.mem_cons_of_mem q hr)) r hr

theorem singleton_seam_left (high : V → Prop) (p : V) (q : List V) (hp : high p) :
    Seam high [p] q := by
  intro x y last _
  have equal : p=x := by simpa using last
  exact Or.inl (by simpa [equal] using hp)

theorem singleton_seam_right (high : V → Prop) (p : List V) (q : V) (hq : high q) :
    Seam high p [q] := by
  intro x y _ first
  have equal : q=y := by simpa using first
  exact Or.inr (by simpa [equal] using hq)

theorem singleton_seams (high : V → Prop) (pivots : List V)
    (allHigh : ∀ p ∈ pivots, high p) : Chain (Seam high) (pivots.map (fun p => [p])) := by
  induction pivots with
  | nil => exact .nil
  | cons p ps ih =>
    cases ps with
    | nil => exact .single [p]
    | cons q qs =>
      exact .cons (singleton_seam_left high p [q] (allHigh p (by simp)))
        (ih (fun r hr => allHigh r (List.mem_cons_of_mem p hr)))

theorem weave_seams (high : V → Prop) (pivots : List V) (paths : List (List V))
    (allHigh : ∀ p ∈ pivots, high p) (enough : paths.length ≤ pivots.length+1) :
    Chain (Seam high) (weave pivots paths) := by
  induction pivots generalizing paths with
  | nil =>
    cases paths with
    | nil => exact .nil
    | cons q qs =>
      cases qs with
      | nil => exact .single q
      | cons r rs => simp at enough
  | cons p ps ih =>
    cases paths with
    | nil => exact singleton_seams high (p::ps) allHigh
    | cons q qs =>
      have tail := ih qs (fun r hr => allHigh r (List.mem_cons_of_mem p hr)) (by simpa using enough)
      have hp := allHigh p (by simp)
      have after : Chain (Seam high) ([p]::weave ps qs) := by
        cases shape : weave ps qs with
        | nil => exact .single [p]
        | cons r rs => exact .cons (singleton_seam_left high p r hp) (by simpa [shape] using tail)
      exact .cons (singleton_seam_right high q p hp) after

end Erdos556.PivotInterleaving
