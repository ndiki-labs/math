module
import all Erdos556.CyclicChunkOrder
import all Erdos556.StrongPathCover

/-! Private #556, Christian Hissibini.
Source r85, threshold798:70 selected high pivots and a cover of the remaining
witnesses by at most64 strong paths construct the cyclic order, seven-pivot
block and an injective covering family of at most134 actual weak steps.
Selecting those high pivots from J remains a separate graph obligation.
-/
namespace Erdos556.SevenPivotRecruitment

open Erdos556Splices PivotInterleaving MinimalPathCover

theorem prepend_high_seams (high : V → Prop) (pivots : List V) (chunks : List (List V))
    (allHigh : ∀ p ∈ pivots, high p) (seams : Chain (Seam high) chunks) :
    Chain (Seam high) (pivots.map (fun p => [p])++chunks) := by
  induction pivots with
  | nil => exact seams
  | cons p ps ih =>
    have tail := ih (fun q hq => allHigh q (List.mem_cons_of_mem p hq))
    change Chain (Seam high) ([p]::(ps.map (fun p => [p])++chunks))
    cases shape : ps.map (fun p => [p])++chunks with
    | nil => exact .single [p]
    | cons q qs =>
      exact .cons (singleton_seam_left high p q (allHigh p (by simp))) (by simpa [shape] using tail)

def arrange (pivots : List V) (paths : List (List V)) : List (List V) :=
  (pivots.take 7).map (fun p => [p])++weave (pivots.drop 7) paths

theorem arrange_family (pivots : List V) (paths : List (List V)) :
    (arrange pivots paths).flatten.Perm (pivots++paths.flatten) := by
  have perm := (weave_family (pivots.drop 7) paths).append_left (pivots.take 7)
  change (((pivots.take 7).map (fun p => [p]))++weave (pivots.drop 7) paths).flatten.Perm _
  rw [List.flatten_append, flatten_singletons]
  simpa only [← List.append_assoc, List.take_append_drop] using perm

theorem arrange_length (pivots : List V) (paths : List (List V)) :
    (arrange pivots paths).length=pivots.length+paths.length := by
  simp [arrange, weave_length]
  omega

theorem arrange_chains {V : Type u} {good : V → V → Prop}
    (pivots : List V) (paths : List (List V)) (chains : ∀ p ∈ paths, Chain good p) :
    ∀ p ∈ arrange pivots paths, Chain good p := by
  intro p hp
  rcases List.mem_append.mp hp with left | right
  · obtain ⟨x, _, rfl⟩ := List.mem_map.mp left
    exact .single x
  · exact weave_chains _ _ chains p right

theorem arrange_nonempty (pivots : List V) (paths : List (List V))
    (nonempty : ∀ p ∈ paths, p ≠ []) : ∀ p ∈ arrange pivots paths, p ≠ [] := by
  intro p hp
  rcases List.mem_append.mp hp with left | right
  · obtain ⟨x, _, rfl⟩ := List.mem_map.mp left
    simp
  · exact weave_nonempty _ _ nonempty p right

theorem arrange_seams (high : V → Prop) (pivots : List V) (paths : List (List V))
    (size : pivots.length=70) (few : paths.length ≤ 64) (allHigh : ∀ p ∈ pivots, high p) :
    Chain (Seam high) (arrange pivots paths) := by
  apply prepend_high_seams high (pivots.take 7) _
  · intro p hp
    exact allHigh p (List.mem_of_mem_take hp)
  · apply weave_seams high (pivots.drop 7) paths
    · intro p hp
      exact allHigh p (List.mem_of_mem_drop hp)
    · simp [size]
      exact few

theorem arrange_block (high : V → Prop) (pivots : List V) (paths : List (List V))
    (size : pivots.length=70) (allHigh : ∀ p ∈ pivots, high p)
    (i : Nat) (hi : i < (arrange pivots paths).flatten.length) (inBlock : i < 7) :
    high ((arrange pivots paths).flatten[i]'hi) := by
  have prefixSize : (pivots.take 7).length=7 := by simp [size]
  have member : (pivots.take 7)[i]'(by omega) ∈ pivots :=
    List.mem_of_mem_take (List.getElem_mem (by omega))
  have equal : (arrange pivots paths).flatten=
      pivots.take 7++(weave (pivots.drop 7) paths).flatten := by
    unfold arrange
    rw [List.flatten_append, flatten_singletons]
  have opt := congrArg (fun xs : List V => xs[i]?) equal
  rw [List.getElem?_eq_getElem hi,
    List.getElem?_append_left (by omega : i < (pivots.take 7).length),
    List.getElem?_eq_getElem (by omega : i < (pivots.take 7).length)] at opt
  rw [Option.some.inj opt]
  exact allHigh _ member

theorem recruit_order {V : Type u} {good : V → V → Prop}
    (high : V → Prop) (pivots remaining : List V) (g : Nat)
    (size : (pivots++remaining).length=g) (distinct : (pivots++remaining).Nodup)
    (pivotSize : pivots.length=70) (allHigh : ∀ p ∈ pivots, high p)
    (paths : List (List V)) (cover : Cover good remaining paths) (few : paths.length ≤ 64) :
    ∃ (W : Fin g → V) (t : Nat) (weak : Fin t → Fin g),
      Function.Injective W ∧ (List.ofFn W).Perm (pivots++remaining) ∧
      t ≤ 134 ∧ Function.Injective weak ∧
      (∀ j, high (W (weak j)) ∨ high (W (next (weak j)))) ∧
      (∀ i, ¬ good (W i) (W (next i)) → ∃ j, weak j=i) ∧
      (∀ i : Fin g, i.val < 7 → high (W i)) := by
  let chunks := arrange pivots paths
  have family : chunks.flatten.Perm (pivots++remaining) :=
    (arrange_family pivots paths).trans (cover.1.append_left pivots)
  have chunkSize : chunks.flatten.length=g := family.length_eq.trans size
  have positive : 0 < g := by simp only [List.length_append] at size; omega
  have chunkLength : chunks.length ≤ 134 := by
    dsimp [chunks]
    rw [arrange_length, pivotSize]
    omega
  have block := arrange_block high pivots paths pivotSize allHigh
  have firstHigh : ∀ x, chunks.flatten.head?=some x → high x := by
    intro x first
    have hi : 0 < chunks.flatten.length := by omega
    have equal : chunks.flatten[0]'hi=x := by
      rw [List.head?_eq_getElem?, List.getElem?_eq_getElem hi] at first
      exact Option.some.inj first
    have h : high (chunks.flatten[0]'hi) := block 0 hi (by decide)
    simpa only [equal] using h
  obtain ⟨W, t, weak, WDistinct, WFamily, budget, weakDistinct, incident, coverage⟩ :=
    CyclicChunkOrder.recruit_cyclic_order high chunks g chunkSize positive
      (family.symm.nodup distinct) (arrange_nonempty pivots paths (fun p hp => (cover.2 p hp).1))
      (arrange_chains pivots paths (fun p hp => (cover.2 p hp).2))
      (arrange_seams high pivots paths pivotSize few allHigh) firstHigh
  refine ⟨W, t, weak, WDistinct, WFamily ▸ family, by omega, weakDistinct, incident, coverage, ?_⟩
  intro i hi
  have actual : W i=chunks.flatten[i.val]'(by omega) := by
    have opt := congrArg (fun xs : List V => xs[i.val]?) WFamily
    have leftSome : (List.ofFn W)[i.val]?=some (W i) := by simp
    rw [leftSome, List.getElem?_eq_getElem (by omega : i.val < chunks.flatten.length)] at opt
    exact Option.some.inj opt
  rw [actual]
  exact block i.val (by change i.val < chunks.flatten.length; omega) hi

end Erdos556.SevenPivotRecruitment
