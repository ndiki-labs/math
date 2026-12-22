module
import all Erdos556.PivotInterleaving

/-! Private #556, Christian Hissibini.
Turn nonempty strong path chunks with high-pivot seams into a cyclic witness
order and recruit the ACTUAL weak-step family. The weak steps inject into
chunk boundaries; hence there are at most as many as chunks, including the
closing step. The family is not an assumed table of graph cases.
-/
namespace Erdos556.CyclicChunkOrder

open Erdos556Splices ChunkBoundaries PivotInterleaving

theorem flatten_chain {V : Type u} {good : V → V → Prop}
    (high : V → Prop) (chunks : List (List V))
    (nonempty : ∀ p ∈ chunks, p ≠ []) (chains : ∀ p ∈ chunks, Chain good p)
    (seams : Chain (Seam high) chunks) :
    Chain (fun x y => good x y ∨ high x ∨ high y) chunks.flatten := by
  induction chunks with
  | nil => exact .nil
  | cons p ps ih =>
    have pGood : Chain (fun x y => good x y ∨ high x ∨ high y) p :=
      CyclicOpening.chain_map_relation (fun h => Or.inl h) (chains p (by simp))
    cases ps with
    | nil => simpa using pGood
    | cons q qs =>
      have tailNE := fun r hr => nonempty r (List.mem_cons_of_mem p hr)
      have tailChains := fun r hr => chains r (List.mem_cons_of_mem p hr)
      have tailGood := ih tailNE tailChains (CyclicOpening.chain_tail seams)
      have seam : Seam high p q := by cases seams with | cons h _ => exact h
      let x := p.getLast (nonempty p (by simp))
      let y := q.head (tailNE q (by simp))
      have pLast : p.getLast?=some x := List.getLast?_eq_some_getLast _
      have qFirst : q.head?=some y := List.head?_eq_some_head _
      have tailFirst : (q::qs).flatten.head?=some y := by
        simp [qFirst]
      exact joinChain pGood tailGood pLast tailFirst (Or.inr (seam x y pLast qFirst))

theorem recruit_cyclic_order {V : Type u} {good : V → V → Prop}
    (high : V → Prop) (chunks : List (List V)) (g : Nat)
    (size : chunks.flatten.length=g) (positive : 0 < g)
    (distinct : chunks.flatten.Nodup)
    (nonempty : ∀ p ∈ chunks, p ≠ []) (chains : ∀ p ∈ chunks, Chain good p)
    (seams : Chain (Seam high) chunks)
    (firstHigh : ∀ x, chunks.flatten.head?=some x → high x) :
    ∃ (W : Fin g → V) (t : Nat) (weak : Fin t → Fin g),
      Function.Injective W ∧ List.ofFn W=chunks.flatten ∧
      t ≤ chunks.length ∧ Function.Injective weak ∧
      (∀ j, high (W (weak j)) ∨ high (W (next (weak j)))) ∧
      (∀ i, ¬ good (W i) (W (next i)) → ∃ j, weak j=i) := by
  classical
  let W : Fin g → V := fun i => chunks.flatten[i.val]'(by rw [size]; exact i.isLt)
  have WDistinct : Function.Injective W := by
    intro i j equal
    exact Fin.ext (distinct.eq_of_getElem_eq (by omega) (by omega) equal)
  have WFamily : List.ofFn W=chunks.flatten := by
    apply List.ext_getElem
    · simp [size]
    · intro i hi hi'
      simp [W]
  let boundary : Fin chunks.length → Fin g := fun i =>
    ⟨boundaryAt chunks i, by rw [← size]; exact boundary_lt chunks nonempty i⟩
  have strongAway (i : Fin g) (away : ∀ j, boundary j ≠ i) : good (W i) (W (next i)) := by
    have room : i.val+1 < g := by
      apply Classical.byContradiction
      intro last
      have lastEq : i.val=g-1 := by omega
      have chunkPositive : 0 < chunks.length := by
        cases chunks with
        | nil => simp at size; omega
        | cons p ps => simp
      have boundaryLast := last_boundary chunks chunkPositive nonempty
      have same : boundary ⟨chunks.length-1, by omega⟩=i := by
        apply Fin.ext
        dsimp [boundary]
        omega
      exact away _ same
    have avoid : ∀ j, boundaryAt chunks j ≠ i.val := by
      intro j equal
      exact away j (Fin.ext equal)
    have step := nonboundary_step chunks nonempty chains i.val (by omega) avoid
    have nextEq := SevenPivotOrder.next_of_not_last room
    simpa [W, nextEq] using step
  let bad := (List.finRange g).filter (fun i => decide (¬ good (W i) (W (next i))))
  have badDistinct : bad.Nodup := (List.nodup_finRange g).filter _
  have badSubset : bad ⊆ List.ofFn boundary := by
    intro i hi
    have notGood : ¬ good (W i) (W (next i)) := by simpa [bad] using (List.mem_filter.mp hi).2
    have found : ∃ j, boundary j=i := by
      apply Classical.byContradiction
      intro absent
      exact notGood (strongAway i (fun j equal => absent ⟨j, equal⟩))
    exact List.mem_ofFn.mpr found
  have budget : bad.length ≤ chunks.length := by
    have count := badDistinct.length_le_of_subset badSubset
    simpa using count
  let weak : Fin bad.length → Fin g := fun j => bad[j.val]
  have weakDistinct : Function.Injective weak := by
    intro i j equal
    exact Fin.ext (badDistinct.eq_of_getElem_eq i.isLt j.isLt equal)
  have chain := flatten_chain high chunks nonempty chains seams
  have incident : ∀ j, high (W (weak j)) ∨ high (W (next (weak j))) := by
    intro j
    have member : weak j ∈ bad := List.getElem_mem j.isLt
    have notGood : ¬ good (W (weak j)) (W (next (weak j))) := by
      simpa [bad] using (List.mem_filter.mp member).2
    by_cases room : (weak j).val+1 < g
    · have step := IndexedPaths.chain_step chain (weak j).val (by omega)
      have nextEq := SevenPivotOrder.next_of_not_last room
      have step' : good (W (weak j)) (W (next (weak j))) ∨
          high (W (weak j)) ∨ high (W (next (weak j))) := by
        simpa [W, nextEq] using step
      exact step'.resolve_left notGood
    · have nextZero : next (weak j)=(⟨0, positive⟩ : Fin g) := by
        apply Fin.ext
        simp [next, show (weak j).val+1=g by omega]
      apply Or.inr
      rw [nextZero]
      apply firstHigh
      rw [List.head?_eq_getElem?, List.getElem?_eq_getElem (by omega)]
  refine ⟨W, bad.length, weak, WDistinct, WFamily, budget, weakDistinct, incident, ?_⟩
  intro i notGood
  have member : i ∈ bad := by simp [bad, notGood]
  obtain ⟨j, hj, equal⟩ := List.mem_iff_getElem.mp member
  exact ⟨⟨j, hj⟩, equal⟩

end Erdos556.CyclicChunkOrder
