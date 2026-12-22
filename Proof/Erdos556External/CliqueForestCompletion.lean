module
import all Erdos556External.CompatibleForestCycle

/-! Private #556, Christian Hissibini. Necessary common structural
consumer for the insertion forests in r85 C11-STABLES (blue attachments)
and C13-NOYAU-9-12 (at most three edges before a fourth insertion).
Actual component paths are joined by clique edges, with no new witness
at the seams. Singleton and two-vertex components are included. The
construction/recruitment of the witnessed forest remains a separate
obligation. This helper is not an independent unit of master coverage.
-/
namespace Erdos556External.CliqueForestCompletion
open Erdos556 Erdos556Splices
set_option autoImplicit false

theorem actual_clique_seams {N : Nat} (colour : EdgeColouring N) (c : Fin 3)
    (C : List (Fin N)) (clique : ∀ x∈C,∀ y∈C,x≠y → colour x y=c)
    (chunks : List (List (Fin N))) (distinct : chunks.flatten.Nodup)
    (endpoints : ∀ p∈chunks,∀ x,p.head?=some x ∨ p.getLast?=some x → x∈C) :
    Chain (fun p q => ∀ x y,p.getLast?=some x → q.head?=some y → colour x y=c) chunks := by
  induction chunks with
  | nil => exact .nil
  | cons p ps ih =>
    cases ps with
    | nil => exact .single p
    | cons q qs =>
      have split : (p++(q::qs).flatten).Nodup := distinct
      have tailND := (List.nodup_append.mp split).2.1
      have tailEnds : ∀ r∈q::qs,∀ x,r.head?=some x ∨ r.getLast?=some x → x∈C :=
        fun r hr x hx => endpoints r (List.mem_cons_of_mem p hr) x hx
      refine .cons ?_ (ih tailND tailEnds)
      intro x y hx hy
      apply clique x (endpoints p (by simp) x (Or.inr hx)) y (endpoints q (by simp) y (Or.inl hy))
      exact (List.nodup_append.mp split).2.2 x (List.mem_of_getLast? hx) y
        (List.mem_flatten.mpr ⟨q,by simp,List.mem_of_head? hy⟩)

theorem cycle_from_actual_components {N : Nat} (colour : EdgeColouring N) (c : Fin 3)
    (C : List (Fin N)) (clique : ∀ x∈C,∀ y∈C,x≠y → colour x y=c)
    (chunks : List (List (Fin N))) (nonempty : ∀ p∈chunks,p≠[])
    (chains : ∀ p∈chunks,Chain (fun x y => colour x y=c) p)
    (distinct : chunks.flatten.Nodup)
    (endpoints : ∀ p∈chunks,∀ x,p.head?=some x ∨ p.getLast?=some x → x∈C)
    (three : 3≤chunks.flatten.length) :
    MonochromaticCycle chunks.flatten.length colour := by
  have flatNE : chunks.flatten≠[] := by intro empty;rw [empty] at three;simp at three
  have chunksNE : chunks≠[] := by intro empty;apply flatNE;rw [empty];rfl
  let a := chunks.flatten.head flatNE
  let b := chunks.flatten.getLast flatNE
  have first : chunks.flatten.head?=some a := List.head?_eq_some_head _
  have last : chunks.flatten.getLast?=some b := List.getLast?_eq_some_getLast _
  have aIn : a∈C := by
    cases shape : chunks with
    | nil => exact False.elim (chunksNE shape)
    | cons p ps =>
      have pIn : p∈chunks := by simp [shape]
      have same := CompatibleForestCycle.flatten_first p ps (nonempty p pIn)
      have atA : p.head?=some a := by rw [shape] at first;exact same.symm.trans first
      exact endpoints p pIn a (Or.inl atA)
  let lastChunk := chunks.getLast chunksNE
  have lastChunkAt : chunks.getLast?=some lastChunk := List.getLast?_eq_some_getLast _
  have lastChunkIn : lastChunk∈chunks := List.mem_of_getLast? lastChunkAt
  have bIn : b∈C := by
    have same := CompatibleForestCycle.flatten_last chunks lastChunk lastChunkAt (nonempty lastChunk lastChunkIn)
    exact endpoints lastChunk lastChunkIn b (Or.inr (same.symm.trans last))
  have different : a≠b := by
    have firstValue : chunks.flatten[0]=a := by
      apply Option.some.inj
      simpa only [List.head?_eq_getElem?,List.getElem?_eq_getElem (by omega : 0<chunks.flatten.length)] using first
    have lastValue : chunks.flatten[chunks.flatten.length-1]=b := by
      apply Option.some.inj
      simpa only [List.getLast?_eq_getElem?,List.getElem?_eq_getElem (by omega : chunks.flatten.length-1<chunks.flatten.length)] using last
    intro same
    have bad := distinct.eq_of_getElem_eq (by omega : 0<chunks.flatten.length)
      (by omega : chunks.flatten.length-1<chunks.flatten.length) (firstValue.trans (same.trans lastValue.symm))
    omega
  have wholeChain := CompatibleForestCycle.flatten_chain_with_edges chunks nonempty chains
    (actual_clique_seams colour c C clique chunks distinct endpoints)
  exact CompatibleForestCycle.monochromatic_of_simple_cycle colour c
    ⟨chunks.flatten,a,b,⟨distinct,wholeChain⟩,rfl,three,first,last,clique b bIn a aIn different.symm⟩

#print axioms Erdos556External.CliqueForestCompletion.actual_clique_seams
#print axioms Erdos556External.CliqueForestCompletion.cycle_from_actual_components
end Erdos556External.CliqueForestCompletion
