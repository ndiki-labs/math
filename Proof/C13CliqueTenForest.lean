module
import all C13CliqueTenExteriorCycle
import Mathlib.Combinatorics.SimpleGraph.Acyclic

/-! Christian Hissibini, private. The actual induced exterior of a
ten-clique is acyclic once long routes are forbidden. -/
namespace Erdos556External.C13CliqueTenForest

open RamseyC12 C12RostaFrame C12ExteriorGeodesic C13CliqueRestrictedEar SimpleGraph
open C12ShortCircumference (relation)
set_option autoImplicit false
set_option maxRecDepth 16384

abbrev graph {n : Nat} (G : Graph n) (f : Fin 10 ↪ Fin n) :=
  (physicalGraph G).induce (Set.range f)ᶜ

theorem acyclic {n : Nat} (G : Graph n) (f : Fin 10 ↪ Fin n)
    (two : (relation G).IsTwoConnected) (noLong : ¬∃ k,2≤k ∧ Nonempty (Route G f k)) :
    (graph G f).IsAcyclic := by
  intro z W cycle
  apply noLong
  let word (i : Fin W.length) : Fin n := (W.getVert i.val).val
  have injective : Function.Injective word := by
    intro i j eq
    have lo : i.val∈{s | s≤W.length-1} := by have := i.isLt;simp;omega
    have hi : j.val∈{s | s≤W.length-1} := by have := j.isLt;simp;omega
    exact Fin.ext (cycle.getVert_injOn' lo hi (Subtype.ext eq))
  let R : Rim G W.length := ⟨⟨word,injective⟩,?_⟩
  · have clean : Disjoint (Set.range R.vertices) (Set.range f) := Set.disjoint_left.mpr (by
      rintro _ ⟨i,rfl⟩ seen
      exact (W.getVert i.val).property seen)
    exact C13CliqueTenExteriorCycle.route G f two R cycle.three_le_length clean
  intro i j next
  change j.val=(i.val+1)%W.length at next
  change G.adj (word i) (word j)=true
  have physical : G.adj (W.getVert i.val).val (W.getVert (i.val+1)).val=true :=
    W.adj_getVert_succ i.isLt
  by_cases before : i.val+1<W.length
  · rw [Nat.mod_eq_of_lt before] at next
    simpa only [word,next] using physical
  have last : i.val+1=W.length := by have := i.isLt;omega
  have zero : j.val=0 := by rw [last,Nat.mod_self] at next;exact next
  have wrap : W.getVert (i.val+1)=W.getVert 0 :=
    (congrArg W.getVert last).trans (W.getVert_length.trans W.getVert_zero.symm)
  rw [wrap] at physical
  simpa only [word,zero] using physical

#print axioms acyclic
end Erdos556External.C13CliqueTenForest
