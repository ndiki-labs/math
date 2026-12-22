module
import all C13PentagonAlignment
import Mathlib.Tactic.FinCases

/-! Christian Hissibini, private. Two full cuts on three pairwise
disjoint pentagons supply four pairwise disjoint two-vertex detours
on the centre pentagon. -/
namespace Erdos556External.C13FullPentagonCuts

open RamseyC12 C12RimSplice C12RostaFrame C12RostaRed C13ShortestOddRim C13RimExterior
open C12ShortCircumference (relation)
open RamseyC9 (cycleStep)
open C13PentagonAlignment (pair consecutive)
set_option autoImplicit false
set_option maxRecDepth 16384

structure Aligned {n : Nat} {G : Graph n} (base : Rim G 5) where
  vertices : Fin 5 ↪ Fin n
  internal : ∀ i j,consecutive i j=true → (relation G).Adj (vertices i) (vertices j)
  crossing : ∀ i j,i∈pair j → (relation G).Adj (base.vertices i) (vertices j)
  fresh : ∀ i j,base.vertices i≠vertices j

private theorem forward_bijective (a : Fin 5) : Function.Bijective
    (fun i : Fin 5=>cycleStep a i.val) := by
  revert a
  decide +kernel

private theorem backward_bijective (a : Fin 5) : Function.Bijective
    (fun i : Fin 5=>cycleStep a (5-i.val)) := by
  revert a
  decide +kernel

private theorem preserve_forward (a i j : Fin 5) :
    consecutive (cycleStep a i.val) (cycleStep a j.val)=consecutive i j := by
  revert a i j
  decide +kernel

private theorem preserve_backward (a i j : Fin 5) :
    consecutive (cycleStep a (5-i.val)) (cycleStep a (5-j.val))=consecutive i j := by
  revert a i j
  decide +kernel

theorem recruit {n : Nat} (G : Graph n) (r : Rim G 5) (E : Exterior G r) (t : Rim E.graph 5)
    (shorter : MissingShorterOdd G 5) (full : ∀ i,(touches r (E.label (t.vertices i))).card=2) :
    ∃ A : Aligned r, Set.range A.vertices=Set.range (E.label ∘ t.vertices) := by
  obtain ⟨center,marks,direction⟩ := C13PentagonAlignment.recruit G r E t shorter full
  have shape : Function.Bijective center ∧
      ∀ i j,consecutive (center i) (center j)=consecutive i j := by
    rcases direction with forward | backward
    · have eq : center=(fun i=>cycleStep (center 0) i.val) := funext forward
      refine ⟨eq.symm ▸ forward_bijective (center 0),?_⟩
      intro i j
      rw [forward i,forward j]
      exact preserve_forward _ _ _
    have eq : center=(fun i=>cycleStep (center 0) (5-i.val)) := funext backward
    refine ⟨eq.symm ▸ backward_bijective (center 0),?_⟩
    intro i j
    rw [backward i,backward j]
    exact preserve_backward _ _ _
  let index := Equiv.ofBijective center shape.1
  let vertex := (index.symm.toEmbedding.trans t.vertices).trans E.label
  have flip (i : Fin 5) : center (index.symm i)=i := index.apply_symm_apply i
  have along (i j : Fin 5) (near : consecutive i j=true) :
      (relation G).Adj (vertex i) (vertex j) := by
    have now := shape.2 (index.symm i) (index.symm j)
    have exactStep : consecutive (index.symm i) (index.symm j)=true := by
      rw [←now,flip,flip]
      exact near
    rcases Bool.or_eq_true_iff.mp exactStep with d | d
    · have eq : cycleStep (index.symm i) 1=index.symm j := beq_iff_eq.mp d
      have edge := t.follows (index.symm i) (cycleStep (index.symm i) 1) rfl
      rw [eq] at edge
      exact edge
    have eq : cycleStep (index.symm j) 1=index.symm i := beq_iff_eq.mp d
    have edge := t.follows (index.symm j) (cycleStep (index.symm j) 1) rfl
    rw [eq] at edge
    exact (relation G).symmetric edge
  have touchesBase (i j : Fin 5) (belongs : i∈pair j) :
      (relation G).Adj (r.vertices i) (vertex j) := by
    have row := marks (index.symm j)
    rw [flip] at row
    exact (touches_iff r _ _).mp (row ▸ belongs)
  let A : Aligned r := ⟨vertex,along,touchesBase,fun i j=>E.fresh _ i⟩
  refine ⟨A,?_⟩
  ext x
  constructor
  · rintro ⟨i,rfl⟩
    exact ⟨index.symm i,rfl⟩
  rintro ⟨i,rfl⟩
  refine ⟨index i,?_⟩
  change E.label (t.vertices (index.symm (index i)))=E.label (t.vertices i)
  rw [index.symm_apply_apply]

set_option maxHeartbeats 0 in
theorem two_full_cuts {n : Nat} (G : Graph n) (r : Rim G 5) (A B : Aligned r)
    (apart : Disjoint (Set.range A.vertices) (Set.range B.vertices)) : G.ContainsCycle 13 := by
  classical
  let labels : Fin 13→Fin n := ![r.vertices 0,A.vertices 1,A.vertices 0,r.vertices 1,
    B.vertices 2,B.vertices 1,r.vertices 2,A.vertices 3,A.vertices 2,r.vertices 3,
    B.vertices 4,B.vertices 3,r.vertices 4]
  have xApart (i j : Fin 5) : A.vertices i≠B.vertices j := by
    intro eq
    exact Set.disjoint_left.mp apart ⟨i,rfl⟩ ⟨j,eq.symm⟩
  have ax (i j : Fin 5) : A.vertices i≠r.vertices j := (A.fresh j i).symm
  have bx (i j : Fin 5) : B.vertices i≠r.vertices j := (B.fresh j i).symm
  have ab (i j : Fin 5) : B.vertices i≠A.vertices j := (xApart j i).symm
  have unique : Function.Injective labels := by
    intro i j eq
    fin_cases i <;> fin_cases j <;>
      simp_all [labels,A.fresh,B.fresh,xApart,ax,bx,ab]
  apply (exact_iff G).mp
  refine ⟨labels,unique,?_⟩
  intro i
  fin_cases i
  · exact A.crossing 0 1 (by decide)
  · exact A.internal 1 0 (by decide)
  · exact (relation G).symmetric (A.crossing 1 0 (by decide))
  · exact B.crossing 1 2 (by decide)
  · exact B.internal 2 1 (by decide)
  · exact (relation G).symmetric (B.crossing 2 1 (by decide))
  · exact A.crossing 2 3 (by decide)
  · exact A.internal 3 2 (by decide)
  · exact (relation G).symmetric (A.crossing 3 2 (by decide))
  · exact B.crossing 3 4 (by decide)
  · exact B.internal 4 3 (by decide)
  · exact (relation G).symmetric (B.crossing 4 3 (by decide))
  exact r.follows 4 0 (by decide)

set_option pp.fullNames true in
#check @two_full_cuts
#print axioms recruit
#print axioms two_full_cuts

end Erdos556External.C13FullPentagonCuts
