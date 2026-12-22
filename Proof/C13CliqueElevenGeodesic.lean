module
import all C13CliqueAnchoredConnection
import all C13CliqueElevenAttachments

/-! Christian Hissibini, private. For a clique of size eleven, the
first eleven vertices of a shortest connection have nine interior
vertices with no clique attachments. -/
namespace Erdos556External.C13CliqueElevenGeodesic

open RamseyC12 C12ExteriorGeodesic C12CliqueExteriorPaths SimpleGraph
open C12ShortCircumference (relation)
open C13BipartiteBlock (StableCap)
set_option autoImplicit false
set_option maxRecDepth 16384

structure Prefix {n : Nat} (G : Graph n) (f : Fin 11 ↪ Fin n) where
  vertex : Fin 11 ↪ Fin n
  clean : ∀ i,vertex i∉Set.range f
  bare : ∀ i : Fin 11,0 < i.val → i.val<10 → attachments G f (vertex i)=∅
  noChord : ∀ i j,G.adj (vertex i) (vertex j)=true → i.val+1=j.val ∨ j.val+1=i.val
  spread : ∀ x∉Set.range f,∀ i j,G.adj x (vertex i)=true → G.adj x (vertex j)=true →
    i.val ≤ j.val+2

theorem recruit {n : Nat} (G : Graph n) (f : Fin 11 ↪ Fin n)
    (clique : ∀ i j,i≠j→G.adj (f i) (f j)=true) (large : 38≤n)
    (avoid : ¬G.ContainsCycle 13) (two : (relation G).IsTwoConnected)
    (stable : StableCap (relation G) 20) : Nonempty (Prefix G f) := by
  obtain ⟨C⟩ := C13CliqueAnchoredConnection.recruit G f (by decide) (by omega) two stable
  obtain ⟨E,_,_⟩ := C12ExteriorEar.ear_of_connection C (fun i=>Set.mem_union_right _ ⟨i,rfl⟩)
  have positive : 0<C.walk.length := by
    by_contra! tiny
    have same := congrArg C.walk.getVert (show 0=C.walk.length by omega)
    exact C.pair.1 (C.walk.getVert_zero.symm.trans (same.trans C.walk.getVert_length))
  have room : 10≤C.walk.length := by
    by_contra! small
    exact avoid (C13CliqueEar.cycle_of_ear G f f.injective clique (by omega) E (by omega) (by omega))
  let v (i : Fin 11) := (C.walk.getVert i.val).val
  have index (i : Fin 11) : i.val≤C.walk.length := by have := i.isLt;omega
  have once : Function.Injective v := fun i j eq =>
    Fin.ext (C.path.getVert_injOn (index i) (index j) (Subtype.ext eq))
  refine ⟨⟨⟨v,once⟩,fun i hit=>(C.walk.getVert i.val).property (Or.inr hit),?_,?_,?_⟩⟩
  · intro i positive inside
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro a touch
    exact interior_unattached C i.val positive (by omega) a (attached touch)
  · intro i j edge
    have vi := i.isLt
    have vj := j.isLt
    by_contra! nonconsecutive
    by_cases same : i=j
    · subst j
      rw [G.loopless] at edge
      cases edge
    have ne : i.val≠j.val := fun eq=>same (Fin.ext eq)
    by_cases early : i.val<j.val
    · exact C13CliqueAnchoredConnection.no_chord C i.val j.val (index j) (by omega) edge
    exact C13CliqueAnchoredConnection.no_chord C j.val i.val (index i) (by omega)
      ((G.symm _ _).trans edge)
  intro x xOut i j left right
  by_contra! far
  let z : ↥(C13CliqueAnchoredConnection.Exterior f) := ⟨x,fun h=>h.elim (by simp) xOut⟩
  exact disjoint_closed_neighborhoods C j.val i.val (by omega) (index i) z
    (Or.inr ((G.symm _ _).trans right)) (Or.inr ((G.symm _ _).trans left))

#print axioms recruit
end Erdos556External.C13CliqueElevenGeodesic
