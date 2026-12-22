module
import all C13RimGeometry
import all C13RimFourExcluded
import all C13RimTwoBlocks

/-! Christian Hissibini, private. The actual stopped rim provides the
minimum degree and triangle hypotheses of the twelve-position closure. -/
namespace Erdos556External.C13RimInputs

open SimpleGraph C13StabilityRecruitment C13RimGeometry
open C13StabilitySeparator (AfterCut)
open scoped Classical
set_option autoImplicit false

private theorem nested_cut {V : Type} (G : SimpleGraph V) (x : V) (y : ↥({x}ᶜ : Set V))
    (connected : (AfterCut G x y.val).Connected) :
    ((G.induce ({x}ᶜ : Set V)).induce ({y}ᶜ : Set ↥({x}ᶜ : Set V))).Connected := by
  let S := ↥(({x,y.val} : Set V)ᶜ)
  let T := ↥({y}ᶜ : Set ↥({x}ᶜ : Set V))
  let H := (G.induce ({x}ᶜ : Set V)).induce ({y}ᶜ : Set ↥({x}ᶜ : Set V))
  let forward (v : S) : T :=
    ⟨⟨v.val,fun same=>v.property (Set.mem_insert_iff.mpr (Or.inl same))⟩,
      fun same=>v.property (Set.mem_insert_iff.mpr (Or.inr (congrArg Subtype.val same)))⟩
  let backward (v : T) : S :=
    ⟨v.val.val,fun member=>
      (Set.mem_insert_iff.mp member).elim v.val.property (fun same=>v.property (Subtype.ext same))⟩
  let map : AfterCut G x y.val →g H := ⟨forward,fun edge=>edge⟩
  obtain ⟨w⟩ := connected.nonempty
  let : Nonempty T := ⟨forward w⟩
  refine ⟨?_⟩
  intro u v
  obtain ⟨p⟩ := connected (backward u) (backward v)
  have erases (w : T) : forward (backward w)=w := Subtype.ext (Subtype.ext rfl)
  exact ((p.map map).copy (erases u) (erases v)).reachable

theorem triangles {V : Type} [Fintype V] (G : SimpleGraph V)
    (room : 4≤Fintype.card V) (deletion : DeletionConnected G) (ceiling : CycleCeiling G)
    (stopped : ¬Admissible G) (C : Rim G) :
    ∀ i : Fin 12,
      5≤({w : Fin 12 | (G.comap C.vertex).Adj i w ∧ (G.comap C.vertex).Adj (i+1) w} : Set (Fin 12)).ncard := by
  classical
  intro i
  let x := C.vertex i
  let y : ↥({x}ᶜ : Set V) := ⟨C.vertex (i+1),(C.step i).ne.symm⟩
  have physical : 5≤({w : V | G.Adj x w ∧ G.Adj y.val w} : Set V).ncard := by
    by_contra! insufficient
    apply stopped
    refine ⟨x,y,C.step i,by omega,?_⟩
    exact C13ContractibleEdge.preserves_deleted_connected G room deletion x y
      (nested_cut G x y (C13RimGeometry.no_cut C i deletion ceiling))
  let W := ({w : Fin 12 | (G.comap C.vertex).Adj i w ∧ (G.comap C.vertex).Adj (i+1) w} : Set (Fin 12))
  have image : C.vertex '' W=({w : V | G.Adj x w ∧ G.Adj y.val w} : Set V) := by
    ext w
    constructor
    · rintro ⟨z,edges,rfl⟩
      exact edges
    intro edges
    obtain ⟨z,actual⟩ := C13RimGeometry.every_triangle_on_rim C i ceiling w edges.1 edges.2
    refine ⟨z,?_,actual⟩
    change G.Adj x (C.vertex z) ∧ G.Adj y.val (C.vertex z)
    rwa [actual]
  rw [←image,Set.ncard_image_of_injective _ C.vertex.injective] at physical
  exact physical

theorem degree {V : Type} [Fintype V] (G : SimpleGraph V)
    (room : 4≤Fintype.card V) (deletion : DeletionConnected G) (ceiling : CycleCeiling G)
    (stopped : ¬Admissible G) (C : Rim G) :
    ∀ i : Fin 12,6≤(G.comap C.vertex).degree i := by
  classical
  intro i
  let H := G.comap C.vertex
  let W := ({w : Fin 12 | H.Adj i w ∧ H.Adj (i+1) w} : Set (Fin 12))
  have stock : 5≤W.ncard := triangles G room deletion ceiling stopped C i
  have included : insert (i+1) W⊆H.neighborSet i := by
    rintro v (eq|mem)
    · exact eq.symm ▸ C.step i
    exact mem.1
  have free : i+1∉W := fun member=>H.irrefl member.2
  have count := Set.ncard_le_ncard included
  rw [Set.ncard_insert_of_notMem free] at count
  change W.ncard+1≤Nat.card ↥(H.neighborSet i) at count
  rw [Nat.card_eq_fintype_card,H.card_neighborSet_eq_degree] at count
  exact (by omega : 6≤W.ncard+1).trans count

#print axioms triangles
#print axioms degree
end Erdos556External.C13RimInputs
