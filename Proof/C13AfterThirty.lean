module
import all OddEarClosure
import all C13ColourThirtyExteriorUpper

/-! Christian Hissibini, private. Connect the r153 thirty-vertex reduction to
the two independent exterior path budgets. Keep its original block and colour. -/
namespace Erdos556External.C13AfterThirty

open Erdos556 RamseyC9 C13DoubleLayer C13StrongSeed
open C13ColourBlockFrontier (booleanView relation_view)
open C12ShortCircumference (relation edge_count)
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1200000

private theorem induced_le (H : Graph 49) (B : VertexSubset 49) :
    (H.induced B.vertex).edgeCount≤H.edgeCount := by
  let L := (List.finRange B.order).map B.vertex
  have once : L.Nodup := (List.nodup_finRange _).map B.injective
  let U := (List.finRange 49).filter (fun x=>decide (x∉L))
  have free (x) (hx : x∈U) : x∉L := of_decide_eq_true (List.mem_filter.mp hx).2
  have split : (L++U).Perm (List.finRange 49) := by
    apply (List.perm_ext_iff_of_nodup (List.nodup_append.mpr
      ⟨once,(List.nodup_finRange _).filter _,fun x hx y hy e=>free y hy (e ▸ hx)⟩)
        (List.nodup_finRange _)).mpr
    intro x
    refine ⟨fun _=>List.mem_finRange _,fun h=>List.mem_append.mpr ?_⟩
    by_cases mem : x∈L
    · exact Or.inl mem
    exact Or.inr (List.mem_filter.mpr ⟨h,decide_eq_true mem⟩)
  have eq := H.edgeCountIn_perm split
  rw [H.edgeCountIn_append,H.edgeCountIn_finRange] at eq
  rw [←Graph.edgeCountIn_finRange,H.edgeCountIn_induced]
  change H.edgeCountIn L≤H.edgeCount
  omega

theorem frontier (colour : Erdos556.EdgeColouring 49) (sym : ∀ x y,colour x y=colour y x)
    (absent : ¬MonochromaticCycle 13 colour) :
    ∃ blue : Fin 3,∃ _D : Data colour sym blue,391≤(colourGraph colour sym blue).edgeCount ∧
      (∃ xs : List (Fin 49),xs.Nodup ∧ (xs.length=48 ∨ xs.length=49) ∧
        C13OddRimBudget.manuscriptFloor xs.length≤(colourGraph colour sym blue).edgeCountIn xs) ∧
      ∀ A : Seed colour blue 4,24≤A.order → ¬Strong A := by
  classical
  obtain ⟨c,C,B,_,big,dense,two,_,_,_,_⟩ :=
    C13ColourThirtyExteriorUpper.reduce colour sym absent
  let H:=colourGraph colour sym c
  let G:=H.induced B.vertex
  let E : Fin B.order ↪ Fin 49 := ⟨B.vertex,B.injective⟩
  have cap := C13StableAsymmetricKernels.stable_cap colour sym absent c
  have nonbip : ¬G.Bipartite := by
    intro part
    have small := C13BipartiteBlock.bipartite_order_le H E cap part
    omega
  have connected : G.IsTwoConnected := by
    change (relation (booleanView G)).IsTwoConnected at two
    rw [relation_view] at two
    exact two
  have maxOrder : B.order≤49 := by simpa using Fintype.card_le_of_injective B.vertex B.injective
  have lower : 391≤C13OddRimBudget.manuscriptFloor B.order := by
    rcases (show B.order=48 ∨ B.order=49 by omega) with e|e <;> rw [e] <;> decide +kernel
  have many : 391≤H.edgeCount := by
    change C13OddRimBudget.manuscriptFloor B.order≤(booleanView G).edgeCount at dense
    rw [←edge_count,relation_view] at dense
    exact lower.trans (dense.trans (induced_le H B))
  let D : Data colour sym c := {
    absent:=absent
    stable:=by
      intro L distinct independent
      have estimate := cap L.toFinset (fun x hx y hy e=>
        independent x (List.mem_toFinset.mp hx) y (List.mem_toFinset.mp hy) e.1 e.2)
      rwa [List.toFinset_card_of_nodup distinct] at estimate
    dense:=(by decide : 390≤391).trans many
    n:=B.order,large:=big,B:=G,two:=connected,nonbip:=nonbip
    embed:=E,subgraph:=fun _ _ e=>e.2 }
  refine ⟨c,D,many,?_,fun A enough strong=>excludes A D strong enough⟩
  refine ⟨(List.finRange B.order).map B.vertex,(List.nodup_finRange _).map B.injective,?_,?_⟩
  · rw [List.length_map,List.length_finRange]
    omega
  rw [List.length_map,List.length_finRange]
  change C13OddRimBudget.manuscriptFloor B.order≤(booleanView G).edgeCount at dense
  rw [←edge_count,relation_view] at dense
  change C13OddRimBudget.manuscriptFloor B.order≤(H.induced B.vertex).edgeCount at dense
  rw [←Graph.edgeCountIn_finRange,H.edgeCountIn_induced] at dense
  exact dense

#print axioms frontier
end Erdos556External.C13AfterThirty
