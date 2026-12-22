module
import all C13StabilityCore

/-! Christian Hissibini, private. Saturation at order thirteen makes every
missing edge obey the degree-sum bound on the entire graph. -/
namespace Erdos556External.C13Terminal13Saturation

open RamseyC9 ThresholdSaturation SimpleGraph
set_option autoImplicit false

theorem degree_sum (G : Graph 13) (two : G.IsTwoConnected)
    (ceiling : ¬G.HasCycleAtLeast 13) (saturated : Saturated G 13)
    (x y : Fin 13) (different : x≠y) (missing : ¬G.Adj x y) :
    G.degreeIn (List.finRange 13) x+G.degreeIn (List.finRange 13) y≤12 := by
  classical
  obtain ⟨n,long,⟨P⟩⟩ := saturated x y different missing
  have stock := Fintype.card_le_of_injective P.vertex P.injective
  simp only [Fintype.card_fin] at stock
  have exactSize : n=12 := by omega
  subst n
  have filled : Function.Surjective P.vertex := Finite.surjective_of_injective P.injective
  have sub : List.finRange 13⊆P.vertexList := by
    intro v _
    obtain ⟨j,rfl⟩ := filled v
    exact (P.mem_vertexList _).mpr ⟨j,rfl⟩
  have left := G.degreeIn_le_of_subset (List.nodup_finRange 13) sub x
  have right := G.degreeIn_le_of_subset (List.nodup_finRange 13) sub y
  by_contra! abundant
  exact ceiling (G.cycleAtLeast_of_path_endpoint_degrees two P (by decide) (by decide) (by omega))

theorem saturate (G : Graph 13) (two : G.IsTwoConnected)
    (ceiling : ¬G.HasCycleAtLeast 13) :
    ∃ H : Graph 13,(∀ x y,G.Adj x y → H.Adj x y) ∧ G.edgeCount≤H.edgeCount ∧
      H.IsTwoConnected ∧ ¬H.HasCycleAtLeast 13 ∧
      ∀ x y,x≠y → ¬H.Adj x y → H.degreeIn (List.finRange 13) x+H.degreeIn (List.finRange 13) y≤12 := by
  obtain ⟨H,contains,many,connected,short,saturated⟩ :=
    exists_two_connected_saturated_extension G (by decide) two ceiling
  exact ⟨H,contains,many,connected,short,degree_sum H connected short saturated⟩

#print axioms saturate
end Erdos556External.C13Terminal13Saturation
