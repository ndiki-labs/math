module
import all C8Order27Geometry
import all C8Order27Profiles

/-! Christian Hissibini, private. The 27-vertex case of the C8 bound. -/
namespace Erdos556External.C8OrderTwentySeven
open Erdos556 RamseyC9 ExteriorBlockReduction
set_option autoImplicit false

theorem contains (G : Graph 27) (linked : G.IsTwoConnected) (dense : 128≤G.edgeCount) :
    ContainsExact G 8 :=
  contains_from_budget C8Order27Profiles.bound G linked dense

def TriangleNonspanning : Prop :=
  ∀ n (G : Graph n),28≤n → n≤29 → G.IsTwoConnected →
    (∀ x,5≤G.degreeIn (List.finRange n) x) → 4*n+20≤G.edgeCount →
    ContainsExact G 3 → ¬G.HasCycleAtLeast n → ContainsExact G 8

theorem ramsey_from_nonspanning_triangles28 (triangle : TriangleNonspanning) : RamseyProperty 8 29 := by
  apply C8HamiltonHighCaps.ramsey_from_nonspanning_triangles
  intro n G lo hi linked floor dense has noHamilton
  by_cases h26 : n=26
  · subst n
    exact C8OrderTwentySix.contains G linked (by omega)
  by_cases h27 : n=27
  · subst n
    exact contains G linked (by omega)
  exact triangle n G (by omega) hi linked floor dense has noHamilton

#print axioms contains
#print axioms ramsey_from_nonspanning_triangles28
end Erdos556External.C8OrderTwentySeven
