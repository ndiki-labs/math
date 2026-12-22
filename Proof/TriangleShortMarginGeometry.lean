module
import all Odd27TriangleShortConnectivity5
import all Odd27TriangleClose5
import all Erdos556External.OddRamp83ExteriorRoutes

/-! Adapted for C125/C127 from Odd64ShortStandard (Christian Hissibini), private. The short standard path at the weakest
post-seed surplus uses the triangle-free graph and a separation of eight. -/
namespace Erdos556External.TriangleShortMarginGeometry

open SimpleGraph Erdos556.OddWindows PathExtension TwoPathExtension EvenDepartureSpan
open OddRamp83ExteriorRoutes Even47Bicycle
set_option autoImplicit false

theorem extend {V : Type} [Fintype V] {p δ margin links : Nat} (G : SimpleGraph V)
    (degreeFloor : 29≤δ) (surplus : 5≤margin) (density : Fintype.card V+margin≤4*δ)
   
    (ambient : 20≤Fintype.card V) (minimum : ∀ v,δ≤degree G.Adj v)
    (reach : 17≤links) (shortBudget : 25≤links+margin)
    (connected : ∀ D : Set V,D.ncard<links → (G.induce Dᶜ).Connected)
    (triangleFree : ∀ x y z,G.Adj x y → G.Adj x z → ¬G.Adj y z)
    (P : Path G.Adj (p+1)) (lower : 3≤p) (upper : p≤16) : Extends P := by
  classical
  by_cases short : p≤10
  · exact Odd27TriangleShortConnectivity5.extend G minimum (by omega) surplus density
      (by omega) connected P lower (by omega)
  by_contra absent
  have estimate : p+6≤4*(δ-(p+2-1)) := by omega
  rcases EvenExteriorBlock.recruit (threshold := p+2) G minimum
    (by omega) P estimate absent with ⟨⟨block⟩⟩ | small
  · have ready : Enough p 8 (p+2-1) := by
      rw [Enough,ite_eq_left (by decide : 8<14)]
      unfold shortCapacity
      omega
    obtain ⟨i,j,far,near,q,long,Q,apart,enter,leave⟩ :=
      EvenAdaptiveExteriorRoutes.route_from_block G
        (fun D few=>connected D (by omega)) P block
        (by omega) (by omega) (by omega) ready
    apply absent
    apply Odd27TriangleClose5.close_detour (span := 8) G minimum (by omega) (by omega) (by omega)
      triangleFree long P Q apart (fun r lo hi _ _=>by omega) i j far (by omega) enter leave
  rcases BicycleLengthBound.path_length_cases G minimum P absent small with all|few <;> omega

#check extend
#print axioms extend
end Erdos556External.TriangleShortMarginGeometry
