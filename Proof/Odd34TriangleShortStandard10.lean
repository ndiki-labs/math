module
import all Odd34TriangleClose10
import all Erdos556External.OddRamp83ExteriorRoutes

/-! Adapted for C125/C127 from Odd64ShortStandard (Christian Hissibini), private. The short standard path at the weakest
post-seed surplus uses the triangle-free graph and a separation of eight. -/
namespace Erdos556External.Odd34TriangleShortStandard10

open SimpleGraph Erdos556.OddWindows PathExtension TwoPathExtension EvenDepartureSpan
open OddRamp83ExteriorRoutes Even47Bicycle
set_option autoImplicit false

theorem extend {V : Type} [Fintype V] {m p δ : Nat} (G : SimpleGraph V) (five : Odd34TriangleClose10.FiveDetour) (six : Odd34TriangleClose10.SixDetour)
    (range : 34≤m)
    (degreeFloor : m+5≤δ) (density : Fintype.card V+10≤4*δ)
   
    (ambient : 4*m-4≤Fintype.card V) (minimum : ∀ v,δ≤degree G.Adj v)
    (connected : ∀ D : Set V,D.ncard<p+1 → (G.induce Dᶜ).Connected)
    (triangleFree : ∀ x y z,G.Adj x y → G.Adj x z → ¬G.Adj y z)
    (P : Path G.Adj (p+1)) (lower : 8≤p) (upper : p≤16) : Extends P := by
  classical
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
    apply Odd34TriangleClose10.close_detour (span := 8) G five six minimum density (by omega)
      triangleFree long P Q apart (fun r lo hi _ _=>by omega) i j far (by omega) enter leave
  rcases BicycleLengthBound.path_length_cases G minimum P absent small with all|few <;> omega

#check extend
#print axioms extend
end Erdos556External.Odd34TriangleShortStandard10
