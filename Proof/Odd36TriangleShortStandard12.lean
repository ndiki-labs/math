module
import all Odd36TriangleClose12
import all Erdos556External.OddRamp83ExteriorRoutes

/-! Adapted for C125/C127 from Odd64ShortStandard (Christian Hissibini), private. The short standard path at the weakest
post-seed surplus uses the triangle-free graph and a separation of eight. -/
namespace Erdos556External.Odd36TriangleShortStandard12

open SimpleGraph Erdos556.OddWindows PathExtension TwoPathExtension EvenDepartureSpan
open OddRamp83ExteriorRoutes Even47Bicycle
set_option autoImplicit false

theorem extend {V : Type} [Fintype V] {m sectors p δ : Nat} (G : SimpleGraph V) (six : Odd36TriangleClose12.SixDetour)
    (range : 36≤m) (choice : sectors=3 ∨ sectors=4 ∨ sectors=5)
    (degreeFloor : m+5≤δ) (density : Fintype.card V+12≤4*δ)
   
    (ambient : 4*m-4≤Fintype.card V) (minimum : ∀ v,δ≤degree G.Adj v)
    (connected : ∀ D : Set V,D.ncard<p+1 → (G.induce Dᶜ).Connected)
    (triangleFree : ∀ x y z,G.Adj x y → G.Adj x z → ¬G.Adj y z)
    (P : Path G.Adj (p+1)) (lower : 10≤p) (upper : p≤16) : Extends P := by
  classical
  by_contra absent
  have thresholdEq : threshold p sectors=p+2 := by
    unfold threshold
    rcases choice with rfl|rfl|rfl <;> omega
  have widthEq : width p sectors=8 := by
    unfold width
    rcases choice with rfl|rfl|rfl <;> omega
  have available : threshold p sectors-1≤p+1 := by
    rw [thresholdEq]
    omega
  have estimate : p+6≤4*(δ-(threshold p sectors-1)) := by rw [thresholdEq];omega
  rcases EvenExteriorBlock.recruit (threshold := threshold p sectors) G minimum
    (by omega) P estimate absent with ⟨⟨block⟩⟩ | small
  · have ready : Enough p (width p sectors) (threshold p sectors-1) := by
      rw [thresholdEq,widthEq,Enough,ite_eq_left (by decide : 8<14)]
      unfold shortCapacity
      omega
    obtain ⟨i,j,far,near,q,long,Q,apart,enter,leave⟩ :=
      EvenAdaptiveExteriorRoutes.route_from_block G
        (fun D few=>connected D (few.trans_le available)) P block
        (by omega) (Nat.min_le_right _ _) (by omega) ready
    apply absent
    apply Odd36TriangleClose12.close_detour (span := 8) G six minimum density (by omega)
      triangleFree long P Q apart (fun r lo hi _ _=>by omega) i j far (by omega) enter leave
  rcases BicycleLengthBound.path_length_cases G minimum P absent small with all|few <;> omega

#check extend
#print axioms extend
end Erdos556External.Odd36TriangleShortStandard12
