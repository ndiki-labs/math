module
import all Odd46CloseDetour
import all Odd70TriangleFreeDetours
import all Odd70ShortOutsideEight
import all Erdos556External.OddRamp83ExteriorRoutes

/-! The remaining short path at margin eighteen, without a triangle-free hypothesis. -/
namespace Erdos556External.Odd46PathSixteen

open SimpleGraph Erdos556.OddWindows PathExtension TwoPathExtension EvenDepartureSpan
open OddRamp83ExteriorRoutes Even47Bicycle
set_option autoImplicit false

theorem extend {V : Type} [Fintype V] {m sectors p δ : Nat} (G : SimpleGraph V)
    (range : 46≤m) (choice : sectors=3 ∨ sectors=4 ∨ sectors=5)
    (degreeFloor : m+5≤δ) (density : Fintype.card V+18≤4*δ)
    (ambient : 4*m-4≤Fintype.card V) (minimum : ∀ v,δ≤degree G.Adj v)
    (connected : ∀ D : Set V,D.ncard<8*sectors+1 → (G.induce Dᶜ).Connected)
    (P : Path G.Adj (p+1)) (lower : 16≤p) (upper : p≤16) : Extends P := by
  classical
  by_contra absent
  have thresholdEq : threshold p sectors=p+2 := by
    unfold threshold
    rcases choice with rfl|rfl|rfl <;> omega
  have widthEq : width p sectors=8 := by
    unfold width
    rcases choice with rfl|rfl|rfl <;> omega
  have available : threshold p sectors-1≤8*sectors+1 := by
    unfold threshold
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
    have exactLength : p=16 := by omega
    have narrow : Odd67Routes.width p=8 := by simp [exactLength,Odd67Routes.width]
    apply Odd46CloseDetour.close_detour G minimum density lower long P Q apart
      (fun r lo hi _ _ => ?_) i j (by omega) (by omega) enter leave
    omega
  rcases BicycleLengthBound.path_length_cases G minimum P absent small with all|few <;> omega

#check extend
#print axioms extend
end Erdos556External.Odd46PathSixteen
