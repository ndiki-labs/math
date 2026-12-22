module
public meta import Lean.PrivateName
import all OddPathSix10
import all OddTrianglePathSeven10
import all OddTrianglePathEight10
import all OddTrianglePathNine10
import all Odd34TriangleRoutesWide
import all Odd34TriangleClose10
import all Odd34TriangleShortStandard10
import all Erdos556External.OddAdaptivePathAdvance

namespace Erdos556External.Odd34TriangleAdvanceWide
open SimpleGraph Erdos556.OddWindows PathExtension TwoPathExtension
open Odd34TriangleRoutesWide
set_option autoImplicit false

macro "odd36TriangleShortFactWide%" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `Erdos556External.OddAdaptivePathAdvance
    `Erdos556External.OddAdaptivePathAdvance.short_path_extension))

theorem extend {V : Type} [Fintype V] {m p δ : Nat} (G : SimpleGraph V) (five : Odd34TriangleClose10.FiveDetour) (six : Odd34TriangleClose10.SixDetour)
    (lower : 34≤m) (upper : m≤34) (last : p≤2*m-3)
    (stock : m+7≤δ) (density : Fintype.card V+10≤4*δ) (ambient : 4*m-4≤Fintype.card V)
    (minimum : ∀ v,δ≤degree G.Adj v)
    (connected : ∀ D : Set V,D.ncard<routes m → (G.induce Dᶜ).Connected)
    (free : ∀ x y z,G.Adj x y → G.Adj x z → ¬G.Adj y z)
    (P : Path G.Adj (p+1)) (start : 3≤p) : Extends P := by
  by_cases short : p≤5
  · exact odd36TriangleShortFactWide% G minimum (by omega) (by omega) P start
  by_cases sixSteps : p=6
  · subst p
    exact OddPathSix10.extend G minimum (by omega) density P
  by_cases seven : p=7
  · subst p
    exact OddTrianglePathSeven10.extend G minimum (by omega) density free P
  by_cases eight : p=8
  · subst p
    exact OddTrianglePathEight10.extend G minimum (by omega) density free P
  by_cases nine : p=9
  · subst p
    exact OddTrianglePathNine10.extend G minimum (by omega) density free P
  by_cases long : 17≤p
  swap
  · have enough : p+1≤routes m := by have floor:=route_floor m;omega
    exact Odd34TriangleShortStandard10.extend G five six (by omega) (by omega) density ambient minimum
      (fun D size=>connected D (size.trans_le enough)) free P (by omega) (by omega)
  by_contra absent
  have estimate : p+6≤4*(δ-routes m) := by change p+6≤4*(δ-21);omega
  rcases components_or_route G lower upper long last minimum estimate connected P absent with
    small | ⟨i,j,far,near,q,Qlong,Q,apart,enter,leave⟩
  · rcases BicycleLengthBound.path_length_cases G minimum P absent small with all | few <;> omega
  apply absent
  apply Odd34TriangleClose10.close_detour G five six minimum density (by omega) free Qlong P Q apart _ i j far near enter leave
  intro r rlo rhi R disjoint
  obtain ⟨a,alo,ahi,checked⟩ := lift lower upper stock long last rlo rhi
  unfold Budget at checked
  apply Odd67TriangleFreeLong.extend G minimum P R disjoint free rlo
  refine ⟨a,alo,ahi,by omega,?_⟩
  rcases (show a=4 ∨ a=5 ∨ a=6 by omega) with rfl|rfl|rfl <;> omega

#print axioms extend
end Erdos556External.Odd34TriangleAdvanceWide
