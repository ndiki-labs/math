module
public meta import Lean.PrivateName
import all Odd38TriangleRoutesPaid
import all Master7779PathTen14
import all OddTriangleCloseDetour14
import all OddTriangleShortStandard14
import all Erdos556External.OddAdaptivePathAdvance

namespace Erdos556External.Odd38TriangleAdvancePaid
open SimpleGraph Erdos556.OddWindows PathExtension TwoPathExtension
open Odd38TriangleRoutesPaid
set_option autoImplicit false

macro "odd42TriangleShortFact%" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `Erdos556External.OddAdaptivePathAdvance
    `Erdos556External.OddAdaptivePathAdvance.short_path_extension))

theorem extend {V : Type} [Fintype V] {m p δ : Nat} (G : SimpleGraph V)
    (lower : 38≤m) (upper : m≤38) (last : p≤2*m-2)
    (stock : 53≤δ) (density : Fintype.card V+18≤4*δ) (ambient : 4*m-4≤Fintype.card V)
    (minimum : ∀ v,δ≤degree G.Adj v)
    (connected : ∀ D : Set V,D.ncard<routes m → (G.induce Dᶜ).Connected)
    (free : ∀ x y z,G.Adj x y → G.Adj x z → ¬G.Adj y z)
    (P : Path G.Adj (p+1)) (start : 3≤p) : Extends P := by
  by_cases short : p≤9
  · exact odd42TriangleShortFact% G minimum (by omega) (by omega) P start
  by_cases ten : p=10
  · subst p
    exact Master7779PathTen14.extend G minimum (by omega) (by omega) P
  by_cases long : 17≤p
  swap
  · have enough : p+1≤routes m := by have floor:=route_floor m;omega
    exact OddTriangleShortStandard14.extend G (by omega) (Or.inl rfl) (by omega) (by omega) ambient minimum
      (fun D size=>connected D (size.trans_le enough)) free P (by omega) (by omega)
  by_contra absent
  have estimate : p+6≤4*(δ-routes m) := by have roof:=route_roof m;omega
  rcases components_or_route G lower upper long last minimum estimate connected P absent with
    small | ⟨i,j,far,near,q,Qlong,Q,apart,enter,leave⟩
  · rcases BicycleLengthBound.path_length_cases G minimum P absent small with all | few <;> omega
  apply absent
  apply OddTriangleCloseDetour14.close_detour G minimum (by omega) free Qlong P Q apart _ i j far near enter leave
  intro r rlo rhi R disjoint
  obtain ⟨a,alo,ahi,checked⟩ := lift lower upper stock long last rlo rhi
  unfold Budget at checked
  apply Odd67TriangleFreeLong.extend G minimum P R disjoint free rlo
  refine ⟨a,alo,ahi,by omega,?_⟩
  rcases (show a=4 ∨ a=5 ∨ a=6 by omega) with rfl|rfl|rfl <;> omega

#print axioms extend
end Erdos556External.Odd38TriangleAdvancePaid
