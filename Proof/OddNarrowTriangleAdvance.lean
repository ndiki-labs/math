module
public meta import Lean.PrivateName
import all OddNarrowRoutes
import all OddVariableCloseDetour
import all OddNarrowShortStandard
import all Erdos556External.OddAdaptivePathAdvance

namespace Erdos556External.OddNarrowTriangleAdvance
open SimpleGraph Erdos556.OddWindows PathExtension TwoPathExtension
open OddNarrowRoutes
set_option autoImplicit false

macro "narrowShortPathFact%" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `Erdos556External.OddAdaptivePathAdvance
    `Erdos556External.OddAdaptivePathAdvance.short_path_extension))

theorem extend {V : Type} [Fintype V] {m p δ : Nat} (G : SimpleGraph V)
    (lower : 48≤m) (upper : m≤49) (last : p≤2*m-2)
    (stock : m+7≤δ) (density : Fintype.card V+17≤4*δ) (ambient : 4*m-4≤Fintype.card V)
    (minimum : ∀ v,δ≤degree G.Adj v)
    (connected : ∀ D : Set V,D.ncard<routes m → (G.induce Dᶜ).Connected)
    (free : ∀ x y z,G.Adj x y → G.Adj x z → ¬G.Adj y z)
    (P : Path G.Adj (p+1)) (start : 3≤p) : Extends P := by
  by_cases short : p≤12
  · exact narrowShortPathFact% G minimum (by omega) (by omega) P start
  by_cases long : 17≤p
  swap
  · have enough : p+1≤routes m := by have floor:=route_floor m;omega
    exact OddNarrowShortStandard.extend G (by omega) (Or.inl rfl) (by omega) density ambient minimum
      (fun D size=>connected D (size.trans_le enough)) free P (by omega) (by omega)
  by_contra absent
  have estimate : p+6≤4*(δ-routes m) := by have roof:=route_roof m;omega
  rcases components_or_route G lower upper long last minimum estimate connected P absent with
    small | ⟨i,j,far,near,q,Qlong,Q,apart,enter,leave⟩
  · rcases BicycleLengthBound.path_length_cases G minimum P absent small with all | few <;> omega
  apply absent
  apply OddVariableCloseDetour.close_detour G minimum density long Qlong P Q apart _ i j far near enter leave
  intro r rlo rhi R disjoint
  obtain ⟨a,alo,ahi,checked⟩ := lift lower upper stock long last rlo rhi
  unfold OddGeneralLongBudget.margin at checked
  simp only [ite_true] at checked
  apply Odd67TriangleFreeLong.extend G minimum P R disjoint free rlo
  refine ⟨a,alo,ahi,by omega,?_⟩
  rcases (show a=4 ∨ a=5 ∨ a=6 by omega) with rfl|rfl|rfl <;> omega

#print axioms extend
end Erdos556External.OddNarrowTriangleAdvance
