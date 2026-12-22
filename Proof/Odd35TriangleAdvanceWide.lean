module
public meta import Lean.PrivateName
import all OddPathSeven11
import all Odd35TriangleRoutesWide
import all Odd35TriangleClose11
import all Odd35TriangleShortStandard11
import all Erdos556External.OddAdaptivePathAdvance

namespace Erdos556External.Odd35TriangleAdvanceWide
open SimpleGraph Erdos556.OddWindows PathExtension TwoPathExtension
open Odd35TriangleRoutesWide
set_option autoImplicit false

macro "odd36TriangleShortFactWide%" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `Erdos556External.OddAdaptivePathAdvance
    `Erdos556External.OddAdaptivePathAdvance.short_path_extension))

theorem extend {V : Type} [Fintype V] {m p δ : Nat} (G : SimpleGraph V) (six : Odd35TriangleClose11.SixDetour)
    (lower : 35≤m) (upper : m≤35) (last : p≤2*m-2)
    (stock : m+7≤δ) (density : Fintype.card V+11≤4*δ) (ambient : 4*m-4≤Fintype.card V)
    (minimum : ∀ v,δ≤degree G.Adj v)
    (connected : ∀ D : Set V,D.ncard<routes m → (G.induce Dᶜ).Connected)
    (free : ∀ x y z,G.Adj x y → G.Adj x z → ¬G.Adj y z)
    (P : Path G.Adj (p+1)) (start : 3≤p) : Extends P := by
  by_cases short : p≤6
  · exact odd36TriangleShortFactWide% G minimum (by omega) (by omega) P start
  by_cases seven : p=7
  · subst p
    exact OddPathSeven11.extend G minimum (by omega) density P
  by_cases long : 17≤p
  swap
  · have enough : p+1≤routes m := by have floor:=route_floor m;omega
    exact Odd35TriangleShortStandard11.extend G six (by omega) (by omega) density ambient minimum
      (fun D size=>connected D (size.trans_le enough)) free P (by omega) (by omega)
  by_contra absent
  have estimate : p+6≤4*(δ-routes m) := by change p+6≤4*(δ-21);omega
  rcases components_or_route G lower upper long last minimum estimate connected P absent with
    small | ⟨i,j,far,near,q,Qlong,Q,apart,enter,leave⟩
  · rcases BicycleLengthBound.path_length_cases G minimum P absent small with all | few <;> omega
  apply absent
  apply Odd35TriangleClose11.close_detour G six minimum density (by omega) free Qlong P Q apart _ i j far near enter leave
  intro r rlo rhi R disjoint
  obtain ⟨a,alo,ahi,checked⟩ := lift lower upper stock long last rlo rhi
  unfold Budget at checked
  apply Odd67TriangleFreeLong.extend G minimum P R disjoint free rlo
  refine ⟨a,alo,ahi,by omega,?_⟩
  rcases (show a=4 ∨ a=5 ∨ a=6 by omega) with rfl|rfl|rfl <;> omega

#print axioms extend
end Erdos556External.Odd35TriangleAdvanceWide
