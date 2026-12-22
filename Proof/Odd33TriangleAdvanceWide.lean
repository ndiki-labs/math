module
import all Odd33TriangleRoutesWide
import all Odd33TriangleVeryShort9
import all Odd33TriangleFive9
import all Odd33TriangleSix9

namespace Erdos556External.Odd33TriangleAdvanceWide
open SimpleGraph Erdos556.OddWindows PathExtension TwoPathExtension
open Odd33TriangleRoutesWide
set_option autoImplicit false

theorem extend {V : Type} [Fintype V] {m p δ : Nat} (G : SimpleGraph V)
    (lower : 33≤m) (upper : m≤33) (last : p≤2*m-3)
    (stock : m+7≤δ) (density : Fintype.card V+9≤4*δ) (ambient : 4*m-4≤Fintype.card V)
    (minimum : ∀ v,δ≤degree G.Adj v)
    (connected : ∀ D : Set V,D.ncard<routes m → (G.induce Dᶜ).Connected)
    (free : ∀ x y z,G.Adj x y → G.Adj x z → ¬G.Adj y z)
    (P : Path G.Adj (p+1)) (start : 3≤p) : Extends P := by
  by_cases long : 17≤p
  swap
  · exact Odd33TriangleVeryShort9.extend G (by omega) density (by omega) minimum
      (fun D few=>connected D (by simp only [routes]; omega)) free P start (by omega)
  by_contra absent
  have estimate : p+6≤4*(δ-routes m) := by change p+6≤4*(δ-21);omega
  rcases components_or_route G lower upper long last minimum estimate connected P absent with
    small | ⟨i,j,far,near,q,Qlong,Q,apart,enter,leave⟩
  · rcases BicycleLengthBound.path_length_cases G minimum P absent small with all | few <;> omega
  apply absent
  apply Odd33TriangleClose9.close_detour G Odd33TriangleFive9.extend Odd33TriangleSix9.extend
    minimum density (by omega) free Qlong P Q apart _ i j far near enter leave
  intro r rlo rhi R disjoint
  obtain ⟨a,alo,ahi,checked⟩ := lift lower upper stock long last rlo rhi
  unfold Budget at checked
  apply Odd67TriangleFreeLong.extend G minimum P R disjoint free rlo
  refine ⟨a,alo,ahi,by omega,?_⟩
  rcases (show a=4 ∨ a=5 ∨ a=6 by omega) with rfl|rfl|rfl <;> omega

#print axioms extend
end Erdos556External.Odd33TriangleAdvanceWide
