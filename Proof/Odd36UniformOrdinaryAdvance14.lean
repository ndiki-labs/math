module
import all Odd36UniformLongNumbers
import all Odd36CloseDetour14
import all Odd42OrdinaryRoutes
import all Erdos556External.OddAdaptivePathAdvance

namespace Erdos556External.Odd36UniformOrdinaryAdvance14
open SimpleGraph Erdos556.OddWindows PathExtension TwoPathExtension OddLongDetoursCharged
open Odd36UniformLongNumbers
set_option autoImplicit false

theorem extend {V : Type} [Fintype V] {m p δ : Nat} (G : SimpleGraph V) (short : Odd36CloseDetour14.ShortDetours)
    (lower : 36≤m) (upper : m≤36) (last : p≤2*m-2)
    (stock : 44≤δ) (density : Fintype.card V+14≤4*δ) (ambient : 4*m-4≤Fintype.card V)
    (minimum : ∀ v,δ≤degree G.Adj v)
    (connected : ∀ D : Set V,D.ncard<25 → (G.induce Dᶜ).Connected)
    (P : Path G.Adj (p+1)) (long : 17≤p) : Extends P := by
  by_contra absent
  have estimate : p+6≤4*(δ-25) := by omega
  rcases Odd42OrdinaryRoutes.components_or_route G (by omega) minimum estimate connected P absent with
    small | ⟨i,j,far,near,q,Qlong,Q,apart,enter,leave⟩
  · rcases BicycleLengthBound.path_length_cases G minimum P absent small with all | few <;> omega
  apply absent
  apply Odd36CloseDetour14.close_detour G short minimum (by omega) (by omega) (by omega) Qlong P Q apart _ i j far near enter leave
  intro r rlo rhi R disjoint
  obtain ⟨a,alo,ahi,checked⟩ := sectors (δ:=δ) long (by omega) rlo rhi (by omega)
  unfold Budget at checked
  apply OddLongDetoursCharged.extend G minimum P R disjoint rlo
  refine ⟨a,alo,ahi,by omega,?_⟩
  rcases (show a=4 ∨ a=5 ∨ a=6 by omega) with rfl|rfl|rfl <;> omega

#print axioms extend
end Erdos556External.Odd36UniformOrdinaryAdvance14
