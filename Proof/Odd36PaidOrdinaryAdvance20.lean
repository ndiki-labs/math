module
import all Odd36PaidLongNumbers
import all Odd38OrdinaryRoutes24
import all Odd37CloseDetour15
import all Odd37FiveDetour
import all Odd37SixDetour

namespace Erdos556External.Odd36PaidOrdinaryAdvance20
open SimpleGraph Erdos556.OddWindows PathExtension TwoPathExtension OddLongDetoursCharged
open Odd36PaidLongNumbers
set_option autoImplicit false

private theorem short : Odd37CloseDetour15.ShortDetours := by
  intro V _ δ p q G minimum density stock long cases P Q apart
  rcases cases with rfl|rfl
  · exact Odd37FiveDetour.extend G minimum density long P Q apart
  exact Odd37SixDetour.extend G minimum density stock long P Q apart

theorem extend {V : Type} [Fintype V] {m p δ : Nat} (G : SimpleGraph V) (lower : 36≤m) (upper : m≤36) (last : p≤2*m-2)
    (stock : 52≤δ) (density : Fintype.card V+20≤4*δ) (ambient : 4*m-4≤Fintype.card V)
    (minimum : ∀ v,δ≤degree G.Adj v)
    (connected : ∀ D : Set V,D.ncard<24 → (G.induce Dᶜ).Connected)
    (P : Path G.Adj (p+1)) (long : 17≤p) : Extends P := by
  by_contra absent
  have estimate : p+6≤4*(δ-24) := by omega
  rcases Odd38OrdinaryRoutes24.components_or_route (m:=38) G (by decide) (by decide) long (by omega) minimum estimate connected P absent with
    small | ⟨i,j,far,near,q,Qlong,Q,apart,enter,leave⟩
  · rcases BicycleLengthBound.path_length_cases G minimum P absent small with all | few <;> omega
  apply absent
  apply Odd37CloseDetour15.close_detour G short minimum (by omega) (by omega) (by omega) Qlong P Q apart _ i j far near enter leave
  intro r rlo rhi R disjoint
  obtain ⟨a,alo,ahi,checked⟩ := sectors (δ:=δ) long (by omega) rlo rhi (by omega)
  unfold Budget at checked
  apply OddLongDetoursCharged.extend G minimum P R disjoint rlo
  refine ⟨a,alo,ahi,by omega,?_⟩
  rcases (show a=4 ∨ a=5 ∨ a=6 by omega) with rfl|rfl|rfl <;> omega

#print axioms extend
end Erdos556External.Odd36PaidOrdinaryAdvance20
