module
import all Odd35ExteriorArrivals
import all Odd34UniformLongNumbers
import all Odd34CloseDetour12
import all Odd42OrdinaryRoutes
import all Erdos556External.OddAdaptivePathAdvance

namespace Erdos556External.Odd34UniformOrdinaryAdvance12
open SimpleGraph Erdos556.OddWindows PathExtension TwoPathExtension OddLongDetoursCharged
open Odd34UniformLongNumbers
set_option autoImplicit false

theorem extend {V : Type} [Fintype V] {m p δ : Nat} (G : SimpleGraph V) (short : Odd34CloseDetour12.ShortDetours)
    (lower : 34≤m) (upper : m≤34) (last : p≤2*m-2)
    (stock : 42≤δ) (density : Fintype.card V+12≤4*δ) (ambient : 4*m-4≤Fintype.card V)
    (minimum : ∀ v,δ≤degree G.Adj v)
    (connected : ∀ D : Set V,D.ncard<25 → (G.induce Dᶜ).Connected)
    (P : Path G.Adj (p+1)) (long : 17≤p) : Extends P := by
  by_contra absent
  have found :
      (∀ v : Outside P, Nat.card {w : Outside P // (GraphPathComponents.outsideGraph G P).Reachable v w}≤2) ∨
      ∃ i j : Fin (p+1), (i.val + 8 ≤ j.val) ∧ (j.val ≤ i.val + Odd42OrdinaryRoutes.width p) ∧
        ∃ q : Nat,3≤q ∧ ∃ Q : Path G.Adj (q+1),(∀ a b,P.vertex a≠Q.vertex b) ∧
          G.Adj (P.vertex i) (Q.vertex ⟨0,by omega⟩) ∧
          G.Adj (Q.vertex ⟨q,by omega⟩) (P.vertex j) := by
    by_cases shortPath : p≤62
    · exact Odd42OrdinaryRoutes.components_or_route G (by omega) minimum (by omega) connected P absent
    have estimate : p+6≤4*(δ-24) := by omega
    rcases EvenExteriorBlock.recruit (threshold:=25) G minimum (by decide) P estimate absent with ⟨⟨block⟩⟩ | small
    · have ready : 8≤Odd42OrdinaryRoutes.width p ∧ EvenDepartureSpan.Enough p (Odd42OrdinaryRoutes.width p) 25 := by
        rcases (show p=63 ∨ p=64 ∨ p=65 ∨ p=66 by omega) with rfl|rfl|rfl|rfl <;> decide +kernel
      exact Or.inr (Odd35ExteriorArrivals.route_from_block G connected P block
        (by decide) (by decide) (by omega) block.large ready.1 ready.2)
    exact Or.inl small
  rcases found with small | ⟨i,j,far,near,q,Qlong,Q,apart,enter,leave⟩
  · rcases BicycleLengthBound.path_length_cases G minimum P absent small with all | few <;> omega
  apply absent
  apply Odd34CloseDetour12.close_detour G short minimum (by omega) (by omega) (by omega) (by omega) Qlong P Q apart _ i j far near enter leave
  intro r rlo rhi R disjoint
  obtain ⟨a,alo,ahi,checked⟩ := sectors (δ:=δ) long (by omega) rlo rhi (by omega)
  unfold Budget at checked
  apply OddLongDetoursCharged.extend G minimum P R disjoint rlo
  refine ⟨a,alo,ahi,by omega,?_⟩
  rcases (show a=4 ∨ a=5 ∨ a=6 by omega) with rfl|rfl|rfl <;> omega

#print axioms extend
end Erdos556External.Odd34UniformOrdinaryAdvance12
