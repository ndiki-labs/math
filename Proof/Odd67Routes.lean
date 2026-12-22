module
import all Erdos556External.EvenAdaptiveBicycle

/-! Christian Hissibini, private. The three, four and five sectors use up to
25, 33 and 41 disjoint routes after the seed has been removed. For shorter
standard paths every position can be used, with a separation of eight. -/
namespace Erdos556External.Odd67Routes

open SimpleGraph Erdos556.OddWindows PathExtension TwoPathExtension
open EvenDepartureSpan
set_option autoImplicit false
universe u

def threshold (p : Nat) : Nat := min 26 (p+2)

def width (p : Nat) : Nat := if p<48 then 8 else max 14 ((p-24)/3+1)

theorem enough_departures {p : Nat} (start : 13≤p) : 8≤width p ∧ Enough p (width p) (threshold p-1) := by
  unfold width
  split_ifs with short
  · refine ⟨by decide,?_⟩
    rw [Enough,ite_eq_left (by decide : 8<14)]
    by_cases tiny : p<24
    · have count : threshold p-1=p+1 := by unfold threshold;omega
      rw [count]
      unfold shortCapacity
      omega
    have count : threshold p-1=25 := by unfold threshold;omega
    rw [count]
    unfold shortCapacity
    omega
  refine ⟨by omega,?_⟩
  have available : threshold p-1=25 := by unfold threshold;omega
  rw [available,Enough,ite_eq_right (by omega)]
  omega

theorem components_or_route {V : Type u} [Fintype V] {p δ : Nat} (G : SimpleGraph V)
    (start : 13≤p)
    (minimum : ∀ v,δ≤degree G.Adj v)
    (margin : p+6≤4*(δ-(25)))
    (connected : ∀ D : Set V,D.ncard<25 → (G.induce Dᶜ).Connected)
    (P : Path G.Adj (p+1)) (absent : ¬Extends P) :
    (∀ v : Outside P, Nat.card {w : Outside P //
      (GraphPathComponents.outsideGraph G P).Reachable v w}≤2) ∨
    ∃ i j : Fin (p+1), i.val+8≤j.val ∧ j.val≤ i.val+width p ∧
      ∃ q : Nat,3≤q ∧ ∃ Q : Path G.Adj (q+1),
        (∀ a b,P.vertex a≠Q.vertex b) ∧
        G.Adj (P.vertex i) (Q.vertex ⟨0,by omega⟩) ∧
        G.Adj (Q.vertex ⟨q,by omega⟩) (P.vertex j) := by
  have count : threshold p-1≤25 := by unfold threshold;omega
  have enoughThreshold : 7≤threshold p := by unfold threshold;omega
  have estimate : p+6≤4*(δ-(threshold p-1)) :=
    margin.trans (Nat.mul_le_mul_left _ (Nat.sub_le_sub_left count _))
  rcases EvenExteriorBlock.recruit (threshold := threshold p) G minimum
    (by omega) P estimate absent with ⟨⟨block⟩⟩ | small
  · have ⟨wide,enough⟩ := enough_departures start
    exact Or.inr (EvenAdaptiveExteriorRoutes.route_from_block G
      (fun D few=>connected D (few.trans_le count)) P block enoughThreshold
      (Nat.min_le_right _ _) wide enough)
  exact Or.inl small

#print axioms enough_departures
#print axioms components_or_route

end Erdos556External.Odd67Routes
