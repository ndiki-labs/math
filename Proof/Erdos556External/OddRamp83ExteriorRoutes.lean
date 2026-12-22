module
import all Erdos556External.EvenAdaptiveBicycle

/-! Christian Hissibini, private. The three, four and five sectors use up to
25, 33 and 41 disjoint routes after the seed has been removed. For shorter
standard paths every position can be used, with a separation of eight. -/
namespace Erdos556External.OddRamp83ExteriorRoutes

open SimpleGraph Erdos556.OddWindows PathExtension TwoPathExtension
open EvenDepartureSpan
set_option autoImplicit false
universe u

def threshold (p sectors : Nat) : Nat := min (8*sectors+2) (p+2)

def width (p sectors : Nat) : Nat := max 8 (p/sectors)

theorem enough_departures {p sectors : Nat} (choice : sectors=3 ∨ sectors=4 ∨ sectors=5)
    (start : 17≤p) :
    8≤width p sectors ∧ Enough p (width p sectors) (threshold p sectors-1) := by
  refine ⟨Nat.le_max_left _ _,?_⟩
  rcases choice with rfl | rfl | rfl
  · by_cases short : p<24
    · have count : threshold p 3-1=p+1 := by unfold threshold;omega
      have span : width p 3=8 := by unfold width;omega
      rw [count,span,Enough,ite_eq_left (by decide : 8<14)]
      unfold shortCapacity
      omega
    have count : threshold p 3-1=25 := by unfold threshold;omega
    have span : width p 3=p/3 := by unfold width;omega
    rw [count,span,Enough]
    unfold shortCapacity
    split_ifs <;> omega
  · by_cases short : p<32
    · have count : threshold p 4-1=p+1 := by unfold threshold;omega
      have span : width p 4=8 := by unfold width;omega
      rw [count,span,Enough,ite_eq_left (by decide : 8<14)]
      unfold shortCapacity
      omega
    have count : threshold p 4-1=33 := by unfold threshold;omega
    have span : width p 4=p/4 := by unfold width;omega
    rw [count,span,Enough]
    unfold shortCapacity
    split_ifs <;> omega
  by_cases short : p<40
  · have count : threshold p 5-1=p+1 := by unfold threshold;omega
    have span : width p 5=8 := by unfold width;omega
    rw [count,span,Enough,ite_eq_left (by decide : 8<14)]
    unfold shortCapacity
    omega
  have count : threshold p 5-1=41 := by unfold threshold;omega
  have span : width p 5=p/5 := by unfold width;omega
  rw [count,span,Enough]
  unfold shortCapacity
  split_ifs <;> omega

theorem components_or_route {V : Type u} [Fintype V] {p δ sectors : Nat} (G : SimpleGraph V)
    (choice : sectors=3 ∨ sectors=4 ∨ sectors=5) (start : 17≤p)
    (minimum : ∀ v,δ≤degree G.Adj v)
    (margin : p+6≤4*(δ-(8*sectors+1)))
    (connected : ∀ D : Set V,D.ncard<8*sectors+1 → (G.induce Dᶜ).Connected)
    (P : Path G.Adj (p+1)) (absent : ¬Extends P) :
    (∀ v : Outside P, Nat.card {w : Outside P //
      (GraphPathComponents.outsideGraph G P).Reachable v w}≤2) ∨
    ∃ i j : Fin (p+1), i.val+8≤j.val ∧ j.val≤ i.val+width p sectors ∧
      ∃ q : Nat,3≤q ∧ ∃ Q : Path G.Adj (q+1),
        (∀ a b,P.vertex a≠Q.vertex b) ∧
        G.Adj (P.vertex i) (Q.vertex ⟨0,by omega⟩) ∧
        G.Adj (Q.vertex ⟨q,by omega⟩) (P.vertex j) := by
  have count : threshold p sectors-1≤8*sectors+1 := by unfold threshold;omega
  have enoughThreshold : 7≤threshold p sectors := by unfold threshold;rcases choice with rfl | rfl | rfl <;> omega
  have estimate : p+6≤4*(δ-(threshold p sectors-1)) :=
    margin.trans (Nat.mul_le_mul_left _ (Nat.sub_le_sub_left count _))
  rcases EvenExteriorBlock.recruit (threshold := threshold p sectors) G minimum
    (by omega) P estimate absent with ⟨⟨block⟩⟩ | small
  · have ⟨wide,enough⟩ := enough_departures choice start
    exact Or.inr (EvenAdaptiveExteriorRoutes.route_from_block G
      (fun D few=>connected D (few.trans_le count)) P block enoughThreshold
      (Nat.min_le_right _ _) wide enough)
  exact Or.inl small

#print axioms enough_departures
#print axioms components_or_route

end Erdos556External.OddRamp83ExteriorRoutes
