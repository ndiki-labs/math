module
import all TeamC36Conditional
import all C36FourDetour

namespace Erdos556External.TeamC36AfterFour

open SimpleGraph Erdos556 Erdos556.OddWindows PathExtension TwoPathExtension
set_option autoImplicit false

def RemainingDetours : Prop :=
  ∀ {V : Type} [Fintype V] {s d links p r : Nat} (G : SimpleGraph V),
    (∀ v,d-1≤degree G.Adj v) → 26≤d-1 → Fintype.card V=s-1 → Fintype.card V+5≤4*(d-1) →
    TeamC36CyclicNumbers.OrderPlan s d links → TeamC36Bicycle.Budget s d links → 4*d<s+17 →
    (19≤p ∨ Fintype.card V+6≤4*(d-1)) →
    (∀ D : Set V,D.ncard<links-1 → (G.induce Dᶜ).Connected) →
    14≤p → p≤33 → (r=3 ∨ r=5 ∨ r=6) →
    ∀ (P : Path G.Adj (p+1)) (R : Path G.Adj (r+1)), (∀ a b,P.vertex a≠R.vertex b) →
    Extends P ∨ OutsideExtension P R

theorem close (other : RemainingDetours) : TeamC36Ordinary.WeakDetours := by
  intro V _ s d links p r G minimum stock size margin plan budget weak slack network
    long roof low high P R fresh
  by_cases four : r=4
  · subst r
    let surplus := 4*(d-1)-Fintype.card V
    have dense : Fintype.card V+surplus≤4*(d-1) := by dsimp [surplus];omega
    have floor : 5≤surplus := by dsimp [surplus];omega
    have credit : 34≤(d-1)+surplus := by simpa only [surplus,size] using budget.2.1
    exact C36FourDetour.extend G minimum dense floor credit stock long roof
      (slack.imp (by omega) id) P R fresh
  exact other G minimum stock size margin plan budget weak slack network long roof (by omega) P R fresh

theorem ramsey_from_three_five_six (other : RemainingDetours) : RamseyProperty 36 141 :=
  TeamC36Conditional.ramsey_from_weak_detours (close other)

#print axioms ramsey_from_three_five_six

end Erdos556External.TeamC36AfterFour
