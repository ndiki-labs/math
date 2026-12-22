module
import all TeamC36AfterFive
import all C36ThreeDetour

namespace Erdos556External.TeamC36AfterThree
open SimpleGraph Erdos556 Erdos556.OddWindows PathExtension TwoPathExtension
set_option autoImplicit false

def RemainingDetour : Prop :=
  ∀ {V : Type} [Fintype V] {s d links p : Nat} (G : SimpleGraph V),
    (∀ v,d-1≤degree G.Adj v) → 26≤d-1 → Fintype.card V=s-1 → Fintype.card V+5≤4*(d-1) →
    TeamC36CyclicNumbers.OrderPlan s d links → TeamC36Bicycle.Budget s d links → 4*d<s+17 →
    (19≤p ∨ Fintype.card V+6≤4*(d-1)) →
    (∀ D : Set V,D.ncard<links-1 → (G.induce Dᶜ).Connected) →
    14≤p → p≤33 →
    ∀ (P : Path G.Adj (p+1)) (Q : Path G.Adj 7), (∀ a b,P.vertex a≠Q.vertex b) →
    Extends P ∨ OutsideExtension P Q

theorem close (six : RemainingDetour) : TeamC36AfterFive.RemainingDetours := by
  intro V _ s d links p r G minimum stock size margin plan budget weak slack network
    long roof length P Q apart
  rcases length with rfl | rfl
  · let surplus := 4*(d-1)-Fintype.card V
    have dense : Fintype.card V+surplus≤4*(d-1) := by dsimp [surplus];omega
    have floor : 5≤surplus := by dsimp [surplus];omega
    have credit : 34≤(d-1)+surplus := by simpa only [surplus,size] using budget.2.1
    have payment : 25≤(links-1)+surplus := by simpa only [surplus,size] using budget.2.2.1
    have wide : 16≤p ∨ 6≤surplus := by dsimp [surplus];omega
    exact C36ThreeDetour.extend G minimum dense floor stock credit wide payment long roof network P Q apart
  exact six G minimum stock size margin plan budget weak slack network long roof P Q apart

theorem ramsey_from_six (six : RemainingDetour) : RamseyProperty 36 141 :=
  TeamC36AfterFive.ramsey_from_three_and_six (close six)

#print axioms ramsey_from_six
end Erdos556External.TeamC36AfterThree
