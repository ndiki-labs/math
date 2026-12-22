module
import all TeamC34Conditional
import all C34ThreeDetour
import all C34FourDetour
import all C34FiveDetour

namespace Erdos556External.TeamC34AfterFive
open SimpleGraph Erdos556 Erdos556.OddWindows PathExtension TwoPathExtension
set_option autoImplicit false

def LastDetour : Prop :=
  ∀ {V : Type} [Fintype V] {p δ surplus : Nat} (G : SimpleGraph V),
    (∀ x,δ≤degree G.Adj x) → Fintype.card V+surplus≤4*δ →
    5≤surplus → 24≤δ → 30≤δ+surplus → 14≤p → p≤31 →
    (16≤p ∨ Fintype.card V+6≤4*δ) →
    ∀ (P : Path G.Adj (p+1)) (Q : Path G.Adj 7), (∀ a b,P.vertex a≠Q.vertex b) →
    Extends P ∨ OutsideExtension P Q

private theorem close (six : LastDetour) : TeamC34Ordinary.ShortDetours := by
  intro V _ s d links p r G minimum stock size margin plan budget slack network long roof low high P Q apart
  let surplus := 4*(d-1)-Fintype.card V
  have dense : Fintype.card V+surplus≤4*(d-1) := by dsimp [surplus];omega
  have floor : 5≤surplus := by dsimp [surplus];omega
  have credit : 30≤(d-1)+surplus := by simpa only [surplus,size] using budget.2.1
  have payment : 22≤(links-1)+surplus := by simpa only [surplus,size] using budget.2.2.1
  have wide : 16≤p ∨ 6≤surplus := by dsimp [surplus];omega
  rcases (show r=3 ∨ r=4 ∨ r=5 ∨ r=6 by omega) with rfl|rfl|rfl|rfl
  · exact C34ThreeDetour.extend G minimum dense floor credit wide payment long roof network P Q apart
  · exact C34FourDetour.extend G minimum dense floor credit stock long roof slack P Q apart
  · exact C34FiveDetour.extend G minimum dense floor stock credit long roof slack P Q apart
  exact six G minimum dense floor stock credit long roof slack P Q apart

theorem ramsey_from_six (six : LastDetour) : RamseyProperty 34 133 :=
  TeamC34Conditional.ramsey_from_weak_detours (close six)

#print axioms ramsey_from_six
end Erdos556External.TeamC34AfterFive
