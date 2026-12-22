module
import all TeamC34Bicycle
import all C34CloseDetour

namespace Erdos556External.TeamC34Ordinary

open SimpleGraph Erdos556.OddWindows PathExtension TwoPathExtension
set_option autoImplicit false

def ShortDetours : Prop :=
  ∀ {V : Type} [Fintype V] {s d links p r : Nat} (G : SimpleGraph V),
    (∀ v,d-1≤degree G.Adj v) → 24≤d-1 → Fintype.card V=s-1 → Fintype.card V+5≤4*(d-1) →
    TeamC34CyclicNumbers.OrderPlan s d links → TeamC34Bicycle.Budget s d links →
    (16≤p ∨ Fintype.card V+6≤4*(d-1)) →
    (∀ D : Set V,D.ncard<links-1 → (G.induce Dᶜ).Connected) →
    14≤p → p≤31 → 3≤r → r≤6 →
    ∀ (P : Path G.Adj (p+1)) (R : Path G.Adj (r+1)), (∀ a b,P.vertex a≠R.vertex b) →
    Extends P ∨ OutsideExtension P R

theorem close (weak : ShortDetours) : TeamC34Bicycle.Closer := by
  intro V _ s d links p q span G minimum floor size margin plan budget slack network
    pLong roof qLong P Q apart longer i j gap near enter leave
  apply C34CloseDetour.close_detour G minimum margin (by rcases slack with h|h; exact Or.inl (by omega); exact Or.inr h) floor pLong roof qLong P Q apart
    _ longer i j gap near enter leave
  intro r low high R fresh
  exact weak G minimum floor size margin plan budget slack network pLong roof low high P R fresh

#print axioms close

end Erdos556External.TeamC34Ordinary
