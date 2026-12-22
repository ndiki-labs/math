module
public meta import Lean.PrivateName
import all TeamC36Bicycle
import all C36CloseDetour
import all Even22OrdinaryShort

namespace Erdos556External.TeamC36Ordinary

open SimpleGraph Erdos556.OddWindows PathExtension TwoPathExtension
set_option autoImplicit false

macro "historicalShort14%" name:ident : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `Even22OrdinaryShort name.getId))

def WeakDetours : Prop :=
  ∀ {V : Type} [Fintype V] {s d links p r : Nat} (G : SimpleGraph V),
    (∀ v,d-1≤degree G.Adj v) → 26≤d-1 → Fintype.card V=s-1 → Fintype.card V+5≤4*(d-1) →
    TeamC36CyclicNumbers.OrderPlan s d links → TeamC36Bicycle.Budget s d links → 4*d<s+17 →
    (19≤p ∨ Fintype.card V+6≤4*(d-1)) →
    (∀ D : Set V,D.ncard<links-1 → (G.induce Dᶜ).Connected) →
    14≤p → p≤33 → 3≤r → r≤6 →
    ∀ (P : Path G.Adj (p+1)) (R : Path G.Adj (r+1)), (∀ a b,P.vertex a≠R.vertex b) →
    Extends P ∨ OutsideExtension P R

theorem close (weak : WeakDetours) : TeamC36Bicycle.Closer := by
  intro V _ s d links p q span G minimum floor size margin plan budget slack network
    pLong roof qLong P Q apart longer i j gap near enter leave
  by_cases rich : s+17≤4*d
  · exact Odd36CloseDetour14.close_detour G
      (historicalShort14% Erdos556External.Even22OrdinaryShort.short14) minimum (by omega)
      (by omega) (by omega) qLong P Q apart longer i j gap near enter leave
  have weakRow : 4*d<s+17 := by omega
  have stock := budget.1 weakRow
  apply C36CloseDetour.close_detour G minimum margin (by rcases slack with h|h; exact Or.inl (by omega); exact Or.inr h) stock pLong roof qLong P Q apart
    _ longer i j gap near enter leave
  intro r low high R fresh
  exact weak G minimum stock size margin plan budget weakRow slack network pLong roof low high P R fresh

#print axioms close

end Erdos556External.TeamC36Ordinary
