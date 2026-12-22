module
import all TeamC71Assembly
import all Odd35AdvanceBundle
import all Odd35FiveDetour
import all Odd35SixDetour

namespace Erdos556External.TeamC71Prepared

open SimpleGraph Erdos556 Erdos556.OddWindows PathExtension TwoPathExtension
set_option autoImplicit false

def FourDetour : Prop :=
  ∀ {V : Type} [Fintype V] {p δ : Nat} (G : SimpleGraph V),
    (∀ v,δ≤degree G.Adj v) → Fintype.card V+13≤4*δ → 43≤δ →
    ∀ (P : Path G.Adj (p+1)) (Q : Path G.Adj 5),
      (∀ a b,P.vertex a≠Q.vertex b) → Extends P ∨ OutsideExtension P Q

private theorem short (four : FourDetour) : Odd35CloseDetour13.ShortDetours := by
  intro V _ δ p q G minimum density stock long roof cases P Q apart
  rcases cases with rfl|rfl|rfl
  · exact four G minimum density stock P Q apart
  · exact Odd35FiveDetour.extend G minimum density stock long P Q apart
  exact Odd35SixDetour.extend G minimum density stock long roof P Q apart

theorem ramsey_from_short_detours (four : FourDetour) (six : Odd35TriangleClose11.SixDetour) :
    RamseyProperty 71 281 :=
  TeamC71Assembly.ramsey (Odd35AdvanceBundle.build (short four) six)

#check @ramsey_from_short_detours
#print axioms ramsey_from_short_detours
end Erdos556External.TeamC71Prepared
