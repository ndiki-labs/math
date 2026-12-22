module
import all TeamC69Prepared
import all Odd34ThreeDetour12
import all Odd34FourDetour
import all Odd34FiveDetour
import all Odd34TriangleFive10
import all Odd34TriangleSix10

namespace Erdos556External.TeamC69Short

open SimpleGraph Erdos556 Erdos556.OddWindows PathExtension TwoPathExtension
set_option autoImplicit false

def OrdinarySix : Prop :=
  ∀ {V : Type} [Fintype V] {p δ : Nat} (G : SimpleGraph V),
    (∀ x,δ≤degree G.Adj x) → Fintype.card V+12≤4*δ → 42≤δ → 10≤p →
    ∀ (P : Path G.Adj (p+1)) (Q : Path G.Adj 7),
       (∀ i j,P.vertex i≠Q.vertex j) → Extends P ∨ OutsideExtension P Q

private theorem short (six : OrdinarySix) : Odd34CloseDetour12.ShortDetours := by
  intro V _ δ p q G minimum margin stock start last cases P Q apart
  rcases cases with rfl|rfl|rfl
  · exact Odd34FourDetour.extend G minimum margin stock start P Q apart
  · exact Odd34FiveDetour.extend G minimum margin stock start P Q apart
  exact six G minimum margin stock start P Q apart

theorem ramsey_from_ordinary_six (six : OrdinarySix) :
    RamseyProperty 69 273 :=
  TeamC69Prepared.ramsey_from_short_detours (short six)
    Odd34TriangleFive10.extend Odd34TriangleSix10.extend

#check ramsey_from_ordinary_six
#print axioms ramsey_from_ordinary_six
end Erdos556External.TeamC69Short
