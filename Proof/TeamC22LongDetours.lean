module
import all C22LongStart
import all TeamC22Long7Table
import all TeamC22Long8Table
import all TeamC22Long9Table

namespace Erdos556External.TeamC22LongDetours
open SimpleGraph Erdos556.OddWindows PathExtension TwoPathExtension
set_option autoImplicit false
universe u

theorem extend {V : Type u} [Fintype V] {p q δ : Nat} (G : SimpleGraph V)
    (minimum : ∀ x,δ≤degree G.Adj x) (stock : 16≤δ)
    (density : Fintype.card V+4≤4*δ)
    (P : Path G.Adj (p+1)) (Q : Path G.Adj (q+1)) (apart : ∀ i j,P.vertex i≠Q.vertex j)
    (pLo : 19≤p) (pHi : p≤19) (qLo : 7≤q)
    (mode : q=7 ∨ q=8 ∧ Fintype.card V+14≤4*δ ∨ q=9 ∧ Fintype.card V+17≤4*δ) :
    Extends P ∨ OutsideExtension P Q := by
  rcases mode with rfl|⟨rfl,mid⟩|⟨rfl,large⟩
  · exact C22LongStart.extend (minimumP:=19) (surplus:=4) (present:=10141282173668590862233499860994)
      (possible:=10141436919715339448345687752958) G minimum stock density P Q apart pLo pHi
      pLo qLo (by decide) (by decide) (by decide +kernel) (by decide +kernel) TeamC22Long7.coverage
  · exact C22LongStart.extend (minimumP:=19) (surplus:=14) (present:=1329238137067089541494669293780205570)
      (possible:=1329258419940928972173565985155711486) G minimum stock mid P Q apart pLo pHi
      pLo qLo (by decide) (by decide) (by decide +kernel) (by decide +kernel) TeamC22Long8.coverage
  · exact C22LongStart.extend (minimumP:=19) (surplus:=17) (present:=174225901101657560382789293674359104471042)
      (possible:=174228559618497442240733640806329415894014) G minimum stock large P Q apart pLo pHi
      pLo qLo (by decide) (by decide) (by decide +kernel) (by decide +kernel) TeamC22Long9.coverage

#print axioms extend
end Erdos556External.TeamC22LongDetours
