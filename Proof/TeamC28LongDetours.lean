module
import all C28LongStart
import all TeamC28Long7Table
import all TeamC28Long8Table
import all TeamC28Long9Table

namespace Erdos556External.TeamC28LongDetours
open SimpleGraph Erdos556.OddWindows PathExtension TwoPathExtension
set_option autoImplicit false
universe u

theorem extend {V : Type u} [Fintype V] {p q δ : Nat} (G : SimpleGraph V)
    (minimum : ∀ x,δ≤degree G.Adj x) (stock : 21≤δ)
    (density : Fintype.card V+3≤4*δ)
    (P : Path G.Adj (p+1)) (Q : Path G.Adj (q+1)) (apart : ∀ i j,P.vertex i≠Q.vertex j)
    (pLo : 23≤p) (pHi : p≤25) (qLo : 7≤q) (qHi : q≤p-16) :
    Extends P ∨ OutsideExtension P Q := by
  rcases (show q=7 ∨ q=8 ∨ q=9 by omega) with rfl|rfl|rfl
  · exact C28LongStart.extend (present:=10141282173668590862233499860994) (possible:=10141436919715339448345687752958) G minimum stock density P Q apart pLo pHi qLo qHi
      (by decide +kernel) (by decide +kernel) TeamC28Long7.coverage
  · exact C28LongStart.extend (present:=1329238137067089541494669293780205570) (possible:=1329258419940928972173565985155711486) G minimum stock density P Q apart pLo pHi qLo qHi
      (by decide +kernel) (by decide +kernel) TeamC28Long8.coverage
  exact C28LongStart.extend (present:=174225901101657560382789293674359104471042) (possible:=174228559618497442240733640806329415894014) G minimum stock density P Q apart pLo pHi qLo qHi
    (by decide +kernel) (by decide +kernel) TeamC28Long9.coverage

#print axioms extend
end Erdos556External.TeamC28LongDetours
