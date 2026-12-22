module
import all C46StockCloseDetour13
import all C46StockFourDetour
import all C46StockFiveDetour
import all C46StockSixDetour
import all OddPathNine12

namespace Erdos556External.C46StockOrdinary13

open SimpleGraph Erdos556.OddWindows PathExtension TwoPathExtension Even47Bicycle
set_option autoImplicit false

theorem short_detours : C46StockCloseDetour13.ShortDetours := by
  intro V _ δ p q G minimum margin stock long roof kind P Q apart
  rcases kind with rfl|rfl|rfl
  · exact C46StockFourDetour.extend G minimum margin stock P Q apart
  · exact C46StockFiveDetour.extend G minimum margin stock long P Q apart
  exact C46StockSixDetour.extend G minimum margin stock long roof P Q apart

theorem close_detour {V : Type} [Fintype V] {δ p q span : Nat} (G : SimpleGraph V)
    (minimum : ∀ v,δ≤degree G.Adj v) (margin : Fintype.card V+13≤4*δ)
    (stock : 38≤δ) (pLong : 9≤p) (roof : p≤43) (qLong : 3≤q)
    (P : Path G.Adj (p+1)) (Q : Path G.Adj (q+1))
    (apart : ∀ a b,P.vertex a≠Q.vertex b)
    (longer : ∀ r : Nat,7≤r → r+2≤span → ∀ R : Path G.Adj (r+1),
      (∀ a b,P.vertex a≠R.vertex b) → Extends P ∨ OutsideExtension P R)
    (i j : Fin (p+1)) (separated : i.val+8≤j.val) (near : j.val ≤ i.val+span)
    (enter : G.Adj (P.vertex i) (Q.vertex ⟨0,by omega⟩))
    (leave : G.Adj (Q.vertex ⟨q,by omega⟩) (P.vertex j)) : Extends P := by
  by_cases short : p=9
  · subst p
    exact OddPathNine12.extend G minimum (by omega) (by omega) P
  exact C46StockCloseDetour13.close_detour G short_detours minimum margin stock (by omega) roof
    qLong P Q apart longer i j separated near enter leave

#print axioms close_detour
end Erdos556External.C46StockOrdinary13
