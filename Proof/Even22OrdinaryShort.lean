module
import all Even22PathEight10
import all Even22PathNine10
import all OddPathSeven10
import all Odd29PathSix9
import all Even22CloseDetour10
import all Even22ThreeDetour10
import all Even22FourDetour10
import all Even22FiveDetour10
import all Even22SixDetour10
import all Odd36CloseDetour14
import all OddFourDetour14
import all Odd36FiveDetour
import all Odd36SixDetour
import all OddPathEight11
import all OddPathNine12
import all OddPathTen14
import all OddPathEleven14

namespace Erdos556External.Even22OrdinaryShort

open SimpleGraph Erdos556.OddWindows PathExtension TwoPathExtension
set_option autoImplicit false

def Stock (order δ : Nat) : Prop :=
  order+14≤4*δ ∨ (order+11≤4*δ ∧ 35≤δ) ∨ 37≤δ

private theorem short14 : Odd36CloseDetour14.ShortDetours := by
  intro V _ δ p q G minimum margin stock pLong kind P Q apart
  rcases kind with rfl|rfl|rfl
  · exact OddFourDetour14.extend G minimum margin pLong P Q apart
  · exact Odd36FiveDetour.extend G minimum margin stock pLong P Q apart
  exact Odd36SixDetour.extend G minimum margin stock pLong P Q apart

private theorem short10 : Even22CloseDetour10.ShortDetours := by
  intro V _ δ p q G minimum margin stock pLong roof kind P Q apart
  rcases kind with rfl|rfl|rfl|rfl
  · exact Even22ThreeDetour10.extend G minimum margin stock pLong roof P Q apart
  · exact Even22FourDetour10.extend G minimum margin stock pLong roof P Q apart
  · exact Even22FiveDetour10.extend G minimum margin stock pLong roof P Q apart
  exact Even22SixDetour10.extend G minimum margin stock pLong roof P Q apart

theorem ordinary_advance {V : Type} [Fintype V] {δ p : Nat} (G : SimpleGraph V)
    (minimum : ∀ v,δ≤degree G.Adj v) (degreeFloor : 29≤δ)
    (margin : Fintype.card V+10≤4*δ) (stock : Stock (Fintype.card V) δ)
    (P : Path G.Adj (p+1)) (lower : 6≤p) (upper : p≤9) : Extends P := by
  rcases (show p=6 ∨ p=7 ∨ p=8 ∨ p=9 by omega) with rfl|rfl|rfl|rfl
  · exact Odd29PathSix9.extend G minimum (by omega) (by omega) P
  · exact OddPathSeven10.extend G minimum (by omega) margin P
  · rcases stock with rich|small|large
    · exact OddPathEight11.extend G minimum (by omega) (by omega) P
    · exact Even22PathEight10.extend_stock35 G minimum small.2 margin P
    exact Even22PathEight10.extend G minimum large margin P
  rcases stock with rich|small|large
  · exact OddPathNine12.extend G minimum (by omega) (by omega) P
  · exact Even22PathNine10.extend_stock35 G minimum small.2 margin P
  exact Even22PathNine10.extend G minimum large margin P

theorem ordinaryClose {V : Type} [Fintype V] {δ p q span : Nat} (G : SimpleGraph V)
    (minimum : ∀ v,δ≤degree G.Adj v) (degreeFloor : 29≤δ)
    (margin : Fintype.card V+10≤4*δ) (stock : Stock (Fintype.card V) δ)
    (pLong : 10≤p) (roof : p≤41) (qLong : 3≤q)
    (P : Path G.Adj (p+1)) (Q : Path G.Adj (q+1))
    (apart : ∀ a b,P.vertex a≠Q.vertex b)
    (longer : ∀ r : Nat,7≤r → r+2≤span → ∀ R : Path G.Adj (r+1),
      (∀ a b,P.vertex a≠R.vertex b) → Extends P ∨ OutsideExtension P R)
    (i j : Fin (p+1)) (separated : i.val+8≤j.val) (near : j.val≤ i.val+span)
    (enter : G.Adj (P.vertex i) (Q.vertex ⟨0,by omega⟩))
    (leave : G.Adj (Q.vertex ⟨q,by omega⟩) (P.vertex j)) : Extends P := by
  rcases stock with rich|small|large
  · by_cases short : p<12
    · rcases (show p=10 ∨ p=11 by omega) with rfl|rfl
      · exact OddPathTen14.extend G minimum (by omega) rich P
      exact OddPathEleven14.extend G minimum (by omega) rich P
    exact Odd36CloseDetour14.close_detour G short14 minimum rich (by omega) (by omega) qLong
      P Q apart longer i j separated near enter leave
  · exact Even22CloseDetour10.close_detour G short10 minimum margin small.2 pLong roof qLong
      P Q apart longer i j separated near enter leave
  exact Even22CloseDetour10.close_detour G short10 minimum margin (by omega) pLong roof qLong
    P Q apart longer i j separated near enter leave

#print axioms ordinary_advance
#print axioms ordinaryClose
end Erdos556External.Even22OrdinaryShort
