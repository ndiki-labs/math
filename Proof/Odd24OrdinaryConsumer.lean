module
public meta import Lean.PrivateName
import all Odd24OrdinaryModes
import all Odd24CycleMixed
import all Odd24CloseDetour6
import all Odd24OrdinaryFourDetour6
import all Odd24OrdinaryFiveDetour6
import all Odd24OrdinarySixDetour6
import all Odd28FourDetour7
import all Odd28FiveDetour7
import all Odd28SixDetour7
import all Even22OrdinaryShort

namespace Erdos556External.Odd24OrdinaryConsumer
open SimpleGraph Erdos556.OddWindows PathExtension TwoPathExtension Odd24OrdinaryLongNumbers
set_option autoImplicit false
set_option maxHeartbeats 0

macro "c53OrdinaryHistory%" name:ident : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `Even22OrdinaryShort name.getId))

def Strong : Prop :=
  ∀ {V : Type} [Fintype V] {p δ q : Nat} (G : SimpleGraph V),
    (∀ v, δ≤degree G.Adj v) → Fintype.card V+10≤4*δ → 31≤δ → 14≤p → p≤46 → 3≤q → q≤6 →
    ∀ (P : Path G.Adj (p+1)) (Q : Path G.Adj (q+1)), (∀ a b, P.vertex a≠Q.vertex b) →
      Extends P ∨ OutsideExtension P Q

def WeakThree : Prop :=
  ∀ {V : Type} [Fintype V] {p δ surplus links : Nat} (G : SimpleGraph V),
    (∀ v, δ≤degree G.Adj v) → Fintype.card V+surplus≤4*δ →
    6≤surplus → 37≤δ → 30≤links+surplus → 14≤p → p≤46 →
    (∀ D : Set V, D.ncard<links → (G.induce Dᶜ).Connected) →
    ∀ (P : Path G.Adj (p+1)) (Q : Path G.Adj 4), (∀ a b, P.vertex a≠Q.vertex b) →
      Extends P ∨ OutsideExtension P Q

theorem close (strong : Strong) (weakThree : WeakThree)
    {V : Type} [Fintype V] {p q δ span : Nat} (G : SimpleGraph V) (m : Mode)
    (degreeEnough : stock m-1≤δ) (dense : Fintype.card V+(margin m-3)≤4*δ)
    (minimum : ∀ v,δ≤degree G.Adj v)
    (connected : ∀ D : Set V,D.ncard<links m-1 → (G.induce Dᶜ).Connected)
    (pLong : 14≤p) (roof : p≤46) (qLong : 3≤q)
    (P : Path G.Adj (p+1)) (Q : Path G.Adj (q+1)) (apart : ∀ a b,P.vertex a≠Q.vertex b)
    (longer : ∀ r : Nat,7≤r → r+2≤span → ∀ R : Path G.Adj (r+1),
      (∀ a b,P.vertex a≠R.vertex b) → Extends P ∨ OutsideExtension P R)
    (i j : Fin (p+1)) (gap : i.val+8≤ j.val) (near : j.val≤ i.val+span)
    (enter : G.Adj (P.vertex i) (Q.vertex 0)) (leave : G.Adj (Q.vertex (Fin.last q)) (P.vertex j)) :
    Extends P := by
  have floor : 31≤δ := by cases m <;> simp only [stock] at degreeEnough <;> omega
  have raw : 9≤margin m := by cases m <;> decide
  by_cases rich : 17≤margin m
  · exact Odd36CloseDetour14.close_detour G
      (c53OrdinaryHistory% Erdos556External.Even22OrdinaryShort.short14) minimum
      (by omega) (by omega) (by omega) qLong P Q apart longer i j gap near enter leave
  apply Odd24CloseDetour6.close_detour G minimum (by omega) floor (by omega) (by omega) qLong
    P Q apart _ longer i j gap near enter leave
  intro r lower upper R fresh
  by_cases middle : 13≤margin m
  · have stock31 : 31≤δ := by
      cases m <;> simp only [margin,stock] at rich middle degreeEnough <;> omega
    exact strong G minimum (by omega) stock31 pLong roof lower upper P R fresh
  have stock37 : 37≤δ := by
    cases m <;> simp only [margin,stock] at middle degreeEnough <;> omega
  by_cases first : r=3
  · subst r
    have payment : 30≤(links m-1)+(margin m-3) := by
      cases m <;> simp only [links,margin] at middle ⊢ <;> omega
    exact weakThree G minimum dense (by omega) stock37 payment pLong roof connected P R fresh
  rcases (show r=4 ∨ r=5 ∨ r=6 by omega) with rfl|rfl|rfl
  all_goals
    by_cases seven : 10≤margin m
    · first
      | exact Odd28FourDetour7.extend G minimum (by omega) (by omega) pLong (by omega) P R fresh
      | exact Odd28FiveDetour7.extend G minimum (by omega) (by omega) pLong (by omega) P R fresh
      | exact Odd28SixDetour7.extend G minimum (by omega) (by omega) pLong (by omega) P R fresh
    have stock40 : 40≤δ := by
      cases m <;> simp only [margin,stock] at seven degreeEnough <;> omega
    first
    | exact Odd24OrdinaryFourDetour6.extend G minimum (by omega) stock40 pLong roof P R fresh
    | exact Odd24OrdinaryFiveDetour6.extend G minimum (by omega) stock40 pLong roof P R fresh
    | exact Odd24OrdinarySixDetour6.extend G minimum (by omega) stock40 pLong roof P R fresh

theorem ordinary (strong : Strong) (weakThree : WeakThree)
    (recruit : Odd26LongDetoursBlock.SparseRecruitment.{0}) : Odd24CycleMixed.Ordinary := by
  intro V _ G s order low minimum connected p P pLo pHi
  apply Odd24OrdinaryModes.long recruit _ G s order low minimum connected P pLo pHi
  intro W _ a b δ span H mode stockEnough density minDeg conn aLow aHigh bLow
  exact close strong weakThree H mode stockEnough density minDeg conn (by omega) aHigh bLow

#print axioms close
#print axioms ordinary
end Erdos556External.Odd24OrdinaryConsumer
