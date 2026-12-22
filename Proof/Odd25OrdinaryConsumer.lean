module
public meta import Lean.PrivateName
import all Odd25OrdinaryModes
import all Odd25OrdinaryRaccord
import all Odd26CloseDetour6
import all Odd25OrdinaryFourDetour6
import all Odd25OrdinaryFiveDetour6
import all Odd25OrdinarySixDetour6
import all Odd28FourDetour7
import all Odd28FiveDetour7
import all Odd28SixDetour7
import all Even22OrdinaryShort

namespace Erdos556External.Odd25OrdinaryConsumer
open SimpleGraph Erdos556.OddWindows PathExtension TwoPathExtension Odd25OrdinaryLongNumbers
set_option autoImplicit false

macro "c53OrdinaryHistory%" name:ident : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `Even22OrdinaryShort name.getId))

def Strong : Prop :=
  ∀ {V : Type} [Fintype V] {p δ q : Nat} (G : SimpleGraph V),
    (∀ v, δ≤degree G.Adj v) → Fintype.card V+11≤4*δ → 32≤δ → 14≤p → p≤48 → 3≤q → q≤6 →
    ∀ (P : Path G.Adj (p+1)) (Q : Path G.Adj (q+1)), (∀ a b, P.vertex a≠Q.vertex b) →
      Extends P ∨ OutsideExtension P Q

def WeakThree : Prop :=
  ∀ {V : Type} [Fintype V] {p δ surplus links : Nat} (G : SimpleGraph V),
    (∀ v, δ≤degree G.Adj v) → Fintype.card V+surplus≤4*δ →
    6≤surplus → 38≤δ → 30≤links+surplus → 14≤p → p≤48 →
    (∀ D : Set V, D.ncard<links → (G.induce Dᶜ).Connected) →
    ∀ (P : Path G.Adj (p+1)) (Q : Path G.Adj 4), (∀ a b, P.vertex a≠Q.vertex b) →
      Extends P ∨ OutsideExtension P Q

theorem close (strong : Strong) (weakThree : WeakThree)
    {V : Type} [Fintype V] {p q δ span : Nat} (G : SimpleGraph V) (m : Mode)
    (degreeEnough : stock m-1≤δ) (dense : Fintype.card V+(margin m-3)≤4*δ)
    (minimum : ∀ v,δ≤degree G.Adj v)
    (connected : ∀ D : Set V,D.ncard<links m-1 → (G.induce Dᶜ).Connected)
    (pLong : 14≤p) (roof : p≤48) (qLong : 3≤q)
    (P : Path G.Adj (p+1)) (Q : Path G.Adj (q+1)) (apart : ∀ a b,P.vertex a≠Q.vertex b)
    (longer : ∀ r : Nat,7≤r → r+2≤span → ∀ R : Path G.Adj (r+1),
      (∀ a b,P.vertex a≠R.vertex b) → Extends P ∨ OutsideExtension P R)
    (i j : Fin (p+1)) (gap : i.val+8≤ j.val) (near : j.val≤ i.val+span)
    (enter : G.Adj (P.vertex i) (Q.vertex 0)) (leave : G.Adj (Q.vertex (Fin.last q)) (P.vertex j)) :
    Extends P := by
  have floor : 32≤δ := by cases m <;> simp only [stock] at degreeEnough <;> omega
  have raw : 9≤margin m := by cases m <;> decide
  by_cases rich : 17≤margin m
  · exact Odd36CloseDetour14.close_detour G
      (c53OrdinaryHistory% Erdos556External.Even22OrdinaryShort.short14) minimum
      (by omega) (by omega) (by omega) qLong P Q apart longer i j gap near enter leave
  apply Odd26CloseDetour6.close_detour G minimum (by omega) floor (by omega) (by omega) qLong
    P Q apart _ longer i j gap near enter leave
  intro r lower upper R fresh
  by_cases middle : 14≤margin m
  · have stock32 : 32≤δ := by
      cases m <;> simp only [margin,stock] at rich middle degreeEnough <;> omega
    exact strong G minimum (by omega) stock32 pLong roof lower upper P R fresh
  have stock38 : 38≤δ := by
    cases m <;> simp only [margin,stock] at middle degreeEnough <;> omega
  by_cases first : r=3
  · subst r
    have payment : 30≤(links m-1)+(margin m-3) := by cases m <;> decide
    exact weakThree G minimum dense (by omega) stock38 payment pLong roof connected P R fresh
  rcases (show r=4 ∨ r=5 ∨ r=6 by omega) with rfl|rfl|rfl
  all_goals
    by_cases seven : 10≤margin m
    · first
      | exact Odd28FourDetour7.extend G minimum (by omega) (by omega) pLong (by omega) P R fresh
      | exact Odd28FiveDetour7.extend G minimum (by omega) (by omega) pLong (by omega) P R fresh
      | exact Odd28SixDetour7.extend G minimum (by omega) (by omega) pLong (by omega) P R fresh
    have stock41 : 41≤δ := by
      cases m <;> simp only [margin,stock] at seven degreeEnough <;> omega
    first
    | exact Odd25OrdinaryFourDetour6.extend G minimum (by omega) stock41 pLong roof P R fresh
    | exact Odd25OrdinaryFiveDetour6.extend G minimum (by omega) stock41 pLong roof P R fresh
    | exact Odd25OrdinarySixDetour6.extend G minimum (by omega) stock41 pLong roof P R fresh

theorem middle (strong : Strong) (weakThree : WeakThree) : Odd25OrdinaryRaccord.MiddleCloser := by
  intro V _ p q G s order low minimum connected pLo pHi qLo P Q fresh i j gap near enter leave
  let m := Odd25OrdinaryModes.mode s.val
  let d := Odd25Ramp.minimumDegree 25 s.val
  have row := Odd25OrdinaryModes.valid s low
  change stock m≤d ∧ s.val+margin m≤4*d ∧ links m=Odd25LateRows.links s.val at row
  obtain ⟨degreeEnough,dense,linkEq⟩ := row
  have raw : 9≤margin m := by cases m <;> decide
  exact close strong weakThree (span:=8) G m (by omega) (by omega) minimum
    (fun D few=>connected D (by rw [←linkEq];exact few)) pLo (by omega) qLo P Q fresh
    (fun r lo hi R disjoint=>by omega) i j gap near enter leave

theorem long (strong : Strong) (weakThree : WeakThree)
    (recruit : Odd26LongDetoursBlock.SparseRecruitment.{0}) : Odd25OrdinaryRaccord.Long := by
  intro V _ G s order low minimum connected p P pLo pHi
  apply Odd25OrdinaryModes.long recruit _ G s order low minimum connected P pLo pHi
  intro W _ a b δ span H mode stockEnough density minDeg conn aLow aHigh bLow
  exact close strong weakThree H mode stockEnough density minDeg conn (by omega) aHigh bLow

theorem ordinary (strong : Strong) (weakThree : WeakThree)
    (recruit : Odd26LongDetoursBlock.SparseRecruitment.{0}) : Odd25CycleMixed.Ordinary :=
  Odd25OrdinaryRaccord.ordinary (middle strong weakThree) (long strong weakThree recruit)

#print axioms close
#print axioms ordinary
end Erdos556External.Odd25OrdinaryConsumer
