module
public meta import Lean.PrivateName
import all Odd27OrdinaryModes
import all Odd27OrdinaryRaccord
import all Odd27CloseDetour13
import all Odd27OrdinaryCloseDetour6
import all Odd28CloseDetour7
import all Odd28ThreeDetour7
import all Odd28FourDetour7
import all Odd28FiveDetour7
import all Odd28SixDetour7
import all Odd28StrongClose11
import all Odd28StrongThreeDetour
import all Odd28StrongFourDetour
import all Odd28StrongFiveDetour
import all Odd28StrongSixDetour
import all Even22OrdinaryShort

namespace Erdos556External.Odd27OrdinaryConsumer
open SimpleGraph Erdos556.OddWindows PathExtension TwoPathExtension Odd27OrdinaryLongNumbers
set_option autoImplicit false

macro "c55OrdinaryHistory%" name:ident : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `Even22OrdinaryShort name.getId))

def Strong13 : Prop :=
  ∀ {V : Type} [Fintype V] {p δ q : Nat} (G : SimpleGraph V),
    (∀ v, δ≤degree G.Adj v) → Fintype.card V+13≤4*δ → 34≤δ → 14≤p → p≤52 → 3≤q → q≤6 →
    ∀ (P : Path G.Adj (p+1)) (Q : Path G.Adj (q+1)), (∀ a b, P.vertex a≠Q.vertex b) →
      Extends P ∨ OutsideExtension P Q

def Weak6 : Prop :=
  ∀ {V : Type} [Fintype V] {p δ q : Nat} (G : SimpleGraph V),
    (∀ v, δ≤degree G.Adj v) → Fintype.card V+6≤4*δ → 44≤δ → 14≤p → p≤52 → 3≤q → q≤6 →
    (∀ D : Set V, D.ncard<25 → (G.induce Dᶜ).Connected) →
    ∀ (P : Path G.Adj (p+1)) (Q : Path G.Adj (q+1)), (∀ a b, P.vertex a≠Q.vertex b) →
      Extends P ∨ OutsideExtension P Q

theorem close (strong13 : Strong13) (weak6 : Weak6)
    {V : Type} [Fintype V] {p q δ span : Nat} (G : SimpleGraph V) (m : Mode)
    (degreeEnough : stock m-1≤δ) (dense : Fintype.card V+(margin m-3)≤4*δ)
    (minimum : ∀ v,δ≤degree G.Adj v)
    (connected : ∀ D : Set V,D.ncard<links m-1 → (G.induce Dᶜ).Connected)
    (pLong : 14≤p) (roof : p≤52) (qLong : 3≤q)
    (P : Path G.Adj (p+1)) (Q : Path G.Adj (q+1)) (apart : ∀ a b,P.vertex a≠Q.vertex b)
    (longer : ∀ r : Nat,7≤r → r+2≤span → ∀ R : Path G.Adj (r+1),
      (∀ a b,P.vertex a≠R.vertex b) → Extends P ∨ OutsideExtension P R)
    (i j : Fin (p+1)) (gap : i.val+8≤ j.val) (near : j.val≤ i.val+span)
    (enter : G.Adj (P.vertex i) (Q.vertex 0)) (leave : G.Adj (Q.vertex (Fin.last q)) (P.vertex j)) :
    Extends P := by
  have floor : 33≤δ := by cases m <;> simp only [stock] at degreeEnough <;> omega
  by_cases rich : 17≤margin m
  · exact Odd36CloseDetour14.close_detour G
      (c55OrdinaryHistory% Erdos556External.Even22OrdinaryShort.short14) minimum
      (by omega) (by omega) (by omega) qLong P Q apart longer i j gap near enter leave
  by_cases lowerDegree : m=Mode.case5
  · subst m
    have stock34 : 34≤δ := by simpa [stock] using degreeEnough
    have dense13 : Fintype.card V+13≤4*δ := by simpa [margin] using dense
    exact Odd27CloseDetour13.close_detour G minimum dense13 qLong P Q apart
      (fun r low high R fresh => strong13 G minimum dense13 stock34 pLong roof low high P R fresh)
      longer i j gap near enter leave
  by_cases medium : 14≤margin m
  · have stock35 : 35≤δ := by
      cases m
      all_goals first
        | exact (lowerDegree rfl).elim
        | simp only [margin,stock] at medium degreeEnough rich
          omega
    have enough : Fintype.card V+11≤4*δ := by omega
    apply Odd28StrongClose11.close_detour G minimum enough stock35 pLong (by omega) qLong
      P Q apart longer i j gap near enter leave
  have links26 : 26≤links m := by cases m <;> simp only [margin,links] at medium ⊢ <;> omega
  have connected25 (D : Set V) (few : D.ncard<25) := connected D (by omega)
  by_cases seven : 10≤margin m
  · have stock43 : 43≤δ := by cases m <;> simp only [stock,margin] at degreeEnough medium seven <;> omega
    apply Odd28CloseDetour7.close_detour G minimum (by omega) (by omega) pLong (by omega) qLong
      P Q apart _ longer i j gap near enter leave
    intro r low high R fresh
    rcases (show r=3 ∨ r=4 ∨ r=5 ∨ r=6 by omega) with rfl|rfl|rfl|rfl
    · exact Odd28ThreeDetour7.extend G minimum (by omega) (by omega) pLong (by omega) connected25 P R fresh
    · exact Odd28FourDetour7.extend G minimum (by omega) (by omega) pLong (by omega) P R fresh
    · exact Odd28FiveDetour7.extend G minimum (by omega) (by omega) pLong (by omega) P R fresh
    exact Odd28SixDetour7.extend G minimum (by omega) (by omega) pLong (by omega) P R fresh
  have stock44 : 44≤δ := by cases m <;> simp only [stock,margin] at degreeEnough seven <;> omega
  have dense6 : Fintype.card V+6≤4*δ := by
    have raw : 9≤margin m := by cases m <;> decide
    omega
  exact Odd27OrdinaryCloseDetour6.close_detour G minimum dense6 stock44 (by omega) roof qLong
    P Q apart (fun r low high R fresh => weak6 G minimum dense6 stock44 pLong roof low high connected25 P R fresh)
    longer i j gap near enter leave

theorem middle (strong13 : Strong13) (weak6 : Weak6) : Odd27OrdinaryRaccord.MiddleCloser := by
  intro V _ p q G s order low minimum connected pLo pHi qLo P Q fresh i j gap near enter leave
  let m := Odd27OrdinaryModes.mode s.val
  let d := Odd27Ramp.minimumDegree 27 s.val
  have row := Odd27OrdinaryModes.valid s low
  change stock m≤d ∧ s.val+margin m≤4*d ∧ links m=Odd27LateRows.links s.val at row
  obtain ⟨degreeEnough,dense,linkEq⟩ := row
  have raw : 9≤margin m := by cases m <;> decide
  exact close strong13 weak6 (span:=8) G m (by omega) (by omega) minimum
    (fun D few=>connected D (by rw [←linkEq];exact few)) pLo (by omega) qLo P Q fresh
    (fun r lo hi R disjoint=>by omega) i j gap near enter leave

theorem long (strong13 : Strong13) (weak6 : Weak6) : Odd27OrdinaryRaccord.Long := by
  intro V _ G s order low minimum connected p P pLo pHi
  apply Odd27OrdinaryModes.long _ G s order low minimum connected P pLo pHi
  intro W _ a b δ span H mode stockEnough density minDeg conn aLow aHigh bLow
  exact close strong13 weak6 H mode stockEnough density minDeg conn (by omega) aHigh bLow

theorem ordinary (strong13 : Strong13) (weak6 : Weak6) : Odd27CycleMixed.Ordinary :=
  Odd27OrdinaryRaccord.ordinary (middle strong13 weak6) (long strong13 weak6)

#print axioms close
end Erdos556External.Odd27OrdinaryConsumer
