module
public meta import Lean.PrivateName
import all Odd28OrdinaryModes
import all Odd28MiddleClose7
import all Odd28OrdinaryRaccord
import all Odd28CloseDetour7
import all Odd28FourDetour7
import all Odd28FiveDetour7
import all Odd28SixDetour7

namespace Erdos556External.Odd28OrdinaryConsumers

open SimpleGraph Erdos556.OddWindows PathExtension TwoPathExtension Odd28OrdinaryLongNumbers
set_option autoImplicit false

macro "c57Historic%" name:ident : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `Even22OrdinaryShort name.getId))

def Strong : Prop :=
  ∀ {V : Type} [Fintype V] {δ p q : Nat} (G : SimpleGraph V),
    (∀ v,δ≤degree G.Adj v) → Fintype.card V+11≤4*δ → 35≤δ →
    14≤p → p≤54 → 3≤q → q≤6 →
    ∀ (P : Path G.Adj (p+1)) (Q : Path G.Adj (q+1)),
      (∀ a b,P.vertex a≠Q.vertex b) → Extends P ∨ OutsideExtension P Q

private theorem weakTail {V : Type} [Fintype V] {δ p q : Nat} (G : SimpleGraph V)
    (minimum : ∀ v,δ≤degree G.Adj v) (margin : Fintype.card V+7≤4*δ) (stock : 41≤δ)
    (long : 14≤p) (roof : p≤54) (caseQ : q=4 ∨ q=5 ∨ q=6)
    (P : Path G.Adj (p+1)) (Q : Path G.Adj (q+1)) (apart : ∀ a b,P.vertex a≠Q.vertex b) :
    Extends P ∨ OutsideExtension P Q := by
  rcases caseQ with rfl|rfl|rfl
  · exact Odd28FourDetour7.extend G minimum margin (by omega) long roof P Q apart
  · exact Odd28FiveDetour7.extend G minimum margin (by omega) long roof P Q apart
  exact Odd28SixDetour7.extend G minimum margin (by omega) long roof P Q apart

private theorem weak {V : Type} [Fintype V] {δ p q : Nat} (G : SimpleGraph V)
    (minimum : ∀ v,δ≤degree G.Adj v) (margin : Fintype.card V+7≤4*δ) (stock : 41≤δ)
    (connected : ∀ D : Set V,D.ncard<25 → (G.induce Dᶜ).Connected)
    (long : 14≤p) (roof : p≤54) (qLow : 3≤q) (qHigh : q≤6)
    (P : Path G.Adj (p+1)) (Q : Path G.Adj (q+1)) (apart : ∀ a b,P.vertex a≠Q.vertex b) :
    Extends P ∨ OutsideExtension P Q := by
  by_cases first : q=3
  · subst q
    exact Odd28ThreeDetour7.extend G minimum margin stock long roof connected P Q apart
  exact weakTail G minimum margin stock long roof (by omega) P Q apart

theorem middle : Odd28OrdinaryRaccord.MiddleCloser := by
  apply Odd28MiddleClose7.middle
  · intro V _ δ p q G minimum margin stock _ pLow pHigh shape P Q apart
    exact weakTail G minimum (by omega) (by omega) pLow (by omega) shape P Q apart
  intro V _ δ p q G minimum margin stock _ pLow pHigh shape P Q apart
  exact weakTail G minimum margin (by omega) pLow (by omega) shape P Q apart

theorem close (strong : Strong) : Odd28OrdinaryLong.Closer := by
  intro V _ p q δ span G m stockEnough density minimum connected pLong roof qLong
    P Q apart longer i j gap near enter leave
  have floor : 36≤stock m := by cases m <;> decide
  have minimumMargin : 10≤margin m := by cases m <;> decide
  by_cases rich : 17≤margin m
  · exact Odd36CloseDetour14.close_detour G
      (c57Historic% Erdos556External.Even22OrdinaryShort.short14) minimum
      (by omega) (by omega) (by omega) qLong P Q apart longer i j gap near enter leave
  apply Odd28CloseDetour7.close_detour G minimum (by omega) (by omega) (by omega) roof qLong
    P Q apart _ longer i j gap near enter leave
  intro r rLo rHi R fresh
  by_cases wide : 26≤links m
  · have stockWide : 45≤stock m := by
      cases m <;> simp only [links,stock] at wide ⊢ <;> omega
    exact weak G minimum (by omega) (by omega)
      (fun D small=>connected D (by omega)) (by omega) roof rLo rHi P R fresh
  have stockMargin : 14≤margin m := by
    cases m <;> simp only [links,margin] at wide ⊢ <;> omega
  exact strong G minimum (by omega) (by omega) (by omega) roof rLo rHi P R fresh

theorem long (strong : Strong) : Odd28OrdinaryRaccord.Long := by
  intro V _ G s order lower minimum connected p P short roof
  exact Odd28OrdinaryModes.long (close strong) G s order lower minimum connected P short roof

#print axioms middle
#print axioms long
end Erdos556External.Odd28OrdinaryConsumers
