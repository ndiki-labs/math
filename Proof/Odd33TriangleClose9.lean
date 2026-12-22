module
import all OddTriangleShortenEight9
import all Odd33TriangleThree9
import all Odd33TriangleFour9
import all OddTriangleCloseDetour13

/-! Christian Hissibini, private candidate. Consume the actual
adaptive block and its disjoint routes at the selected order. -/
namespace Erdos556External.Odd33TriangleClose9

open SimpleGraph Erdos556 RamseyC9 Erdos556.OddWindows
open GraphBicycles ActualOddBase ActualCoreComponents
open PathExtension TwoPathExtension Even47Bicycle
set_option autoImplicit false

def SixDetour : Prop :=
  ∀ {V : Type} [Fintype V] {p δ : Nat} (G : SimpleGraph V),
    (∀ x,δ≤degree G.Adj x) → Fintype.card V+9≤4*δ → p+17≤2*δ →
    (∀ x y z,G.Adj x y → G.Adj x z → ¬G.Adj y z) →
    ∀ (P : Path G.Adj (p+1)) (Q : Path G.Adj 7),
      (∀ a b,P.vertex a≠Q.vertex b) → Extends P ∨ OutsideExtension P Q

def FiveDetour : Prop :=
  ∀ {V : Type} [Fintype V] {p δ : Nat} (G : SimpleGraph V),
    (∀ x,δ≤degree G.Adj x) → Fintype.card V+9≤4*δ → p+17≤2*δ →
    (∀ x y z,G.Adj x y → G.Adj x z → ¬G.Adj y z) →
    ∀ (P : Path G.Adj (p+1)) (Q : Path G.Adj 6),
      (∀ a b,P.vertex a≠Q.vertex b) → Extends P ∨ OutsideExtension P Q

theorem close_detour {V : Type} [Fintype V] {δ p q span : Nat} (G : SimpleGraph V) (five : FiveDetour) (six : SixDetour)
    (minimum : ∀ v,δ≤degree G.Adj v) (margin : Fintype.card V+9≤4*δ)
    (stockRoom : p+17≤2*δ)
    (free : ∀ x y z,G.Adj x y → G.Adj x z → ¬G.Adj y z) (qLong : 3≤q)
    (P : Path G.Adj (p+1)) (Q : Path G.Adj (q+1))
    (apart : ∀ a b, P.vertex a≠Q.vertex b)
    (longer : ∀ r : Nat,7≤r → r+2≤span → ∀ R : Path G.Adj (r+1),
      (∀ a b,P.vertex a≠R.vertex b) → Extends P ∨ OutsideExtension P R)
    (i j : Fin (p+1)) (separated : i.val+8≤j.val) (near : j.val≤ i.val+span)
    (enter : G.Adj (P.vertex i) (Q.vertex ⟨0,by omega⟩))
    (leave : G.Adj (Q.vertex ⟨q,by omega⟩) (P.vertex j)) : Extends P := by
  classical
  by_contra noStandard
  let target := j.val-i.val
  have lower : 8≤target := by dsimp only [target];omega
  have upper : target≤span := by dsimp only [target];omega
  let eligible (r : Nat) : Prop := 3≤r ∧ ∃ R : Path G.Adj (r+1),
    R.vertex ⟨0,by omega⟩=Q.vertex ⟨0,by omega⟩ ∧
    R.vertex ⟨r,by omega⟩=Q.vertex ⟨q,by omega⟩ ∧
    ∀ a b,P.vertex a≠R.vertex b
  obtain ⟨short,qLow,qHigh,S,first,last,fresh⟩ :=
    OddTriangleShortenEight9.shorten_eight G minimum margin free P Q qLong apart noStandard
  have possible : eligible short := ⟨qLow,S,first,last,fresh⟩
  let length := Nat.findGreatest eligible target
  have within : length≤target := Nat.findGreatest_le _
  obtain ⟨long,R,start,finish,newApart⟩ : eligible length :=
    Nat.findGreatest_spec (P := eligible) (m := short) (n := target) (by omega) possible
  have nearEnough : target-1≤length := by
    by_contra shortPath
    have extension : Extends P ∨ OutsideExtension P R := by
      by_cases small : length≤6
      · by_cases exactSix : length=6
        · generalize valueEq : length = len at R newApart exactSix ⊢
          clear valueEq
          subst len
          exact six G minimum margin stockRoom free P R newApart
        by_cases exactFour : length=4
        · generalize valueEq : length = len at R newApart exactFour ⊢
          clear valueEq
          subst len
          exact Odd33TriangleFour9.extend G minimum margin stockRoom free P R newApart
        by_cases exactFive : length=5
        · generalize valueEq : length = len at R newApart exactFive ⊢
          clear valueEq
          subst len
          exact five G minimum margin stockRoom free P R newApart
        have exactThree : length=3 := by omega
        generalize valueEq : length = len at R newApart exactThree ⊢
        clear valueEq
        subst len
        exact Odd33TriangleThree9.extend G minimum margin stockRoom free P R newApart
      exact longer length (by omega) (by omega) R newApart
    rcases extension with ready | outside
    · exact noStandard ready
    obtain ⟨d,one,two,U,uStart,uEnd,uApart⟩ := outside
    have eligibleLonger : eligible (length+d) :=
      ⟨by omega,U,uStart.trans start,uEnd.trans finish,uApart⟩
    have contradict : length+d≤length := Nat.le_findGreatest (by omega) eligibleLonger
    omega
  apply noStandard
  apply bridge_detour P R newApart i j (by omega) (by dsimp only [target] at within;omega)
    (by dsimp only [target] at nearEnough;omega)
  · rw [start]
    exact enter
  · rw [finish]
    exact leave

#print axioms close_detour
end Erdos556External.Odd33TriangleClose9
