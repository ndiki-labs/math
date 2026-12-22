module
import all Odd22TriangleLow
import all Erdos556External.Even47Bicycle
import all Odd22TriangleShortenEight4
import all Odd22TriangleThree4
import all Odd22TriangleFour4
import all Odd22TriangleFive4
import all Odd22TriangleSix4

/-! Christian Hissibini, private candidate. Consume the actual
adaptive block and its disjoint routes at the selected order. -/
namespace Erdos556External.Odd22TriangleClose4

open SimpleGraph Erdos556 RamseyC9 Erdos556.OddWindows
open GraphBicycles ActualOddBase ActualCoreComponents
open PathExtension TwoPathExtension Even47Bicycle
set_option autoImplicit false

theorem close_detour {V : Type} [Fintype V] {δ p q span : Nat} (G : SimpleGraph V)
    (minimum : ∀ v,δ≤degree G.Adj v) (margin : Fintype.card V+4≤4*δ)
    (floor : 37≤δ) (pathLong : 11≤p) (ceiling : p≤41)
    (stock : p+33≤2*δ)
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
    Odd22TriangleShortenEight4.shorten_eight G minimum margin pathLong floor ceiling free P Q qLong apart noStandard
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
          exact Odd22TriangleSix4.extend G minimum margin (by omega) stock free P R newApart
        by_cases exactFour : length=4
        · generalize valueEq : length = len at R newApart exactFour ⊢
          clear valueEq
          subst len
          exact Odd22TriangleFour4.extend G minimum margin (by omega) stock free P R newApart
        by_cases exactFive : length=5
        · generalize valueEq : length = len at R newApart exactFive ⊢
          clear valueEq
          subst len
          exact Odd22TriangleFive4.extend G minimum margin (by omega) stock free P R newApart
        have exactThree : length=3 := by omega
        generalize valueEq : length = len at R newApart exactThree ⊢
        clear valueEq
        subst len
        exact Odd22TriangleThree4.extend G minimum margin (by omega) stock free P R newApart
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

theorem closer : Odd22TriangleLow.Closer := by
  intro V _ δ p q span G minimum margin floor lo hi stock free long P Q apart longer i j far near enter leave
  exact close_detour G minimum margin floor lo hi stock free long P Q apart longer i j far near enter leave

theorem weak : Odd22TriangleBook.Weak := Odd22TriangleLow.weak closer

#print axioms closer
#print axioms weak

end Erdos556External.Odd22TriangleClose4
