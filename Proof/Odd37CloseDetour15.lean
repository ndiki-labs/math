module
import all Erdos556External.Even47Bicycle
import all Odd67TriangleFreeLong
import all Erdos556External.ExactLongDetours
import all OddThreeDetour15
import all OddFourDetour15
import all OddShortOutsideEight15

/-! Christian Hissibini, private candidate. Consume the actual
adaptive block and its disjoint routes at the selected order. -/
namespace Erdos556External.Odd37CloseDetour15

open SimpleGraph Erdos556 RamseyC9 Erdos556.OddWindows
open GraphBicycles ActualOddBase ActualCoreComponents
open PathExtension TwoPathExtension Even47Bicycle
set_option autoImplicit false

def ShortDetours : Prop :=
  ∀ {V : Type} [Fintype V] {δ p q : Nat} (G : SimpleGraph V),
    (∀ v,δ≤degree G.Adj v) → Fintype.card V+15≤4*δ → 11≤δ → 12≤p →
    (q=5 ∨ q=6) → ∀ (P : Path G.Adj (p+1)) (Q : Path G.Adj (q+1)),
    (∀ a b, P.vertex a≠Q.vertex b) → Extends P ∨ OutsideExtension P Q

theorem close_detour {V : Type} [Fintype V] {δ p q span : Nat} (G : SimpleGraph V) (small : ShortDetours)
    (minimum : ∀ v,δ≤degree G.Adj v) (margin : Fintype.card V+15≤4*δ)
    (stock : 11≤δ) (pLong : 12≤p) (qLong : 3≤q)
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
    OddShortOutsideEight15.shorten_eight G minimum margin P Q qLong apart noStandard
  have possible : eligible short := ⟨qLow,S,first,last,fresh⟩
  let length := Nat.findGreatest eligible target
  have within : length≤target := Nat.findGreatest_le _
  obtain ⟨long,R,start,finish,newApart⟩ : eligible length :=
    Nat.findGreatest_spec (P := eligible) (m := short) (n := target) (by omega) possible
  have nearEnough : target-1≤length := by
    by_contra shortPath
    have extension : Extends P ∨ OutsideExtension P R := by
      by_cases short : length≤6
      · have choice : length=3 ∨ length=4 ∨ length=5 ∨ length=6 := by omega
        have changeRoute (d : Nat) (eq : length=d)
            (advance : ∀ (S : Path G.Adj (d+1)),(∀ i j,P.vertex i≠S.vertex j) →
              Extends P ∨ OutsideExtension P S) : Extends P ∨ OutsideExtension P R := by
          change ∀ (S : Path G.Adj (d+1)),_ at advance
          generalize h : length = l at R newApart eq ⊢
          subst d
          exact advance R newApart
        rcases choice with eq|eq|eq|eq
        · exact changeRoute 3 eq (OddThreeDetour15.extend G minimum margin P)
        · exact changeRoute 4 eq (OddFourDetour15.extend G minimum margin P)
        · exact changeRoute 5 eq (small G minimum margin stock pLong (Or.inl rfl) P)
        exact changeRoute 6 eq (small G minimum margin stock pLong (Or.inr rfl) P)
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
end Erdos556External.Odd37CloseDetour15
