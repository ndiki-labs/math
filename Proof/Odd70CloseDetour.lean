module
import all Erdos556External.Even47Bicycle
import all Erdos556External.EvenAdaptiveDetourNumbers
import all Erdos556External.ExactLongDetours
import all Odd70ThreeDetour
import all Odd70FourDetour
import all Odd70FiveDetour
import all Odd70SixDetour
import all Odd70ShortOutsideEight

/-! Christian Hissibini, private candidate. Consume the actual
adaptive block and its disjoint routes at the selected order. -/
namespace Erdos556External.Odd70CloseDetour

open SimpleGraph Erdos556 RamseyC9 Erdos556.OddWindows
open GraphBicycles ActualOddBase ActualCoreComponents
open PathExtension TwoPathExtension Even47Bicycle
set_option autoImplicit false

theorem close_detour {V : Type} [Fintype V] {s d links p q : Nat} (G : SimpleGraph V)
    (minimum : ∀ v, d-1≤degree G.Adj v) (size : Fintype.card V=s-1)
    (margin : Fintype.card V+17≤4*(d-1))
    (plan : EvenAdaptiveDetourNumbers.PathPlan s d links p)
    (pLong : 17≤p) (qLong : 3≤q)
    (P : Path G.Adj (p+1)) (Q : Path G.Adj (q+1))
    (apart : ∀ a b, P.vertex a≠Q.vertex b)
    (i j : Fin (p+1)) (separated : i.val+8≤j.val) (near : j.val≤ i.val+plan.width)
    (enter : G.Adj (P.vertex i) (Q.vertex ⟨0,by omega⟩))
    (leave : G.Adj (Q.vertex ⟨q,by omega⟩) (P.vertex j)) : Extends P := by
  classical
  by_contra noStandard
  let target := j.val-i.val
  have lower : 8≤target := by dsimp only [target];omega
  have upper : target≤plan.width := by dsimp only [target];omega
  let eligible (r : Nat) : Prop := 3≤r ∧ ∃ R : Path G.Adj (r+1),
    R.vertex ⟨0,by omega⟩=Q.vertex ⟨0,by omega⟩ ∧
    R.vertex ⟨r,by omega⟩=Q.vertex ⟨q,by omega⟩ ∧
    ∀ a b,P.vertex a≠R.vertex b
  obtain ⟨short,qLow,qHigh,S,first,last,fresh⟩ :=
    Odd70ShortOutsideEight.shorten_eight G minimum margin P Q qLong apart noStandard
  have possible : eligible short := ⟨qLow,S,first,last,fresh⟩
  let length := Nat.findGreatest eligible target
  have within : length≤target := Nat.findGreatest_le _
  obtain ⟨long,R,start,finish,newApart⟩ : eligible length :=
    Nat.findGreatest_spec (P := eligible) (m := short) (n := target) (by omega) possible
  have nearEnough : target-1≤length := by
    by_contra shortPath
    have extension : Extends P ∨ OutsideExtension P R := by
      by_cases small : length≤6
      · have choice : length=3 ∨ length=4 ∨ length=5 ∨ length=6 := by omega
        have changeRoute (d : Nat) (eq : length=d)
            (advance : ∀ (S : Path G.Adj (d+1)),(∀ i j,P.vertex i≠S.vertex j) →
              Extends P ∨ OutsideExtension P S) : Extends P ∨ OutsideExtension P R := by
          change ∀ (S : Path G.Adj (d+1)),_ at advance
          generalize h : length = l at R newApart eq ⊢
          subst d
          exact advance R newApart
        rcases choice with eq|eq|eq|eq
        · exact changeRoute 3 eq (Odd70ThreeDetour.extend G minimum margin P)
        · exact changeRoute 4 eq (Odd70FourDetour.extend G minimum margin P)
        · exact changeRoute 5 eq (Odd70FiveDetour.extend G minimum margin (by omega) P)
        exact changeRoute 6 eq (Odd70SixDetour.extend G minimum margin pLong P)
      have longDetour : 7≤length := by omega
      have lengthBudget : length+2≤plan.width := by omega
      obtain ⟨count, lower, upper, h⟩ := plan.detours length longDetour lengthBudget
      unfold EvenAdaptiveDetourNumbers.LongMargin at h
      rw [←size] at h
      exact ExactLongDetours.extend G minimum P R newApart longDetour ⟨count,lower,upper,h⟩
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
end Erdos556External.Odd70CloseDetour
