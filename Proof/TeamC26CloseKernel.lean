module
import all TeamC26Bicycle
import all C32ShortenEight
import all Odd37CloseDetour15


namespace Erdos556External.TeamC26CloseKernel

open SimpleGraph Erdos556.OddWindows PathExtension TwoPathExtension Even47Bicycle
open C26ProfileTables
open C26DeparturePlan
set_option autoImplicit false

def Shortener : Prop :=
  ∀ {V : Type} [Fintype V] {p q : Nat} (G : SimpleGraph V) (order : Fin 102),
    52≤order.val →
    (∀ v,C26ProfileTables.degree order.val-1≤TwoPathExtension.degree G.Adj v) → Fintype.card V=order.val-1 →
    (∀ D : Set V,D.ncard<C26ProfileTables.links order.val-1 → (G.induce Dᶜ).Connected) →
    ∀ plan : Plan order.val (C26ProfileTables.degree order.val) (C26ProfileTables.links order.val) p, 16≤p → p≤23 → 3≤q →
    ∀ (P : Path G.Adj (p+1)) (Q : Path G.Adj (q+1)), (∀ a b,P.vertex a≠Q.vertex b) →
    ∀ (i j : Fin (p+1)), i.val+8≤ j.val → j.val≤ i.val+plan.width →
      G.Adj (P.vertex i) (Q.vertex 0) → G.Adj (Q.vertex (Fin.last q)) (P.vertex j) →
      ¬Extends P → j.val-i.val<q →
      ∃ r : Nat,3≤r ∧ r≤j.val-i.val ∧ ∃ R : Path G.Adj (r+1),
        R.vertex 0=Q.vertex 0 ∧ R.vertex (Fin.last r)=Q.vertex (Fin.last q) ∧
        ∀ a b,P.vertex a≠R.vertex b

def ShortDetours : Prop :=
  ∀ {V : Type} [Fintype V] {p r : Nat} (G : SimpleGraph V) (order : Fin 102),
    52≤order.val →
    (∀ v,C26ProfileTables.degree order.val-1≤TwoPathExtension.degree G.Adj v) → Fintype.card V=order.val-1 →
    (∀ D : Set V,D.ncard<C26ProfileTables.links order.val-1 → (G.induce Dᶜ).Connected) →
    ∀ plan : Plan order.val (C26ProfileTables.degree order.val) (C26ProfileTables.links order.val) p, 16≤p → p≤23 → 3≤r → r≤6 →
    ∀ (P : Path G.Adj (p+1)) (R : Path G.Adj (r+1)), (∀ a b,P.vertex a≠R.vertex b) →
    ∀ (i j : Fin (p+1)), i.val+8≤ j.val → j.val≤ i.val+plan.width →
      G.Adj (P.vertex i) (R.vertex 0) → G.Adj (R.vertex (Fin.last r)) (P.vertex j) →
      Extends P ∨ OutsideExtension P R

theorem close (shorten : Shortener) (small : ShortDetours) : TeamC26Bicycle.Closer := by
  intro V _ p q G order row minimum size network plan pLong roof qLong
    P Q apart longer i j separated near enter leave
  let span := plan.width
  classical
  by_contra noStandard
  let target := j.val-i.val
  have lower : 8≤target := by dsimp only [target];omega
  have upper : target≤span := by dsimp only [target,span];omega
  let eligible (r : Nat) : Prop := 3≤r ∧ ∃ R : Path G.Adj (r+1),
    R.vertex ⟨0,by omega⟩=Q.vertex ⟨0,by omega⟩ ∧
    R.vertex ⟨r,by omega⟩=Q.vertex ⟨q,by omega⟩ ∧
    ∀ a b,P.vertex a≠R.vertex b
  obtain ⟨short,qLow,qHigh,S,first,last,fresh⟩ :=
    (show ∃ r : Nat, 3≤r ∧ r≤target ∧ ∃ R : Path G.Adj (r+1),
      R.vertex 0=Q.vertex 0 ∧ R.vertex (Fin.last r)=Q.vertex (Fin.last q) ∧
      ∀ a b,P.vertex a≠R.vertex b from by
      by_cases within : q≤target
      · exact ⟨q,qLong,within,Q,rfl,rfl,apart⟩
      exact shorten G order row minimum size network plan pLong roof qLong P Q apart i j separated near enter leave noStandard
        (by omega))
  have possible : eligible short := ⟨qLow,S,first,last,fresh⟩
  let length := Nat.findGreatest eligible target
  have within : length≤target := Nat.findGreatest_le _
  obtain ⟨long,R,start,finish,newApart⟩ : eligible length :=
    Nat.findGreatest_spec (P := eligible) (m := short) (n := target) (by omega) possible
  have nearEnough : target-1≤length := by
    by_contra shortPath
    have extension : Extends P ∨ OutsideExtension P R := by
      by_cases short : length≤6
      · have inEdge : G.Adj (P.vertex i) (R.vertex 0) := by
          rw [show R.vertex 0=Q.vertex 0 from start]
          exact enter
        have outEdge : G.Adj (R.vertex (Fin.last length)) (P.vertex j) := by
          rw [show R.vertex (Fin.last length)=Q.vertex (Fin.last q) from finish]
          exact leave
        exact small G order row minimum size network plan pLong roof long short P R newApart i j separated near inEdge outEdge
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

#print axioms close

end Erdos556External.TeamC26CloseKernel
