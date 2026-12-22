module
import all Odd28ThreeDetour7
import all Odd28ShortenEight7Stock35
import all Even22OrdinaryShort
import all Odd28LateRows

namespace Erdos556External.Odd28MiddleClose7
open SimpleGraph Erdos556.OddWindows PathExtension TwoPathExtension Even47Bicycle
set_option autoImplicit false

def Remaining (buffer floor : Nat) : Prop :=
  ∀ {V : Type} [Fintype V] {δ p q : Nat} (G : SimpleGraph V),
    (∀ v,δ≤degree G.Adj v) → Fintype.card V+buffer≤4*δ → floor≤δ →
    (∀ D : Set V,D.ncard<25 → (G.induce Dᶜ).Connected) →
    14≤p → p≤16 → (q=4 ∨ q=5 ∨ q=6) →
    ∀ (P : Path G.Adj (p+1)) (Q : Path G.Adj (q+1)),
    (∀ i j,P.vertex i≠Q.vertex j) → Extends P ∨ OutsideExtension P Q

private theorem close_low {V : Type} [Fintype V] {δ p q buffer floor : Nat} (G : SimpleGraph V) (small : Remaining buffer floor)
    (minimum : ∀ v,δ≤degree G.Adj v) (margin : Fintype.card V+buffer≤4*δ)
    (surplus : 7≤buffer) (stock : floor≤δ) (strength : 41≤floor)
    (connected : ∀ D : Set V,D.ncard<25 → (G.induce Dᶜ).Connected)
    (pLong : 14≤p) (roof : p≤16) (qLong : 3≤q)
    (P : Path G.Adj (p+1)) (Q : Path G.Adj (q+1))
    (apart : ∀ a b, P.vertex a≠Q.vertex b)
    (i j : Fin (p+1)) (separated : i.val+8≤j.val) (near : j.val ≤ i.val+8)
    (enter : G.Adj (P.vertex i) (Q.vertex ⟨0,by omega⟩))
    (leave : G.Adj (Q.vertex ⟨q,by omega⟩) (P.vertex j)) : Extends P := by
  classical
  by_contra noStandard
  let target := j.val-i.val
  have lower : 8≤target := by dsimp only [target];omega
  have upper : target≤8 := by dsimp only [target];omega
  let eligible (r : Nat) : Prop := 3≤r ∧ ∃ R : Path G.Adj (r+1),
    R.vertex ⟨0,by omega⟩=Q.vertex ⟨0,by omega⟩ ∧
    R.vertex ⟨r,by omega⟩=Q.vertex ⟨q,by omega⟩ ∧
    ∀ a b,P.vertex a≠R.vertex b
  obtain ⟨short,qLow,qHigh,S,first,last,fresh⟩ :=
    Odd28ShortenEight7Stock35.shorten_eight G minimum (by omega) (by omega) (by omega) (by omega)
      P Q qLong apart noStandard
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
        · exact changeRoute 3 eq (Odd28ThreeDetour7.extend G minimum (by omega) (by omega) pLong (by omega) connected P)
        · exact changeRoute 4 eq (small G minimum margin stock connected pLong roof (Or.inl rfl) P)
        · exact changeRoute 5 eq (small G minimum margin stock connected pLong roof (Or.inr (Or.inl rfl)) P)
        exact changeRoute 6 eq (small G minimum margin stock connected pLong roof (Or.inr (Or.inr rfl)) P)
      omega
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

private def Available (s : Nat) : Prop :=
  let d := Odd28Ramp.minimumDegree 28 s
  let k := Odd28LateRows.links s
  36≤d ∧ ((s+13≤4*d ∧ (s+14≤4*d ∨ 38≤d)) ∨
    (s+11≤4*d ∧ 45≤d ∧ 26≤k) ∨ (s+10≤4*d ∧ 55≤d ∧ 26≤k))

private instance (s : Nat) : Decidable (Available s) := by unfold Available; infer_instance

private theorem checked (s : Fin 226) (start : 113≤s.val) : Available s.val := by
  have all : ∀ s : Fin 226,113≤s.val → Available s.val := by decide +kernel
  exact all s start

theorem middle (remaining8 : Remaining 8 44) (remaining7 : Remaining 7 54)
    {V : Type} [Fintype V] {p q : Nat} (G : SimpleGraph V) (s : Fin 226)
    (order : Fintype.card V+1=s.val) (start : 113≤s.val)
    (minimum : ∀ v,Odd28Ramp.minimumDegree 28 s.val-1≤degree G.Adj v)
    (connected : ∀ D : Set V,D.ncard<Odd28LateRows.links s.val-1 → (G.induce Dᶜ).Connected)
    (pLong : 14≤p) (roof : p≤16) (qLong : 3≤q)
    (P : Path G.Adj (p+1)) (Q : Path G.Adj (q+1)) (apart : ∀ a b,P.vertex a≠Q.vertex b)
    (i j : Fin (p+1)) (separated : i.val+8≤j.val) (near : j.val ≤ i.val+8)
    (enter : G.Adj (P.vertex i) (Q.vertex ⟨0,by omega⟩))
    (leave : G.Adj (Q.vertex ⟨q,by omega⟩) (P.vertex j)) : Extends P := by
  let d := Odd28Ramp.minimumDegree 28 s.val
  let k := Odd28LateRows.links s.val
  have row := checked s start
  change 36≤d ∧ ((s.val+13≤4*d ∧ (s.val+14≤4*d ∨ 38≤d)) ∨
    (s.val+11≤4*d ∧ 45≤d ∧ 26≤k) ∨ (s.val+10≤4*d ∧ 55≤d ∧ 26≤k)) at row
  obtain ⟨lower,mode⟩ := row
  change (∀ v,d-1≤degree G.Adj v) at minimum
  change (∀ D : Set V,D.ncard<k-1 → (G.induce Dᶜ).Connected) at connected
  rcases mode with ⟨dense,strict|enough⟩|⟨dense,floor,links⟩|⟨dense,floor,links⟩
  · exact Even22OrdinaryShort.ordinaryClose (span:=8) G minimum (by omega) (by omega)
      (Or.inr (Or.inl ⟨by omega,by omega⟩)) (by omega) (by omega) qLong P Q apart
      (fun r lo hi _ _=>by omega) i j separated near enter leave
  · exact Even22OrdinaryShort.ordinaryClose (span:=8) G minimum (by omega) (by omega)
      (Or.inr (Or.inr (by omega))) (by omega) (by omega) qLong P Q apart
      (fun r lo hi _ _=>by omega) i j separated near enter leave
  · exact close_low G remaining8 minimum (by omega) (by decide) (by omega) (by decide)
      (fun D few=>connected D (by omega)) pLong roof qLong P Q apart i j separated near enter leave
  exact close_low G remaining7 minimum (by omega) (by decide) (by omega) (by decide)
    (fun D few=>connected D (by omega)) pLong roof qLong P Q apart i j separated near enter leave

#print axioms middle
end Erdos556External.Odd28MiddleClose7
