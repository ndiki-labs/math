module
import all Odd28TriangleShortStandard6
import all Odd28TriangleVeryShort9
import all Odd28TriangleFreeLong
import all Odd33TriangleClose9
import all Odd30TriangleClose13
import all Odd67Routes
import all OddSelectExteriorRoutes
import all EvenCyclicDepartureCapacity

namespace Erdos556External.Odd28TriangleAdvance

open SimpleGraph Erdos556.OddWindows PathExtension TwoPathExtension
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 3500000

inductive Mode where
  | head21 | paid21 | narrow21 | low22 | plain23 | paid25 | wide6

def routes : Mode → Nat
  | .head21 | .paid21 | .narrow21 => 16
  | .low22 => 17
  | .plain23 => 18
  | .paid25 => 20
  | .wide6 => 21

def stock : Mode → Nat
  | .head21 => 39
  | .paid21 => 42
  | .narrow21 => 43
  | .low22 | .plain23 => 34
  | .paid25 => 42
  | .wide6 => 43

def margin : Mode → Nat
  | .head21 => 42
  | .paid21 => 27
  | .narrow21 => 25
  | .low22 => 11
  | .plain23 => 10
  | .paid25 => 9
  | .wide6 => 6

def Far : Prop :=
  ∀ {V : Type} [Fintype V] {δ p q span : Nat} (G : SimpleGraph V),
    (∀ v,δ≤degree G.Adj v) → Fintype.card V+10≤4*δ → 34≤δ →
    52≤p → p≤53 →
    (∀ x y z,G.Adj x y→G.Adj x z→¬G.Adj y z) → 3≤q →
    ∀ (P : Path G.Adj (p+1)) (Q : Path G.Adj (q+1)),
    (∀ a b,P.vertex a≠Q.vertex b) →
    (∀ r,7≤r → r+2≤span → ∀ R : Path G.Adj (r+1),
      (∀ a b,P.vertex a≠R.vertex b) → Extends P ∨ OutsideExtension P R) →
    ∀ (i j : Fin (p+1)),i.val+8 ≤ j.val → j.val ≤ i.val+span →
    G.Adj (P.vertex i) (Q.vertex ⟨0,by omega⟩) →
    G.Adj (Q.vertex ⟨q,by omega⟩) (P.vertex j) → Extends P

private def hits (mode : Mode) (p : Nat) : Nat := min (routes mode) (min (p+1) (stock mode+1-(p+9)/4))

private def span (mode : Mode) (p : Nat) : Nat :=
  ((List.range (p+1)).find? (fun w=>decide
    (8≤w ∧ EvenCyclicDepartureCapacity.blockCapacity p w<hits mode p))).getD 8

private def Budget (mode : Mode) (p q a δ : Nat) : Prop :=
  3*(a-1)+q+2+OddReducedWindowBudget.limit p q<margin mode+p+2 ∧
    a*((p+5)/2)/2+a*((q+2)/2)<margin mode+(a-4)*δ+p+q+2

private instance (mode : Mode) (p q a δ : Nat) : Decidable (Budget mode p q a δ) := by
  unfold Budget
  infer_instance

private def cell (mode : Mode) (p q : Nat) : Bool :=
  decide (Budget mode p q 4 (stock mode)) || decide (Budget mode p q 5 (stock mode)) ||
    decide (Budget mode p q 6 (stock mode))

private def check (mode : Mode) (p : Nat) : Bool :=
  decide (8≤span mode p ∧ EvenCyclicDepartureCapacity.blockCapacity p (span mode p)<hits mode p ∧
    p+6≤4*(stock mode-hits mode p)) &&
    (List.range (span mode p-8)).all (fun i=>cell mode p (7+i))

private theorem audit (mode : Mode) : (List.range 38).all (fun i=>check mode (16+i))=true := by
  cases mode <;> decide +kernel

private theorem checked (mode : Mode) {p : Nat} (start : 16≤p) (last : p≤53) : check mode p=true := by
  have row := List.all_eq_true.mp (audit mode) (p-16) (List.mem_range.mpr (by omega))
  simpa only [show 16+(p-16)=p by omega] using row

theorem extend {V : Type} [Fintype V] {p δ : Nat} (G : SimpleGraph V) (mode : Mode) (farCase : Far)
    (degree : stock mode≤δ) (dense : Fintype.card V+margin mode≤4*δ) (ambient : 108≤Fintype.card V)
    (minimum : ∀ v,δ≤TwoPathExtension.degree G.Adj v)
    (connected : ∀ D : Set V,D.ncard<routes mode → (G.induce Dᶜ).Connected)
    (free : ∀ x y z,G.Adj x y→G.Adj x z→¬G.Adj y z)
    (P : Path G.Adj (p+1)) (start : 3≤p) (last : p≤53) : Extends P := by
  have rawStock : 34≤δ := by cases mode <;> simp only [stock] at degree <;> omega
  by_cases long : 16≤p
  swap
  · have smallConnected := fun D (few : D.ncard<p+1)=>connected D (by cases mode <;> simp only [routes] <;> omega)
    by_cases weak : mode=.wide6
    · subst mode
      exact Odd28TriangleShortStandard6.extend G (by simpa only [stock] using degree)
        dense ambient minimum connected free P start (by omega)
    have margin9 : Fintype.card V+9≤4*δ := by cases mode <;> first | exact False.elim (weak rfl) | simp only [margin] at dense; omega
    exact Odd28TriangleVeryShort9.extend G rawStock margin9 ambient minimum smallConnected free P start (by omega)
  by_contra absent
  have all := checked mode long last
  unfold check at all
  obtain ⟨geometry,cells⟩ := Bool.and_eq_true_iff.mp all
  obtain ⟨wide,space,estimate⟩ := (of_decide_eq_true geometry :
    8≤span mode p ∧ EvenCyclicDepartureCapacity.blockCapacity p (span mode p)<hits mode p ∧
      p+6≤4*(stock mode-hits mode p))
  let threshold := hits mode p+1
  have large : 7≤threshold := by
    have floor : 16≤routes mode := by cases mode <;> decide
    have enough : 34≤stock mode := by cases mode <;> decide
    unfold threshold hits
    omega
  have packing : p+6≤4*(δ-(threshold-1)) := by
    have monotone := Nat.mul_le_mul_left 4 (Nat.sub_le_sub_right degree (hits mode p))
    dsimp only [threshold]
    omega
  rcases EvenExteriorBlock.recruit (threshold:=threshold) G minimum (by omega) P packing absent with
    ⟨⟨block⟩⟩|small
  · have room : threshold≤p+2 := by unfold threshold hits;omega
    have connectedRetained : ∀ D : Set V,D.ncard<threshold-1 → (G.induce Dᶜ).Connected := by
      intro D few
      apply connected D
      have count := Nat.min_le_left (routes mode) (p+1)
      unfold threshold hits at few
      omega
    have spanRoom : EvenCyclicDepartureCapacity.Enough p (span mode p) (threshold-1) := by
      exact Or.inr (by simpa only [threshold,Nat.add_sub_cancel] using space)
    obtain ⟨i,j,far,near,q,qlong,Q,apart,enter,leave⟩ :=
      OddSelectExteriorRoutes.route_from_block G connectedRetained P block large room
        (EvenCyclicDepartureCapacity.select (by omega) wide spanRoom)
    have close : (∀ r,7≤r → r+2≤span mode p → ∀ R : Path G.Adj (r+1),
        (∀ i j,P.vertex i≠R.vertex j) → Extends P ∨ OutsideExtension P R) → False := by
      intro longer
      by_cases weak : mode=.wide6
      · subst mode
        exact absent (Odd28TriangleClose6.close_detour G minimum dense (by omega) (by
          change 43≤δ at degree
          omega) free qlong P Q apart longer i j far near enter leave)
      by_cases strong : 13≤margin mode
      · exact absent (Odd30TriangleClose13.close_detour G minimum (by omega) (by omega)
          free qlong P Q apart longer i j far near enter leave)
      have margin9 : Fintype.card V+9≤4*δ := by
        cases mode <;> first | exact False.elim (weak rfl) | simp only [margin] at dense; omega
      by_cases stockRoom : p+17≤2*δ
      · exact absent (Odd33TriangleClose9.close_detour G Odd33TriangleFive9.extend
          Odd33TriangleSix9.extend minimum margin9 stockRoom free qlong P Q apart
          longer i j far near enter leave)
      have margin10 : Fintype.card V+10≤4*δ := by
        cases mode <;> simp_all [stock,margin] <;> omega
      exact absent (farCase G minimum margin10 rawStock (by omega) last
        free qlong P Q apart longer i j far near enter leave)
    apply close
    intro r rlo rhi R disjoint
    have bit := List.all_eq_true.mp cells (r-7) (List.mem_range.mpr (by omega))
    change cell mode p (7+(r-7))=true at bit
    rw [show 7+(r-7)=r by omega] at bit
    have existsSector : ∃ a,4≤a ∧ a≤6 ∧ Budget mode p r a (stock mode) := by
      rcases Bool.or_eq_true_iff.mp bit with pair|last
      · rcases Bool.or_eq_true_iff.mp pair with first|second
        · exact ⟨4,by decide,by decide,of_decide_eq_true first⟩
        exact ⟨5,by decide,by decide,of_decide_eq_true second⟩
      exact ⟨6,by decide,by decide,of_decide_eq_true last⟩
    obtain ⟨a,alo,ahi,first,second⟩ := existsSector
    have step := Nat.mul_le_mul_left (a-4) degree
    apply Odd28TriangleFreeLong.extend G minimum P R disjoint free rlo
    refine ⟨a,alo,ahi,by omega,?_⟩
    rcases (show a=4 ∨ a=5 ∨ a=6 by omega) with rfl|rfl|rfl <;> omega
  rcases BicycleLengthBound.path_length_cases G minimum P absent small with all|few <;> omega

#check extend
#print axioms extend
end Erdos556External.Odd28TriangleAdvance
