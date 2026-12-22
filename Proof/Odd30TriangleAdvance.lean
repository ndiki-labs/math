module
import all Odd30TriangleVeryShort9
import all Odd33TriangleClose9
import all Odd30TriangleClose13
import all Odd67Routes
import all OddSelectExteriorRoutes
import all EvenCyclicDepartureCapacity

namespace Erdos556External.Odd30TriangleAdvance

open SimpleGraph Erdos556.OddWindows PathExtension TwoPathExtension
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 3500000

inductive Mode where
  | narrow21
  | low22
  | strong23
  | plain23
  | paid25
  | wide14
  | wide13

def routes : Mode → Nat
  | .narrow21 => 16
  | .low22 => 17
  | .strong23 | .plain23 => 18
  | .paid25 => 20
  | .wide14 | .wide13 => 21

def stock : Mode → Nat
  | .narrow21 | .wide13 => 46
  | .low22 => 35
  | .strong23 => 36
  | .plain23 => 37
  | .paid25 => 38
  | .wide14 => 45

def margin : Mode → Nat
  | .narrow21 => 29
  | .low22 => 14
  | .strong23 => 13
  | .plain23 => 12
  | .paid25 => 11
  | .wide14 | .wide13 => 9

private def hits (mode : Mode) (p : Nat) : Nat := min (routes mode) (p+1)

private def span (mode : Mode) (p : Nat) : Nat :=
  ((List.range (p+1)).find? (fun w=>decide
    (8≤w ∧ EvenCyclicDepartureCapacity.blockCapacity p w<hits mode p))).getD 8

private def Budget (mode : Mode) (p q a δ : Nat) : Prop :=
  3*(a-1)+q+2+(p+q+1)/((q+1)/4)<margin mode+p+2 ∧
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

private theorem audit (mode : Mode) : (List.range 42).all (fun i=>check mode (16+i))=true := by
  cases mode <;> decide +kernel

private theorem checked (mode : Mode) {p : Nat} (start : 16≤p) (last : p≤57) : check mode p=true := by
  have row := List.all_eq_true.mp (audit mode) (p-16) (List.mem_range.mpr (by omega))
  simpa only [show 16+(p-16)=p by omega] using row

theorem extend {V : Type} [Fintype V] {p δ : Nat} (G : SimpleGraph V) (mode : Mode)
    (degree : stock mode≤δ) (dense : Fintype.card V+margin mode≤4*δ) (ambient : 116≤Fintype.card V)
    (minimum : ∀ v,δ≤TwoPathExtension.degree G.Adj v)
    (connected : ∀ D : Set V,D.ncard<routes mode → (G.induce Dᶜ).Connected)
    (free : ∀ x y z,G.Adj x y→G.Adj x z→¬G.Adj y z)
    (P : Path G.Adj (p+1)) (start : 3≤p) (last : p≤57) : Extends P := by
  have rawStock : 35≤δ := by cases mode <;> simp only [stock] at degree <;> omega
  have rawMargin : Fintype.card V+9≤4*δ := by cases mode <;> simp only [margin] at dense <;> omega
  by_cases long : 16≤p
  swap
  · exact Odd30TriangleVeryShort9.extend G rawStock rawMargin ambient minimum
      (fun D few=>connected D (by cases mode <;> simp only [routes] <;> omega)) free P start (by omega)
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
      by_cases strong : 13≤margin mode
      · exact absent (Odd30TriangleClose13.close_detour G minimum (by omega) (by omega)
          free qlong P Q apart longer i j far near enter leave)
      have stockRoom : p+17≤2*δ := by
        cases mode <;> simp only [margin,stock] at strong degree <;> omega
      exact absent (Odd33TriangleClose9.close_detour G Odd33TriangleFive9.extend
        Odd33TriangleSix9.extend minimum (by omega) stockRoom free qlong P Q apart
        longer i j far near enter leave)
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
    apply Odd67TriangleFreeLong.extend G minimum P R disjoint free rlo
    refine ⟨a,alo,ahi,by omega,?_⟩
    rcases (show a=4 ∨ a=5 ∨ a=6 by omega) with rfl|rfl|rfl <;> omega
  rcases BicycleLengthBound.path_length_cases G minimum P absent small with all|few <;> omega

#check extend
#print axioms extend
end Erdos556External.Odd30TriangleAdvance
