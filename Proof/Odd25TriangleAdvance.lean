module
import all TriangleCloseFar6
import all Odd27TriangleClose5
import all TriangleShortMarginGeometry
import all Odd26TriangleVeryShort9
import all TriangleFreeLongSparseSectors
import all Odd33TriangleClose9
import all Odd30TriangleClose13
import all Odd67Routes
import all OddSelectExteriorRoutes
import all EvenCyclicDepartureCapacity

namespace Erdos556External.Odd25TriangleAdvance

open SimpleGraph Erdos556.OddWindows PathExtension TwoPathExtension
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 3500000

inductive Mode where
  | early20 | middle20 | late20
  | early21 | middle21 | near21 | late21
  | early22 | late22 | paid23 | paid24 | head25 | early26 | late26

def modes : List Mode :=
  [.early20,.middle20,.late20,.early21,.middle21,.near21,.late21,
    .early22,.late22,.paid23,.paid24,.head25,.early26,.late26]

def routes : Mode → Nat
  | .early20 | .middle20 | .late20 => 15
  | .early21 | .middle21 | .near21 | .late21 => 16
  | .early22 | .late22 => 17
  | .paid23 => 18
  | .paid24 => 19
  | .head25 => 20
  | .early26 | .late26 => 21

def stock : Mode → Nat
  | .early20 | .middle21 => 34
  | .middle20 | .near21 => 35
  | .late20 | .late21 => 36
  | .early21 | .early22 => 31
  | .late22 | .paid23 => 37
  | .paid24 => 38
  | .head25 => 45
  | .early26 => 39
  | .late26 => 40

def margin : Mode → Nat
  | .early20 => 15
  | .middle20 => 13
  | .late20 | .near21 => 11
  | .early21 => 20
  | .middle21 => 12
  | .late21 | .early22 => 10
  | .late22 => 9
  | .paid23 => 8
  | .paid24 => 7
  | .head25 => 81
  | .early26 => 6
  | .late26 => 5

private def hits (mode : Mode) (p : Nat) : Nat := min (routes mode) (min (p+1) (stock mode+1-(p+9)/4))

private def span (mode : Mode) (p : Nat) : Nat :=
  ((List.range (p+1)).find? (fun w=>decide
    (8≤w ∧ EvenCyclicDepartureCapacity.blockCapacity p w<hits mode p))).getD 8

private def Budget (mode : Mode) (p q a δ : Nat) : Prop :=
  2*(a-1)+q+2+OddReducedWindowBudget.limit p q<margin mode+p+2 ∧
    a*((p+5)/2)/2+a*((q+2)/2)<margin mode+(a-4)*δ+p+q+2

private instance (mode : Mode) (p q a δ : Nat) : Decidable (Budget mode p q a δ) := by
  unfold Budget
  infer_instance

private def cell (mode : Mode) (p q : Nat) : Bool :=
  (List.range 10).any fun i => decide (Budget mode p q (4+i) (stock mode))

private def check (mode : Mode) (p : Nat) : Bool :=
  decide (8≤span mode p ∧ EvenCyclicDepartureCapacity.blockCapacity p (span mode p)<hits mode p ∧
    p+6≤4*(stock mode-hits mode p)) &&
    (List.range (span mode p-8)).all (fun i=>cell mode p (7+i))

private theorem audit (mode : Mode) : (List.range 32).all (fun i=>check mode (16+i))=true := by
  cases mode <;> decide +kernel

private theorem checked (mode : Mode) {p : Nat} (start : 16≤p) (last : p≤47) : check mode p=true := by
  have row := List.all_eq_true.mp (audit mode) (p-16) (List.mem_range.mpr (by omega))
  simpa only [show 16+(p-16)=p by omega] using row

theorem extend {V : Type} [Fintype V] {p δ : Nat} (G : SimpleGraph V) (mode : Mode)
    (degree : stock mode≤δ) (dense : Fintype.card V+margin mode≤4*δ) (ambient : 49≤Fintype.card V)
    (minimum : ∀ v,δ≤TwoPathExtension.degree G.Adj v)
    (connected : ∀ D : Set V,D.ncard<routes mode → (G.induce Dᶜ).Connected)
    (free : ∀ x y z,G.Adj x y→G.Adj x z→¬G.Adj y z)
    (P : Path G.Adj (p+1)) (start : 3≤p) (last : p≤47) : Extends P := by
  have rawStock : 31≤δ := by cases mode <;> simp only [stock] at degree <;> omega
  by_cases long : 16≤p
  swap
  · by_cases enoughLinks : 17≤routes mode
    · have room : 25≤routes mode+margin mode := by
        cases mode <;> simp_all [routes,margin]
      have enoughMargin : 5≤margin mode := by cases mode <;> decide
      exact TriangleShortMarginGeometry.extend G (by omega) enoughMargin dense (by omega)
        minimum enoughLinks room connected free P start (by omega)
    have smallConnected (D : Set V) (few : D.ncard<min (p+1) 15) : (G.induce Dᶜ).Connected := by
      apply connected D
      have bound := Nat.min_le_right (p+1) 15
      cases mode <;> simp only [routes] <;> omega
    have margin9 : Fintype.card V+9≤4*δ := by
      cases mode <;> simp_all [routes,margin] <;> omega
    exact Odd26TriangleVeryShort9.extend G rawStock margin9 (by omega) minimum smallConnected free P start (by omega)
  by_contra absent
  have all := checked mode long last
  unfold check at all
  obtain ⟨geometry,cells⟩ := Bool.and_eq_true_iff.mp all
  obtain ⟨wide,space,estimate⟩ := (of_decide_eq_true geometry :
    8≤span mode p ∧ EvenCyclicDepartureCapacity.blockCapacity p (span mode p)<hits mode p ∧
      p+6≤4*(stock mode-hits mode p))
  let threshold := hits mode p+1
  have large : 7≤threshold := by
    have floor : 15≤routes mode := by cases mode <;> decide
    have enough : 31≤stock mode := by cases mode <;> decide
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
      by_cases stockRoom : p+33≤2*δ
      · have enoughMargin : 5≤margin mode := by cases mode <;> decide
        exact absent (Odd27TriangleClose5.close_detour G minimum (by omega) (by omega) stockRoom
          free qlong P Q apart longer i j far near enter leave)
      have dense6 : Fintype.card V+6≤4*δ := by
        cases mode <;> simp_all [margin,stock] <;> omega
      by_cases farPath : 34≤p
      · have room : p+15≤2*δ ∨ (Fintype.card V+9≤4*δ ∧ p+7≤2*δ) := by
          cases mode <;> simp_all [stock,margin] <;> omega
        exact absent (TriangleCloseFar6.close_detour G minimum dense6 farPath room
          free qlong P Q apart longer i j far near enter leave)
      have dense9 : Fintype.card V+9≤4*δ := by
        cases mode <;> simp_all [stock,margin] <;> omega
      exact absent (Odd33TriangleClose9.close_detour G Odd33TriangleFive9.extend
        Odd33TriangleSix9.extend minimum dense9 (by omega) free qlong P Q apart
        longer i j far near enter leave)
    apply close
    intro r rlo rhi R disjoint
    have bit := List.all_eq_true.mp cells (r-7) (List.mem_range.mpr (by omega))
    change cell mode p (7+(r-7))=true at bit
    rw [show 7+(r-7)=r by omega] at bit
    obtain ⟨i,_,existsSector⟩ := List.any_eq_true.mp bit
    let a := 4+i
    obtain ⟨first,second⟩ := (of_decide_eq_true existsSector : Budget mode p r a (stock mode))
    have lowerA : 4≤a := by dsimp [a];omega
    have step := Nat.mul_le_mul_left (a-4) degree
    have multiplier : a*δ=4*δ+(a-4)*δ := by
      calc
        a*δ = (4+(a-4))*δ := congrArg (fun n=>n*δ) (by omega)
        _ = _ := Nat.add_mul _ _ _
    apply TriangleFreeLongSparseSectors.extend G minimum P R disjoint free rlo
    exact ⟨a,lowerA,by omega,by omega⟩
  rcases BicycleLengthBound.path_length_cases G minimum P absent small with all|few <;> omega

#check extend
#print axioms extend
end Erdos556External.Odd25TriangleAdvance
