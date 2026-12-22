module
import all C38ExteriorBlock5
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

namespace Erdos556External.Odd22TriangleAdvance

open SimpleGraph Erdos556.OddWindows PathExtension TwoPathExtension
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 3500000

structure Mode where
  routes : Nat
  stock : Nat
  margin : Nat

def hits (mode : Mode) (p : Nat) : Nat := min (mode.routes) (min (p+1) (mode.stock-(p+8)/4))

def span (mode : Mode) (p : Nat) : Nat :=
  ((List.range (p+1)).find? (fun w=>decide
    (8≤w ∧ EvenCyclicDepartureCapacity.blockCapacity p w<hits mode p))).getD 8

def Budget (mode : Mode) (p q a δ : Nat) : Prop :=
  2*(a-1)+q+2+OddReducedWindowBudget.limit p q<mode.margin+p+2 ∧
    a*((p+5)/2)/2+a*((q+2)/2)<mode.margin+(a-4)*δ+p+q+2

instance (mode : Mode) (p q a δ : Nat) : Decidable (Budget mode p q a δ) := by
  unfold Budget
  infer_instance

def cell (mode : Mode) (p q : Nat) : Bool :=
  (List.range 10).any fun i => decide (Budget mode p q (4+i) (mode.stock))

def CloseReady (mode : Mode) (p : Nat) : Prop :=
  (11≤p ∧ 5≤mode.margin ∧ p+33≤2*mode.stock) ∨
    (34≤p ∧ 6≤mode.margin ∧ (p+15≤2*mode.stock ∨ (9≤mode.margin ∧ p+7≤2*mode.stock))) ∨
    (9≤mode.margin ∧ p+17≤2*mode.stock)

instance (mode : Mode) (p : Nat) : Decidable (CloseReady mode p) := by
  unfold CloseReady
  infer_instance

def ShortReady (mode : Mode) (p : Nat) : Prop :=
  (p≤13 ∧ 27≤mode.stock ∧ 5≤mode.margin ∧ 2*p+4 < mode.routes+mode.margin) ∨
  (p≤16 ∧ 29≤mode.stock ∧ 5≤mode.margin ∧ 17≤mode.routes ∧ 25≤mode.routes+mode.margin) ∨
  (p≤16 ∧ 31≤mode.stock ∧ 9≤mode.margin ∧ min (p+1) 15≤mode.routes)

instance (mode : Mode) (p : Nat) : Decidable (ShortReady mode p) := by
  unfold ShortReady
  infer_instance

def check (mode : Mode) (p : Nat) : Bool :=
  decide (ShortReady mode p) ||
    (decide (6≤hits mode p ∧ 8≤span mode p ∧
       EvenCyclicDepartureCapacity.blockCapacity p (span mode p)<hits mode p ∧
       p+5≤4*(mode.stock-hits mode p)) && decide (CloseReady mode p) &&
      (List.range (span mode p-8)).all (fun i=>cell mode p (7+i)))

theorem through_route {V : Type} [Fintype V] {p δ : Nat} (G : SimpleGraph V) (mode : Mode)
    (stockFloor : 28≤mode.stock) (degree : mode.stock≤δ)
    (dense : Fintype.card V+mode.margin≤4*δ) (ambient : 49≤Fintype.card V)
    (minimum : ∀ v,δ≤TwoPathExtension.degree G.Adj v)
    (connected : ∀ D : Set V,D.ncard<mode.routes → (G.induce Dᶜ).Connected)
    (free : ∀ x y z,G.Adj x y→G.Adj x z→¬G.Adj y z)
    (P : Path G.Adj (p+1)) (start : 3≤p) (last : p≤41)
    (geometry : 6≤hits mode p ∧ 8≤span mode p ∧
       EvenCyclicDepartureCapacity.blockCapacity p (span mode p)<hits mode p ∧
       p+5≤4*(mode.stock-hits mode p))
    (cells : (List.range (span mode p-8)).all (fun i=>cell mode p (7+i))=true)
    (closer : ∀ {q : Nat},3≤q → ∀ Q : Path G.Adj (q+1),
       (∀ a b,P.vertex a≠Q.vertex b) →
       (∀ r,7≤r → r+2≤span mode p → ∀ R : Path G.Adj (r+1),
         (∀ i j,P.vertex i≠R.vertex j) → Extends P ∨ OutsideExtension P R) →
       ∀ i j : Fin (p+1),i.val+8≤j.val → j.val ≤ i.val+span mode p →
       G.Adj (P.vertex i) (Q.vertex ⟨0,by omega⟩) →
       G.Adj (Q.vertex ⟨q,by omega⟩) (P.vertex j) → Extends P) : Extends P := by
  by_contra absent
  obtain ⟨six,wide,space,estimate⟩ := geometry
  let threshold := hits mode p+1
  have large : 7≤threshold := by dsimp [threshold];omega
  have packing : p+5≤4*(δ-(threshold-1)) := by
    have monotone := Nat.mul_le_mul_left 4 (Nat.sub_le_sub_right degree (hits mode p))
    dsimp only [threshold]
    omega
  rcases C38ExteriorBlock5.recruit (threshold:=threshold) G minimum (by omega) P packing absent with
    ⟨⟨block⟩⟩|small
  · have room : threshold≤p+2 := by unfold threshold hits;omega
    have connectedRetained : ∀ D : Set V,D.ncard<threshold-1 → (G.induce Dᶜ).Connected := by
      intro D few
      apply connected D
      have count := Nat.min_le_left (mode.routes) (p+1)
      unfold threshold hits at few
      omega
    have spanRoom : EvenCyclicDepartureCapacity.Enough p (span mode p) (threshold-1) := by
      exact Or.inr (by simpa only [threshold,Nat.add_sub_cancel] using space)
    obtain ⟨i,j,far,near,q,qlong,Q,apart,enter,leave⟩ :=
      OddSelectExteriorRoutes.route_from_block G connectedRetained P block large room
        (EvenCyclicDepartureCapacity.select (by omega) wide spanRoom)
    refine absent (closer qlong Q apart ?_ i j far near enter leave)
    intro r rlo rhi R disjoint
    have bit := List.all_eq_true.mp cells (r-7) (List.mem_range.mpr (by omega))
    change cell mode p (7+(r-7))=true at bit
    rw [show 7+(r-7)=r by omega] at bit
    obtain ⟨i,_,existsSector⟩ := List.any_eq_true.mp bit
    let a := 4+i
    obtain ⟨first,second⟩ := (of_decide_eq_true existsSector : Budget mode p r a (mode.stock))
    have lowerA : 4≤a := by dsimp [a];omega
    have step := Nat.mul_le_mul_left (a-4) degree
    have multiplier : a*δ=4*δ+(a-4)*δ := by
      calc
        a*δ = (4+(a-4))*δ := congrArg (fun n=>n*δ) (by omega)
        _ = _ := Nat.add_mul _ _ _
    apply TriangleFreeLongSparseSectors.extend G minimum P R disjoint free rlo
    exact ⟨a,lowerA,by omega,by omega⟩
  rcases BicycleLengthBound.path_length_cases G minimum P absent small with all|few <;> omega


theorem extend {V : Type} [Fintype V] {p δ : Nat} (G : SimpleGraph V) (mode : Mode)
    (stockFloor : 28≤mode.stock) (degree : mode.stock≤δ)
    (dense : Fintype.card V+mode.margin≤4*δ) (ambient : 49≤Fintype.card V)
    (minimum : ∀ v,δ≤TwoPathExtension.degree G.Adj v)
    (connected : ∀ D : Set V,D.ncard<mode.routes → (G.induce Dᶜ).Connected)
    (free : ∀ x y z,G.Adj x y→G.Adj x z→¬G.Adj y z)
    (P : Path G.Adj (p+1)) (start : 3≤p) (last : p≤41) (ready : check mode p=true) : Extends P := by
  unfold check at ready
  rcases Bool.or_eq_true_iff.mp ready with short | all
  · rcases (of_decide_eq_true short : ShortReady mode p) with
      ⟨roof,stockReady,marg,budget⟩ | ⟨roof,stockReady,marg,routesReady,budget⟩ |
        ⟨roof,stockReady,marg,routesReady⟩
    · exact Odd27TriangleShortConnectivity5.extend G minimum (by omega) marg dense budget
        connected P start roof
    · exact TriangleShortMarginGeometry.extend G (by omega) marg dense (by omega) minimum
        routesReady budget connected free P start roof
    exact Odd26TriangleVeryShort9.extend G (by omega) (by omega) (by omega) minimum
      (fun D few=>connected D (few.trans_le routesReady)) free P start roof
  obtain ⟨geometryAndClose,cells⟩ := Bool.and_eq_true_iff.mp all
  obtain ⟨geometry,closure⟩ := Bool.and_eq_true_iff.mp geometryAndClose
  have closing : CloseReady mode p := of_decide_eq_true closure
  refine through_route G mode stockFloor degree dense ambient minimum connected free P start last
    (of_decide_eq_true geometry) cells ?_
  intro q qlong Q apart longer i j far near enter leave
  rcases closing with ⟨longEnough,margin5,stockRoom⟩ | ⟨farPath,margin6,room⟩ | ⟨margin9,stockRoom⟩
  · exact Odd27TriangleClose5.close_detour G minimum (by omega) longEnough (by omega)
      free qlong P Q apart longer i j far near enter leave
  · have room' : p+15≤2*δ ∨ (Fintype.card V+9≤4*δ ∧ p+7≤2*δ) := by
      rcases room with usual | ⟨more,small⟩
      · exact Or.inl (by omega)
      exact Or.inr ⟨by omega, by omega⟩
    exact TriangleCloseFar6.close_detour G minimum (by omega) farPath room'
      free qlong P Q apart longer i j far near enter leave
  exact Odd33TriangleClose9.close_detour G Odd33TriangleFive9.extend
    Odd33TriangleSix9.extend minimum (by omega) (by omega) free qlong P Q apart
    longer i j far near enter leave

#print axioms through_route
#print axioms extend
end Erdos556External.Odd22TriangleAdvance
