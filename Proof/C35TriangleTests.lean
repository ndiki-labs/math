module
public meta import Lean.PrivateName
import all OddShortFan
import all Odd22TriangleAdvance
import all C41TriangleClose
import all C43TriangleCloseSliding
import all Erdos556External.TriangleEvenCycle116

-- C35TriangleAdvance
section
namespace Erdos556External.C35TriangleAdvance
open SimpleGraph Erdos556.OddWindows PathExtension TwoPathExtension
open Odd22TriangleAdvance (Mode hits span cell Budget ShortReady)
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 3500000

def CloseReady (mode : Mode) (p : Nat) : Prop :=
  (11≤p ∧ 5≤mode.margin ∧ p+27≤2*mode.stock) ∨
  (34≤p ∧ 6≤mode.margin ∧ (p+15≤2*mode.stock ∨ 9≤mode.margin ∧ p+7≤2*mode.stock)) ∨
  (((7≤mode.margin ∧ 29≤p) ∨ (8≤mode.margin ∧ 24≤p)) ∧ p+15≤2*mode.stock) ∨
  (9≤mode.margin ∧ p+17≤2*mode.stock)

instance (mode : Mode) (p : Nat) : Decidable (CloseReady mode p) := by
  unfold CloseReady
  infer_instance

def DirectShort (mode : Mode) (p : Nat) : Prop := p+3≤mode.stock ∧ p+5≤mode.margin

instance (mode : Mode) (p : Nat) : Decidable (DirectShort mode p) := by
  unfold DirectShort
  infer_instance

macro "c35HistoricalShort%" : term => pure (Lean.mkIdent (Lean.mkPrivateNameCore
  `Erdos556External.TriangleEvenCycle116 `Erdos556External.TriangleEvenCycle116.short_extension))

def FanReady (mode : Mode) (p : Nat) : Prop :=
  p+9≤mode.stock ∧ 5*((p+2)/2)<mode.stock+p+1+mode.margin ∧ 2*p+4<mode.routes+mode.margin

instance (mode : Mode) (p : Nat) : Decidable (FanReady mode p) := by
  unfold FanReady
  infer_instance

def check (mode : Mode) (p : Nat) : Bool :=
  (decide (FanReady mode p) || decide (DirectShort mode p) || decide (ShortReady mode p)) ||
    (decide (6≤hits mode p ∧ 8≤span mode p ∧
       EvenCyclicDepartureCapacity.blockCapacity p (span mode p)<hits mode p ∧
       p+5≤4*(mode.stock-hits mode p)) && decide (CloseReady mode p) &&
      (List.range (span mode p-8)).all (fun i=>cell mode p (7+i)))

theorem through_route {V : Type} [Fintype V] {p δ : Nat} (G : SimpleGraph V) (mode : Mode)
    (stockFloor : 23≤mode.stock) (degree : mode.stock≤δ)
    (dense : Fintype.card V+mode.margin≤4*δ) (ambient : 49≤Fintype.card V)
    (minimum : ∀ v,δ≤TwoPathExtension.degree G.Adj v)
    (connected : ∀ D : Set V,D.ncard<mode.routes → (G.induce Dᶜ).Connected)
    (free : ∀ x y z,G.Adj x y→G.Adj x z→¬G.Adj y z)
    (P : Path G.Adj (p+1)) (start : 3≤p) (last : p≤31)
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
    (stockFloor : 23≤mode.stock) (degree : mode.stock≤δ)
    (dense : Fintype.card V+mode.margin≤4*δ) (ambient : 49≤Fintype.card V)
    (minimum : ∀ v,δ≤TwoPathExtension.degree G.Adj v)
    (connected : ∀ D : Set V,D.ncard<mode.routes → (G.induce Dᶜ).Connected)
    (free : ∀ x y z,G.Adj x y→G.Adj x z→¬G.Adj y z)
    (P : Path G.Adj (p+1)) (start : 3≤p) (last : p≤31) (ready : check mode p=true) : Extends P := by
  unfold check at ready
  rcases Bool.or_eq_true_iff.mp ready with short | all
  · rcases Bool.or_eq_true_iff.mp short with direct | short
    · rcases Bool.or_eq_true_iff.mp direct with fresh | direct
      · obtain ⟨small,cost,price⟩ := (of_decide_eq_true fresh : FanReady mode p)
        exact OddShortFan.extend G minimum (by omega) (by omega) dense price connected P start
      obtain ⟨stockRoom,rich⟩ := (of_decide_eq_true direct : DirectShort mode p)
      exact c35HistoricalShort% G minimum P start (by omega) (by omega)
    rcases (of_decide_eq_true short : ShortReady mode p) with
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
  rcases closing with ⟨longEnough,margin5,stockRoom⟩ | ⟨farPath,margin6,room⟩ |
    ⟨payment,stockRoom⟩ | ⟨margin9,stockRoom⟩
  · exact C41TriangleClose.close5 G minimum (by omega) longEnough (by omega)
      free qlong P Q apart longer i j far near enter leave
  · have room' : p+15≤2*δ ∨ (Fintype.card V+9≤4*δ ∧ p+7≤2*δ) := by
      rcases room with usual | ⟨more,small⟩
      · exact Or.inl (by omega)
      exact Or.inr ⟨by omega, by omega⟩
    exact TriangleCloseFar6.close_detour G minimum (by omega) farPath room'
      free qlong P Q apart longer i j far near enter leave
  · exact C43TriangleCloseSliding.close_detour G minimum dense payment (by omega)
        free qlong P Q apart longer i j far near enter leave
  exact Odd33TriangleClose9.close_detour G Odd33TriangleFive9.extend
    Odd33TriangleSix9.extend minimum (by omega) (by omega) free qlong P Q apart
    longer i j far near enter leave

#print axioms through_route
#print axioms extend
end Erdos556External.C35TriangleAdvance
end

-- C35TriangleModes
section
namespace Erdos556External.C35TriangleModes
open Odd22TriangleAdvance (Mode)
open C35TriangleAdvance (check)
set_option autoImplicit false
set_option maxRecDepth 32768
set_option maxHeartbeats 0

structure Table where
  mode : Mode
  roof : Nat

def pathChecks (entry : Table) : Bool :=
  (List.range (entry.roof-2)).all fun p=>check entry.mode (p+3)

theorem at_path (entry : Table) (checks : pathChecks entry=true) {p : Nat} (lo : 3≤p)
    (hi : p≤entry.roof) : check entry.mode p=true := by
  have result := List.all_eq_true.mp checks (p-3) (List.mem_range.mpr (by omega))
  simpa only [show p-3+3=p by omega] using result

def catalogue : List Table :=
  [⟨⟨10,24,32⟩,30⟩, ⟨⟨11,24,29⟩,30⟩, ⟨⟨12,24,28⟩,30⟩, ⟨⟨12,24,30⟩,31⟩, ⟨⟨13,23,11⟩,30⟩, ⟨⟨13,24,27⟩,31⟩, ⟨⟨13,25,10⟩,30⟩, ⟨⟨14,23,10⟩,31⟩, ⟨⟨14,25,9⟩,31⟩, ⟨⟨15,24,9⟩,31⟩, ⟨⟨17,27,8⟩,31⟩, ⟨⟨18,28,7⟩,31⟩, ⟨⟨19,29,6⟩,31⟩, ⟨⟨20,29,5⟩,31⟩]

def Fits (actual : Mode) (needed : Nat) (candidate : Table) : Prop :=
  candidate.mode.routes≤actual.routes ∧ candidate.mode.stock≤actual.stock ∧
    candidate.mode.margin≤actual.margin ∧ needed≤candidate.roof

instance (actual : Mode) (needed : Nat) (candidate : Table) :
    Decidable (Fits actual needed candidate) := by
  unfold Fits
  infer_instance

def possible (actual : Mode) (needed : Nat) : Bool :=
  catalogue.any fun e=>decide (Fits actual needed e)

private theorem every (i : Fin 14) :
    let entry := catalogue.get ⟨i.val,by change i.val<14;exact i.isLt⟩
    (pathChecks entry && decide (23≤entry.mode.stock))=true := by
  fin_cases i <;> decide +kernel

def Supported (actual : Mode) (needed : Nat) : Prop :=
  ∃ e, Fits actual needed e ∧ 23≤e.mode.stock ∧ ∀ p : Nat, 3≤p → p≤needed → check e.mode p=true

theorem supported (actual : Mode) (needed : Nat) (found : possible actual needed=true) :
    Supported actual needed := by
  obtain ⟨m,listed,fit⟩ := List.any_eq_true.mp found
  obtain ⟨j,same⟩ := List.mem_iff_get.mp listed
  let i : Fin 14 := ⟨j.val,by have h:=j.isLt; change j.val<14 at h;exact h⟩
  have proof := every i
  change (pathChecks (catalogue.get j) && decide (23≤(catalogue.get j).mode.stock))=true at proof
  rw [same] at proof
  have fits : Fits actual needed m := of_decide_eq_true fit
  obtain ⟨coverage,floor⟩ := Bool.and_eq_true_iff.mp proof
  exact ⟨m,fits,of_decide_eq_true floor,fun p lo hi=>at_path m coverage lo (hi.trans fits.2.2.2)⟩

#print axioms supported
end Erdos556External.C35TriangleModes
end
