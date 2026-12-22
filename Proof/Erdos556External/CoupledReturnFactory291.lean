module
import all Erdos556External.ActualCoupledRecruitment291
import all Erdos556External.CoupledReserve291

/-! Private R70 necessary real return construction, Christian Hissibini.
Source r85 coupled return: one actual W/old-anchor set and two disjoint
reserves are fixed BEFORE all future attached paths. Free orders may be
unequal. Full real graph and the original strict marks are retained.
This is the constructor from the recruited spine and explicit numeric
reserve guards; recruiting those guards on ALL actualm,p remains OPEN.
Consumer CoupledOddBand291. No Ramsey/admission claim from this module.
-/
namespace Erdos556External.CoupledReturnFactory291
open Erdos556 Erdos556Splices BipartiteLayerTransport DominantBudgetRecruitment
open CommonNeighbourPools ReserveWindow798 SevenPivotOrder ActualTailReturnFactory
open CoupledAdaptiveFrame291
open CoupledRecruitmentProfiles291 (g rho R0)
open ActualCoupledRecruitment291 (Spine)
set_option autoImplicit false
set_option maxRecDepth 16384

def Ready {N g : Nat} (D : Nat) (colour : EdgeColouring N) (c : Fin 3)
    (W : Fin g → Fin N) (free : List (Fin N)) : Prop :=
  ∀ inside : OddWindows.Path (fun x y=>colour x y=c) (D+1),
    (∀ j,inside.vertex j∈free) → ∀ u v : Fin g,u≠v →
      colour (inside.vertex ⟨D,by omega⟩) (W u)=c →
      colour (W v) (inside.vertex ⟨0,by omega⟩)=c → Nonempty (OddReturn.ReturnFor colour c inside W)

structure Factory {m : Nat} {colour : EdgeColouring (8*m+1)}
    (F : ActualSaturatedStage291.StageData colour)
    (frame : CleanCut colour F.red F.green F.blue (cut F) (outer F)
      (2*g m (outer F).length-3)) (free : Bool → Nat) where
  spine : Spine F frame
  reserve : Bool → List (Fin (8*m+1))
  reserveDistinct : ∀ side,(reserve side).Nodup
  reservesApart : Disjoint (reserve false) (reserve true)
  reserveInside : ∀ side,reserve side⊆freePool (pool frame.clean) spine.banned (sideTest frame.clean side)
  freeSize : ∀ side,
    (DistinctRepresentatives.available (freePool (pool frame.clean) spine.banned (sideTest frame.clean side))
      (reserve side)).length=free side
  returns : ∀ side,Ready (2*m+1-2*g m (outer F).length) colour spine.chosen spine.W
    (DistinctRepresentatives.available (freePool (pool frame.clean) spine.banned (sideTest frame.clean side))
      (reserve side))

theorem build {m : Nat} (lower : 291≤m) (upper : m≤700)
    {colour : EdgeColouring (8*m+1)} (F : ActualSaturatedStage291.StageData colour)
    (frame : CleanCut colour F.red F.green F.blue (cut F) (outer F)
      (2*g m (outer F).length-3)) (spine : Spine F frame)
    (gUpper : g m (outer F).length≤m) (n0 free : Bool → Nat)
    (sideRoom : ∀ side,n0 side+R0 m (outer F).length≤(frame.clean side).length)
    (profiles : ∀ side,CoupledReserve291.Valid (g m (outer F).length) (n0 side) (free side)
      (CoupledReserve291.ordinaryMarked m (rho m (outer F).length) (R0 m (outer F).length))
      (CoupledReserve291.pivotMarked m (rho m (outer F).length) (R0 m (outer F).length))) :
    Nonempty (Factory F frame free) := by
  classical
  let p:=(outer F).length
  let vertices:=pool frame.clean
  have gBound : g m p≤m := gUpper
  have sumBound : CoupledRecruitmentProfiles291.cutSum m p≤vertices.length :=
    (correlated_clean_bounds F frame).1
  let P:=CoupledRecruitmentProfiles291.contracts lower upper
    (CoupledRecruitmentProfiles291.actual_admissible lower upper F) sumBound
  have room : 0+7≤g m p := by
    have hp : CoupledRecruitmentProfiles291.cover m p+6≤g m p := P.pivotRoom
    have hc : 1≤CoupledRecruitmentProfiles291.cover m p := P.coverPositive
    omega
  have positive : 0<g m p := by omega
  have outsideW : ∀ x∈vertices,∀ i,x≠spine.W i := by
    intro x hx i
    obtain ⟨j,equal⟩:=spine.inJ i
    rw [equal]
    exact frame.outside x hx j
  have covers : ∀ side x,x∈vertices →
      (sideTest frame.clean side x || sideTest frame.clean (!side) x)=true := by
    intro side x hx
    change x∈frame.clean false++frame.clean true at hx
    cases side <;> rcases List.mem_append.mp hx with h|h <;> simp [sideTest,h]
  have separates : ∀ side x,x∈vertices → sideTest frame.clean side x=true →
      sideTest frame.clean (!side) x=false := by
    intro side x _ hx
    have member : x∈frame.clean side:=of_decide_eq_true hx
    have disjoint:=(List.nodup_append.mp frame.distinct).2.2
    cases side
    · have absent : x∉frame.clean true:=fun ht=>disjoint x member x ht rfl
      simp [sideTest,absent]
    · have absent : x∉frame.clean false:=fun ht=>disjoint x ht x member rfl
      simp [sideTest,absent]
  have each : ∀ side,∃ reserve : List (Fin (8*m+1)),reserve.Nodup ∧
      reserve⊆freePool vertices spine.banned (sideTest frame.clean side) ∧
      (reserve++freePool vertices spine.banned (sideTest frame.clean (!side))).Nodup ∧
      (DistinctRepresentatives.available (freePool vertices spine.banned (sideTest frame.clean side)) reserve).length=free side ∧
      RealReserveContext798.ReplacementContract colour spine.chosen spine.banned reserve
        (freePool vertices spine.banned (sideTest frame.clean side)) spine.W 0 room := by
    intro side
    have loss:=RecruitedReturn798.freePool_loss vertices spine.banned (sideTest frame.clean side) frame.distinct
    have actualFilter:=actual_side_filter frame.clean frame.distinct side
    have actualSize:=sideRoom side
    have removed:=spine.bannedBudget
    have sideBound : n0 side≤(freePool vertices spine.banned (sideTest frame.clean side)).length := by
      change ((pool frame.clean).filter (sideTest frame.clean side)).length≤_ at loss
      rw [actualFilter] at loss
      omega
    exact CoupledReserve291.reserve_context m (rho m p) (g m p) (R0 m p) (n0 side) (free side) (profiles side)
      vertices spine.banned colour spine.chosen F.symmetric
      (sideTest frame.clean side) (sideTest frame.clean (!side)) frame.distinct (covers side) (separates side)
      removed sideBound spine.W outsideW spine.majority 0 room
      (fun j _ hj=>spine.highDegree j (spine.block j hj))
  let reserve:=fun side=>Classical.choose (each side)
  have spec:=fun side=>Classical.choose_spec (each side)
  have apartReserves : Disjoint (reserve false) (reserve true) := by
    intro x hx y hy equal
    have left:=(mem_freePool vertices spine.banned (sideTest frame.clean false) x).mp ((spec false).2.1 hx)
    have right:=(mem_freePool vertices spine.banned (sideTest frame.clean true) y).mp ((spec true).2.1 hy)
    have leftIn : x∈frame.clean false:=of_decide_eq_true left.2.2
    have rightIn : y∈frame.clean true:=of_decide_eq_true right.2.2
    exact (List.nodup_append.mp frame.distinct).2.2 x leftIn y rightIn equal
  refine ⟨{
    spine:=spine
    reserve:=reserve
    reserveDistinct:=fun side=>(spec side).1
    reservesApart:=apartReserves
    reserveInside:=fun side=>(spec side).2.1
    freeSize:=fun side=>(spec side).2.2.2.1
    returns:=?_ }⟩
  intro side inside pathFree u v differentUV exit enter
  apply ReservedCycleReturn.return_from_reserved_cycle colour spine.chosen F.symmetric vertices spine.banned (reserve side)
    (freePool vertices spine.banned (sideTest frame.clean side)) frame.distinct
    (fun _ hx=>((mem_freePool _ _ _ _).mp hx).1) (fun _ hx=>((mem_freePool _ _ _ _).mp hx).2.1)
    spine.W spine.injective outsideW 0 room (spec side).2.2.2.2 inside (by omega) pathFree
    spine.base spine.baseDistinct spine.baseBanned spine.baseMember
    (by
      intro i hi
      have strong:=spine.strong i hi
      have identity : (2*m+1-2*g m p)+1+(g m p-1)=2*m-g m p+1 := by omega
      change (2*m+1-2*g m p)+1+(g m p-1)≤
        (common vertices colour spine.chosen (spine.W i) (spine.W (next i))).length
      rw [identity]
      exact strong)
    u v differentUV exit enter

#print axioms build
end Erdos556External.CoupledReturnFactory291
