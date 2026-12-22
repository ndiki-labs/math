module
import all Odd62LayerSchedule

/-! A checked stopping schedule for an odd-cycle ramp.
The recurrence and sparse-stage theorem are those of Odd62LayerSchedule. -/
namespace Erdos556External.OddGeneralLayerSchedule

open Odd62LayerSchedule (scheduleOK sparse_stage_of_schedule outsideCap baseline)
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 1000000

def shoreCheck (m edgeFloor target : Nat) : Bool :=
  (List.range (6*m-target)).all fun i =>
    let t := target+i
    let outside := 8*m+1-t
    decide ((2*m+3)*(t-(2*m+3))+outside+(4*m-5)+outsideCap m outside<edgeFloor)

structure Profile where
  m : Nat
  edgeFloor : Nat
  target : Nat
  steps : List Nat
  schedule : scheduleOK m edgeFloor target (4*m-1) steps=true
  room : steps.length+(7*m-4-target+1)/2≤m-5
  target_enough : 23*m/4+1≤target ∧ 4*m+6≤target ∧ 10≤m
  shore_checked : shoreCheck m edgeFloor target=true

def Profile.bound (p : Profile) : Nat := p.steps.length+(7*p.m-4-p.target+1)/2

theorem Profile.bound_le (p : Profile) : p.bound≤p.m-5 := p.room

theorem Profile.small_shore_excluded (p : Profile) {t : Nat}
    (lower : p.target≤t) (upper : t<6*p.m) :
    (2*p.m+3)*(t-(2*p.m+3))+(8*p.m+1-t)+(4*p.m-5)+outsideCap p.m (8*p.m+1-t)<p.edgeFloor := by
  have member : t-p.target∈List.range (6*p.m-p.target) := List.mem_range.mpr (by omega)
  have row := List.all_eq_true.mp p.shore_checked (t-p.target) member
  rw [show p.target+(t-p.target)=t by omega] at row
  exact of_decide_eq_true row

theorem Profile.sparse_stage (p : Profile) (order : Nat → Nat)
    (initial : 4*p.m-1≤order 0)
    (monotone : ∀ j,order j≤order (j+1))
    (budget : ∀ j, j≤p.m-5 → order j<p.target →
      p.edgeFloor≤baseline p.m (order j)+(4*p.m-5)*(order (j+1)-order j))
    (noLarge : ∀ j,j≤p.m-5 → order j<7*p.m-4) :
    ∃ j, j≤p.bound ∧ p.target≤order j ∧ order (j+1)-order j≤1 :=
  sparse_stage_of_schedule p.schedule p.bound_le order initial monotone budget noLarge

#print axioms Profile.bound_le
#print axioms Profile.small_shore_excluded
#print axioms Profile.sparse_stage

end Erdos556External.OddGeneralLayerSchedule
