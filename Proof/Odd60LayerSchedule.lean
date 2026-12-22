module
import all Odd62LayerSchedule

/-! Checked stopping schedules for both dense colours at m=60 and 61.
The recurrence and sparse-stage theorem are those of Odd62LayerSchedule. -/
namespace Erdos556External.Odd60LayerSchedule

open Odd62LayerSchedule (scheduleOK sparse_stage_of_schedule outsideCap baseline)
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 1000000

inductive Profile
  | c121First | c121Second | c123First | c123Second
  deriving DecidableEq

def Profile.m : Profile → Nat
  | .c121First | .c121Second => 60
  | .c123First | .c123Second => 61

def Profile.edgeFloor : Profile → Nat
  | .c121First => 38480
  | .c121Second => 37849
  | .c123First => 39772
  | .c123Second => 39120

def Profile.target : Profile → Nat
  | .c121First => 352
  | .c121Second => 348
  | .c123First => 357
  | .c123Second => 353

def Profile.steps : Profile → List Nat
  | .c121First => [279,315,338,349,352]
  | .c121Second => [276,310,333,344,348]
  | .c123First => [284,320,343,354,357]
  | .c123Second => [281,315,338,349,353]

def Profile.bound (p : Profile) : Nat :=
  p.steps.length+(7*p.m-4-p.target+1)/2

theorem Profile.schedule (p : Profile) :
    scheduleOK p.m p.edgeFloor p.target (4*p.m-1) p.steps=true := by
  cases p <;> decide +kernel

theorem Profile.bound_le (p : Profile) : p.bound≤41 ∧ p.bound≤p.m-5 := by
  cases p <;> decide +kernel

theorem Profile.target_enough (p : Profile) :
    23*p.m/4+1≤p.target ∧ 4*p.m+6≤p.target ∧ 10≤p.m := by
  cases p <;> decide +kernel

private def Profile.shoreCheck (p : Profile) : Bool :=
  (List.range (6*p.m-p.target)).all fun i =>
    let t := p.target+i
    let outside := 8*p.m+1-t
    decide ((2*p.m+3)*(t-(2*p.m+3))+outside+(4*p.m-5)+outsideCap p.m outside<p.edgeFloor)

private theorem Profile.shore_checked (p : Profile) : p.shoreCheck=true := by
  cases p <;> decide +kernel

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
  sparse_stage_of_schedule p.schedule p.bound_le.2 order initial monotone budget noLarge

#print axioms Profile.schedule
#print axioms Profile.bound_le
#print axioms Profile.small_shore_excluded
#print axioms Profile.sparse_stage

end Erdos556External.Odd60LayerSchedule
