module
import Lean.Elab.Tactic.Omega
import Lean.Elab.Tactic.Decide

/-!
The four early growth schedules of the private 62–63 ramp.
The arithmetic below models the edge cap on the actual exterior. The
transport theorem consumes a genuine edge budget for each actual layer.
-/
namespace Erdos556External.Odd62LayerSchedule

set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 1000000

def chooseTwo (n : Nat) : Nat := n*(n-1)/2

def outsideCap (m p : Nat) : Nat :=
  if p≤2*m then chooseTwo p
  else chooseTwo (2*m)+chooseTwo (p-2*m+1)

def baseline (m t : Nat) : Nat :=
  let p := 8*m+1-t
  t*t/4+p+outsideCap m p

def stepOK (m edgeFloor target prior next : Nat) : Bool :=
  decide (next≤target) &&
    (List.range (target-prior)).all fun i =>
      let t := prior+i
      decide (baseline m t+(4*m-5)*(next-1-t)<edgeFloor)

def scheduleOK (m edgeFloor target : Nat) : Nat → List Nat → Bool
  | prior, [] => decide (target≤prior)
  | prior, next::tail =>
    stepOK m edgeFloor target prior next && scheduleOK m edgeFloor target next tail

private theorem advance_of_check {m edgeFloor target prior next t u : Nat}
    (check : stepOK m edgeFloor target prior next=true)
    (low : prior≤t) (monotone : t≤u)
    (budget : t<target → edgeFloor≤baseline m t+(4*m-5)*(u-t)) :
    next≤u := by
  obtain ⟨roof, rows⟩ := Bool.and_eq_true_iff.mp check
  have targetRoof : next≤target := of_decide_eq_true roof
  by_cases final : next≤u
  · exact final
  have early : t<target := by omega
  have domain : t-prior∈List.range (target-prior) := List.mem_range.mpr (by omega)
  have row := List.all_eq_true.mp rows (t-prior) domain
  rw [show prior+(t-prior)=t by omega] at row
  have strict := of_decide_eq_true row
  have compare := Nat.mul_le_mul_left (4*m-5) (show u-t≤next-1-t by omega)
  have actual := budget early
  omega

private theorem reach_target_aux
    {m edgeFloor target : Nat} (order : Nat → Nat)
    (monotone : ∀ j, order j≤order (j+1))
    (budget : ∀ j, j≤m-5 → order j<target →
      edgeFloor≤baseline m (order j)+(4*m-5)*(order (j+1)-order j))
    (steps : List Nat) {j prior : Nat}
    (check : scheduleOK m edgeFloor target prior steps=true)
    (room : j+steps.length≤m-5)
    (low : prior≤order j) : target≤order (j+steps.length) := by
  induction steps generalizing j prior with
  | nil =>
    have done : target≤prior := of_decide_eq_true (by simpa [scheduleOK] using check)
    simpa using Nat.le_trans done low
  | cons next tail ih =>
    obtain ⟨step,rest⟩ := Bool.and_eq_true_iff.mp check
    have advance := advance_of_check step low (monotone j) (budget j (by simp at room;omega))
    have nextRoom : j+1+tail.length≤m-5 := by simpa [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using room
    simpa [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using ih rest nextRoom advance

/-- Consume the checked growth schedule and the exclusion of orders
at least (7m-4) to recruit a sparse layer with the certified stock. -/
theorem sparse_stage_of_schedule
    {m edgeFloor target : Nat} {steps : List Nat}
    (check : scheduleOK m edgeFloor target (4*m-1) steps=true)
    (room : steps.length+(7*m-4-target+1)/2≤m-5)
    (order : Nat → Nat)
    (initial : 4*m-1≤order 0)
    (monotone : ∀ j,order j≤order (j+1))
    (budget : ∀ j, j≤m-5 → order j<target →
      edgeFloor≤baseline m (order j)+(4*m-5)*(order (j+1)-order j))
    (noLarge : ∀ j, j≤m-5 → order j<7*m-4) :
    ∃ j, j≤steps.length+(7*m-4-target+1)/2 ∧ target≤order j ∧ order (j+1)-order j≤1 := by
  let a := steps.length
  let b := (7*m-4-target+1)/2
  have first : target≤order a := by
    simpa [a] using reach_target_aux order monotone budget steps check (by simp;omega) initial
  by_cases found : ∃ j, j≤a+b ∧ target≤order j ∧ order (j+1)-order j≤1
  · exact found
  exfalso
  have climb (k : Nat) (bound : k≤b) : target+2*k≤order (a+k) := by
    induction k with
    | zero => simpa using first
    | succ k ih =>
      have prev := ih (by omega)
      have step : 1<order (a+k+1)-order (a+k) := by
        by_cases small : order (a+k+1)-order (a+k)≤1
        · exact False.elim (found ⟨a+k,by omega,by omega,small⟩)
        · omega
      have equiv : a+(k+1)=a+k+1 := by omega
      rw [equiv]
      omega
  have last := climb b (Nat.le_refl _)
  have strict := noLarge (a+b) room
  dsimp [b] at last strict
  omega

inductive Profile
  | c125First | c125Second | c127First | c127Second
  deriving DecidableEq

def Profile.m : Profile → Nat
  | .c125First | .c125Second => 62
  | .c127First | .c127Second => 63

def Profile.edgeFloor : Profile → Nat
  | .c125First => 41086
  | .c125Second => 40413
  | .c127First => 42420
  | .c127Second => 41726

def Profile.target : Profile → Nat
  | .c125First => 365
  | .c125Second => 361
  | .c127First => 371
  | .c127Second => 367

def Profile.steps : Profile → List Nat
  | .c125First => [288,325,349,360,364,365]
  | .c125Second => [286,321,344,355,359,361]
  | .c127First => [293,330,354,366,370,371]
  | .c127Second => [290,325,349,361,365,367]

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

end Erdos556External.Odd62LayerSchedule
