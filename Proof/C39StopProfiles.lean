module
import all OddFlexibleTwoCuts
import all OddGeneralActualLayerStop

namespace Erdos556External.C39StopProfiles

open OddGeneralLayerSchedule
open Odd62LayerSchedule (baseline scheduleOK)
set_option autoImplicit false
set_option maxRecDepth 16384

def first : Profile :=
  ⟨19,3876,112,[88,100,108,111,112],by decide +kernel,by decide,by decide,by decide +kernel⟩

def secondMinimum : Profile :=
  ⟨19,3810,111,[87,98,106,109,111],by decide +kernel,by decide,by decide,by decide +kernel⟩

def secondHigh : Profile :=
  ⟨19,3820,111,[87,98,106,110,111],by decide +kernel,by decide,by decide,by decide +kernel⟩

theorem first_stop : OddFlexibleTwoCuts.StopFromDeparture 19 3876 :=
  OddGeneralActualLayerStop.from_initial first

theorem second_minimum_stop : OddFlexibleTwoCuts.StopFromDeparture 19 3810 :=
  OddGeneralActualLayerStop.from_initial secondMinimum

theorem second_high_stop : OddFlexibleTwoCuts.StopFromDeparture 19 3820 :=
  OddGeneralActualLayerStop.from_initial secondHigh

private def orderWitness : Nat → Nat
  | 0 => 75
  | 1 => 87
  | 2 => 98
  | 3 => 105
  | 4 => 109
  | n+5 => 110+2*n

/-- The existing budget alone at floor 3809 cannot force a sparse stage at order 110
    within the 14 stages allowed by the path invariant. -/
theorem old_budget_obstruction :
    ∃ order : Nat → Nat,75≤order 0 ∧
      (∀ j,order j≤order (j+1)) ∧
      (∀ j,j≤14 → order j<114 → 3809≤baseline 19 (order j)+71*(order (j+1)-order j)) ∧
      (∀ j,j≤14 → order j<129) ∧
      (∀ j,j≤14 → 110≤order j → 1<order (j+1)-order j) := by
  refine ⟨orderWitness,by decide,?_,?_,?_,?_⟩
  · intro j
    match j with
    | 0 | 1 | 2 | 3 | 4 => decide
    | n+5 =>
      change 110+2*n≤110+2*(n+1)
      omega
  · intro j inRange
    have checked := (by decide +kernel :
      ∀ i : Fin 15,orderWitness i.val<114 →
        3809≤baseline 19 (orderWitness i.val)+71*(orderWitness (i.val+1)-orderWitness i.val))
    exact checked ⟨j,by omega⟩
  · intro j inRange
    have checked := (by decide +kernel : ∀ i : Fin 15,orderWitness i.val<129)
    exact checked ⟨j,by omega⟩
  · intro j inRange
    have checked := (by decide +kernel :
      ∀ i : Fin 15,110≤orderWitness i.val → 1<orderWitness (i.val+1)-orderWitness i.val)
    exact checked ⟨j,by omega⟩

def stageSaving (t : Nat) : Nat := if t=98 ∨ t=109 then 4 else 0

theorem second_schedule_rows :
    (List.zip [75,87,98,106,109] [87,98,106,109,111]).all
      (fun (low, next) => (List.range (111-low)).all fun i =>
        let t := low+i
        decide (baseline 19 t+71*(next-1-t)<3806+stageSaving t)=true)=true := by
  decide +kernel

theorem weaker_target_schedule : scheduleOK 19 3806 109 75 [87,98,105,109]=true := by
  decide +kernel

#print axioms first_stop
#print axioms second_minimum_stop
#print axioms old_budget_obstruction
#print axioms second_schedule_rows
#print axioms weaker_target_schedule
#print axioms second_high_stop
end Erdos556External.C39StopProfiles
