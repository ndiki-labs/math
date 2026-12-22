module
import all TeamC32LongDetours
import all Erdos556External.EvenAdaptiveDetourNumbers

namespace Erdos556External.C39DeparturePlan
set_option autoImplicit false

abbrev LongMargin := TeamC32LongDetours.LongMargin

def blockChoice (d p threshold : Nat) : Nat :=
  if p=36 ∧ d=26 ∧ threshold=18 then 15 else
  let old := max 7 (threshold-1)
  if p+5 ≤ 4*((d-1)-(old-1)) then old else max 7 (threshold-2)

structure PathPlan (s d links p : Nat) where
  threshold : Nat
  width : Nat
  block : Nat
  large : 7 ≤ threshold
  connected : threshold ≤ links
  fits : threshold ≤ p+2
  wide : 8 ≤ width
  tight : 4*d ≤ s+5 → width=8
  blockLarge : 7 ≤ block
  blockRoom : threshold-1 ≤ block+2
  margin : p+5 ≤ 4*((d-1)-(block-1))
  stockFit : (p+2)/2 ≤ d-1
  ear : (threshold-1 ≤ block+1 ∧ (threshold-1 ≤ block ∨ s-1 < p+1+block+block*((d-1)-(p+2)/2))) ∨ (p=36 ∧ d=26 ∧ s≤95 ∧ threshold=18 ∧ block=15)
  departs : EvenCyclicDepartureCapacity.Enough p width (threshold-1)
  detours : ∀ q, 7 ≤ q → q+2 ≤ width → ∃ a, 4 ≤ a ∧ a ≤ 6 ∧ LongMargin s d p q a

def pathRow (s d links p threshold width : Nat) : Bool :=
  let block := blockChoice d p threshold
  decide (7 ≤ threshold ∧ threshold ≤ links ∧ threshold ≤ p+2 ∧ 8 ≤ width ∧
    (4*d ≤ s+5 → width=8) ∧ 7 ≤ block ∧ threshold-1 ≤ block+2 ∧
    p+5 ≤ 4*((d-1)-(block-1)) ∧ (p+2)/2 ≤ d-1 ∧
    ((threshold-1 ≤ block+1 ∧ (threshold-1 ≤ block ∨ s-1 < p+1+block+block*((d-1)-(p+2)/2))) ∨ (p=36 ∧ d=26 ∧ s≤95 ∧ threshold=18 ∧ block=15)) ∧
    EvenCyclicDepartureCapacity.Enough p width (threshold-1)) &&
    (List.range (width-8)).all (fun j => TeamC32LongDetours.detour s d p (7+j))

def path_row_sound {s d links p threshold width : Nat}
    (checked : pathRow s d links p threshold width=true) :
    PathPlan s d links p := by
  unfold pathRow at checked
  obtain ⟨row, detours⟩ := Bool.and_eq_true_iff.mp checked
  obtain ⟨large, connected, fits, wide, tight, blockLarge, blockRoom, margin, stockFit, ear, departs⟩ :=
    of_decide_eq_true row
  refine ⟨threshold,width,blockChoice d p threshold,large,connected,fits,wide,tight,blockLarge,
    blockRoom,margin,stockFit,ear,departs,?_⟩
  intro q long budget
  have test := List.all_eq_true.mp detours (q-7) (List.mem_range.mpr (by omega))
  rw [show 7+(q-7)=q by omega] at test
  exact TeamC32LongDetours.detour_sound test


end Erdos556External.C39DeparturePlan
