module
import all TeamC32LongDetours
import all Erdos556External.EvenAdaptiveDetourNumbers
import all C35Basis

-- C35DeparturePlan
section
namespace Erdos556External.C35DeparturePlan
set_option autoImplicit false

abbrev LongMargin := TeamC32LongDetours.LongMargin

def blockChoice (d p threshold : Nat) : Nat :=
  if p=32 ∧ d=25 ∧ threshold=18 then 15 else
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
  ear : (threshold-1 ≤ block+1 ∧ (threshold-1 ≤ block ∨ s-1 < p+1+block+block*((d-1)-(p+2)/2))) ∨ (p=32 ∧ d=25 ∧ s≤86 ∧ threshold=18 ∧ block=15)
  departs : EvenCyclicDepartureCapacity.Enough p width (threshold-1)
  detours : ∀ q, 7 ≤ q → q+2 ≤ width → ∃ a, 4 ≤ a ∧ a ≤ 6 ∧ LongMargin s d p q a

def pathRow (s d links p threshold width : Nat) : Bool :=
  let block := blockChoice d p threshold
  decide (7 ≤ threshold ∧ threshold ≤ links ∧ threshold ≤ p+2 ∧ 8 ≤ width ∧
    (4*d ≤ s+5 → width=8) ∧ 7 ≤ block ∧ threshold-1 ≤ block+2 ∧
    p+5 ≤ 4*((d-1)-(block-1)) ∧ (p+2)/2 ≤ d-1 ∧
    ((threshold-1 ≤ block+1 ∧ (threshold-1 ≤ block ∨ s-1 < p+1+block+block*((d-1)-(p+2)/2))) ∨ (p=32 ∧ d=25 ∧ s≤86 ∧ threshold=18 ∧ block=15)) ∧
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


end Erdos556External.C35DeparturePlan
end

-- C35OrdinaryPathNumbers
section
namespace Erdos556External.C35OrdinaryPathNumbers
open Odd17Ramp Odd17LateRows
set_option autoImplicit false

def Ready (s : Nat) : Prop :=
  ∀ p,16≤p → p≤32 → Nonempty (C35DeparturePlan.PathPlan s (minimumDegree 17 s) (links s) p)

def cell (table : Array (Nat×Nat)) (p : Nat) : Nat×Nat := table[p-16]?.getD (0,0)

def check (s : Nat) (table : Array (Nat×Nat)) : Bool :=
  (List.range 17).all fun i=>
    let p := 16+i
    C35DeparturePlan.pathRow s (minimumDegree 17 s) (links s) p (cell table p).1 (cell table p).2

theorem sound {s : Nat} {table : Array (Nat×Nat)} (valid : check s table=true) : Ready s := by
  intro p low high
  unfold check at valid
  have proof := List.all_eq_true.mp valid (p-16) (List.mem_range.mpr (by omega))
  change C35DeparturePlan.pathRow s (minimumDegree 17 s) (links s) (16+(p-16))
    (cell table (16+(p-16))).1 (cell table (16+(p-16))).2=true at proof
  rw [show 16+(p-16)=p by omega] at proof
  exact ⟨C35DeparturePlan.path_row_sound proof⟩

#print axioms sound
end Erdos556External.C35OrdinaryPathNumbers
end

-- C35OrdinaryPathRows69
section
namespace Erdos556External.C35OrdinaryPathNumbers
set_option maxRecDepth 32768
set_option maxHeartbeats 0

private def cells69 : Array (Nat×Nat) := #[(11,8), (12,8), (13,8), (14,8), (15,8), (15,9), (15,10), (15,11), (15,12), (15,13), (15,14), (15,15), (15,16), (15,17), (15,18), (15,19), (15,20)]
private theorem row69 : Ready 69 := sound (table:=cells69) (by decide +kernel)

private def cells70 : Array (Nat×Nat) := #[(11,8), (12,8), (13,8), (14,8), (15,8), (16,8), (16,9), (16,10), (16,11), (16,12), (16,13), (16,14), (16,15), (16,16), (16,17), (16,18), (16,19)]
private theorem row70 : Ready 70 := sound (table:=cells70) (by decide +kernel)

private def cells71 : Array (Nat×Nat) := #[(11,8), (12,8), (13,8), (14,8), (15,8), (16,8), (16,9), (16,10), (16,11), (16,12), (16,13), (16,14), (16,15), (16,16), (16,17), (16,18), (16,19)]
private theorem row71 : Ready 71 := sound (table:=cells71) (by decide +kernel)

private def cells72 : Array (Nat×Nat) := #[(11,8), (12,8), (13,8), (14,8), (15,8), (16,8), (16,9), (16,10), (16,11), (16,12), (16,13), (16,14), (16,15), (16,16), (16,17), (16,18), (16,19)]
private theorem row72 : Ready 72 := sound (table:=cells72) (by decide +kernel)

private def cells73 : Array (Nat×Nat) := #[(11,8), (12,8), (13,8), (14,8), (15,8), (16,8), (17,8), (17,9), (17,10), (17,11), (17,12), (17,13), (17,14), (17,15), (17,16), (17,17), (17,18)]
private theorem row73 : Ready 73 := sound (table:=cells73) (by decide +kernel)

private def cells74 : Array (Nat×Nat) := #[(11,8), (12,8), (13,8), (14,8), (15,8), (16,8), (17,8), (18,8), (18,8), (18,8), (18,8), (18,8), (18,8), (18,8), (18,8), (18,8), (18,9)]
private theorem row74 : Ready 74 := sound (table:=cells74) (by decide +kernel)

private def cells75 : Array (Nat×Nat) := #[(11,8), (12,8), (13,8), (14,8), (15,8), (16,8), (17,8), (18,8), (18,8), (18,8), (18,8), (18,8), (18,8), (18,8), (18,8), (18,8), (18,9)]
private theorem row75 : Ready 75 := sound (table:=cells75) (by decide +kernel)

private def cells76 : Array (Nat×Nat) := #[(11,8), (12,8), (13,8), (14,8), (15,8), (16,8), (17,8), (18,8), (18,8), (18,8), (18,8), (18,8), (18,8), (18,8), (18,8), (18,8), (18,9)]
private theorem row76 : Ready 76 := sound (table:=cells76) (by decide +kernel)

theorem ready69 (s : Nat) (lo : 69≤s) (hi : s<77) : Ready s := by
  have orders : s=69 ∨ s=70 ∨ s=71 ∨ s=72 ∨ s=73 ∨ s=74 ∨ s=75 ∨ s=76 := by omega
  rcases orders with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact row69
  · exact row70
  · exact row71
  · exact row72
  · exact row73
  · exact row74
  · exact row75
  · exact row76

end Erdos556External.C35OrdinaryPathNumbers
end

-- C35OrdinaryPathRows77
section
namespace Erdos556External.C35OrdinaryPathNumbers
set_option maxRecDepth 32768
set_option maxHeartbeats 0

private def cells77 : Array (Nat×Nat) := #[(11,8), (12,8), (13,8), (14,8), (15,8), (16,8), (17,8), (18,8), (18,8), (18,8), (18,8), (18,8), (18,8), (18,8), (18,8), (18,8), (18,9)]
private theorem row77 : Ready 77 := sound (table:=cells77) (by decide +kernel)

private def cells78 : Array (Nat×Nat) := #[(11,8), (12,8), (13,8), (14,8), (15,8), (16,8), (17,8), (18,8), (18,8), (18,8), (18,8), (18,8), (18,8), (18,8), (18,8), (18,8), (18,9)]
private theorem row78 : Ready 78 := sound (table:=cells78) (by decide +kernel)

private def cells79 : Array (Nat×Nat) := #[(11,8), (12,8), (13,8), (14,8), (15,8), (16,8), (17,8), (18,8), (18,8), (18,8), (18,8), (18,8), (18,8), (18,8), (18,8), (18,8), (18,9)]
private theorem row79 : Ready 79 := sound (table:=cells79) (by decide +kernel)

private def cells80 : Array (Nat×Nat) := #[(11,8), (12,8), (13,8), (14,8), (15,8), (16,8), (16,9), (16,10), (16,11), (16,12), (16,13), (16,14), (16,15), (16,16), (16,17), (16,18), (16,19)]
private theorem row80 : Ready 80 := sound (table:=cells80) (by decide +kernel)

private def cells81 : Array (Nat×Nat) := #[(11,8), (12,8), (13,8), (14,8), (15,8), (16,8), (17,8), (18,8), (18,8), (18,8), (18,8), (18,8), (18,8), (18,8), (18,8), (18,8), (18,9)]
private theorem row81 : Ready 81 := sound (table:=cells81) (by decide +kernel)

private def cells82 : Array (Nat×Nat) := #[(11,8), (12,8), (13,8), (14,8), (15,8), (16,8), (17,8), (18,8), (18,8), (18,8), (18,8), (18,8), (18,8), (18,8), (18,8), (18,8), (18,9)]
private theorem row82 : Ready 82 := sound (table:=cells82) (by decide +kernel)

private def cells83 : Array (Nat×Nat) := #[(11,8), (12,8), (13,8), (14,8), (15,8), (16,8), (17,8), (18,8), (18,8), (18,8), (18,8), (18,8), (18,8), (18,8), (18,8), (18,8), (18,9)]
private theorem row83 : Ready 83 := sound (table:=cells83) (by decide +kernel)

private def cells84 : Array (Nat×Nat) := #[(11,8), (12,8), (13,8), (14,8), (15,8), (16,8), (17,8), (18,8), (18,8), (18,8), (18,8), (18,8), (18,8), (18,8), (18,8), (18,8), (18,9)]
private theorem row84 : Ready 84 := sound (table:=cells84) (by decide +kernel)

theorem ready77 (s : Nat) (lo : 77≤s) (hi : s<85) : Ready s := by
  have orders : s=77 ∨ s=78 ∨ s=79 ∨ s=80 ∨ s=81 ∨ s=82 ∨ s=83 ∨ s=84 := by omega
  rcases orders with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact row77
  · exact row78
  · exact row79
  · exact row80
  · exact row81
  · exact row82
  · exact row83
  · exact row84

end Erdos556External.C35OrdinaryPathNumbers
end

-- C35OrdinaryPathRows85
section
namespace Erdos556External.C35OrdinaryPathNumbers
set_option maxRecDepth 32768
set_option maxHeartbeats 0

private def cells85 : Array (Nat×Nat) := #[(11,8), (12,8), (13,8), (14,8), (15,8), (16,8), (17,8), (18,8), (18,8), (18,8), (18,8), (18,8), (18,8), (18,8), (18,8), (18,8), (18,9)]
private theorem row85 : Ready 85 := sound (table:=cells85) (by decide +kernel)

private def cells86 : Array (Nat×Nat) := #[(11,8), (12,8), (13,8), (14,8), (15,8), (16,8), (17,8), (18,8), (18,8), (18,8), (18,8), (18,8), (18,8), (18,8), (18,8), (18,8), (18,9)]
private theorem row86 : Ready 86 := sound (table:=cells86) (by decide +kernel)

private def cells87 : Array (Nat×Nat) := #[(11,8), (12,8), (13,8), (14,8), (15,8), (16,8), (17,8), (18,8), (18,8), (18,8), (18,8), (18,8), (18,8), (18,8), (18,8), (18,8), (18,9)]
private theorem row87 : Ready 87 := sound (table:=cells87) (by decide +kernel)

private def cells88 : Array (Nat×Nat) := #[(11,8), (12,8), (13,8), (14,8), (15,8), (16,8), (17,8), (18,8), (18,8), (18,8), (18,8), (18,8), (18,8), (18,8), (18,8), (18,8), (18,9)]
private theorem row88 : Ready 88 := sound (table:=cells88) (by decide +kernel)

private def cells89 : Array (Nat×Nat) := #[(11,8), (12,8), (13,8), (14,8), (15,8), (16,8), (17,8), (18,8), (18,8), (18,8), (18,8), (18,8), (18,8), (18,8), (18,8), (18,8), (18,9)]
private theorem row89 : Ready 89 := sound (table:=cells89) (by decide +kernel)

private def cells90 : Array (Nat×Nat) := #[(11,8), (12,8), (13,8), (14,8), (15,8), (16,8), (17,8), (18,8), (18,8), (18,8), (18,8), (18,8), (18,8), (18,8), (18,8), (18,8), (18,9)]
private theorem row90 : Ready 90 := sound (table:=cells90) (by decide +kernel)

private def cells91 : Array (Nat×Nat) := #[(11,8), (12,8), (13,8), (14,8), (15,8), (16,8), (17,8), (18,8), (18,8), (18,8), (18,8), (18,8), (18,8), (18,8), (18,8), (18,8), (18,9)]
private theorem row91 : Ready 91 := sound (table:=cells91) (by decide +kernel)

private def cells92 : Array (Nat×Nat) := #[(11,8), (12,8), (13,8), (14,8), (15,8), (16,8), (17,8), (18,8), (18,8), (18,8), (18,8), (18,8), (18,8), (18,8), (18,8), (18,8), (18,9)]
private theorem row92 : Ready 92 := sound (table:=cells92) (by decide +kernel)

theorem ready85 (s : Nat) (lo : 85≤s) (hi : s<93) : Ready s := by
  have orders : s=85 ∨ s=86 ∨ s=87 ∨ s=88 ∨ s=89 ∨ s=90 ∨ s=91 ∨ s=92 := by omega
  rcases orders with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact row85
  · exact row86
  · exact row87
  · exact row88
  · exact row89
  · exact row90
  · exact row91
  · exact row92

end Erdos556External.C35OrdinaryPathNumbers
end

-- C35OrdinaryPathRows93
section
namespace Erdos556External.C35OrdinaryPathNumbers
set_option maxRecDepth 32768
set_option maxHeartbeats 0

private def cells93 : Array (Nat×Nat) := #[(11,8), (12,8), (13,8), (14,8), (15,8), (16,8), (17,8), (18,8), (18,8), (18,8), (18,8), (18,8), (18,8), (18,8), (18,8), (18,8), (18,9)]
private theorem row93 : Ready 93 := sound (table:=cells93) (by decide +kernel)

private def cells94 : Array (Nat×Nat) := #[(11,8), (12,8), (13,8), (14,8), (15,8), (16,8), (17,8), (18,8), (18,8), (18,8), (18,8), (18,8), (18,8), (18,8), (18,8), (18,8), (18,9)]
private theorem row94 : Ready 94 := sound (table:=cells94) (by decide +kernel)

private def cells95 : Array (Nat×Nat) := #[(11,8), (12,8), (13,8), (14,8), (15,8), (16,8), (17,8), (18,8), (18,8), (18,8), (18,8), (18,8), (18,8), (18,8), (18,8), (18,8), (18,9)]
private theorem row95 : Ready 95 := sound (table:=cells95) (by decide +kernel)

private def cells96 : Array (Nat×Nat) := #[(11,8), (12,8), (13,8), (14,8), (15,8), (16,8), (17,8), (18,8), (18,8), (18,8), (18,8), (18,8), (18,8), (18,8), (18,8), (18,8), (18,9)]
private theorem row96 : Ready 96 := sound (table:=cells96) (by decide +kernel)

private def cells97 : Array (Nat×Nat) := #[(11,8), (12,8), (13,8), (14,8), (15,8), (16,8), (17,8), (18,8), (18,8), (18,8), (18,8), (18,8), (18,8), (18,8), (18,8), (18,8), (18,9)]
private theorem row97 : Ready 97 := sound (table:=cells97) (by decide +kernel)

private def cells98 : Array (Nat×Nat) := #[(11,8), (12,8), (13,8), (14,8), (15,8), (16,8), (17,8), (18,8), (18,8), (18,8), (18,8), (18,8), (18,8), (18,8), (18,8), (18,8), (18,9)]
private theorem row98 : Ready 98 := sound (table:=cells98) (by decide +kernel)

private def cells99 : Array (Nat×Nat) := #[(11,8), (12,8), (13,8), (14,8), (15,8), (16,8), (17,8), (18,8), (18,8), (18,8), (18,8), (18,8), (18,8), (18,8), (18,8), (18,8), (18,9)]
private theorem row99 : Ready 99 := sound (table:=cells99) (by decide +kernel)

private def cells100 : Array (Nat×Nat) := #[(11,8), (12,8), (13,8), (14,8), (15,8), (16,8), (17,8), (18,8), (18,8), (18,8), (18,8), (18,8), (18,8), (18,8), (18,8), (18,8), (18,9)]
private theorem row100 : Ready 100 := sound (table:=cells100) (by decide +kernel)

theorem ready93 (s : Nat) (lo : 93≤s) (hi : s<101) : Ready s := by
  have orders : s=93 ∨ s=94 ∨ s=95 ∨ s=96 ∨ s=97 ∨ s=98 ∨ s=99 ∨ s=100 := by omega
  rcases orders with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact row93
  · exact row94
  · exact row95
  · exact row96
  · exact row97
  · exact row98
  · exact row99
  · exact row100

end Erdos556External.C35OrdinaryPathNumbers
end

-- C35OrdinaryPathRows101
section
namespace Erdos556External.C35OrdinaryPathNumbers
set_option maxRecDepth 32768
set_option maxHeartbeats 0

private def cells101 : Array (Nat×Nat) := #[(11,8), (12,8), (13,8), (14,8), (15,8), (16,8), (17,8), (18,8), (18,8), (18,8), (18,8), (18,8), (18,8), (18,8), (18,8), (18,8), (18,9)]
private theorem row101 : Ready 101 := sound (table:=cells101) (by decide +kernel)

private def cells102 : Array (Nat×Nat) := #[(11,8), (12,8), (13,8), (14,8), (15,8), (16,8), (17,8), (18,8), (18,8), (18,8), (18,8), (18,8), (18,8), (18,8), (18,8), (18,8), (18,9)]
private theorem row102 : Ready 102 := sound (table:=cells102) (by decide +kernel)

private def cells103 : Array (Nat×Nat) := #[(11,8), (12,8), (13,8), (14,8), (15,8), (16,8), (17,8), (18,8), (18,8), (18,8), (18,8), (18,8), (18,8), (18,8), (18,8), (18,8), (18,9)]
private theorem row103 : Ready 103 := sound (table:=cells103) (by decide +kernel)

private def cells104 : Array (Nat×Nat) := #[(11,8), (12,8), (13,8), (14,8), (15,8), (16,8), (17,8), (18,8), (18,8), (18,8), (18,8), (18,8), (18,8), (18,8), (18,8), (18,8), (19,8)]
private theorem row104 : Ready 104 := sound (table:=cells104) (by decide +kernel)

private def cells105 : Array (Nat×Nat) := #[(11,8), (12,8), (13,8), (14,8), (15,8), (16,8), (17,8), (18,8), (18,8), (18,8), (18,8), (18,8), (18,8), (18,8), (18,8), (18,8), (18,9)]
private theorem row105 : Ready 105 := sound (table:=cells105) (by decide +kernel)

private def cells106 : Array (Nat×Nat) := #[(11,8), (12,8), (13,8), (14,8), (15,8), (16,8), (17,8), (18,8), (18,8), (18,8), (18,8), (18,8), (18,8), (18,8), (18,8), (18,8), (18,9)]
private theorem row106 : Ready 106 := sound (table:=cells106) (by decide +kernel)

private def cells107 : Array (Nat×Nat) := #[(11,8), (12,8), (13,8), (14,8), (15,8), (16,8), (17,8), (18,8), (18,8), (18,8), (18,8), (18,8), (18,8), (18,8), (18,8), (18,8), (18,9)]
private theorem row107 : Ready 107 := sound (table:=cells107) (by decide +kernel)

private def cells108 : Array (Nat×Nat) := #[(11,8), (12,8), (13,8), (14,8), (15,8), (16,8), (17,8), (18,8), (18,8), (18,8), (18,8), (18,8), (18,8), (18,8), (18,8), (18,8), (19,8)]
private theorem row108 : Ready 108 := sound (table:=cells108) (by decide +kernel)

theorem ready101 (s : Nat) (lo : 101≤s) (hi : s<109) : Ready s := by
  have orders : s=101 ∨ s=102 ∨ s=103 ∨ s=104 ∨ s=105 ∨ s=106 ∨ s=107 ∨ s=108 := by omega
  rcases orders with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact row101
  · exact row102
  · exact row103
  · exact row104
  · exact row105
  · exact row106
  · exact row107
  · exact row108

end Erdos556External.C35OrdinaryPathNumbers
end

-- C35OrdinaryPathRows109
section
namespace Erdos556External.C35OrdinaryPathNumbers
set_option maxRecDepth 32768
set_option maxHeartbeats 0

private def cells109 : Array (Nat×Nat) := #[(11,8), (12,8), (13,8), (14,8), (15,8), (16,8), (17,8), (18,8), (18,8), (18,8), (18,8), (18,8), (18,8), (18,8), (18,8), (18,8), (19,8)]
private theorem row109 : Ready 109 := sound (table:=cells109) (by decide +kernel)

private def cells110 : Array (Nat×Nat) := #[(11,8), (12,8), (13,8), (14,8), (15,8), (16,8), (17,8), (18,8), (18,8), (18,8), (18,8), (18,8), (18,8), (18,8), (18,8), (18,8), (18,9)]
private theorem row110 : Ready 110 := sound (table:=cells110) (by decide +kernel)

private def cells111 : Array (Nat×Nat) := #[(11,8), (12,8), (13,8), (14,8), (15,8), (16,8), (17,8), (18,8), (18,8), (18,8), (18,8), (18,8), (18,8), (18,8), (18,8), (18,8), (18,9)]
private theorem row111 : Ready 111 := sound (table:=cells111) (by decide +kernel)

private def cells112 : Array (Nat×Nat) := #[(11,8), (12,8), (13,8), (14,8), (15,8), (16,8), (17,8), (18,8), (18,8), (18,8), (18,8), (18,8), (18,8), (18,8), (18,8), (18,8), (19,8)]
private theorem row112 : Ready 112 := sound (table:=cells112) (by decide +kernel)

private def cells113 : Array (Nat×Nat) := #[(11,8), (12,8), (13,8), (14,8), (15,8), (16,8), (17,8), (18,8), (18,8), (18,8), (18,8), (18,8), (18,8), (18,8), (18,8), (18,8), (19,8)]
private theorem row113 : Ready 113 := sound (table:=cells113) (by decide +kernel)

private def cells114 : Array (Nat×Nat) := #[(11,8), (12,8), (13,8), (14,8), (15,8), (16,8), (17,8), (18,8), (18,8), (18,8), (18,8), (18,8), (18,8), (18,8), (18,8), (18,8), (19,8)]
private theorem row114 : Ready 114 := sound (table:=cells114) (by decide +kernel)

private def cells115 : Array (Nat×Nat) := #[(11,8), (12,8), (13,8), (14,8), (15,8), (16,8), (17,8), (18,8), (18,8), (18,8), (18,8), (18,8), (18,8), (18,8), (18,8), (18,8), (18,9)]
private theorem row115 : Ready 115 := sound (table:=cells115) (by decide +kernel)

private def cells116 : Array (Nat×Nat) := #[(11,8), (12,8), (13,8), (14,8), (15,8), (16,8), (17,8), (18,8), (18,8), (18,8), (18,8), (18,8), (18,8), (18,8), (18,8), (18,8), (19,8)]
private theorem row116 : Ready 116 := sound (table:=cells116) (by decide +kernel)

theorem ready109 (s : Nat) (lo : 109≤s) (hi : s<117) : Ready s := by
  have orders : s=109 ∨ s=110 ∨ s=111 ∨ s=112 ∨ s=113 ∨ s=114 ∨ s=115 ∨ s=116 := by omega
  rcases orders with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact row109
  · exact row110
  · exact row111
  · exact row112
  · exact row113
  · exact row114
  · exact row115
  · exact row116

end Erdos556External.C35OrdinaryPathNumbers
end

-- C35OrdinaryPathRows117
section
namespace Erdos556External.C35OrdinaryPathNumbers
set_option maxRecDepth 32768
set_option maxHeartbeats 0

private def cells117 : Array (Nat×Nat) := #[(11,8), (12,8), (13,8), (14,8), (15,8), (16,8), (17,8), (18,8), (18,8), (18,8), (18,8), (18,8), (18,8), (18,8), (18,8), (18,8), (19,8)]
private theorem row117 : Ready 117 := sound (table:=cells117) (by decide +kernel)

private def cells118 : Array (Nat×Nat) := #[(11,8), (12,8), (13,8), (14,8), (15,8), (16,8), (17,8), (18,8), (18,8), (18,8), (18,8), (18,8), (18,8), (18,8), (18,8), (18,8), (19,8)]
private theorem row118 : Ready 118 := sound (table:=cells118) (by decide +kernel)

private def cells119 : Array (Nat×Nat) := #[(11,8), (12,8), (13,8), (14,8), (15,8), (16,8), (17,8), (18,8), (18,8), (18,8), (18,8), (18,8), (18,8), (18,8), (18,8), (18,8), (19,8)]
private theorem row119 : Ready 119 := sound (table:=cells119) (by decide +kernel)

private def cells120 : Array (Nat×Nat) := #[(11,8), (12,8), (13,8), (14,8), (15,8), (16,8), (17,8), (18,8), (18,8), (18,8), (18,8), (18,8), (18,8), (18,8), (18,8), (18,8), (19,8)]
private theorem row120 : Ready 120 := sound (table:=cells120) (by decide +kernel)

private def cells121 : Array (Nat×Nat) := #[(11,8), (12,8), (13,8), (14,8), (15,8), (16,8), (17,8), (18,8), (18,8), (18,8), (18,8), (18,8), (18,8), (18,8), (18,8), (18,8), (19,8)]
private theorem row121 : Ready 121 := sound (table:=cells121) (by decide +kernel)

private def cells122 : Array (Nat×Nat) := #[(11,8), (12,8), (13,8), (14,8), (15,8), (16,8), (17,8), (18,8), (18,8), (18,8), (18,8), (18,8), (18,8), (18,8), (18,8), (18,8), (19,8)]
private theorem row122 : Ready 122 := sound (table:=cells122) (by decide +kernel)

private def cells123 : Array (Nat×Nat) := #[(11,8), (12,8), (13,8), (14,8), (15,8), (16,8), (17,8), (18,8), (18,8), (18,8), (18,8), (18,8), (18,8), (18,8), (18,8), (18,8), (19,8)]
private theorem row123 : Ready 123 := sound (table:=cells123) (by decide +kernel)

private def cells124 : Array (Nat×Nat) := #[(11,8), (12,8), (13,8), (14,8), (15,8), (16,8), (17,8), (18,8), (18,8), (18,8), (18,8), (18,8), (18,8), (18,8), (18,8), (18,8), (19,8)]
private theorem row124 : Ready 124 := sound (table:=cells124) (by decide +kernel)

theorem ready117 (s : Nat) (lo : 117≤s) (hi : s<125) : Ready s := by
  have orders : s=117 ∨ s=118 ∨ s=119 ∨ s=120 ∨ s=121 ∨ s=122 ∨ s=123 ∨ s=124 := by omega
  rcases orders with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact row117
  · exact row118
  · exact row119
  · exact row120
  · exact row121
  · exact row122
  · exact row123
  · exact row124

end Erdos556External.C35OrdinaryPathNumbers
end

-- C35OrdinaryPathRows125
section
namespace Erdos556External.C35OrdinaryPathNumbers
set_option maxRecDepth 32768
set_option maxHeartbeats 0

private def cells125 : Array (Nat×Nat) := #[(11,8), (12,8), (13,8), (14,8), (15,8), (16,8), (17,8), (18,8), (18,8), (18,8), (18,8), (18,8), (18,8), (18,8), (18,8), (18,8), (19,8)]
private theorem row125 : Ready 125 := sound (table:=cells125) (by decide +kernel)

private def cells126 : Array (Nat×Nat) := #[(11,8), (12,8), (13,8), (14,8), (15,8), (16,8), (17,8), (18,8), (18,8), (18,8), (18,8), (18,8), (18,8), (18,8), (18,8), (18,8), (19,8)]
private theorem row126 : Ready 126 := sound (table:=cells126) (by decide +kernel)

private def cells127 : Array (Nat×Nat) := #[(11,8), (12,8), (13,8), (14,8), (15,8), (16,8), (17,8), (18,8), (18,8), (18,8), (18,8), (18,8), (18,8), (18,8), (18,8), (18,8), (19,8)]
private theorem row127 : Ready 127 := sound (table:=cells127) (by decide +kernel)

private def cells128 : Array (Nat×Nat) := #[(11,8), (12,8), (13,8), (14,8), (15,8), (16,8), (17,8), (18,8), (18,8), (18,8), (18,8), (18,8), (18,8), (18,8), (18,8), (18,8), (19,8)]
private theorem row128 : Ready 128 := sound (table:=cells128) (by decide +kernel)

private def cells129 : Array (Nat×Nat) := #[(11,8), (12,8), (13,8), (14,8), (15,8), (16,8), (17,8), (18,8), (18,8), (18,8), (18,8), (18,8), (18,8), (18,8), (18,8), (18,8), (19,8)]
private theorem row129 : Ready 129 := sound (table:=cells129) (by decide +kernel)

private def cells130 : Array (Nat×Nat) := #[(11,8), (12,8), (13,8), (14,8), (15,8), (16,8), (17,8), (18,8), (18,8), (18,8), (18,8), (18,8), (18,8), (18,8), (18,8), (18,8), (19,8)]
private theorem row130 : Ready 130 := sound (table:=cells130) (by decide +kernel)

private def cells131 : Array (Nat×Nat) := #[(11,8), (12,8), (13,8), (14,8), (15,8), (16,8), (17,8), (18,8), (18,8), (18,8), (18,8), (18,8), (18,8), (18,8), (18,8), (18,8), (19,8)]
private theorem row131 : Ready 131 := sound (table:=cells131) (by decide +kernel)

private def cells132 : Array (Nat×Nat) := #[(11,8), (12,8), (13,8), (14,8), (15,8), (16,8), (17,8), (18,8), (18,8), (18,8), (18,8), (18,8), (18,8), (18,8), (18,8), (18,8), (19,8)]
private theorem row132 : Ready 132 := sound (table:=cells132) (by decide +kernel)

theorem ready125 (s : Nat) (lo : 125≤s) (hi : s<133) : Ready s := by
  have orders : s=125 ∨ s=126 ∨ s=127 ∨ s=128 ∨ s=129 ∨ s=130 ∨ s=131 ∨ s=132 := by omega
  rcases orders with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact row125
  · exact row126
  · exact row127
  · exact row128
  · exact row129
  · exact row130
  · exact row131
  · exact row132

end Erdos556External.C35OrdinaryPathNumbers
end

-- C35OrdinaryPathRows133
section
namespace Erdos556External.C35OrdinaryPathNumbers
set_option maxRecDepth 32768
set_option maxHeartbeats 0

private def cells133 : Array (Nat×Nat) := #[(11,8), (12,8), (13,8), (14,8), (15,8), (16,8), (17,8), (18,8), (18,8), (18,8), (18,8), (18,8), (18,8), (18,8), (18,8), (18,8), (19,8)]
private theorem row133 : Ready 133 := sound (table:=cells133) (by decide +kernel)

private def cells134 : Array (Nat×Nat) := #[(11,8), (12,8), (13,8), (14,8), (15,8), (16,8), (17,8), (18,8), (18,8), (18,8), (18,8), (18,8), (18,8), (18,8), (18,8), (18,8), (19,8)]
private theorem row134 : Ready 134 := sound (table:=cells134) (by decide +kernel)

private def cells135 : Array (Nat×Nat) := #[(11,8), (12,8), (13,8), (14,8), (15,8), (16,8), (17,8), (18,8), (18,8), (18,8), (18,8), (18,8), (18,8), (18,8), (18,8), (18,8), (19,8)]
private theorem row135 : Ready 135 := sound (table:=cells135) (by decide +kernel)

private def cells136 : Array (Nat×Nat) := #[(11,8), (12,8), (13,8), (14,8), (15,8), (16,8), (17,8), (18,8), (18,8), (18,8), (18,8), (18,8), (18,8), (18,8), (18,8), (18,8), (19,8)]
private theorem row136 : Ready 136 := sound (table:=cells136) (by decide +kernel)

private def cells137 : Array (Nat×Nat) := #[(11,8), (12,8), (13,8), (14,8), (15,8), (16,8), (17,8), (18,8), (18,8), (18,8), (18,8), (18,8), (18,8), (18,8), (18,8), (18,8), (19,8)]
private theorem row137 : Ready 137 := sound (table:=cells137) (by decide +kernel)

theorem ready133 (s : Nat) (lo : 133≤s) (hi : s<138) : Ready s := by
  have orders : s=133 ∨ s=134 ∨ s=135 ∨ s=136 ∨ s=137 := by omega
  rcases orders with rfl|rfl|rfl|rfl|rfl
  · exact row133
  · exact row134
  · exact row135
  · exact row136
  · exact row137

end Erdos556External.C35OrdinaryPathNumbers
end

-- C35OrdinaryPathBook
section
namespace Erdos556External.C35OrdinaryPathNumbers
set_option autoImplicit false

theorem ready (s : Fin 138) (lo : 69≤s.val) : Ready s.val := by
  have top := s.isLt
  by_cases cut77 : s.val<77
  · exact ready69 s.val (by omega) cut77
  by_cases cut85 : s.val<85
  · exact ready77 s.val (by omega) cut85
  by_cases cut93 : s.val<93
  · exact ready85 s.val (by omega) cut93
  by_cases cut101 : s.val<101
  · exact ready93 s.val (by omega) cut101
  by_cases cut109 : s.val<109
  · exact ready101 s.val (by omega) cut109
  by_cases cut117 : s.val<117
  · exact ready109 s.val (by omega) cut117
  by_cases cut125 : s.val<125
  · exact ready117 s.val (by omega) cut125
  by_cases cut133 : s.val<133
  · exact ready125 s.val (by omega) cut133
  exact ready133 s.val (by omega) top

#print axioms ready
end Erdos556External.C35OrdinaryPathNumbers
end
