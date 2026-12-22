module
import all C39RankedProfileCheck77
import all C39RankedProfileCheck85
import all C39RankedProfileCheck93
import all C39RankedProfileCheck101
import all C39RankedProfileCheck109
import all C39RankedProfileCheck117
import all C39RankedProfileCheck125
import all C39RankedProfileCheck133
import all C39RankedProfileCheck141
import all C39RankedProfileCheck149

/-! Every cut required by the degree and connectivity profile is paid. -/
namespace Erdos556External.C39RankedProfileRows

open C39RankedProfileChecks
set_option autoImplicit false

abbrev ceiling := C39RankedProfileData.ceiling
abbrev degree := C39RankedProfileData.degree
abbrev links := C39RankedProfileData.links

theorem verified {s : Nat} (late : 77≤s) (top : s≤153) :
    C39RankedProfileChecks.verified s=true := by
  by_cases bounded77 : s≤84
  · exact C39RankedProfileCheck77.covers late bounded77
  by_cases bounded85 : s≤92
  · exact C39RankedProfileCheck85.covers (by omega) bounded85
  by_cases bounded93 : s≤100
  · exact C39RankedProfileCheck93.covers (by omega) bounded93
  by_cases bounded101 : s≤108
  · exact C39RankedProfileCheck101.covers (by omega) bounded101
  by_cases bounded109 : s≤116
  · exact C39RankedProfileCheck109.covers (by omega) bounded109
  by_cases bounded117 : s≤124
  · exact C39RankedProfileCheck117.covers (by omega) bounded117
  by_cases bounded125 : s≤132
  · exact C39RankedProfileCheck125.covers (by omega) bounded125
  by_cases bounded133 : s≤140
  · exact C39RankedProfileCheck133.covers (by omega) bounded133
  by_cases bounded141 : s≤148
  · exact C39RankedProfileCheck141.covers (by omega) bounded141
  exact C39RankedProfileCheck149.covers (by omega) top

theorem covers {s t a b : Nat} (late : 77≤s) (top : s≤153)
    (few : t<C39RankedProfileData.links s) (lower : C39RankedProfileData.degree s+1≤a) (sorted : a≤b) (mass : a+b=s+t) :
    C39BridgeNumbers.Paid C39RankedProfileData.ceiling s (C39RankedProfileData.degree s) t a b := by
  let t₀ := C39RankedProfileData.plainThrough s
  have info := C39RankedProfileData.rowSizes late top
  obtain ⟨head,tail⟩ := Bool.and_eq_true_iff.mp (verified late top)
  by_cases small : t≤t₀
  · let larger := b+(t₀-t)
    have largeSorted : a≤larger := by dsimp [larger];omega
    have largeMass : a+larger=s+t₀ := by dsimp [larger];omega
    have idx : a-(C39RankedProfileData.degree s+1)∈List.range (width s t₀) := by
      unfold width
      exact List.mem_range.mpr (by omega)
    have cell := List.all_eq_true.mp head (a-(C39RankedProfileData.degree s+1)) idx
    change decide (C39RankedProfileData.ceiling (C39RankedProfileData.degree s+1+(a-(C39RankedProfileData.degree s+1)))+
      C39RankedProfileData.ceiling (s+t₀-(C39RankedProfileData.degree s+1+(a-(C39RankedProfileData.degree s+1))))≤C39RankedProfileData.ceiling s)=true at cell
    rw [show C39RankedProfileData.degree s+1+(a-(C39RankedProfileData.degree s+1))=a by omega,show s+t₀-a=larger by omega] at cell
    have newBound : C39RankedProfileData.ceiling a+C39RankedProfileData.ceiling larger≤C39RankedProfileData.ceiling s := of_decide_eq_true cell
    have ceilingOrder : C39RankedProfileData.ceiling b≤C39RankedProfileData.ceiling larger :=
      C39RankedProfileData.monotone (by dsimp [larger];omega) (by dsimp [t₀] at *;omega)
    exact Or.inl (Or.inl (OddPaidCuts.plain ((Nat.add_le_add_left ceilingOrder _).trans newBound)))
  change (List.range (C39RankedProfileData.links s-(t₀+1))).all (fun i => row s (t₀+1+i))=true at tail
  have index : t-(t₀+1)∈List.range (C39RankedProfileData.links s-(t₀+1)) := List.mem_range.mpr (by omega)
  have chosen := List.all_eq_true.mp tail (t-(t₀+1)) index
  rw [show t₀+1+(t-(t₀+1))=t by omega] at chosen
  have idx : a-(C39RankedProfileData.degree s+1)∈List.range (width s t) := by
    unfold width
    exact List.mem_range.mpr (by omega)
  have cell := List.all_eq_true.mp chosen (a-(C39RankedProfileData.degree s+1)) idx
  change C39BridgeNumbers.reflects C39RankedProfileData.ceiling s (C39RankedProfileData.degree s) t
    (C39RankedProfileData.degree s+1+(a-(C39RankedProfileData.degree s+1))) (s+t-(C39RankedProfileData.degree s+1+(a-(C39RankedProfileData.degree s+1))))=true at cell
  rw [show C39RankedProfileData.degree s+1+(a-(C39RankedProfileData.degree s+1))=a by omega,show s+t-a=b by omega] at cell
  exact C39BridgeNumbers.sound cell

#print axioms covers
end Erdos556External.C39RankedProfileRows
