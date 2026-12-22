module
import all C51RankedProfileCheck104
import all C51RankedProfileCheck120
import all C51RankedProfileCheck134
import all C51RankedProfileCheck151
import all C51RankedProfileCheck168
import all C51RankedProfileCheck185

/-! Every cut required by the degree and connectivity profile is paid. -/
namespace Erdos556External.C51RankedProfileRows

open C51RankedProfileChecks
set_option autoImplicit false

abbrev ceiling := C51RankedProfileData.ceiling
abbrev degree := C51RankedProfileData.degree
abbrev links := C51RankedProfileData.links

theorem verified {s : Nat} (late : 104≤s) (top : s≤201) :
    C51RankedProfileChecks.verified s=true := by
  by_cases early : s≤119
  · exact C51RankedProfileCheck104.covers late early
  by_cases stage : s≤133
  · exact C51RankedProfileCheck120.covers (by omega) stage
  by_cases stage : s≤150
  · exact C51RankedProfileCheck134.covers (by omega) stage
  by_cases stage : s≤167
  · exact C51RankedProfileCheck151.covers (by omega) stage
  by_cases stage : s≤184
  · exact C51RankedProfileCheck168.covers (by omega) stage
  exact C51RankedProfileCheck185.covers (by omega) top

theorem covers {s t a b : Nat} (late : 104≤s) (top : s≤201)
    (few : t<C51RankedProfileData.links s) (lower : C51RankedProfileData.degree s+1≤a) (sorted : a≤b) (mass : a+b=s+t) :
    C51RankedBridgeNumbers.Paid C51RankedProfileData.ceiling s (C51RankedProfileData.degree s) t a b := by
  let t₀ := C51RankedProfileData.plainThrough s
  have info := C51RankedProfileData.rowSizes late top
  obtain ⟨head,tail⟩ := Bool.and_eq_true_iff.mp (verified late top)
  by_cases small : t≤t₀
  · let larger := b+(t₀-t)
    have largeSorted : a≤larger := by dsimp [larger];omega
    have largeMass : a+larger=s+t₀ := by dsimp [larger];omega
    have idx : a-(C51RankedProfileData.degree s+1)∈List.range (width s t₀) := by
      unfold width
      exact List.mem_range.mpr (by omega)
    have cell := List.all_eq_true.mp head (a-(C51RankedProfileData.degree s+1)) idx
    change decide (C51RankedProfileData.ceiling (C51RankedProfileData.degree s+1+(a-(C51RankedProfileData.degree s+1)))+
      C51RankedProfileData.ceiling (s+t₀-(C51RankedProfileData.degree s+1+(a-(C51RankedProfileData.degree s+1))))≤C51RankedProfileData.ceiling s)=true at cell
    rw [show C51RankedProfileData.degree s+1+(a-(C51RankedProfileData.degree s+1))=a by omega,show s+t₀-a=larger by omega] at cell
    have newBound : C51RankedProfileData.ceiling a+C51RankedProfileData.ceiling larger≤C51RankedProfileData.ceiling s := of_decide_eq_true cell
    have ceilingOrder : C51RankedProfileData.ceiling b≤C51RankedProfileData.ceiling larger :=
      C51RankedProfileData.monotone (by dsimp [larger];omega) (by dsimp [t₀] at *;omega)
    exact Or.inl (Or.inl (OddPaidCuts.plain ((Nat.add_le_add_left ceilingOrder _).trans newBound)))
  change (List.range (C51RankedProfileData.links s-(t₀+1))).all (fun i => row s (t₀+1+i))=true at tail
  have index : t-(t₀+1)∈List.range (C51RankedProfileData.links s-(t₀+1)) := List.mem_range.mpr (by omega)
  have chosen := List.all_eq_true.mp tail (t-(t₀+1)) index
  rw [show t₀+1+(t-(t₀+1))=t by omega] at chosen
  have idx : a-(C51RankedProfileData.degree s+1)∈List.range (width s t) := by
    unfold width
    exact List.mem_range.mpr (by omega)
  have cell := List.all_eq_true.mp chosen (a-(C51RankedProfileData.degree s+1)) idx
  change C51RankedBridgeNumbers.reflects C51RankedProfileData.ceiling s (C51RankedProfileData.degree s) t
    (C51RankedProfileData.degree s+1+(a-(C51RankedProfileData.degree s+1))) (s+t-(C51RankedProfileData.degree s+1+(a-(C51RankedProfileData.degree s+1))))=true at cell
  rw [show C51RankedProfileData.degree s+1+(a-(C51RankedProfileData.degree s+1))=a by omega,show s+t-a=b by omega] at cell
  exact C51RankedBridgeNumbers.sound cell

#print axioms covers
end Erdos556External.C51RankedProfileRows
