module
import all C49RankedProfileCheck100
import all C49RankedProfileCheck116
import all C49RankedProfileCheck132
import all C49RankedProfileCheck148
import all C49RankedProfileCheck164
import all C49RankedProfileCheck180

/-! Every cut required by the degree and connectivity profile is paid. -/
namespace Erdos556External.C49RankedProfileRows

open C49RankedProfileChecks
set_option autoImplicit false

abbrev ceiling := C49RankedProfileData.ceiling
abbrev degree := C49RankedProfileData.degree
abbrev links := C49RankedProfileData.links

theorem verified {s : Nat} (late : 100≤s) (top : s≤193) :
    C49RankedProfileChecks.verified s=true := by
  by_cases early : s≤115
  · exact C49RankedProfileCheck100.covers late early
  by_cases stage : s≤131
  · exact C49RankedProfileCheck116.covers (by omega) stage
  by_cases stage : s≤147
  · exact C49RankedProfileCheck132.covers (by omega) stage
  by_cases stage : s≤163
  · exact C49RankedProfileCheck148.covers (by omega) stage
  by_cases stage : s≤179
  · exact C49RankedProfileCheck164.covers (by omega) stage
  exact C49RankedProfileCheck180.covers (by omega) top

theorem covers {s t a b : Nat} (late : 100≤s) (top : s≤193)
    (few : t<C49RankedProfileData.links s) (lower : C49RankedProfileData.degree s+1≤a) (sorted : a≤b) (mass : a+b=s+t) :
    C49RankedBridgeNumbers.Paid C49RankedProfileData.ceiling s (C49RankedProfileData.degree s) t a b := by
  let t₀ := C49RankedProfileData.plainThrough s
  have info := C49RankedProfileData.rowSizes late top
  obtain ⟨head,tail⟩ := Bool.and_eq_true_iff.mp (verified late top)
  by_cases small : t≤t₀
  · let larger := b+(t₀-t)
    have largeSorted : a≤larger := by dsimp [larger];omega
    have largeMass : a+larger=s+t₀ := by dsimp [larger];omega
    have idx : a-(C49RankedProfileData.degree s+1)∈List.range (width s t₀) := by
      unfold width
      exact List.mem_range.mpr (by omega)
    have cell := List.all_eq_true.mp head (a-(C49RankedProfileData.degree s+1)) idx
    change decide (C49RankedProfileData.ceiling (C49RankedProfileData.degree s+1+(a-(C49RankedProfileData.degree s+1)))+
      C49RankedProfileData.ceiling (s+t₀-(C49RankedProfileData.degree s+1+(a-(C49RankedProfileData.degree s+1))))≤C49RankedProfileData.ceiling s)=true at cell
    rw [show C49RankedProfileData.degree s+1+(a-(C49RankedProfileData.degree s+1))=a by omega,show s+t₀-a=larger by omega] at cell
    have newBound : C49RankedProfileData.ceiling a+C49RankedProfileData.ceiling larger≤C49RankedProfileData.ceiling s := of_decide_eq_true cell
    have ceilingOrder : C49RankedProfileData.ceiling b≤C49RankedProfileData.ceiling larger :=
      C49RankedProfileData.monotone (by dsimp [larger];omega) (by dsimp [t₀] at *;omega)
    exact Or.inl (Or.inl (OddPaidCuts.plain ((Nat.add_le_add_left ceilingOrder _).trans newBound)))
  change (List.range (C49RankedProfileData.links s-(t₀+1))).all (fun i => row s (t₀+1+i))=true at tail
  have index : t-(t₀+1)∈List.range (C49RankedProfileData.links s-(t₀+1)) := List.mem_range.mpr (by omega)
  have chosen := List.all_eq_true.mp tail (t-(t₀+1)) index
  rw [show t₀+1+(t-(t₀+1))=t by omega] at chosen
  have idx : a-(C49RankedProfileData.degree s+1)∈List.range (width s t) := by
    unfold width
    exact List.mem_range.mpr (by omega)
  have cell := List.all_eq_true.mp chosen (a-(C49RankedProfileData.degree s+1)) idx
  change C49RankedBridgeNumbers.reflects C49RankedProfileData.ceiling s (C49RankedProfileData.degree s) t
    (C49RankedProfileData.degree s+1+(a-(C49RankedProfileData.degree s+1))) (s+t-(C49RankedProfileData.degree s+1+(a-(C49RankedProfileData.degree s+1))))=true at cell
  rw [show C49RankedProfileData.degree s+1+(a-(C49RankedProfileData.degree s+1))=a by omega,show s+t-a=b by omega] at cell
  exact C49RankedBridgeNumbers.sound cell

#print axioms covers
end Erdos556External.C49RankedProfileRows
