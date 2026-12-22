module
import all C37RankedProfileCheck73
import all C37RankedProfileCheck81
import all C37RankedProfileCheck89
import all C37RankedProfileCheck97
import all C37RankedProfileCheck105
import all C37RankedProfileCheck113
import all C37RankedProfileCheck121
import all C37RankedProfileCheck129
import all C37RankedProfileCheck137
import all C37RankedProfileCheck145

/-! Every cut required by the degree and connectivity profile is paid. -/
namespace Erdos556External.C37RankedProfileRows

open C37RankedProfileChecks
set_option autoImplicit false

abbrev ceiling := C37RankedProfileData.ceiling
abbrev degree := C37RankedProfileData.degree
abbrev links := C37RankedProfileData.links

theorem verified {s : Nat} (late : 73≤s) (top : s≤145) :
    C37RankedProfileChecks.verified s=true := by
  by_cases bounded73 : s≤80
  · exact C37RankedProfileCheck73.covers late bounded73
  by_cases bounded81 : s≤88
  · exact C37RankedProfileCheck81.covers (by omega) bounded81
  by_cases bounded89 : s≤96
  · exact C37RankedProfileCheck89.covers (by omega) bounded89
  by_cases bounded97 : s≤104
  · exact C37RankedProfileCheck97.covers (by omega) bounded97
  by_cases bounded105 : s≤112
  · exact C37RankedProfileCheck105.covers (by omega) bounded105
  by_cases bounded113 : s≤120
  · exact C37RankedProfileCheck113.covers (by omega) bounded113
  by_cases bounded121 : s≤128
  · exact C37RankedProfileCheck121.covers (by omega) bounded121
  by_cases bounded129 : s≤136
  · exact C37RankedProfileCheck129.covers (by omega) bounded129
  by_cases bounded137 : s≤144
  · exact C37RankedProfileCheck137.covers (by omega) bounded137
  exact C37RankedProfileCheck145.covers (by omega) top

theorem covers {s t a b : Nat} (late : 73≤s) (top : s≤145)
    (few : t<C37RankedProfileData.links s) (lower : C37RankedProfileData.degree s+1≤a) (sorted : a≤b) (mass : a+b=s+t) :
    C37BridgeNumbers.Paid C37RankedProfileData.ceiling s (C37RankedProfileData.degree s) t a b := by
  let t₀ := C37RankedProfileData.plainThrough s
  have info := C37RankedProfileData.rowSizes late top
  obtain ⟨head,tail⟩ := Bool.and_eq_true_iff.mp (verified late top)
  by_cases small : t≤t₀
  · let larger := b+(t₀-t)
    have largeSorted : a≤larger := by dsimp [larger];omega
    have largeMass : a+larger=s+t₀ := by dsimp [larger];omega
    have idx : a-(C37RankedProfileData.degree s+1)∈List.range (width s t₀) := by
      unfold width
      exact List.mem_range.mpr (by omega)
    have cell := List.all_eq_true.mp head (a-(C37RankedProfileData.degree s+1)) idx
    change decide (C37RankedProfileData.ceiling (C37RankedProfileData.degree s+1+(a-(C37RankedProfileData.degree s+1)))+
      C37RankedProfileData.ceiling (s+t₀-(C37RankedProfileData.degree s+1+(a-(C37RankedProfileData.degree s+1))))≤C37RankedProfileData.ceiling s)=true at cell
    rw [show C37RankedProfileData.degree s+1+(a-(C37RankedProfileData.degree s+1))=a by omega,show s+t₀-a=larger by omega] at cell
    have newBound : C37RankedProfileData.ceiling a+C37RankedProfileData.ceiling larger≤C37RankedProfileData.ceiling s := of_decide_eq_true cell
    have ceilingOrder : C37RankedProfileData.ceiling b≤C37RankedProfileData.ceiling larger :=
      C37RankedProfileData.monotone (by dsimp [larger];omega) (by dsimp [t₀] at *;omega)
    exact Or.inl (Or.inl (OddPaidCuts.plain ((Nat.add_le_add_left ceilingOrder _).trans newBound)))
  change (List.range (C37RankedProfileData.links s-(t₀+1))).all (fun i => row s (t₀+1+i))=true at tail
  have index : t-(t₀+1)∈List.range (C37RankedProfileData.links s-(t₀+1)) := List.mem_range.mpr (by omega)
  have chosen := List.all_eq_true.mp tail (t-(t₀+1)) index
  rw [show t₀+1+(t-(t₀+1))=t by omega] at chosen
  have idx : a-(C37RankedProfileData.degree s+1)∈List.range (width s t) := by
    unfold width
    exact List.mem_range.mpr (by omega)
  have cell := List.all_eq_true.mp chosen (a-(C37RankedProfileData.degree s+1)) idx
  change C37BridgeNumbers.reflects C37RankedProfileData.ceiling s (C37RankedProfileData.degree s) t
    (C37RankedProfileData.degree s+1+(a-(C37RankedProfileData.degree s+1))) (s+t-(C37RankedProfileData.degree s+1+(a-(C37RankedProfileData.degree s+1))))=true at cell
  rw [show C37RankedProfileData.degree s+1+(a-(C37RankedProfileData.degree s+1))=a by omega,show s+t-a=b by omega] at cell
  exact C37BridgeNumbers.sound cell

#print axioms covers
end Erdos556External.C37RankedProfileRows
