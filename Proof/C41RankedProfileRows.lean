module
import all C41RankedProfileCheck81
import all C41RankedProfileCheck89
import all C41RankedProfileCheck97
import all C41RankedProfileCheck105
import all C41RankedProfileCheck113
import all C41RankedProfileCheck121
import all C41RankedProfileCheck129
import all C41RankedProfileCheck137
import all C41RankedProfileCheck145
import all C41RankedProfileCheck153
import all C41RankedProfileCheck161

/-! Every cut required by the degree and connectivity profile is paid. -/
namespace Erdos556External.C41RankedProfileRows

open C41RankedProfileChecks
set_option autoImplicit false

abbrev ceiling := C41RankedProfileData.ceiling
abbrev degree := C41RankedProfileData.degree
abbrev links := C41RankedProfileData.links

theorem verified {s : Nat} (late : 81≤s) (top : s≤161) :
    C41RankedProfileChecks.verified s=true := by
  by_cases bounded81 : s≤88
  · exact C41RankedProfileCheck81.covers late bounded81
  by_cases bounded89 : s≤96
  · exact C41RankedProfileCheck89.covers (by omega) bounded89
  by_cases bounded97 : s≤104
  · exact C41RankedProfileCheck97.covers (by omega) bounded97
  by_cases bounded105 : s≤112
  · exact C41RankedProfileCheck105.covers (by omega) bounded105
  by_cases bounded113 : s≤120
  · exact C41RankedProfileCheck113.covers (by omega) bounded113
  by_cases bounded121 : s≤128
  · exact C41RankedProfileCheck121.covers (by omega) bounded121
  by_cases bounded129 : s≤136
  · exact C41RankedProfileCheck129.covers (by omega) bounded129
  by_cases bounded137 : s≤144
  · exact C41RankedProfileCheck137.covers (by omega) bounded137
  by_cases bounded145 : s≤152
  · exact C41RankedProfileCheck145.covers (by omega) bounded145
  by_cases bounded153 : s≤160
  · exact C41RankedProfileCheck153.covers (by omega) bounded153
  exact C41RankedProfileCheck161.covers (by omega) top

theorem covers {s t a b : Nat} (late : 81≤s) (top : s≤161)
    (few : t<C41RankedProfileData.links s) (lower : C41RankedProfileData.degree s+1≤a) (sorted : a≤b) (mass : a+b=s+t) :
    C41BridgeNumbers.Paid C41RankedProfileData.ceiling s (C41RankedProfileData.degree s) t a b := by
  let t₀ := C41RankedProfileData.plainThrough s
  have info := C41RankedProfileData.rowSizes late top
  obtain ⟨head,tail⟩ := Bool.and_eq_true_iff.mp (verified late top)
  by_cases small : t≤t₀
  · let larger := b+(t₀-t)
    have largeSorted : a≤larger := by dsimp [larger];omega
    have largeMass : a+larger=s+t₀ := by dsimp [larger];omega
    have idx : a-(C41RankedProfileData.degree s+1)∈List.range (width s t₀) := by
      unfold width
      exact List.mem_range.mpr (by omega)
    have cell := List.all_eq_true.mp head (a-(C41RankedProfileData.degree s+1)) idx
    change decide (C41RankedProfileData.ceiling (C41RankedProfileData.degree s+1+(a-(C41RankedProfileData.degree s+1)))+
      C41RankedProfileData.ceiling (s+t₀-(C41RankedProfileData.degree s+1+(a-(C41RankedProfileData.degree s+1))))≤C41RankedProfileData.ceiling s)=true at cell
    rw [show C41RankedProfileData.degree s+1+(a-(C41RankedProfileData.degree s+1))=a by omega,show s+t₀-a=larger by omega] at cell
    have newBound : C41RankedProfileData.ceiling a+C41RankedProfileData.ceiling larger≤C41RankedProfileData.ceiling s := of_decide_eq_true cell
    have ceilingOrder : C41RankedProfileData.ceiling b≤C41RankedProfileData.ceiling larger :=
      C41RankedProfileData.monotone (by dsimp [larger];omega) (by dsimp [t₀] at *;omega)
    exact Or.inl (Or.inl (OddPaidCuts.plain ((Nat.add_le_add_left ceilingOrder _).trans newBound)))
  change (List.range (C41RankedProfileData.links s-(t₀+1))).all (fun i => row s (t₀+1+i))=true at tail
  have index : t-(t₀+1)∈List.range (C41RankedProfileData.links s-(t₀+1)) := List.mem_range.mpr (by omega)
  have chosen := List.all_eq_true.mp tail (t-(t₀+1)) index
  rw [show t₀+1+(t-(t₀+1))=t by omega] at chosen
  have idx : a-(C41RankedProfileData.degree s+1)∈List.range (width s t) := by
    unfold width
    exact List.mem_range.mpr (by omega)
  have cell := List.all_eq_true.mp chosen (a-(C41RankedProfileData.degree s+1)) idx
  change C41BridgeNumbers.reflects C41RankedProfileData.ceiling s (C41RankedProfileData.degree s) t
    (C41RankedProfileData.degree s+1+(a-(C41RankedProfileData.degree s+1))) (s+t-(C41RankedProfileData.degree s+1+(a-(C41RankedProfileData.degree s+1))))=true at cell
  rw [show C41RankedProfileData.degree s+1+(a-(C41RankedProfileData.degree s+1))=a by omega,show s+t-a=b by omega] at cell
  exact C41BridgeNumbers.sound cell

#print axioms covers
end Erdos556External.C41RankedProfileRows
