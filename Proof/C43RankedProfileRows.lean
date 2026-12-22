module
import all C43RankedProfileCheck87
import all C43RankedProfileCheck97
import all C43RankedProfileCheck107
import all C43RankedProfileCheck117
import all C43RankedProfileCheck127
import all C43RankedProfileCheck137
import all C43RankedProfileCheck147
import all C43RankedProfileCheck157
import all C43RankedProfileCheck167

/-! Every cut required by the degree and connectivity profile is paid. -/
namespace Erdos556External.C43RankedProfileRows

open C43RankedProfileChecks
set_option autoImplicit false

abbrev ceiling := C43RankedProfileData.ceiling
abbrev degree := C43RankedProfileData.degree
abbrev links := C43RankedProfileData.links

theorem verified {s : Nat} (late : 87≤s) (top : s≤169) :
    C43RankedProfileChecks.verified s=true := by
  by_cases bounded87 : s≤96
  · exact C43RankedProfileCheck87.covers late bounded87
  by_cases bounded97 : s≤106
  · exact C43RankedProfileCheck97.covers (by omega) bounded97
  by_cases bounded107 : s≤116
  · exact C43RankedProfileCheck107.covers (by omega) bounded107
  by_cases bounded117 : s≤126
  · exact C43RankedProfileCheck117.covers (by omega) bounded117
  by_cases bounded127 : s≤136
  · exact C43RankedProfileCheck127.covers (by omega) bounded127
  by_cases bounded137 : s≤146
  · exact C43RankedProfileCheck137.covers (by omega) bounded137
  by_cases bounded147 : s≤156
  · exact C43RankedProfileCheck147.covers (by omega) bounded147
  by_cases bounded157 : s≤166
  · exact C43RankedProfileCheck157.covers (by omega) bounded157
  exact C43RankedProfileCheck167.covers (by omega) top

theorem covers {s t a b : Nat} (late : 87≤s) (top : s≤169)
    (few : t<C43RankedProfileData.links s) (lower : C43RankedProfileData.degree s+1≤a) (sorted : a≤b) (mass : a+b=s+t) :
    C43BridgeNumbers.Paid C43RankedProfileData.ceiling s (C43RankedProfileData.degree s) t a b := by
  let t₀ := C43RankedProfileData.plainThrough s
  have info := C43RankedProfileData.rowSizes late top
  obtain ⟨head,tail⟩ := Bool.and_eq_true_iff.mp (verified late top)
  by_cases small : t≤t₀
  · let larger := b+(t₀-t)
    have largeSorted : a≤larger := by dsimp [larger];omega
    have largeMass : a+larger=s+t₀ := by dsimp [larger];omega
    have idx : a-(C43RankedProfileData.degree s+1)∈List.range (width s t₀) := by
      unfold width
      exact List.mem_range.mpr (by omega)
    have cell := List.all_eq_true.mp head (a-(C43RankedProfileData.degree s+1)) idx
    change decide (C43RankedProfileData.ceiling (C43RankedProfileData.degree s+1+(a-(C43RankedProfileData.degree s+1)))+
      C43RankedProfileData.ceiling (s+t₀-(C43RankedProfileData.degree s+1+(a-(C43RankedProfileData.degree s+1))))≤C43RankedProfileData.ceiling s)=true at cell
    rw [show C43RankedProfileData.degree s+1+(a-(C43RankedProfileData.degree s+1))=a by omega,show s+t₀-a=larger by omega] at cell
    have newBound : C43RankedProfileData.ceiling a+C43RankedProfileData.ceiling larger≤C43RankedProfileData.ceiling s := of_decide_eq_true cell
    have ceilingOrder : C43RankedProfileData.ceiling b≤C43RankedProfileData.ceiling larger :=
      C43RankedProfileData.monotone (by dsimp [larger];omega) (by dsimp [t₀] at *;omega)
    exact Or.inl (Or.inl (OddPaidCuts.plain ((Nat.add_le_add_left ceilingOrder _).trans newBound)))
  change (List.range (C43RankedProfileData.links s-(t₀+1))).all (fun i => row s (t₀+1+i))=true at tail
  have index : t-(t₀+1)∈List.range (C43RankedProfileData.links s-(t₀+1)) := List.mem_range.mpr (by omega)
  have chosen := List.all_eq_true.mp tail (t-(t₀+1)) index
  rw [show t₀+1+(t-(t₀+1))=t by omega] at chosen
  have idx : a-(C43RankedProfileData.degree s+1)∈List.range (width s t) := by
    unfold width
    exact List.mem_range.mpr (by omega)
  have cell := List.all_eq_true.mp chosen (a-(C43RankedProfileData.degree s+1)) idx
  change C43BridgeNumbers.reflects C43RankedProfileData.ceiling s (C43RankedProfileData.degree s) t
    (C43RankedProfileData.degree s+1+(a-(C43RankedProfileData.degree s+1))) (s+t-(C43RankedProfileData.degree s+1+(a-(C43RankedProfileData.degree s+1))))=true at cell
  rw [show C43RankedProfileData.degree s+1+(a-(C43RankedProfileData.degree s+1))=a by omega,show s+t-a=b by omega] at cell
  exact C43BridgeNumbers.sound cell

#print axioms covers
end Erdos556External.C43RankedProfileRows
