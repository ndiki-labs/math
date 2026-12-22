module
import all C45RankedProfileCheck92
import all C45RankedProfileCheck102
import all C45RankedProfileCheck112
import all C45RankedProfileCheck122
import all C45RankedProfileCheck132
import all C45RankedProfileCheck142
import all C45RankedProfileCheck152
import all C45RankedProfileCheck162
import all C45RankedProfileCheck172

/-! Every cut required by the degree and connectivity profile is paid. -/
namespace Erdos556External.C45RankedProfileRows

open C45RankedProfileChecks
set_option autoImplicit false

abbrev ceiling := C45RankedProfileData.ceiling
abbrev degree := C45RankedProfileData.degree
abbrev links := C45RankedProfileData.links

theorem verified {s : Nat} (late : 92≤s) (top : s≤177) :
    C45RankedProfileChecks.verified s=true := by
  by_cases bounded92 : s≤101
  · exact C45RankedProfileCheck92.covers late bounded92
  by_cases bounded102 : s≤111
  · exact C45RankedProfileCheck102.covers (by omega) bounded102
  by_cases bounded112 : s≤121
  · exact C45RankedProfileCheck112.covers (by omega) bounded112
  by_cases bounded122 : s≤131
  · exact C45RankedProfileCheck122.covers (by omega) bounded122
  by_cases bounded132 : s≤141
  · exact C45RankedProfileCheck132.covers (by omega) bounded132
  by_cases bounded142 : s≤151
  · exact C45RankedProfileCheck142.covers (by omega) bounded142
  by_cases bounded152 : s≤161
  · exact C45RankedProfileCheck152.covers (by omega) bounded152
  by_cases bounded162 : s≤171
  · exact C45RankedProfileCheck162.covers (by omega) bounded162
  exact C45RankedProfileCheck172.covers (by omega) top

theorem covers {s t a b : Nat} (late : 92≤s) (top : s≤177)
    (few : t<C45RankedProfileData.links s) (lower : C45RankedProfileData.degree s+1≤a) (sorted : a≤b) (mass : a+b=s+t) :
    C45BridgeNumbers.Paid C45RankedProfileData.ceiling s (C45RankedProfileData.degree s) t a b := by
  let t₀ := C45RankedProfileData.plainThrough s
  have info := C45RankedProfileData.rowSizes late top
  obtain ⟨head,tail⟩ := Bool.and_eq_true_iff.mp (verified late top)
  by_cases small : t≤t₀
  · let larger := b+(t₀-t)
    have largeSorted : a≤larger := by dsimp [larger];omega
    have largeMass : a+larger=s+t₀ := by dsimp [larger];omega
    have idx : a-(C45RankedProfileData.degree s+1)∈List.range (width s t₀) := by
      unfold width
      exact List.mem_range.mpr (by omega)
    have cell := List.all_eq_true.mp head (a-(C45RankedProfileData.degree s+1)) idx
    change decide (C45RankedProfileData.ceiling (C45RankedProfileData.degree s+1+(a-(C45RankedProfileData.degree s+1)))+
      C45RankedProfileData.ceiling (s+t₀-(C45RankedProfileData.degree s+1+(a-(C45RankedProfileData.degree s+1))))≤C45RankedProfileData.ceiling s)=true at cell
    rw [show C45RankedProfileData.degree s+1+(a-(C45RankedProfileData.degree s+1))=a by omega,show s+t₀-a=larger by omega] at cell
    have newBound : C45RankedProfileData.ceiling a+C45RankedProfileData.ceiling larger≤C45RankedProfileData.ceiling s := of_decide_eq_true cell
    have ceilingOrder : C45RankedProfileData.ceiling b≤C45RankedProfileData.ceiling larger :=
      C45RankedProfileData.monotone (by dsimp [larger];omega) (by dsimp [t₀] at *;omega)
    exact Or.inl (Or.inl (OddPaidCuts.plain ((Nat.add_le_add_left ceilingOrder _).trans newBound)))
  change (List.range (C45RankedProfileData.links s-(t₀+1))).all (fun i => row s (t₀+1+i))=true at tail
  have index : t-(t₀+1)∈List.range (C45RankedProfileData.links s-(t₀+1)) := List.mem_range.mpr (by omega)
  have chosen := List.all_eq_true.mp tail (t-(t₀+1)) index
  rw [show t₀+1+(t-(t₀+1))=t by omega] at chosen
  have idx : a-(C45RankedProfileData.degree s+1)∈List.range (width s t) := by
    unfold width
    exact List.mem_range.mpr (by omega)
  have cell := List.all_eq_true.mp chosen (a-(C45RankedProfileData.degree s+1)) idx
  change C45BridgeNumbers.reflects C45RankedProfileData.ceiling s (C45RankedProfileData.degree s) t
    (C45RankedProfileData.degree s+1+(a-(C45RankedProfileData.degree s+1))) (s+t-(C45RankedProfileData.degree s+1+(a-(C45RankedProfileData.degree s+1))))=true at cell
  rw [show C45RankedProfileData.degree s+1+(a-(C45RankedProfileData.degree s+1))=a by omega,show s+t-a=b by omega] at cell
  exact C45BridgeNumbers.sound cell

#print axioms covers
end Erdos556External.C45RankedProfileRows
