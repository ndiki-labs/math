module
import all C47RankedProfileCheck96
import all C47RankedProfileCheck102
import all C47RankedProfileCheck108
import all C47RankedProfileCheck114
import all C47RankedProfileCheck120
import all C47RankedProfileCheck126
import all C47RankedProfileCheck132
import all C47RankedProfileCheck138
import all C47RankedProfileCheck144
import all C47RankedProfileCheck150
import all C47RankedProfileCheck156
import all C47RankedProfileCheck162
import all C47RankedProfileCheck168
import all C47RankedProfileCheck174
import all C47RankedProfileCheck180

/-! Every cut required by the degree and connectivity profile is paid. -/
namespace Erdos556External.C47RankedProfileRows

open C47RankedProfileChecks
set_option autoImplicit false

abbrev ceiling := C47RankedProfileData.ceiling
abbrev degree := C47RankedProfileData.degree
abbrev links := C47RankedProfileData.links

theorem verified {s : Nat} (late : 96≤s) (top : s≤185) :
    C47RankedProfileChecks.verified s=true := by
  by_cases bounded96 : s≤101
  · exact C47RankedProfileCheck96.covers late bounded96
  by_cases bounded102 : s≤107
  · exact C47RankedProfileCheck102.covers (by omega) bounded102
  by_cases bounded108 : s≤113
  · exact C47RankedProfileCheck108.covers (by omega) bounded108
  by_cases bounded114 : s≤119
  · exact C47RankedProfileCheck114.covers (by omega) bounded114
  by_cases bounded120 : s≤125
  · exact C47RankedProfileCheck120.covers (by omega) bounded120
  by_cases bounded126 : s≤131
  · exact C47RankedProfileCheck126.covers (by omega) bounded126
  by_cases bounded132 : s≤137
  · exact C47RankedProfileCheck132.covers (by omega) bounded132
  by_cases bounded138 : s≤143
  · exact C47RankedProfileCheck138.covers (by omega) bounded138
  by_cases bounded144 : s≤149
  · exact C47RankedProfileCheck144.covers (by omega) bounded144
  by_cases bounded150 : s≤155
  · exact C47RankedProfileCheck150.covers (by omega) bounded150
  by_cases bounded156 : s≤161
  · exact C47RankedProfileCheck156.covers (by omega) bounded156
  by_cases bounded162 : s≤167
  · exact C47RankedProfileCheck162.covers (by omega) bounded162
  by_cases bounded168 : s≤173
  · exact C47RankedProfileCheck168.covers (by omega) bounded168
  by_cases bounded174 : s≤179
  · exact C47RankedProfileCheck174.covers (by omega) bounded174
  exact C47RankedProfileCheck180.covers (by omega) top

theorem covers {s t a b : Nat} (late : 96≤s) (top : s≤185)
    (few : t<C47RankedProfileData.links s) (lower : C47RankedProfileData.degree s+1≤a) (sorted : a≤b) (mass : a+b=s+t) :
    C47BridgeNumbers.Paid C47RankedProfileData.ceiling s (C47RankedProfileData.degree s) t a b := by
  let t₀ := C47RankedProfileData.plainThrough s
  have info := C47RankedProfileData.rowSizes late top
  obtain ⟨head,tail⟩ := Bool.and_eq_true_iff.mp (verified late top)
  by_cases small : t≤t₀
  · let larger := b+(t₀-t)
    have largeSorted : a≤larger := by dsimp [larger];omega
    have largeMass : a+larger=s+t₀ := by dsimp [larger];omega
    have idx : a-(C47RankedProfileData.degree s+1)∈List.range (width s t₀) := by
      unfold width
      exact List.mem_range.mpr (by omega)
    have cell := List.all_eq_true.mp head (a-(C47RankedProfileData.degree s+1)) idx
    change decide (C47RankedProfileData.ceiling (C47RankedProfileData.degree s+1+(a-(C47RankedProfileData.degree s+1)))+
      C47RankedProfileData.ceiling (s+t₀-(C47RankedProfileData.degree s+1+(a-(C47RankedProfileData.degree s+1))))≤C47RankedProfileData.ceiling s)=true at cell
    rw [show C47RankedProfileData.degree s+1+(a-(C47RankedProfileData.degree s+1))=a by omega,show s+t₀-a=larger by omega] at cell
    have newBound : C47RankedProfileData.ceiling a+C47RankedProfileData.ceiling larger≤C47RankedProfileData.ceiling s := of_decide_eq_true cell
    have ceilingOrder : C47RankedProfileData.ceiling b≤C47RankedProfileData.ceiling larger :=
      C47RankedProfileData.monotone (by dsimp [larger];omega) (by dsimp [t₀] at *;omega)
    exact Or.inl (Or.inl (OddPaidCuts.plain ((Nat.add_le_add_left ceilingOrder _).trans newBound)))
  change (List.range (C47RankedProfileData.links s-(t₀+1))).all (fun i => row s (t₀+1+i))=true at tail
  have index : t-(t₀+1)∈List.range (C47RankedProfileData.links s-(t₀+1)) := List.mem_range.mpr (by omega)
  have chosen := List.all_eq_true.mp tail (t-(t₀+1)) index
  rw [show t₀+1+(t-(t₀+1))=t by omega] at chosen
  have idx : a-(C47RankedProfileData.degree s+1)∈List.range (width s t) := by
    unfold width
    exact List.mem_range.mpr (by omega)
  have cell := List.all_eq_true.mp chosen (a-(C47RankedProfileData.degree s+1)) idx
  change C47BridgeNumbers.reflects C47RankedProfileData.ceiling s (C47RankedProfileData.degree s) t
    (C47RankedProfileData.degree s+1+(a-(C47RankedProfileData.degree s+1))) (s+t-(C47RankedProfileData.degree s+1+(a-(C47RankedProfileData.degree s+1))))=true at cell
  rw [show C47RankedProfileData.degree s+1+(a-(C47RankedProfileData.degree s+1))=a by omega,show s+t-a=b by omega] at cell
  exact C47BridgeNumbers.sound cell

#print axioms covers
end Erdos556External.C47RankedProfileRows
