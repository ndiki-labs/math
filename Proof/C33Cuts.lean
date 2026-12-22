module
import all C33Shore

-- C33RankedProfileCheck65
section
namespace Erdos556External.C33RankedProfileCheck65
open C33RankedProfileChecks
set_option autoImplicit false
set_option maxRecDepth 32768
set_option maxHeartbeats 0

theorem covers {s : Nat} (lo : 65≤s) (hi : s≤72) : verified s=true := by
  have cases : s=65 ∨ s=66 ∨ s=67 ∨ s=68 ∨ s=69 ∨ s=70 ∨ s=71 ∨ s=72 := by omega
  rcases cases with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide +kernel

#print axioms covers
end Erdos556External.C33RankedProfileCheck65
end

-- C33RankedProfileCheck73
section
namespace Erdos556External.C33RankedProfileCheck73
open C33RankedProfileChecks
set_option autoImplicit false
set_option maxRecDepth 32768
set_option maxHeartbeats 0

theorem covers {s : Nat} (lo : 73≤s) (hi : s≤80) : verified s=true := by
  have cases : s=73 ∨ s=74 ∨ s=75 ∨ s=76 ∨ s=77 ∨ s=78 ∨ s=79 ∨ s=80 := by omega
  rcases cases with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide +kernel

#print axioms covers
end Erdos556External.C33RankedProfileCheck73
end

-- C33RankedProfileCheck81
section
namespace Erdos556External.C33RankedProfileCheck81
open C33RankedProfileChecks
set_option autoImplicit false
set_option maxRecDepth 32768
set_option maxHeartbeats 0

theorem covers {s : Nat} (lo : 81≤s) (hi : s≤88) : verified s=true := by
  have cases : s=81 ∨ s=82 ∨ s=83 ∨ s=84 ∨ s=85 ∨ s=86 ∨ s=87 ∨ s=88 := by omega
  rcases cases with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide +kernel

#print axioms covers
end Erdos556External.C33RankedProfileCheck81
end

-- C33RankedProfileCheck89
section
namespace Erdos556External.C33RankedProfileCheck89
open C33RankedProfileChecks
set_option autoImplicit false
set_option maxRecDepth 32768
set_option maxHeartbeats 0

theorem covers {s : Nat} (lo : 89≤s) (hi : s≤96) : verified s=true := by
  have cases : s=89 ∨ s=90 ∨ s=91 ∨ s=92 ∨ s=93 ∨ s=94 ∨ s=95 ∨ s=96 := by omega
  rcases cases with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide +kernel

#print axioms covers
end Erdos556External.C33RankedProfileCheck89
end

-- C33RankedProfileCheck97
section
namespace Erdos556External.C33RankedProfileCheck97
open C33RankedProfileChecks
set_option autoImplicit false
set_option maxRecDepth 32768
set_option maxHeartbeats 0

theorem covers {s : Nat} (lo : 97≤s) (hi : s≤104) : verified s=true := by
  have cases : s=97 ∨ s=98 ∨ s=99 ∨ s=100 ∨ s=101 ∨ s=102 ∨ s=103 ∨ s=104 := by omega
  rcases cases with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide +kernel

#print axioms covers
end Erdos556External.C33RankedProfileCheck97
end

-- C33RankedProfileCheck105
section
namespace Erdos556External.C33RankedProfileCheck105
open C33RankedProfileChecks
set_option autoImplicit false
set_option maxRecDepth 32768
set_option maxHeartbeats 0

theorem covers {s : Nat} (lo : 105≤s) (hi : s≤112) : verified s=true := by
  have cases : s=105 ∨ s=106 ∨ s=107 ∨ s=108 ∨ s=109 ∨ s=110 ∨ s=111 ∨ s=112 := by omega
  rcases cases with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide +kernel

#print axioms covers
end Erdos556External.C33RankedProfileCheck105
end

-- C33RankedProfileCheck113
section
namespace Erdos556External.C33RankedProfileCheck113
open C33RankedProfileChecks
set_option autoImplicit false
set_option maxRecDepth 32768
set_option maxHeartbeats 0

theorem covers {s : Nat} (lo : 113≤s) (hi : s≤120) : verified s=true := by
  have cases : s=113 ∨ s=114 ∨ s=115 ∨ s=116 ∨ s=117 ∨ s=118 ∨ s=119 ∨ s=120 := by omega
  rcases cases with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide +kernel

#print axioms covers
end Erdos556External.C33RankedProfileCheck113
end

-- C33RankedProfileCheck121
section
namespace Erdos556External.C33RankedProfileCheck121
open C33RankedProfileChecks
set_option autoImplicit false
set_option maxRecDepth 32768
set_option maxHeartbeats 0

theorem covers {s : Nat} (lo : 121≤s) (hi : s≤128) : verified s=true := by
  have cases : s=121 ∨ s=122 ∨ s=123 ∨ s=124 ∨ s=125 ∨ s=126 ∨ s=127 ∨ s=128 := by omega
  rcases cases with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide +kernel

#print axioms covers
end Erdos556External.C33RankedProfileCheck121
end

-- C33RankedProfileCheck129
section
namespace Erdos556External.C33RankedProfileCheck129
open C33RankedProfileChecks
set_option autoImplicit false
set_option maxRecDepth 32768
set_option maxHeartbeats 0

theorem covers {s : Nat} (lo : 129≤s) (hi : s≤129) : verified s=true := by
  have cases : s=129 := by omega
  rcases cases with rfl <;> decide +kernel

#print axioms covers
end Erdos556External.C33RankedProfileCheck129
end

-- C33RankedProfileRows
section
/-! Every cut required by the degree and connectivity profile is paid. -/
namespace Erdos556External.C33RankedProfileRows

open C33RankedProfileChecks
set_option autoImplicit false

abbrev ceiling := C33RankedProfileData.ceiling
abbrev degree := C33RankedProfileData.degree
abbrev links := C33RankedProfileData.links

theorem verified {s : Nat} (late : 65≤s) (top : s≤129) :
    C33RankedProfileChecks.verified s=true := by
  by_cases bounded65 : s≤72
  · exact C33RankedProfileCheck65.covers late bounded65
  by_cases bounded73 : s≤80
  · exact C33RankedProfileCheck73.covers (by omega) bounded73
  by_cases bounded81 : s≤88
  · exact C33RankedProfileCheck81.covers (by omega) bounded81
  by_cases bounded89 : s≤96
  · exact C33RankedProfileCheck89.covers (by omega) bounded89
  by_cases bounded97 : s≤104
  · exact C33RankedProfileCheck97.covers (by omega) bounded97
  by_cases bounded105 : s≤112
  · exact C33RankedProfileCheck105.covers (by omega) bounded105
  by_cases bounded113 : s≤120
  · exact C33RankedProfileCheck113.covers (by omega) bounded113
  by_cases bounded121 : s≤128
  · exact C33RankedProfileCheck121.covers (by omega) bounded121
  exact C33RankedProfileCheck129.covers (by omega) top

theorem covers {s t a b : Nat} (late : 65≤s) (top : s≤129)
    (few : t<C33RankedProfileData.links s) (lower : C33RankedProfileData.degree s+1≤a) (sorted : a≤b) (mass : a+b=s+t) :
    C33BridgeNumbers.Paid C33RankedProfileData.ceiling s (C33RankedProfileData.degree s) t a b := by
  let t₀ := C33RankedProfileData.plainThrough s
  have info := C33RankedProfileData.rowSizes late top
  obtain ⟨head,tail⟩ := Bool.and_eq_true_iff.mp (verified late top)
  by_cases small : t≤t₀
  · let larger := b+(t₀-t)
    have largeSorted : a≤larger := by dsimp [larger];omega
    have largeMass : a+larger=s+t₀ := by dsimp [larger];omega
    have idx : a-(C33RankedProfileData.degree s+1)∈List.range (width s t₀) := by
      unfold width
      exact List.mem_range.mpr (by omega)
    have cell := List.all_eq_true.mp head (a-(C33RankedProfileData.degree s+1)) idx
    change decide (C33RankedProfileData.ceiling (C33RankedProfileData.degree s+1+(a-(C33RankedProfileData.degree s+1)))+
      C33RankedProfileData.ceiling (s+t₀-(C33RankedProfileData.degree s+1+(a-(C33RankedProfileData.degree s+1))))≤C33RankedProfileData.ceiling s)=true at cell
    rw [show C33RankedProfileData.degree s+1+(a-(C33RankedProfileData.degree s+1))=a by omega,show s+t₀-a=larger by omega] at cell
    have newBound : C33RankedProfileData.ceiling a+C33RankedProfileData.ceiling larger≤C33RankedProfileData.ceiling s := of_decide_eq_true cell
    have ceilingOrder : C33RankedProfileData.ceiling b≤C33RankedProfileData.ceiling larger :=
      C33RankedProfileData.monotone (by dsimp [larger];omega) (by dsimp [t₀] at *;omega)
    exact Or.inl (Or.inl (OddPaidCuts.plain ((Nat.add_le_add_left ceilingOrder _).trans newBound)))
  change (List.range (C33RankedProfileData.links s-(t₀+1))).all (fun i => row s (t₀+1+i))=true at tail
  have index : t-(t₀+1)∈List.range (C33RankedProfileData.links s-(t₀+1)) := List.mem_range.mpr (by omega)
  have chosen := List.all_eq_true.mp tail (t-(t₀+1)) index
  rw [show t₀+1+(t-(t₀+1))=t by omega] at chosen
  have idx : a-(C33RankedProfileData.degree s+1)∈List.range (width s t) := by
    unfold width
    exact List.mem_range.mpr (by omega)
  have cell := List.all_eq_true.mp chosen (a-(C33RankedProfileData.degree s+1)) idx
  change C33BridgeNumbers.reflects C33RankedProfileData.ceiling s (C33RankedProfileData.degree s) t
    (C33RankedProfileData.degree s+1+(a-(C33RankedProfileData.degree s+1))) (s+t-(C33RankedProfileData.degree s+1+(a-(C33RankedProfileData.degree s+1))))=true at cell
  rw [show C33RankedProfileData.degree s+1+(a-(C33RankedProfileData.degree s+1))=a by omega,show s+t-a=b by omega] at cell
  exact C33BridgeNumbers.sound cell

#print axioms covers
end Erdos556External.C33RankedProfileRows
end
