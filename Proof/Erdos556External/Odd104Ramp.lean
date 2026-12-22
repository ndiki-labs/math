module
import all Erdos556External.OddFixedRamp188
import all Erdos556External.LowDeficitFirstColour

/-! Christian Hissibini, private. The exact integer four-row bound
permits the uniform surplus thirteen between m=104 and m=110. -/
namespace Erdos556External.Odd104Ramp

open Erdos556 RamseyC9 VariableHereditaryCore OddCutBudgetArithmetic188
set_option autoImplicit false

theorem terminal {m : Nat} (lower : 104≤m) (upper : m≤110) :
    ceiling m 12 (8*m+1)<LowDeficitFirstColour.secondFloor m := by
  have cases : m=104 ∨ m=105 ∨ m=106 ∨ m=107 ∨ m=108 ∨ m=109 ∨ m=110 := by omega
  rcases cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

theorem layer_floor {m : Nat} (large : 104≤m) :
    OddFixedLayerGrowth188.medium m≤LowDeficitFirstColour.secondFloor m := by
  unfold OddFixedLayerGrowth188.medium LowDeficitFirstColour.secondFloor
  omega

theorem below_dominant {m : Nat} (large : 104≤m) :
    LowDeficitFirstColour.secondFloor m≤(total m+2)/3 := by
  unfold LowDeficitFirstColour.secondFloor total
  omega

theorem recruit {m : Nat} (lower : 104≤m)
    (colour : Erdos556.EdgeColouring (8*m+1)) (symmetric : ∀ x y,colour x y=colour y x)
    (c : Fin 3) (absence : ¬ MonochromaticCycle (2*m+1) colour)
    (surplus : ceiling m 12 (8*m+1)<(colourGraph colour symmetric c).edgeCount) :
    Nonempty (Core m 12 colour symmetric c) := by
  classical
  let G := colourGraph colour symmetric c
  let P (s : Nat) := ∃ vertices : List (Fin (8*m+1)), vertices.Nodup ∧
    vertices.length=s ∧ ceiling m 12 s<G.edgeCountIn vertices
  have existsCore : ∃ s,P s := by
    refine ⟨8*m+1,List.finRange _,List.nodup_finRange _,List.length_finRange,?_⟩
    rw [G.edgeCountIn_finRange]
    exact surplus
  let s := Nat.find existsCore
  obtain ⟨vertices,distinct,size,above⟩ := Nat.find_spec existsCore
  change vertices.length=s at size
  change ceiling m 12 s<G.edgeCountIn vertices at above
  have proper : ∀ xs : List (Fin (8*m+1)), xs.Nodup → xs.length<s →
      G.edgeCountIn xs≤ceiling m 12 xs.length := by
    intro xs distinct shorter
    apply Nat.le_of_not_lt
    intro above
    exact Nat.find_min existsCore shorter ⟨xs,distinct,rfl,above⟩
  have orderLower : 4*m+1≤s := by
    apply Nat.le_of_not_lt
    intro small
    have bound := (fixedSmallCoreFact% Erdos556External.InitialHereditaryCore.small_actual_bound)
      (by omega : 2≤m) colour symmetric c absence vertices distinct (by omega)
    change G.edgeCountIn vertices≤m*vertices.length at bound
    rw [size,←ceiling_small m 12 s (by omega) (by omega)] at bound
    exact (not_lt_of_ge bound) above
  have orderUpper : s≤8*m+1 := by
    have bound := distinct.length_le_of_subset
      (show vertices⊆List.finRange (8*m+1) from fun _ _=>List.mem_finRange _)
    simpa only [size,List.length_finRange] using bound
  have minimum : ∀ x∈vertices,(s+3)/4+13≤G.degreeIn vertices x := by
    intro x hx
    have predecessor : (vertices.erase x).length+1=s := by
      rw [List.length_erase_of_mem hx,size]
      have positive : vertices.length>0 := List.length_pos_of_mem hx
      omega
    have erased := proper (vertices.erase x) (distinct.erase x) (by omega)
    have step := ceiling_step m 12 (vertices.erase x).length (by omega)
    rw [predecessor,show ((vertices.erase x).length+4)/4=(s+3)/4 by omega] at step
    have deletion := G.edgeCountIn_erase hx
    omega
  exact ⟨⟨vertices,distinct,by omega,by omega,by simpa only [size] using above,
    by simpa only [size] using proper,by simpa only [size] using minimum⟩⟩

#print axioms terminal
#print axioms recruit

end Erdos556External.Odd104Ramp
