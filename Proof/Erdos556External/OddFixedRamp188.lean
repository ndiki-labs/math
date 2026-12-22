module
public meta import Lean.PrivateName
import all Erdos556External.OddTwoCuts188
import all Erdos556External.VariableHereditaryCore
import Lean

/-! Christian Hissibini, private. Recruit the fixed b=23 minimal induced
core for either dense colour of the two-cut argument. Connectivity and
the prescribed paths of the minimal core are separate obligations. -/
namespace Erdos556External.OddFixedRamp188

open Erdos556 RamseyC9 VariableHereditaryCore OddCutBudgetArithmetic188
set_option autoImplicit false

macro "fixedSmallCoreFact%" name:ident : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `Erdos556External.InitialHereditaryCore name.getId))

theorem medium_excess (m : Nat) (lower : 188≤m) :
    ceiling m 22 (8*m+1) < (21*m^2-3*m+1)/2 := by
  rw [global_value m 22 (by omega)]
  have room := Nat.mul_le_mul_left m (show 188≤m from lower)
  have restore : (21*m^2-3*m)+3*m=21*m^2 := by
    have square : m≤m*m := by
      have mul := Nat.mul_le_mul_left m (show 1≤m by omega)
      simpa only [Nat.mul_one] using mul
    rw [pow_two]
    omega
  simp only [pow_two, Nat.mul_assoc] at room restore ⊢
  omega

theorem dominant_excess (m : Nat) (lower : 188≤m) :
    ceiling m 22 (8*m+1) < (total m+2)/3 := by
  have medium := medium_excess m lower
  have ceilingBound : (21*m^2-3*m+1)/2 ≤ (total m+2)/3 := by
    unfold total
    have nonnegative : 0≤m*m := Nat.zero_le _
    have nonnegative' : 0≤m := Nat.zero_le _
    simp only [pow_two] at *
    omega
  exact medium.trans_le ceilingBound

theorem recruit {m : Nat} (lower : 184≤m)
    (colour : Erdos556.EdgeColouring (8*m+1)) (symmetric : ∀ x y,colour x y=colour y x)
    (c : Fin 3) (absence : ¬ MonochromaticCycle (2*m+1) colour)
    (surplus : ceiling m 22 (8*m+1)<(colourGraph colour symmetric c).edgeCount) :
    Nonempty (Core m 22 colour symmetric c) := by
  classical
  let G := colourGraph colour symmetric c
  let P (s : Nat) := ∃ vertices : List (Fin (8*m+1)), vertices.Nodup ∧
    vertices.length=s ∧ ceiling m 22 s<G.edgeCountIn vertices
  have existsCore : ∃ s,P s := by
    refine ⟨8*m+1,List.finRange _,List.nodup_finRange _,List.length_finRange,?_⟩
    rw [G.edgeCountIn_finRange]
    exact surplus
  let s := Nat.find existsCore
  obtain ⟨vertices,distinct,size,above⟩ := Nat.find_spec existsCore
  change vertices.length=s at size
  change ceiling m 22 s<G.edgeCountIn vertices at above
  have proper : ∀ xs : List (Fin (8*m+1)), xs.Nodup → xs.length<s →
      G.edgeCountIn xs≤ceiling m 22 xs.length := by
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
    rw [size,←ceiling_small m 22 s (by omega) (by omega)] at bound
    exact (not_lt_of_ge bound) above
  have orderUpper : s≤8*m+1 := by
    have bound := distinct.length_le_of_subset
      (show vertices⊆List.finRange (8*m+1) from fun _ _=>List.mem_finRange _)
    simpa only [size,List.length_finRange] using bound
  have minimum : ∀ x∈vertices,(s+3)/4+23≤G.degreeIn vertices x := by
    intro x hx
    have predecessor : (vertices.erase x).length+1=s := by
      rw [List.length_erase_of_mem hx,size]
      have positive : vertices.length>0 := List.length_pos_of_mem hx
      omega
    have erased := proper (vertices.erase x) (distinct.erase x) (by omega)
    have step := ceiling_step m 22 (vertices.erase x).length (by omega)
    rw [predecessor,show ((vertices.erase x).length+4)/4=(s+3)/4 by omega] at step
    have deletion := G.edgeCountIn_erase hx
    omega
  exact ⟨⟨vertices,distinct,by omega,by omega,by simpa only [size] using above,
    by simpa only [size] using proper,by simpa only [size] using minimum⟩⟩

#print axioms medium_excess
#print axioms dominant_excess
#print axioms recruit

end Erdos556External.OddFixedRamp188
