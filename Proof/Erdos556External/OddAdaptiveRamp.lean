module
import all Erdos556External.OddFixedRamp188
import all Erdos556External.ShortRemainderDensityTransfer

/-! Christian Hissibini, private. Recruit the actual minimal core
for the offset floor(m/8). The improved density of the second
colour already exceeds this ramp by at least thirty-six edges. -/
namespace Erdos556External.OddAdaptiveRamp

open Erdos556 RamseyC9 VariableHereditaryCore
open ShortRemainderDensityTransfer OddCutBudgetArithmetic188
set_option autoImplicit false

def offset (m : Nat) : Nat := max 14 (m/8)

theorem offset_eq {m : Nat} (large : 112≤m) : offset m=m/8 :=
  Nat.max_eq_right (by omega)

theorem gain {m : Nat} (large : 112≤m) :
    ceiling m (offset m-1) (8*m+1)+36≤secondFloor m := by
  rw [offset_eq large]
  let b := m/8
  have positive : 14≤b := by dsimp only [b];omega
  have decomp : m=8*b+m%8 := by dsimp only [b];omega
  have room : 2*(b-1)+1≤m := by omega
  have ramp := global_value m (b-1) room
  rw [show 4*(b-1)+4=4*b by omega] at ramp
  have normalized : ceiling m (b-1) (8*m+1)=10*m*m+4*b*m+b := by omega
  change ceiling m (b-1) (8*m+1)+36≤secondFloor m
  rw [normalized]
  unfold secondFloor
  have square : m*m=8*b*m+(m%8)*m := by
    calc
      _ = (8*b+m%8)*m := congrArg (fun x=>x*m) decomp
      _ = _ := by ring
  simp only [pow_two,Nat.mul_assoc] at square ⊢
  omega

theorem middle_le_dominant (m : Nat) (large : 112≤m) :
    secondFloor m≤(total m+2)/3 := by
  unfold secondFloor total
  omega

theorem recruit {m : Nat} (lower : 111≤m)
    (colour : Erdos556.EdgeColouring (8*m+1)) (symmetric : ∀ x y,colour x y=colour y x)
    (c : Fin 3) (absence : ¬ MonochromaticCycle (2*m+1) colour)
    (surplus : ceiling m (offset m-1) (8*m+1)<(colourGraph colour symmetric c).edgeCount) :
    Nonempty (Core m (offset m-1) colour symmetric c) := by
  classical
  let G := colourGraph colour symmetric c
  have rate : 14≤offset m := Nat.le_max_left _ _
  have fits : 2*(offset m-1)+1≤m := by unfold offset;omega
  let P (s : Nat) := ∃ vertices : List (Fin (8*m+1)), vertices.Nodup ∧
    vertices.length=s ∧ ceiling m (offset m-1) s<G.edgeCountIn vertices
  have existsCore : ∃ s,P s := by
    refine ⟨8*m+1,List.finRange _,List.nodup_finRange _,List.length_finRange,?_⟩
    rw [G.edgeCountIn_finRange]
    exact surplus
  let s := Nat.find existsCore
  obtain ⟨vertices,distinct,size,above⟩ := Nat.find_spec existsCore
  change vertices.length=s at size
  change ceiling m (offset m-1) s<G.edgeCountIn vertices at above
  have proper : ∀ xs : List (Fin (8*m+1)), xs.Nodup → xs.length<s →
      G.edgeCountIn xs≤ceiling m (offset m-1) xs.length := by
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
    rw [size,←ceiling_small m (offset m-1) s fits (by omega)] at bound
    exact (not_lt_of_ge bound) above
  have orderUpper : s≤8*m+1 := by
    have bound := distinct.length_le_of_subset
      (show vertices⊆List.finRange (8*m+1) from fun _ _=>List.mem_finRange _)
    simpa only [size,List.length_finRange] using bound
  have minimum : ∀ x∈vertices,(s+3)/4+offset m≤G.degreeIn vertices x := by
    intro x hx
    have predecessor : (vertices.erase x).length+1=s := by
      rw [List.length_erase_of_mem hx,size]
      have positive : vertices.length>0 := List.length_pos_of_mem hx
      omega
    have erased := proper (vertices.erase x) (distinct.erase x) (by omega)
    have step := ceiling_step m (offset m-1) (vertices.erase x).length (by omega)
    rw [predecessor,show ((vertices.erase x).length+4)/4=(s+3)/4 by omega] at step
    have deletion := G.edgeCountIn_erase hx
    omega
  exact ⟨⟨vertices,distinct,by omega,by omega,by simpa only [size] using above,
    by simpa only [size] using proper,by simpa only [size,show offset m-1+1=offset m by omega] using minimum⟩⟩


#print axioms gain
#print axioms recruit

end Erdos556External.OddAdaptiveRamp
