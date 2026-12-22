module
import all Erdos556External.EvenTailCore1502
import all Erdos556External.VariableHereditaryCore

/-! Private necessary actual recruitment for the selected lower even branch.
Christian Hissibini. Reuse the qualified caps at their TRUE allm>=2 types.
The existing variable ramp is unchanged; offset and real palette differ.
DRAFT until the composed scientific root passes all verification gates. -/
namespace Erdos556External.EvenVariableCore291
open RamseyC9 Erdos556 VariableHereditaryCore
open scoped Classical
set_option autoImplicit false

def offset (m : Nat) : Nat := (m-8)/6

private theorem global_balance (m : Nat) (large : 291≤m) :
    6*ceiling m (offset m) (8*m-3)+2*(2*m*((m-8)%6)+9*offset m+6)=
      (8*m-3)*(8*m-3-1) := by
  let C:=offset m
  let r:=(m-8)%6
  have division : m=6*C+8+r := by dsimp [C,r,offset];omega
  have high : ¬8*m-3<4*m := by omega
  have div : (8*m-3)/4=2*m-1 := by omega
  have rem : (8*m-3)%4=1 := by omega
  have q : (coreFact% Erdos556External.InitialHereditaryCore.quarterSum) (8*m-3)=
      (2*m)*(4*m-1) := by
    change ((8*m-3)/4+1)*(2*((8*m-3)/4)+(8*m-3)%4)=_
    rw [div,rem]
    congr 1 <;> omega
  rw [ceiling,if_neg high,q]
  change 6*((2*m)*(4*m-1)+C*(8*m-3)+2*m*(m-(2*C+1)))+
    2*(2*m*r+9*C+6)=_
  have rest : m-(2*C+1)=4*C+7+r := by omega
  have four : 4*m-1=24*C+31+4*r := by omega
  have predecessor : 8*m-3-1=48*C+60+8*r := by omega
  have order : 8*m-3=48*C+61+8*r := by omega
  rw [rest,four,predecessor,order,division]
  ring

theorem recruit {m : Nat} (large : 291≤m)
    (colour : Erdos556.EdgeColouring (8*m-3)) (symmetric : ∀x y,colour x y=colour y x)
    (cycleFree : ¬MonochromaticCycle (2*m) colour) :
    ∃blue : Fin 3,Nonempty (Core m (offset m) colour symmetric blue) := by
  classical
  let N:=8*m-3
  let C:=offset m
  let G:=fun c : Fin 3=>colourGraph colour symmetric c
  have balance:=global_balance m large
  have partition:=DominantColourDensity.actual_edge_partition colour symmetric
  have positive : 0<2*(2*m*((m-8)%6)+9*offset m+6) := by omega
  have dominant : ∃blue : Fin 3,ceiling m C N<(G blue).edgeCount := by
    by_cases zero : ceiling m C N<(G 0).edgeCount
    · exact ⟨0,zero⟩
    by_cases one : ceiling m C N<(G 1).edgeCount
    · exact ⟨1,one⟩
    refine ⟨2,?_⟩
    change 2*((G 0).edgeCount+(G 1).edgeCount+(G 2).edgeCount)=_ at partition
    change 6*ceiling m C N+2*(2*m*((m-8)%6)+9*offset m+6)=_ at balance
    omega
  obtain ⟨blue,density⟩:=dominant
  let P (s : Nat):=∃xs : List (Fin N),xs.Nodup ∧ xs.length=s ∧ ceiling m C s<(G blue).edgeCountIn xs
  have existsCore : ∃s,P s := by
    refine ⟨N,List.finRange _,List.nodup_finRange _,List.length_finRange,?_⟩
    rwa [Graph.edgeCountIn_finRange]
  let s:=Nat.find existsCore
  obtain ⟨vertices,distinct,size,above⟩:=Nat.find_spec existsCore
  change vertices.length=s at size
  change ceiling m C s<(G blue).edgeCountIn vertices at above
  have proper : ∀xs : List (Fin N),xs.Nodup → xs.length<s →
      (G blue).edgeCountIn xs≤ceiling m C xs.length := by
    intro xs nd shorter
    apply Nat.le_of_not_lt
    intro excess
    exact Nat.find_min existsCore shorter ⟨xs,nd,rfl,excess⟩
  have room : 2*C+1≤m := by dsimp [C,offset];omega
  have lower : 4*m+1≤s := by
    apply Nat.le_of_not_lt
    intro small
    have bound:=EvenTailCore1502.linear_list_cap (by omega : 2≤m) colour symmetric blue cycleFree vertices distinct (by omega)
    change (G blue).edgeCountIn vertices≤m*vertices.length at bound
    rw [size,←ceiling_small m C s room (by omega)] at bound
    exact (not_lt_of_ge bound) above
  have upper : s≤N := by
    have bound:=distinct.length_le_of_subset (show vertices⊆List.finRange N from fun _ _=>List.mem_finRange _)
    simpa only [size,List.length_finRange] using bound
  have minimum : ∀x∈vertices,(s+3)/4+(C+1)≤(G blue).degreeIn vertices x := by
    intro x hx
    have erased:=proper (vertices.erase x) (distinct.erase x)
      (by rw [List.length_erase_of_mem hx,size];omega)
    have lengthStep : (vertices.erase x).length+1=s := by rw [List.length_erase_of_mem hx,size];omega
    have step:=ceiling_step m C (vertices.erase x).length (by omega)
    rw [lengthStep] at step
    have division : ((vertices.erase x).length+4)/4=(s+3)/4 := by omega
    rw [division] at step
    have deletion:=(G blue).edgeCountIn_erase hx
    omega
  exact ⟨blue,⟨⟨vertices,distinct,by omega,by simpa only [size] using upper,
    by simpa only [size] using above,by simpa only [size] using proper,by simpa only [size] using minimum⟩⟩⟩

#check recruit
#print axioms recruit
end Erdos556External.EvenVariableCore291
