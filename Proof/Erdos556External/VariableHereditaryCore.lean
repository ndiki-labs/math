module
public meta import Lean.PrivateName
import all Erdos556External.InitialHereditaryCore
import Lean

/-! Private candidate supplier for r85 variable odd ramp, Christian Hissibini.
The actual minimal induced core is recruited from the colouring. The offset
is floor((m-5)/6); the proof below concerns recruitment only, not the entire
nonbipartite/coupled-J branch. No separate helper admission is planned. -/
namespace Erdos556External.VariableHereditaryCore
open RamseyC9 Erdos556
open scoped Classical
set_option autoImplicit false
set_option maxRecDepth 4096

macro "coreFact%" name:ident : term =>
 pure (Lean.mkIdent (Lean.mkPrivateNameCore `Erdos556External.InitialHereditaryCore name.getId))

def offset (m:Nat):Nat:=(m-5)/6

def ceiling (m C s:Nat):Nat:=
  if s<4*m then m*s else
    (coreFact% Erdos556External.InitialHereditaryCore.quarterSum) s+C*s+2*m*(m-(2*C+1))

theorem offset_room (m:Nat) (large:5 ≤ m):2*offset m+1 ≤ m := by
  unfold offset
  omega

theorem base_value (m C:Nat) (room:2*C+1 ≤ m):ceiling m C (4*m)=4*m*m := by
  have div:4*m/4=m:=by omega
  have rem:4*m%4=0:=by omega
  have reconstruct:m-(2*C+1)+(2*C+1)=m:=by omega
  have identity:(m+1)*(2*m)+C*(4*m)+2*m*(m-(2*C+1))=4*m*m := by
    calc
      _ = 2*m*m+2*m*(m-(2*C+1)+(2*C+1)):=by ring
      _ = _:=by rw [reconstruct];ring
  have quarter:(coreFact% Erdos556External.InitialHereditaryCore.quarterSum) (4*m)=
      (m+1)*(2*m) := by
    change (4*m/4+1)*(2*(4*m/4)+4*m%4)=(m+1)*(2*m)
    simp only [div,rem,Nat.add_zero]
  simpa only [ceiling,Nat.lt_irrefl,ite_false,quarter] using identity

theorem ceiling_small (m C s:Nat) (room:2*C+1 ≤ m) (small:s ≤ 4*m):
    ceiling m C s=m*s := by
  by_cases strict:s<4*m
  · exact if_pos strict
  · have same:s=4*m:=by omega
    rw [same,base_value m C room]
    ring

theorem ceiling_step (m C p:Nat) (base:4*m ≤ p):
    ceiling m C (p+1)=ceiling m C p+(p+4)/4+C := by
  have step:=(coreFact% Erdos556External.InitialHereditaryCore.quarter_step) p
  simp only [ceiling,show ¬p+1<4*m by omega,show ¬p<4*m by omega,ite_false,step]
  ring

theorem global_value (m C:Nat) (room:2*C+1 ≤ m):
    ceiling m C (8*m+1)=10*m*m+(4*C+4)*m+C+1 := by
  have div:(8*m+1)/4=2*m:=by omega
  have rem:(8*m+1)%4=1:=by omega
  have reconstruct:m-(2*C+1)+(2*C+1)=m:=by omega
  have identity:(2*m+1)*(2*(2*m)+1)+C*(8*m+1)+2*m*(m-(2*C+1))=
      10*m*m+(4*C+4)*m+C+1 := by
    calc
      _ = 8*m*m+(4*C+4)*m+C+1+2*m*(m-(2*C+1)+(2*C+1)):=by ring
      _ = _:=by rw [reconstruct];ring
  have quarter:(coreFact% Erdos556External.InitialHereditaryCore.quarterSum) (8*m+1)=
      (2*m+1)*(2*(2*m)+1) := by
    change ((8*m+1)/4+1)*(2*((8*m+1)/4)+(8*m+1)%4)=(2*m+1)*(2*(2*m)+1)
    rw [div,rem]
  simpa only [ceiling,show ¬8*m+1<4*m by omega,ite_false,quarter] using identity

theorem global_excess (m:Nat) (large:5 ≤ m):
    ceiling m (offset m) (8*m+1)<CoreBudgetTail.dominantFloor m := by
  let C:=offset m
  let r:=(m-5)%6
  have division:m=6*C+5+r:=by dsimp only [C,offset,r];omega
  have identity:3*(10*m*m+(4*C+4)*m+C+1)+
      (12*C*r+9*C+2*r*r+12*r+7)=32*m*m+4*m := by
    rw [division]
    ring
  have positive:0 < 12*C*r+9*C+2*r*r+12*r+7:=by omega
  have density:32*m*m+4*m ≤ 3*CoreBudgetTail.dominantFloor m := by
    unfold CoreBudgetTail.dominantFloor
    omega
  rw [global_value m (offset m) (offset_room m large)]
  change 10*m*m+(4*C+4)*m+C+1 < CoreBudgetTail.dominantFloor m
  omega

structure Core {N:Nat} (m C:Nat) (colour:Erdos556.EdgeColouring N)
    (symmetric:∀x y,colour x y=colour y x) (blue:Fin 3) where
  vertices:List (Fin N)
  distinct:vertices.Nodup
  lower:4*m+1 ≤ vertices.length
  upper:vertices.length ≤ N
  above:ceiling m C vertices.length < (colourGraph colour symmetric blue).edgeCountIn vertices
  proper:∀xs:List (Fin N),xs.Nodup → xs.length < vertices.length →
    (colourGraph colour symmetric blue).edgeCountIn xs ≤ ceiling m C xs.length
  minimum:∀x∈vertices,(vertices.length+3)/4+(C+1) ≤
    (colourGraph colour symmetric blue).degreeIn vertices x

theorem recruit {m:Nat} (large:291 ≤ m)
    (colour:Erdos556.EdgeColouring (8*m+1)) (symmetric:∀x y,colour x y=colour y x)
    (cycleFree:¬MonochromaticCycle (2*m+1) colour):
    ∃blue:Fin 3,CoreBudgetTail.dominantFloor m ≤ (colourGraph colour symmetric blue).edgeCount ∧
      Nonempty (Core m (offset m) colour symmetric blue) := by
  classical
  obtain ⟨blue,density⟩:=DominantColourDensity.recruit_dominant_colour m colour symmetric
  change CoreBudgetTail.dominantFloor m ≤ (colourGraph colour symmetric blue).edgeCount at density
  let C:=offset m
  let G:=colourGraph colour symmetric blue
  let P (s:Nat):=∃xs:List (Fin (8*m+1)),xs.Nodup ∧ xs.length=s ∧ ceiling m C s<G.edgeCountIn xs
  have existsCore:∃s,P s := by
    refine ⟨8*m+1,List.finRange _,List.nodup_finRange _,List.length_finRange,?_⟩
    rw [G.edgeCountIn_finRange]
    exact Nat.lt_of_lt_of_le (global_excess m (by omega)) density
  let s:=Nat.find existsCore
  obtain ⟨vertices,distinct,size,above⟩:=Nat.find_spec existsCore
  change vertices.length=s at size
  change ceiling m C s<G.edgeCountIn vertices at above
  have proper:∀xs:List (Fin (8*m+1)),xs.Nodup → xs.length<s → G.edgeCountIn xs ≤ ceiling m C xs.length := by
    intro xs nd shorter
    apply Nat.le_of_not_lt
    intro excess
    exact Nat.find_min existsCore shorter ⟨xs,nd,rfl,excess⟩
  have room:2*C+1 ≤ m:=offset_room m (by omega)
  have lower:4*m+1 ≤ s := by
    apply Nat.le_of_not_lt
    intro small
    have bound:=(coreFact% Erdos556External.InitialHereditaryCore.small_actual_bound)
      (by omega : 2 ≤ m) colour symmetric blue cycleFree vertices distinct (by omega)
    change G.edgeCountIn vertices ≤ m*vertices.length at bound
    rw [size,←ceiling_small m C s room (by omega)] at bound
    exact (not_lt_of_ge bound) above
  have upper:s ≤ 8*m+1 := by
    have bound:=distinct.length_le_of_subset
      (show vertices⊆List.finRange (8*m+1) from fun _ _=>List.mem_finRange _)
    simpa only [size,List.length_finRange] using bound
  have minimum:∀x∈vertices,(s+3)/4+(C+1) ≤ G.degreeIn vertices x := by
    intro x hx
    have erased:=proper (vertices.erase x) (distinct.erase x)
      (by rw [List.length_erase_of_mem hx,size];omega)
    have lengthStep:(vertices.erase x).length+1=s:=by rw [List.length_erase_of_mem hx,size];omega
    have step:=ceiling_step m C (vertices.erase x).length (by omega)
    rw [lengthStep] at step
    have division:((vertices.erase x).length+4)/4=(s+3)/4:=by omega
    rw [division] at step
    have deletion:=G.edgeCountIn_erase hx
    omega
  exact ⟨blue,density,⟨⟨vertices,distinct,by omega,by omega,by simpa only [size] using above,
    by simpa only [size] using proper,by simpa only [size] using minimum⟩⟩⟩

#check recruit
#print axioms recruit
end Erdos556External.VariableHereditaryCore
