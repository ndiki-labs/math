module
public meta import Lean.PrivateName
import all Erdos556External.EvenCoarseExterior
import all Erdos556External.InitialCoreCutExclusion
import Lean

/-! Private selected common-ramp recruitment for the large-even branch.
Christian Hissibini. Same constant249 ramp and actual Core structure as
the qualified generic graph consumers. The new palette has order8m-3 and
the exact forbidden cycle is EVEN2m. DRAFT until the full root is checked. -/
namespace Erdos556External.EvenTailCore1502
open RamseyC9 Erdos556 ExteriorPotential InitialHereditaryCore
open scoped Classical
set_option autoImplicit false

macro "evenTailCoreFact%" name:ident : term =>
 pure (Lean.mkIdent (Lean.mkPrivateNameCore `Erdos556External.InitialHereditaryCore name.getId))
macro "evenTailCutFact%" name:ident : term =>
 pure (Lean.mkIdent (Lean.mkPrivateNameCore `Erdos556External.InitialCoreCutExclusion name.getId))

theorem refined_list_cap {N m : Nat} (two : 2≤m)
    (xs : List (Fin N)) (distinct : xs.Nodup) (lower : 2*m≤xs.length) (upper : xs.length≤4*m)
    (colour : Erdos556.EdgeColouring N) (symmetric : ∀x y,colour x y=colour y x)
    (blue : Fin 3) (cycleFree : ¬MonochromaticCycle (2*m) colour) :
    (colourGraph colour symmetric blue).edgeCountIn xs≤
      Nat.choose (2*m) 2+Nat.choose (xs.length-2*m+1) 2 := by
  have cap:=EvenCoarseExterior.actual_list_cap two xs distinct upper colour symmetric blue cycleFree
  have base : triangle (2*m-1)=Nat.choose (2*m) 2 := by unfold triangle;congr 1;omega
  by_cases small : xs.length-1≤2*m-1
  · have same : xs.length=2*m := by omega
    rw [budget,if_pos small,show xs.length-1=2*m-1 by omega,base] at cap
    simpa only [same,Nat.sub_self,Nat.zero_add,Nat.choose_eq_zero_of_lt (by decide : 1<2),Nat.add_zero] using cap
  · have remainder : xs.length-1-(2*m-1)+1=xs.length-2*m+1 := by omega
    rw [budget,if_neg small,base] at cap
    change (colourGraph colour symmetric blue).edgeCountIn xs≤
      Nat.choose (2*m) 2+Nat.choose (xs.length-1-(2*m-1)+1) 2 at cap
    rwa [remainder] at cap

theorem linear_list_cap {N m : Nat} (two : 2≤m)
    (colour : Erdos556.EdgeColouring N) (symmetric : ∀x y,colour x y=colour y x)
    (blue : Fin 3) (cycleFree : ¬MonochromaticCycle (2*m) colour)
    (xs : List (Fin N)) (distinct : xs.Nodup) (small : xs.length≤4*m) :
    (colourGraph colour symmetric blue).edgeCountIn xs≤m*xs.length := by
  by_cases tiny : xs.length≤2*m
  · have bound:=complete_bound (colourGraph colour symmetric blue) xs
    have twice:=choose_twice xs.length
    have product:=Nat.mul_le_mul_left xs.length (show xs.length-1≤2*m by omega)
    have identity : xs.length*(2*m)=2*(m*xs.length) := by ring
    rw [identity] at product
    omega
  · exact Nat.le_trans (refined_list_cap two xs distinct (by omega) small colour symmetric blue cycleFree)
      ((evenTailCoreFact% Erdos556External.InitialHereditaryCore.exterior_numeric)
        m xs.length (by omega) small)

theorem twice_small {N m : Nat} (two : 2≤m)
    (colour : Erdos556.EdgeColouring N) (symmetric : ∀x y,colour x y=colour y x)
    (cycleFree : ¬MonochromaticCycle (2*m) colour) (blue : Fin 3)
    (xs : List (Fin N)) (distinct : xs.Nodup) (short : xs.length≤4*m) :
    2*((colourGraph colour symmetric blue).edgeCountIn xs : Int)≤
      InitialCutBudget.twiceSmall (m:Int) (xs.length:Int) := by
  by_cases tiny : xs.length≤2*m
  · have bound:=Int.ofNat_le.mpr (complete_bound (colourGraph colour symmetric blue) xs)
    have value:=(evenTailCutFact% Erdos556External.InitialCoreCutExclusion.choose_int) xs.length
    rw [InitialCutBudget.twiceSmall,if_pos (show (xs.length:Int)≤2*(m:Int) by omega)]
    omega
  · have bound:=Int.ofNat_le.mpr (refined_list_cap two xs distinct (by omega) short colour symmetric blue cycleFree)
    simp only [Nat.cast_add] at bound
    have first:=(evenTailCutFact% Erdos556External.InitialCoreCutExclusion.choose_int) (2*m)
    have second:=(evenTailCutFact% Erdos556External.InitialCoreCutExclusion.choose_int) (xs.length-2*m+1)
    have castSecond : ((xs.length-2*m+1 : Nat):Int)=(xs.length:Int)-2*(m:Int)+1 := by
      simp only [Nat.cast_add,Nat.cast_sub (show 2*m≤xs.length by omega),Nat.cast_mul,Nat.cast_ofNat,Nat.cast_one]
    simp only [Nat.cast_mul,Nat.cast_ofNat] at first
    rw [castSecond] at second
    rw [InitialCutBudget.twiceSmall,if_neg (show ¬(xs.length:Int)≤2*(m:Int) by omega)]
    ring_nf at bound first second ⊢
    omega

private theorem global_balance (m : Nat) (tail : 1502≤m) :
    6*ceiling m (8*m-3)+2*(2*m*(m-1502)+2247)=(8*m-3)*(8*m-3-1) := by
  obtain ⟨h,rfl⟩:=Nat.exists_eq_add_of_le tail
  have above : ¬8*(1502+h)-3<4*(1502+h) := by omega
  rw [ceiling,if_neg above]
  change 6*(((8*(1502+h)-3)/4+1)*(2*((8*(1502+h)-3)/4)+(8*(1502+h)-3)%4)+
    249*(8*(1502+h)-3)+2*(1502+h)*(1502+h-499))+
    2*(2*(1502+h)*(1502+h-1502)+2247)=_
  rw [show (8*(1502+h)-3)/4=3003+2*h by omega,
    show (8*(1502+h)-3)%4=1 by omega,
    show 8*(1502+h)-3-1=12012+8*h by omega,
    show 8*(1502+h)-3=12013+8*h by omega,
    show 1502+h-499=1003+h by omega,show 1502+h-1502=h by omega]
  ring

theorem recruit {m : Nat} (tail : 1502≤m)
    (colour : Erdos556.EdgeColouring (8*m-3)) (symmetric : ∀x y,colour x y=colour y x)
    (cycleFree : ¬MonochromaticCycle (2*m) colour) :
    ∃blue : Fin 3,Nonempty (Core m colour symmetric blue) := by
  classical
  let N:=8*m-3
  let G:=fun c : Fin 3=>colourGraph colour symmetric c
  have balance:=global_balance m tail
  have partition:=DominantColourDensity.actual_edge_partition colour symmetric
  have positive : 0<2*(2*m*(m-1502)+2247) := by omega
  have dominant : ∃blue : Fin 3,ceiling m N<(G blue).edgeCount := by
    by_cases zero : ceiling m N<(G 0).edgeCount
    · exact ⟨0,zero⟩
    by_cases one : ceiling m N<(G 1).edgeCount
    · exact ⟨1,one⟩
    refine ⟨2,?_⟩
    change 2*((G 0).edgeCount+(G 1).edgeCount+(G 2).edgeCount)=_ at partition
    change 6*ceiling m N+2*(2*m*(m-1502)+2247)=_ at balance
    omega
  obtain ⟨blue,density⟩:=dominant
  let P (s : Nat):=∃xs : List (Fin N),xs.Nodup ∧ xs.length=s ∧ ceiling m s<(G blue).edgeCountIn xs
  have existsCore : ∃s,P s := by
    refine ⟨N,List.finRange _,List.nodup_finRange _,List.length_finRange,?_⟩
    rwa [Graph.edgeCountIn_finRange]
  let s:=Nat.find existsCore
  obtain ⟨vertices,distinct,size,above⟩:=Nat.find_spec existsCore
  change vertices.length=s at size
  change ceiling m s<(G blue).edgeCountIn vertices at above
  have proper : ∀xs : List (Fin N),xs.Nodup → xs.length<s → (G blue).edgeCountIn xs≤ceiling m xs.length := by
    intro xs nd shorter
    apply Nat.le_of_not_lt
    intro excess
    exact Nat.find_min existsCore shorter ⟨xs,nd,rfl,excess⟩
  have lower : 4*m+1≤s := by
    apply Nat.le_of_not_lt
    intro small
    have bound:=linear_list_cap (by omega : 2≤m) colour symmetric blue cycleFree vertices distinct (by omega)
    change (G blue).edgeCountIn vertices≤m*vertices.length at bound
    rw [size,←(evenTailCoreFact% Erdos556External.InitialHereditaryCore.ceiling_small) m s (by omega) (by omega)] at bound
    exact (not_lt_of_ge bound) above
  have upper : s≤N := by
    have bound:=distinct.length_le_of_subset (show vertices⊆List.finRange N from fun _ _=>List.mem_finRange _)
    simpa only [size,List.length_finRange] using bound
  have minimum : ∀x∈vertices,(s+3)/4+250≤(G blue).degreeIn vertices x := by
    intro x hx
    have erased:=proper (vertices.erase x) (distinct.erase x)
      (by rw [List.length_erase_of_mem hx,size];omega)
    have lengthStep : (vertices.erase x).length+1=s := by rw [List.length_erase_of_mem hx,size];omega
    have step:=(evenTailCoreFact% Erdos556External.InitialHereditaryCore.ceiling_step)
      m (vertices.erase x).length (by omega) (by omega)
    rw [lengthStep] at step
    have division : ((vertices.erase x).length+4)/4=(s+3)/4 := by omega
    rw [division] at step
    have deletion:=(G blue).edgeCountIn_erase hx
    omega
  exact ⟨blue,⟨⟨vertices,distinct,by omega,by simpa only [size] using upper,
    by simpa only [size] using above,by simpa only [size] using proper,by simpa only [size] using minimum⟩⟩⟩

#check recruit
#print axioms recruit
#check twice_small
#print axioms twice_small
end Erdos556External.EvenTailCore1502
