module
import all Erdos556External.EvenVariableCore291
import all Erdos556External.CoupledCoreConnectivity

/-! Private actual cut38 consumer for the selected lower-even branch.
Christian Hissibini. Same proved cut budgets, true EVEN small-order cap,
actual colour and all induced cuts. DRAFT until the final root is checked. -/
namespace Erdos556External.EvenVariableConnectivity291
open RamseyC9 VariableHereditaryCore
open scoped Classical
set_option autoImplicit false

private theorem no_ordered_cut {m C:Nat} (large:291 ≤ m) (offset:47 ≤ C) (room:2*C+1 ≤ m)
    (colour:Erdos556.EdgeColouring (8*m-3)) (symmetric:∀x y,colour x y=colour y x)
    (cycleFree:¬Erdos556.MonochromaticCycle (2*m) colour) (blue:Fin 3)
    (H:Core m C colour symmetric blue) (A S B:List (Fin (8*m-3)))
    (cover:(A++S++B).Perm H.vertices) (left:A≠[]) (right:B≠[])
    (separator:S.length ≤ 38) (ordered:(A++S).length ≤ (S++B).length)
    (noCross:∀x∈A,∀y∈B,¬(colourGraph colour symmetric blue).Adj x y):False := by
  let G:=colourGraph colour symmetric blue
  let s:=H.vertices.length
  let a:=(A++S).length
  let b:=(S++B).length
  let k:=S.length
  have aPositive:0<A.length:=List.length_pos_iff.mpr left
  have bPositive:0<B.length:=List.length_pos_iff.mpr right
  have lengthCover:=cover.length_eq
  simp only [List.length_append] at lengthCover
  have mass:a+b=s+k:=by dsimp [a,b,s,k];simp only [List.length_append];omega
  have ab:a ≤ b:=ordered
  have kCap:k ≤ 38:=separator
  have sLow:4*m+1 ≤ s:=H.lower
  have sHigh:s ≤ 8*m+1:=by have upper:=H.upper;omega
  have aShort:a<s:=by dsimp [a,s];simp only [List.length_append];omega
  have bShort:b<s:=by dsimp [b,s];simp only [List.length_append];omega
  have totalND:(A++S++B).Nodup:=cover.nodup_iff.mpr H.distinct
  have aND:(A++S).Nodup:=(List.nodup_append.mp totalND).1
  have bND:(S++B).Nodup:=by
    have same:(A++(S++B)).Nodup:=by simpa only [List.append_assoc] using totalND
    exact (List.nodup_append.mp same).2.1
  have aBound:=H.proper (A++S) aND aShort
  have bBound:=H.proper (S++B) bND bShort
  change G.edgeCountIn (A++S) ≤ ceiling m C a at aBound
  change G.edgeCountIn (S++B) ≤ ceiling m C b at bBound
  have budget:=ActualSeparatorBudget.host_edge_budget G H.vertices A S B cover noCross
  have above:=H.above
  change ceiling m C s<G.edgeCountIn H.vertices at above
  have memberExists:∃x,x∈A:=by
    cases A with
    | nil => exact False.elim (left rfl)
    | cons x xs => exact ⟨x,List.mem_cons_self⟩
  obtain ⟨x,hx⟩:=memberExists
  have hostMember:x∈H.vertices:=cover.subset (List.mem_append_left B (List.mem_append_left S hx))
  have sideOrder:=ActualSeparatorBudget.side_order_of_actual_degree G H.vertices A S B cover noCross
    x hx (H.minimum x hostMember)
  change (s+3)/4+(C+1)+1 ≤ A.length+S.length at sideOrder
  have aStock:m+C+2 ≤ a:=by dsimp [a];rw [List.length_append];omega
  by_cases small:b ≤ 4*m
  · let d:=s-4*m
    have decomp:(s:Int)=4*(m:Int)+(d:Int):=by dsimp [d];omega
    have gap:=CoupledCut38Budget.small_cut_gap (m:Int) (d:Int) (k:Int) (a:Int) (b:Int)
      (by omega) (by dsimp [d];omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    rw [←decomp] at gap
    have aEdges:=EvenTailCore1502.twice_small
      (by omega:2 ≤ m) colour symmetric cycleFree blue (A++S) aND (by change a ≤ 4*m;omega)
    have bEdges:=EvenTailCore1502.twice_small
      (by omega:2 ≤ m) colour symmetric cycleFree blue (S++B) bND small
    change 2*(G.edgeCountIn (A++S):Int) ≤ InitialCutBudget.twiceSmall (m:Int) (a:Int) at aEdges
    change 2*(G.edgeCountIn (S++B):Int) ≤ InitialCutBudget.twiceSmall (m:Int) (b:Int) at bEdges
    have lower:=VariableSmallCutBudget.ceiling_lower m C s room (by omega)
    have scaled:=Nat.mul_le_mul_right d offset
    have ramp: m*s+47*d ≤ ceiling m C s:=by change m*s+C*d ≤ ceiling m C s at lower;omega
    have lifted:=Int.ofNat_le.mpr ramp
    simp only [Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat] at lifted
    have total:=Int.ofNat_le.mpr budget
    simp only [Nat.cast_add] at total
    have strictlyAbove:=Int.ofNat_lt.mpr above
    omega
  · have near:=CoupledCut38Budget.ceiling_near_base m C a room (by omega)
    have growth:=VariableSmallCutBudget.ceiling_growth m C b s (by omega) (by omega)
    have difference:s-b=a-k:=by omega
    rw [difference] at growth
    have gapZ:=CoupledCut38Budget.large_gap (m:Int) (C:Int) (a:Int) (k:Int)
      (by omega) (by omega) (by omega) (by omega) (by omega)
    have gap:m*a+20*C+100 < (m+C)*(a-k) := by
      apply Int.ofNat_lt.mp
      simpa only [Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_sub (show k ≤ a by omega)] using gapZ
    omega

theorem no_bounded_separator {m C:Nat} (large:291 ≤ m) (offset:47 ≤ C) (room:2*C+1 ≤ m)
    (colour:Erdos556.EdgeColouring (8*m-3)) (symmetric:∀x y,colour x y=colour y x)
    (cycleFree:¬Erdos556.MonochromaticCycle (2*m) colour) (blue:Fin 3)
    (H:Core m C colour symmetric blue) (A S B:List (Fin (8*m-3)))
    (cover:(A++S++B).Perm H.vertices) (left:A≠[]) (right:B≠[]) (separator:S.length ≤ 38)
    (noCross:∀x∈A,∀y∈B,¬(colourGraph colour symmetric blue).Adj x y):False := by
  by_cases ordered:(A++S).length ≤ (S++B).length
  · exact no_ordered_cut large offset room colour symmetric cycleFree blue H A S B cover left right separator ordered noCross
  · have permute:(B++S++A).Perm (A++S++B):=by
      have first:(B++S++A).Perm (A++(B++S)):=List.perm_append_comm
      have swap:(B++S).Perm (S++B):=List.perm_append_comm
      simpa only [List.append_assoc] using first.trans (swap.append_left A)
    have reverseOrder:(B++S).length ≤ (S++A).length:=by simp only [List.length_append] at ordered ⊢;omega
    exact no_ordered_cut large offset room colour symmetric cycleFree blue H B S A (permute.trans cover)
      right left separator reverseOrder (fun x hx y hy edge=>noCross y hy x hx ((colourGraph colour symmetric blue).symmetric edge))

theorem forCore {m : Nat} (large : 291≤m)
    (colour : Erdos556.EdgeColouring (8*m-3)) (symmetric : ∀x y,colour x y=colour y x)
    (cycleFree : ¬Erdos556.MonochromaticCycle (2*m) colour) (blue : Fin 3)
    (H : Core m (EvenVariableCore291.offset m) colour symmetric blue) :
    ∀S : Set ↥({v : Fin (8*m-3) | v∈H.vertices}),S.ncard<39 →
      (((InitialCoreConnectivity.actualGraph (colourGraph colour symmetric blue)).induce
        {v|v∈H.vertices}).induce Sᶜ).Connected := by
  apply InitialCoreConnectivity.connectedAfterDeletion_onFamily
    (InitialCoreConnectivity.actualGraph (colourGraph colour symmetric blue)) H.vertices H.distinct
    (by have lower:=H.lower;omega)
  intro removed left right few partition first last noCross
  exact no_bounded_separator large (by unfold EvenVariableCore291.offset;omega)
    (by unfold EvenVariableCore291.offset;omega) colour symmetric cycleFree blue H left removed right
    partition first last (by omega) noCross

theorem recruit {m : Nat} (large : 291≤m)
    (colour : Erdos556.EdgeColouring (8*m-3)) (symmetric : ∀x y,colour x y=colour y x)
    (cycleFree : ¬Erdos556.MonochromaticCycle (2*m) colour) :
    ∃blue : Fin 3,∃H : Core m (EvenVariableCore291.offset m) colour symmetric blue,
      ∀S : Set ↥({v : Fin (8*m-3) | v∈H.vertices}),S.ncard<39 →
        (((InitialCoreConnectivity.actualGraph (colourGraph colour symmetric blue)).induce
          {v|v∈H.vertices}).induce Sᶜ).Connected := by
  obtain ⟨blue,⟨H⟩⟩:=EvenVariableCore291.recruit large colour symmetric cycleFree
  exact ⟨blue,H,forCore large colour symmetric cycleFree blue H⟩

#check recruit
#print axioms recruit
end Erdos556External.EvenVariableConnectivity291
