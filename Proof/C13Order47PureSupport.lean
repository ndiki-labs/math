module
public meta import Lean.PrivateName
import all C13Order47PureLedger

/-! Christian Hissibini, private. Charge the physical contacts lost at
the best of the disjoint endpoint pairs in the actual bipartite cut. -/
namespace Erdos556External.C13Order47PureSupport

open RamseyC12 C12RostaFrame C12RostaRed C13ShortestOddRim
open C12ShortCircumference (relation)
open C13PentagonPartitionBudget (image block)
open C13PartitionEdgeLedger (directed)
open C13RimCutContacts (count)
open scoped BigOperators
set_option autoImplicit false
set_option maxRecDepth 16384

macro "contactCount47%" name:ident : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `C13PentagonTerminalContacts name.getId))
macro "support47%" name:ident : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `C13PentagonTerminalSupport name.getId))

theorem account {n m t q : Nat} (G : Graph n) (label : Fin m ↪ Fin n)
    (chain : C13TerminalChain.Chain G m label (List.replicate t 5))
    (short : MissingShorterOdd G 5) (avoid : ¬G.ContainsCycle 13)
    (endpoints : C13TerminalEndpointPairs.Pairs (relation (G.induced label label.injective)) q)
    (positive : 0<q) :
    ∃ h j s a b i : Nat,
      h≤t ∧ j≤(t-h)*(t-h-1) ∧ h+j+s≤t*(t-1) ∧
      a≤t ∧ b≤t ∧ i≤a ∧ i≤b ∧ a+b≤t+i ∧ 2*(a*b)≤s+i*i+i ∧
      2*G.edgeCount+5*s+2*(q*(2*t-a-b))≤
        2*(G.induced label label.injective).edgeCount+10*t+4*(m*t)+6*(t*(t-1))+4*h+j := by
  classical
  obtain ⟨P,apart,clean,cover⟩ := C13PentagonPartitionBudget.realize chain
  have bound := C13Order47PureLedger.actual_partition G P label short @apart clean cover
  obtain ⟨h,j,high,mid,cutSlots,cutBound⟩ := C13Order47PureLedger.classified G P short avoid @apart
  let attachments := (support47% Erdos556External.C13PentagonTerminalSupport.attachments) P
  let debt := ∑ x : Fin m, (2*t-attachments (label x))
  let contacts := ∑ i : Fin t, directed G (image (P i).vertices) (image label)
  have atMost (x : Fin m) : attachments (label x)≤2*t := by
    have localCap (i : Fin t) : (touches (P i) (label x)).card≤2 := by
      apply at_most_two_contacts G (P i) (by decide) (by decide) short
      intro u eq
      exact Set.disjoint_left.mp (clean i) ⟨u,eq⟩ ⟨x,rfl⟩
    have summed := Finset.sum_le_sum (s:=Finset.univ) (fun i _=>localCap i)
    change (∑ i : Fin t, (touches (P i) (label x)).card)≤2*t
    simpa only [Finset.sum_const,Nat.nsmul_eq_mul,Finset.card_univ,Fintype.card_fin,Nat.mul_comm] using summed
  have correct : contacts=∑ x : Fin m, attachments (label x) := by
    unfold contacts
    simp_rw [(contactCount47% Erdos556External.C13PentagonTerminalContacts.count_on)]
    exact Finset.sum_comm
  have payment : debt+contacts=2*(m*t) := by
    rw [correct]
    unfold debt
    rw [←Finset.sum_add_distrib]
    have hsum := Finset.sum_congr (s₁:=Finset.univ) rfl (fun x _=>Nat.sub_add_cancel (atMost x))
    rw [hsum,Finset.sum_const,Nat.nsmul_eq_mul,Finset.card_univ,Fintype.card_fin]
    exact Nat.mul_left_comm m 2 t
  obtain ⟨x,y,width,loss⟩ := C13PentagonTerminalSupport.select_under_budget G P label
    short avoid @apart clean endpoints positive debt (Nat.le_refl _)
  let A := (support47% Erdos556External.C13PentagonTerminalSupport.marked) P (label x)
  let B := (support47% Erdos556External.C13PentagonTerminalSupport.marked) P (label y)
  let I := A∩B
  let J := Finset.univ \ (A∪B)
  let S := C13Order47PureLedger.narrowCuts P
  change 2*(A.card*B.card)≤S.card+I.card*I.card+I.card at width
  change q*(t+J.card-I.card)≤debt at loss
  have sumSets : (A∪B).card+I.card=A.card+B.card := Finset.card_union_add_card_inter A B
  have totalSets : J.card+(A∪B).card=t := by
    have h := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ (A∪B))
    simpa only [J,Finset.card_univ,Fintype.card_fin] using h
  have leftCap : A.card≤t := by simpa using Finset.card_le_card (Finset.subset_univ A)
  have rightCap : B.card≤t := by simpa using Finset.card_le_card (Finset.subset_univ B)
  have paid : q*(2*t-A.card-B.card)≤debt := by
    rwa [show 2*t-A.card-B.card=t+J.card-I.card by omega]
  refine ⟨h,j,S.card,A.card,B.card,I.card,high,mid,cutSlots,leftCap,rightCap,
    Finset.card_le_card Finset.inter_subset_left,Finset.card_le_card Finset.inter_subset_right,
    by omega,width,?_⟩
  change 2*G.edgeCount≤2*(G.induced label label.injective).edgeCount+10*t+_+2*contacts at bound
  change _+5*S.card≤6*(t*(t-1))+4*h+j at cutBound
  omega

#print axioms account
end Erdos556External.C13Order47PureSupport

