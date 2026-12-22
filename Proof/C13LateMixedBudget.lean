module
public meta import Lean.PrivateName
import all C13LateWindowSchedule
import all C13Order47MixedLedger

/-! Christian Hissibini, private. Subtract the actual cost of narrow
pentagon cuts and the terminal window loss in one mixed removal ledger. -/
namespace Erdos556External.C13LateMixedBudget

open RamseyC12 C12RostaFrame C12RostaRed C13ShortestOddRim
open C12ShortCircumference (relation)
open C13TerminalChain
open C13TerminalCutNumbers (crossCycles)
open C13PentagonPartitionBudget (image)
open C13PartitionEdgeLedger (directed)
open C13LateSupportLedger (free reach delta)
open Erdos556.OddWindows
open scoped BigOperators
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 0

macro "lateSuffix%" name:ident : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `C13Order47MixedLedger name.getId))
macro "latePlain%" name:ident : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `C13HeavyMixedBudget name.getId))
macro "lateRowCount%" name:ident : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `C13PentagonTerminalContacts name.getId))

def missing (p a b i : Nat) : Nat := 2*(a*(p-b))-(i*i+i)

def packingTwice (p : Nat) (tail : List Nat) : Nat :=
  10*p+6*(p*(p-1))+max (4*p) (p*(p-1))+
    2*(tail.sum+crossCycles tail+(tail.map (C13Order47MixedLedger.column p)).sum)

private theorem convex (p h j : Nat) (small : p≤9) (heavy : h≤p) (seven : j≤(p-h)*(p-h-1)) :
    4*h+j≤max (4*p) (p*(p-1)) := by
  have test : ∀ p h : Fin 10,h.val≤p.val →
      4*h.val+(p.val-h.val)*(p.val-h.val-1)≤max (4*p.val) (p.val*(p.val-1)) := by decide +kernel
  apply Nat.le_trans (Nat.add_le_add_left seven (4*h))
  exact test ⟨p,by omega⟩ ⟨h,by omega⟩ heavy

private theorem maximizing {n p : Nat} {G : Graph n} (P : Fin p→Rim G 5) :
    ∃ A : Finset (Fin p), (reach P A).card≤A.card ∧ delta P=A.card-(reach P A).card := by
  classical
  let U := (Finset.univ : Finset (Fin p)).powerset
  let score (A : Finset (Fin p)) := A.card-(reach P A).card
  have nonempty : U.Nonempty := ⟨∅,Finset.mem_powerset.mpr (Finset.empty_subset _)⟩
  obtain ⟨A,hA,big⟩ := Finset.exists_max_image U score nonempty
  have exact : delta P=score A := by
    apply Nat.le_antisymm
    · exact Finset.sup_le (fun x hx=>big x hx)
    exact Finset.le_sup hA
  by_cases h : (reach P A).card≤A.card
  · exact ⟨A,h,exact⟩
  have empty : reach P ∅=∅ := by
    ext x
    simp [reach]
  exact ⟨∅,by simp [empty],by rw [exact,empty];simp [score,Nat.sub_eq_zero_of_le (by omega : A.card≤(reach P A).card)]⟩

theorem account {n m p q : Nat} (G : Graph n) (L : Fin m ↪ Fin n) (tail : List Nat)
    (chain : Chain G m L (List.replicate p 5++tail)) (small : p≤9)
    (short : MissingShorterOdd G 5) (avoid : ¬G.ContainsCycle 13)
    (walk : Path (relation (G.induced L L.injective)).Adj q) (positive : 0<q) (fits : q≤49) :
    ∃ a b i : Nat,a≤p ∧ b≤a ∧ i≤a ∧ i≤p-b ∧ a+(p-b)≤p+i ∧
      2*G.edgeCount+5*missing p a b i+2*C13LateWindowSchedule.credit p (a-b) q≤
        2*(G.induced L L.injective).edgeCount+packingTwice p tail+4*(m*(p+tail.length)) := by
  classical
  obtain ⟨u,A,B,front,back,same⟩ := C13ChainPrefix.split chain _ _ rfl
  obtain ⟨P,apart,clean,cover⟩ := C13PentagonPartitionBudget.realize front
  have Lclean (i : Fin p) : Disjoint (Set.range (P i).vertices) (Set.range L) :=
    (clean i).mono_right (by rintro _ ⟨x,rfl⟩;exact ⟨B x,DFunLike.congr_fun same x⟩)
  have upper := C13Order47PureLedger.actual_partition G P A short @apart clean cover
  obtain ⟨h,j,heavy,seven,_,classified⟩ := C13Order47PureLedger.classified G P short avoid @apart
  have packed := convex p h j small heavy seven
  have outer := (latePlain% Erdos556External.C13HeavyMixedBudget.plain_suffix) G L tail A B same back
  have columns := (lateSuffix% Erdos556External.C13Order47MixedLedger.suffix_columns) back G P short avoid @apart A rfl clean
  rw [same] at columns
  have windows := C13LateWindowSchedule.pays G P L short avoid @apart Lclean walk positive fits
  let contacts := ∑ i : Fin p,directed G (image (P i).vertices) (image L)
  have edgeSum : contacts=∑ x : Fin m,∑ i : Fin p,(touches (P i) (L x)).card := by
    unfold contacts
    simp_rw [(lateRowCount% Erdos556External.C13PentagonTerminalContacts.count_on)]
    exact Finset.sum_comm
  rw [←edgeSum] at windows
  obtain ⟨S,below,achieves⟩ := maximizing P
  let a := S.card
  let b := (reach P S).card
  let T := free P S
  let i := (S∩T).card
  have aFit : a≤p := by simpa using Finset.card_le_card (Finset.subset_univ S)
  have freeSize : T.card=p-b := by
    have h := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ (reach P S))
    change T.card+b=(Finset.univ : Finset (Fin p)).card at h
    rw [Finset.card_univ,Fintype.card_fin] at h
    omega
  have packedSets := Finset.card_union_add_card_inter S T
  have maxUnion : (S∪T).card≤p := by simpa using Finset.card_le_card (Finset.subset_univ (S∪T))
  have minI : i≤T.card := Finset.card_le_card Finset.inter_subset_right
  have cheap := C13LateSupportLedger.narrow P S
  change 2*(a*T.card)≤(C13Order47PureLedger.narrowCuts P).card+i*i+i at cheap
  have loss : missing p a b i≤(C13Order47PureLedger.narrowCuts P).card := by
    rw [freeSize] at cheap
    unfold missing
    omega
  refine ⟨a,b,i,aFit,below,Finset.card_le_card Finset.inter_subset_left,
    minI.trans_eq freeSize,by rw [←freeSize];omega,?_⟩
  change C13LateWindowSchedule.credit p (delta P) q+contacts≤2*(m*p) at windows
  rw [achieves] at windows
  change C13LateWindowSchedule.credit p (a-b) q+contacts≤2*(m*p) at windows
  change (∑ i : Fin p,directed G (image (P i).vertices) (image A))≤contacts+
    (tail.map (C13Order47MixedLedger.column p)).sum at columns
  change (G.induced A A.injective).edgeCount≤(G.induced L L.injective).edgeCount+
    tail.sum+crossCycles tail+tail.length*(2*m) at outer
  unfold packingTwice
  have rateTail : tail.length*(2*m)=2*(m*tail.length) := by ring
  rw [rateTail] at outer
  rw [Nat.mul_add m p,Nat.mul_add 4]
  omega

#print axioms account
end Erdos556External.C13LateMixedBudget

