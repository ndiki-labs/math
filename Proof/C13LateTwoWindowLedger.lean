module
public meta import Lean.PrivateName
import all C13LateWindowSchedule
import all C13LatePathWindows

/-! Christian Hissibini, private. Evaluate the path-window deficit for
the two actual pentagons and retain their exact cut in the edge ledger. -/
namespace Erdos556External.C13LateTwoWindowLedger

open RamseyC12 C12RostaFrame C12RostaRed C13ShortestOddRim Erdos556.OddWindows
open C12ShortCircumference (relation)
open C13RimCutContacts (count)
open C13LateSupportLedger (reach delta)
open C13PentagonPartitionBudget (image block)
open C13PartitionEdgeLedger (directed)
open C13Order47AttachmentSums (charge)
open scoped BigOperators
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 0

macro "pairLedgerContact%" name:ident : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `C13PentagonTerminalContacts name.getId))

private def flip (i : Fin 2) : Fin 2 := if i=0 then 1 else 0
private theorem flip_iff : ∀ i j : Fin 2,flip i=j ↔ i≠j := by decide +kernel
private theorem flip_injective : ∀ i j : Fin 2,flip i=flip j → i=j := by decide +kernel
private theorem cases_two : ∀ i : Fin 2,i=0 ∨ i=1 := by decide +kernel

theorem strong_delta {n : Nat} {G : Graph n} (P : Fin 2→Rim G 5)
    (strong : 2≤count (P 0) (P 1)) : delta P=0 := by
  classical
  have all {i j : Fin 2} (ne : i≠j) : 2≤count (P i) (P j) := by
    rcases cases_two i with rfl|rfl <;> rcases cases_two j with rfl|rfl
    · exact (ne rfl).elim
    · exact strong
    · rw [C13RimCutContacts.symmetric];exact strong
    exact (ne rfl).elim
  have exact (A : Finset (Fin 2)) : reach P A=A.image flip := by
    ext j
    simp only [reach,Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_image]
    constructor
    · rintro ⟨i,hi,ne,_⟩
      exact ⟨i,hi,(flip_iff i j).mpr ne⟩
    rintro ⟨i,hi,eq⟩
    have ne := (flip_iff i j).mp eq
    exact ⟨i,hi,ne,all ne⟩
  apply Nat.eq_zero_of_le_zero
  unfold delta
  apply Finset.sup_le
  intro A _
  rw [exact,Finset.card_image_of_injective _ (@flip_injective)]
  simp

theorem narrow_delta {n : Nat} {G : Graph n} (P : Fin 2→Rim G 5)
    (narrow : count (P 0) (P 1)≤1) : delta P=2 := by
  classical
  have all {i j : Fin 2} (ne : i≠j) : count (P i) (P j)≤1 := by
    rcases cases_two i with rfl|rfl <;> rcases cases_two j with rfl|rfl
    · exact (ne rfl).elim
    · exact narrow
    · rw [C13RimCutContacts.symmetric];exact narrow
    exact (ne rfl).elim
  have exact (A : Finset (Fin 2)) : reach P A=∅ := by
    ext j
    simp only [reach,Finset.mem_filter,Finset.mem_univ,true_and,Finset.notMem_empty,iff_false]
    rintro ⟨i,hi,ne,big⟩
    exact (by decide : ¬(2:Nat)≤1) (big.trans (all ne))
  unfold delta
  apply Nat.le_antisymm
  · apply Finset.sup_le
    intro A _
    rw [exact,Finset.card_empty,Nat.sub_zero]
    simpa using Finset.card_le_card (Finset.subset_univ A)
  have h := Finset.le_sup (f:=fun A : Finset (Fin 2)=>A.card-(reach P A).card)
    (Finset.mem_powerset.mpr (Finset.subset_univ (Finset.univ : Finset (Fin 2))))
  simpa only [exact,Finset.card_empty,Nat.sub_zero,Finset.card_univ,Fintype.card_fin] using h

private noncomputable local instance {i : Type} [Fintype i] : Fintype (Option i) :=
  C13PentagonPartitionBudget.optionFintype

private theorem sum_two (f : Fin 2→Nat) : (∑ i,f i)=f 0+f 1 := by
  have eq : (Finset.univ : Finset (Fin 2))={0,1} := by decide +kernel
  rw [eq,Finset.sum_insert (by decide : (0 : Fin 2)∉({1}:Finset (Fin 2))),Finset.sum_singleton]

theorem exact_cuts {n m : Nat} (G : Graph n) (F : Fin 2→Rim G 5) (L : Fin m ↪ Fin n)
    (short : MissingShorterOdd G 5)
    (apart : ∀ {i j : Fin 2},i≠j → Disjoint (Set.range (F i).vertices) (Set.range (F j).vertices))
    (clean : ∀ i,Disjoint (Set.range (F i).vertices) (Set.range L))
    (cover : (Finset.univ : Finset (Option (Fin 2))).biUnion (block F L)=Finset.univ) :
    G.edgeCount≤(G.induced L L.injective).edgeCount+10+count (F 0) (F 1)+
      (∑ x,(charge (F 0) L x+charge (F 1) L x)) := by
  have ledger := C13Order47PureLedger.actual_partition G F L short @apart clean cover
  have cross : (∑ i : Fin 2,∑ j∈Finset.univ.erase i,count (F i) (F j))=2*count (F 0) (F 1) := by
    rw [sum_two]
    have only0 : (Finset.univ.erase (0 : Fin 2))={1} := by decide +kernel
    have only1 : (Finset.univ.erase (1 : Fin 2))={0} := by decide +kernel
    rw [only0,only1,Finset.sum_singleton,Finset.sum_singleton,C13RimCutContacts.symmetric (F 1) (F 0)]
    omega
  rw [cross,sum_two] at ledger
  rw [(pairLedgerContact% Erdos556External.C13PentagonTerminalContacts.count_on),
      (pairLedgerContact% Erdos556External.C13PentagonTerminalContacts.count_on)] at ledger
  change 2*G.edgeCount≤2*(G.induced L L.injective).edgeCount+20+2*count (F 0) (F 1)+
    2*((∑ x,charge (F 0) L x)+(∑ x,charge (F 1) L x)) at ledger
  rw [Finset.sum_add_distrib]
  omega

theorem charge_windows {n m q : Nat} (G : Graph n) (F : Fin 2→Rim G 5) (L : Fin m ↪ Fin n)
    (short : MissingShorterOdd G 5) (avoid : ¬G.ContainsCycle 13)
    (apart : ∀ {i j : Fin 2},i≠j → Disjoint (Set.range (F i).vertices) (Set.range (F j).vertices))
    (clean : ∀ i,Disjoint (Set.range (F i).vertices) (Set.range L))
    (walk : Path (relation (G.induced L L.injective)).Adj q) (positive : 0<q) (fits : q≤49) :
    C13LateWindowSchedule.credit 2 (if 2≤count (F 0) (F 1) then 0 else 2) q+
      (∑ x,(charge (F 0) L x+charge (F 1) L x))≤4*m := by
  have charging := C13LateWindowSchedule.pays G F L short avoid @apart clean walk positive fits
  have sum : (∑ x : Fin m,∑ i : Fin 2,(touches (F i) (L x)).card)=
      ∑ x,(charge (F 0) L x+charge (F 1) L x) := Finset.sum_congr rfl (fun x _=>sum_two _)
  rw [sum] at charging
  by_cases wide : 2≤count (F 0) (F 1)
  · rw [ite_eq_left wide,strong_delta F wide] at *
    omega
  rw [ite_eq_right wide,narrow_delta F (by omega)] at *
  omega

#print axioms exact_cuts
#print axioms charge_windows
end Erdos556External.C13LateTwoWindowLedger

