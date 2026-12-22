module
public meta import Lean.PrivateName
import all C13Order49ThreePentagonBudget
import all C13PentagonMotifCharges
import all C13PentagonMotifCheck0
import all C13PentagonEdgeWindowsChecked
import all C13Order49ManyPentagons

/-! Christian Hissibini, private. Count the actual attachments of three
disjoint pentagons to the same terminal remainder. -/
namespace Erdos556External.C13Order49ThreePentagonWindows

open RamseyC12 C12RostaFrame C12RostaRed C13ShortestOddRim
open C12ShortCircumference (relation)
open Erdos556.OddWindows (Path)
open C13Order47AttachmentSums (charge)
open C13PentagonMotifWindows (credit check)
open C13RimCutContacts (count symmetric)
open C13PentagonPartitionBudget (image block)
open C13PartitionEdgeLedger (directed)
open scoped BigOperators
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 0

open C13Order49ThreePentagonBudget (paired attachmentCeiling)

theorem sum3 (f : Fin 3→Nat) : (∑ i,f i)=f 0+f 1+f 2 := by
  classical
  have h : (Finset.univ : Finset (Fin 3))={0,1,2} := by decide +kernel
  rw [h]
  simp only [Finset.sum_insert (show (0 : Fin 3)∉({1,2} : Finset (Fin 3)) by decide),
    Finset.sum_insert (show (1 : Fin 3)∉({2} : Finset (Fin 3)) by decide),Finset.sum_singleton]
  omega

private theorem tripleSum (f : Fin 3→Fin 3→Nat) (symm : ∀ i j,f i j=f j i) :
    (∑ i : Fin 3, ∑ j∈Finset.univ.erase i, f i j)=2*(f 0 1+f 0 2+f 1 2) := by
  classical
  have row0 : ((Finset.univ : Finset (Fin 3)).erase 0)={1,2} := by decide +kernel
  have row1 : ((Finset.univ : Finset (Fin 3)).erase 1)={0,2} := by decide +kernel
  have row2 : ((Finset.univ : Finset (Fin 3)).erase 2)={0,1} := by decide +kernel
  rw [sum3,row0,row1,row2]
  simp only [Finset.sum_insert (show (1 : Fin 3)∉({2} : Finset (Fin 3)) by decide),
    Finset.sum_insert (show (0 : Fin 3)∉({2} : Finset (Fin 3)) by decide),
    Finset.sum_insert (show (0 : Fin 3)∉({1} : Finset (Fin 3)) by decide),Finset.sum_singleton]
  rw [symm 1 0,symm 2 0,symm 2 1]
  omega

macro "pentagonWindowContact%" name:ident : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `C13PentagonTerminalContacts name.getId))

noncomputable local instance : Fintype (Option (Fin 3)) :=
  C13PentagonPartitionBudget.optionFintype

theorem paid {n m q : Nat} (G : Graph n) (F : Fin m ↪ Fin n) (P : Fin 3→Rim G 5)
    (short : MissingShorterOdd G 5) (avoid : ¬G.ContainsCycle 13)
    (apart : ∀ {i j},i≠j → Disjoint (Set.range (P i).vertices) (Set.range (P j).vertices))
    (clean : ∀ i,Disjoint (Set.range (P i).vertices) (Set.range F))
    (cover : (Finset.univ : Finset (Option (Fin 3))).biUnion (block P F)=Finset.univ)
    (walk : Path (relation (G.induced F F.injective)).Adj q) (lo : 18≤q) (hi : q≤29)
    (other : Nat) (bounds : ∀ i,(∑ x : Fin m,charge (P i) F x)≤other)
    (otherPair : Nat → Nat) (pairBounds : ∀ i j : Fin 3,i≠j →
      (∑ x : Fin m,(charge (P i) F x+charge (P j) F x))≤otherPair (count (P i) (P j))) :
    let u := count (P 0) (P 1)
    let v := count (P 0) (P 2)
    let w := count (P 1) (P 2)
    G.edgeCount≤(G.induced F F.injective).edgeCount+15+u+v+w+
      attachmentCeiling m q (min other (2*m-credit 0 q)) u v w otherPair := by
  classical
  let A (i : Fin 3) := ∑ x : Fin m,charge (P i) F x
  let one := min other (2*m-credit 0 q)
  let u := count (P 0) (P 1)
  let v := count (P 0) (P 2)
  let w := count (P 1) (P 2)
  have positive : 0<q := by omega
  have each (i : Fin 3) : A i≤one := by
    let j := Erdos556.next i
    have ne : i≠j := (by decide +kernel : ∀ i : Fin 3,i≠Erdos556.next i) i
    have saved := C13PentagonMotifCharges.single G (P i) (P j) F (apart ne)
      (clean i) (clean j) short avoid walk positive (C13PentagonMotifCheck0.checked q lo hi)
    exact le_min (bounds i) (by change credit 0 q + A i≤2*m at saved;omega)
  have two (i j : Fin 3) (ne : i≠j) :
      A i+A j≤paired m q one (count (P i) (P j)) (otherPair (count (P i) (P j))) := by
    let s := count (P i) (P j)
    have naive : A i+A j≤2*one := by have := each i; have := each j;omega
    have additional := pairBounds i j ne
    rw [Finset.sum_add_distrib] at additional
    change A i+A j≤otherPair s at additional
    change A i+A j≤paired m q one s (otherPair s)
    unfold paired
    apply le_min naive
    apply le_min additional
    by_cases empty : s=0
    · rw [ite_eq_left empty]
      omega
    rw [ite_eq_right empty]
    have saved := C13PentagonMotifCharges.one_edge G (P i) (P j) F (apart ne)
      (clean i) (clean j) (Nat.pos_of_ne_zero empty) short avoid walk positive
      (C13PentagonEdgeWindowsChecked.certified q lo hi)
    rw [Finset.sum_add_distrib] at saved
    change credit 1 q+(A i+A j)≤4*m at saved
    omega
  have x := two 0 1 (by decide)
  have y := two 0 2 (by decide)
  have z := two 1 2 (by decide)
  change A 0+A 1≤paired m q one u (otherPair u) at x
  change A 0+A 2≤paired m q one v (otherPair v) at y
  change A 1+A 2≤paired m q one w (otherPair w) at z
  have all : A 0+A 1+A 2≤attachmentCeiling m q one u v w otherPair := by
    unfold attachmentCeiling
    have p := each 0
    have q' := each 1
    have r := each 2
    exact le_min (by omega) (le_min (by omega) (by omega))
  have edges := C13Order47PureLedger.actual_partition G P F short @apart clean cover
  rw [tripleSum _ (fun i j=>symmetric (P i) (P j))] at edges
  have cross (i : Fin 3) : directed G (image (P i).vertices) (image F)=A i :=
    (pentagonWindowContact% Erdos556External.C13PentagonTerminalContacts.count_on) (P i) F Finset.univ
  simp only [cross,sum3] at edges
  change 2*G.edgeCount ≤ 2*(G.induced F F.injective).edgeCount+30+
    2*(u+v+w)+2*(A 0+A 1+A 2) at edges
  change G.edgeCount≤(G.induced F F.injective).edgeCount+15+u+v+w+
    attachmentCeiling m q one u v w otherPair
  omega

#print axioms paid
end Erdos556External.C13Order49ThreePentagonWindows

