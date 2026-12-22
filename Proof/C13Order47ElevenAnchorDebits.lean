module
import Mathlib.Data.Finset.Basic
import all C13Order46FourElevenAnchors
/-! Use the full active set together in the two chord profiles whose
separate group bounds exceed twelve anchor contacts. -/
namespace Erdos556External.C13Order47ElevenAnchorDebits

open RamseyC12
open C13ColourSmallCliqueReturns (Triangular)
open C13SmallCliqueMarkedBlocks (clique threshold)
open C13SmallCliqueChordCap (pathSet)
open C13CliqueNineShortBudget (cliqueSet)
open C13Order45AnchorProfile (Position Chord)
open C13PartitionEdgeLedger (directed)
open scoped Classical BigOperators
set_option autoImplicit false
set_option maxRecDepth 32768
set_option maxHeartbeats 0

open C13Order46FourElevenAnchors (shape)

def tight (c : Nat) : Prop := c=10 ∨ c=17
instance (c : Nat) : Decidable (tight c) := by unfold tight;infer_instance

private def weight (b : Option (Nat × Nat)) (A : Finset Nat) (i : Nat) : Nat :=
  if ∃ j∈A,(C13Order45MarkedSlotFee.lengthsAt b i j).any (fun d=>decide (8≤d ∧ d<11))=true
  then 1 else 3

private def groups (c : Nat) : List (Finset Nat × Nat) :=
  if c=10 then [({0,8,9},3),({1,2,10},3),({3,4,5,6,7,11},6)]
  else [({0,5,6,7,8,10},6),({1,3,4},3),({2,9,11},3)]

private theorem checked (c : Nat) (h : tight c) :
    (groups c).Pairwise (fun a b=>Disjoint a.1 b.1) ∧
    (earOld% C13Order46FourElevenAnchors Erdos556External.C13Order46FourElevenAnchors.groupUnion)
      (groups c)=Finset.range 12 ∧
    (earOld% C13Order46FourElevenAnchors Erdos556External.C13Order46FourElevenAnchors.bills)
      (groups c)=12 ∧
    ∀ g∈(groups c).toFinset,
      (earOld% C13Order46FourElevenAnchors Erdos556External.C13Order46FourElevenAnchors.admissible) (shape c) g := by
  rcases h with rfl|rfl <;> decide +kernel

private theorem numeric (c : Nat) (h : tight c) :
    ∀ B∈((Finset.range 11).erase 0).powerset,
      let A := insert 0 (insert 11 B)
      (∑ i∈A,weight (shape c) A i)≤12 := by
  intro B hB A
  obtain ⟨pair,unions,bill,verified⟩ := checked c h
  have at0 : 0∈A := Finset.mem_insert_self _ _
  have at11 : 11∈A := Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
  have sub : A⊆Finset.range 12 := by
    intro i hi
    rcases Finset.mem_insert.mp hi with rfl|hi
    · decide
    rcases Finset.mem_insert.mp hi with rfl|hi
    · decide
    have h := (Finset.mem_powerset.mp hB) hi
    exact Finset.mem_range.mpr (Nat.lt_trans (Finset.mem_range.mp (Finset.mem_of_mem_erase h)) (by decide))
  have charge := (earOld% C13Order46FourElevenAnchors Erdos556External.C13Order46FourElevenAnchors.groupCharge)
    (shape c) A at0 at11 (groups c) pair (fun g hg=>verified g (List.mem_toFinset.mpr hg))
  rw [unions,Finset.inter_eq_left.mpr sub,bill] at charge
  exact charge

theorem paid {n : Nat} {G : Graph n} {T : Triangular G} (four : T.a=1)
    (length : T.route.length=11) (C : Option (Chord T)) (c : Nat) (valid : tight c)
    (agrees : C.map (fun x=>(x.a.val,x.b.val))=shape c) :
    directed G (pathSet T) (cliqueSet T.vertices)≤12 := by
  classical
  let B := C13Order45AnchorProfile.active T
  let A := B.image Fin.val
  let b := shape c
  have first : (0 : Position T)∈B :=
    (priorTuran% C13Order45MarkedSlotFee Erdos556External.C13Order45MarkedSlotFee.activeFirst) T
  have last : Fin.last T.route.length∈B :=
    (priorTuran% C13Order45MarkedSlotFee Erdos556External.C13Order45MarkedSlotFee.activeLast) T
  have zero : 0∈A := Finset.mem_image.mpr ⟨0,first,rfl⟩
  have endAt : 11∈A := Finset.mem_image.mpr ⟨Fin.last T.route.length,last,length⟩
  have inside : A⊆Finset.range 12 := by
    intro k hk
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hk
    exact Finset.mem_range.mpr (by have := i.isLt;omega)
  let B0 := (A.erase 0).erase 11
  have bSub : B0⊆(Finset.range 11).erase 0 := by
    intro i hi
    obtain ⟨top,rest⟩ := Finset.mem_erase.mp hi
    obtain ⟨bot,inA⟩ := Finset.mem_erase.mp rest
    have below := Finset.mem_range.mp (inside inA)
    exact Finset.mem_erase.mpr ⟨bot,Finset.mem_range.mpr (by omega)⟩
  have actual : insert 0 (insert 11 B0)=A := by
    have h11 : 11∈A.erase 0 := Finset.mem_erase.mpr ⟨by decide,endAt⟩
    rw [show B0=(A.erase 0).erase 11 from rfl,Finset.insert_erase h11,Finset.insert_erase zero]
  have budget := numeric c valid B0 (Finset.mem_powerset.mpr bSub)
  change (∑ i∈insert 0 (insert 11 B0),weight b (insert 0 (insert 11 B0)) i)≤12 at budget
  rw [actual] at budget
  have thresholdEq : threshold T.a=8 := by rw [four];decide
  have cliqueEq : clique T.a=4 := by rw [four];decide
  have weighs (i : Position T) : C13Order45AnchorProfile.fee C B i=weight b A i.val := by
    have condition (j : Position T) : C13Order45AnchorProfile.sameAnchor C i j =
        (C13Order45MarkedSlotFee.lengthsAt b i.val j.val).any (fun d=>decide (8≤d ∧ d<11)) := by
      unfold C13Order45AnchorProfile.sameAnchor
      have view : C13Order45AnchorProfile.lengths C i j =
          C13Order45MarkedSlotFee.lengthsAt (C.map (fun x=>(x.a.val,x.b.val))) i.val j.val := by
        cases C <;> rfl
      simp only [view,agrees,thresholdEq,length,b]
    have same : (B.Nonempty ∧ ∃ j∈B,C13Order45AnchorProfile.sameAnchor C i j=true) ↔
        (∃ j∈A,(C13Order45MarkedSlotFee.lengthsAt b i.val j).any
          (fun e=>decide (8≤e ∧ e<11))=true) := by
      constructor
      · rintro ⟨_,j,hj,h⟩
        exact ⟨j.val,Finset.mem_image.mpr ⟨j,hj,rfl⟩,(condition j).symm ▸ h⟩
      rintro ⟨j,hj,h⟩
      obtain ⟨k,hk,rfl⟩ := Finset.mem_image.mp hj
      exact ⟨⟨0,first⟩,k,hk,condition k ▸ h⟩
    unfold C13Order45AnchorProfile.fee weight
    by_cases h : B.Nonempty ∧ ∃ j∈B,C13Order45AnchorProfile.sameAnchor C i j=true
    · rw [ite_eq_left h,ite_eq_left (same.mp h)]
    rw [ite_eq_right h,ite_eq_right (fun y=>h (same.mpr y))]
    omega
  have sumEq : (∑ i∈B,C13Order45AnchorProfile.fee C B i)=∑ i∈A,weight b A i := by
    rw [show A=B.image Fin.val from rfl,Finset.sum_image (fun _ _ _ _ eq=>Fin.ext eq)]
    exact Finset.sum_congr rfl (fun i _=>weighs i)
  have cost := C13Order45AnchorProfile.cliqueContacts T C
  rw [sumEq] at cost
  exact cost.trans budget

#print axioms paid
end Erdos556External.C13Order47ElevenAnchorDebits
