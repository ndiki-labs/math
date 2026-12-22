module
import Mathlib.Data.Finset.Basic
import all C13Order45MarkedSlotFee
import all C13Order45TuranReturn

/-! Christian Hissibini, private. The eight boundary chords tighten
the anchor budget of the actual fourteen-edge return to a triangle. -/
namespace Erdos556External.C13Order46TriangleFourteenAnchors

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

def selected (c : Nat) : Prop := c∈([6,9,13,20,27,34,41,48] : List Nat)

instance (c : Nat) : Decidable (selected c) := by unfold selected;infer_instance

def cap (c : Nat) : Nat := if c=9 then 15 else if selected c then 17 else 18

private def weight (b : Nat × Nat) (A : Finset Nat) (i : Nat) : Nat :=
  if ∃ j∈A, (C13Order45MarkedSlotFee.lengthsAt (some b) i j).any
       (fun d=>decide (9≤d ∧ d<14))=true then 1 else 2

private def groups : Nat → List (Finset Nat × Nat)
  | 6 => [({0,9},2), ({1,10},2), ({2,11},2), ({3,12},2), ({4,5,6,14},4), ({7,13},2), ({8},2)]
  | 9 => [({0,2},2), ({1,3},2), ({4,5},2), ({6,7},2), ({8,9},2), ({10,13},2), ({11,12,14},3)]
  | 13 => [({0,2,9},3), ({1,10},2), ({3,12},2), ({4,13},2), ({5,6,7,14},4), ({8,11},2)]
  | 20 => [({0,3,4},3), ({1,10},2), ({2,11},2), ({5,6,7,14},4), ({8,12},2), ({9,13},2)]
  | 27 => [({0,6},2), ({1,4},2), ({2,11},2), ({3,12},2), ({5,8,9,14},4), ({7},2), ({10,13},2)]
  | 34 => [({0,8,9},3), ({1,7},2), ({2,6},2), ({3,12},2), ({4,13},2), ({5,10,11,14},4)]
  | 41 => [({0,6,8,9},4), ({1,10},2), ({2,11},2), ({3,7},2), ({4,13},2), ({5,12,14},3)]
  | 48 => [({0,8,9,10},4), ({1,7},2), ({2,11},2), ({3,12},2), ({4,13},2), ({5,14},2), ({6},2)]
  | _ => []

private def groupUnion (rows : List (Finset Nat × Nat)) : Finset Nat :=
  rows.foldr (fun r s=>r.1∪s) ∅

private def bills (rows : List (Finset Nat × Nat)) : Nat :=
  rows.foldr (fun r s=>r.2+s) 0

private def admissible (b : Nat × Nat) (group : Finset Nat × Nat) : Prop :=
  ∀ A∈group.1.powerset, (0∈group.1→0∈A) → (14∈group.1→14∈A) →
    (∑ i∈A,weight b A i)≤group.2

private instance (b : Nat × Nat) (g : Finset Nat × Nat) : Decidable (admissible b g) := by
  unfold admissible
  infer_instance

private theorem table : ∀ c : Fin 64, selected c.val →
    let rows := groups c.val
    rows.Pairwise (fun a b=>Disjoint a.1 b.1) ∧
    groupUnion rows=Finset.range 15 ∧ bills rows≤cap c.val ∧
    ∀ g∈rows.toFinset, admissible (c.val/8,14-c.val%8) g := by
  decide +kernel

private theorem containsGroup {rows : List (Finset Nat × Nat)} {i : Nat} :
    i∈groupUnion rows → ∃ g∈rows,i∈g.1 := by
  induction rows with
  | nil => simp [groupUnion]
  | cons g rest ih =>
      intro hi
      change i∈g.1∪groupUnion rest at hi
      rcases Finset.mem_union.mp hi with h|h
      · exact ⟨g,List.mem_cons.mpr (Or.inl rfl),h⟩
      · obtain ⟨r,hr,atR⟩ := ih h
        exact ⟨r,List.mem_cons.mpr (Or.inr hr),atR⟩

private theorem weight_mono (b : Nat × Nat) {A S : Finset Nat} (sub : S⊆A) (i : Nat) :
    weight b A i≤weight b S i := by
  unfold weight
  split <;> split
  · decide
  · decide
  · rename_i no yes
    obtain ⟨j,hj,h⟩ := yes
    exact (no ⟨j,sub hj,h⟩).elim
  · decide

private theorem groupCharge (b : Nat × Nat) (A : Finset Nat) (atZero : 0∈A) (atEnd : 14∈A)
    (rows : List (Finset Nat × Nat)) (part : rows.Pairwise (fun a b=>Disjoint a.1 b.1))
    (ok : ∀ g∈rows,admissible b g) :
    (∑ i∈A∩groupUnion rows,weight b A i)≤bills rows := by
  induction rows with
  | nil => simp [groupUnion,bills]
  | cons g rest ih =>
      obtain ⟨head,tail⟩ := List.pairwise_cons.mp part
      have sep : Disjoint (A∩g.1) (A∩groupUnion rest) := by
        apply Finset.disjoint_left.mpr
        intro i hi hj
        obtain ⟨r,hr,inR⟩ := containsGroup (Finset.mem_inter.mp hj).2
        exact Finset.disjoint_left.mp (head r hr) (Finset.mem_inter.mp hi).2 inR
      have sub : A∩g.1⊆g.1 := Finset.inter_subset_right
      have smaller : A∩g.1⊆A := Finset.inter_subset_left
      have localFee := ok g (List.mem_cons_self) (A∩g.1) (Finset.mem_powerset.mpr sub)
        (fun h=>Finset.mem_inter.mpr ⟨atZero,h⟩) (fun h=>Finset.mem_inter.mpr ⟨atEnd,h⟩)
      have addUp := Finset.sum_le_sum (s:=A∩g.1) (fun i _=>weight_mono b smaller i)
      have remaining := ih tail (fun r hr=>ok r (List.mem_cons_of_mem _ hr))
      change (∑ i∈A∩(g.1∪groupUnion rest),weight b A i)≤g.2+bills rest
      rw [Finset.inter_union_distrib_left,Finset.sum_union sep]
      exact Nat.add_le_add (addUp.trans localFee) remaining

private theorem numeric : ∀ c : Fin 64, selected c.val →
    ∀ B∈((Finset.range 14).erase 0).powerset,
      let A := insert 0 (insert 14 B)
      (∑ i∈A,weight (c.val/8,14-c.val%8) A i)≤cap c.val := by
  intro c hc B hB A
  obtain ⟨pair,unions,fee,verified⟩ := table c hc
  have at0 : 0∈A := Finset.mem_insert_self _ _
  have at14 : 14∈A := Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
  have sub : A⊆Finset.range 15 := by
    intro i hi
    rcases Finset.mem_insert.mp hi with rfl|hi
    · decide
    rcases Finset.mem_insert.mp hi with rfl|hi
    · decide
    have h := (Finset.mem_powerset.mp hB) hi
    exact Finset.mem_range.mpr (Nat.lt_trans (Finset.mem_range.mp (Finset.mem_of_mem_erase h)) (by decide))
  have charge := groupCharge (c.val/8,14-c.val%8) A at0 at14 (groups c.val)
    pair (fun g hg=>verified g (List.mem_toFinset.mpr hg))
  rw [unions,Finset.inter_eq_left.mpr sub] at charge
  exact charge.trans fee

theorem paid {n : Nat} {G : Graph n} {T : Triangular G} (tri : T.a=0)
    (length : T.route.length=14) (avoid : ¬G.ContainsCycle 13) (P : C13Order45MaxChord.Pick T) :
    directed G (pathSet T) (cliqueSet T.vertices)≤cap P.code := by
  classical
  by_cases chosen : selected P.code
  · let C := C13Order45MaxChord.actual P
    let B := C13Order45AnchorProfile.active T
    let A := B.image Fin.val
    let b := (P.code/8,14-P.code%8)
    have first : (0 : Position T)∈B :=
      (priorTuran% C13Order45MarkedSlotFee Erdos556External.C13Order45MarkedSlotFee.activeFirst) T
    have last : Fin.last T.route.length∈B :=
      (priorTuran% C13Order45MarkedSlotFee Erdos556External.C13Order45MarkedSlotFee.activeLast) T
    have zero : 0∈A := Finset.mem_image.mpr ⟨0,first,rfl⟩
    have endAt : 14∈A := Finset.mem_image.mpr ⟨Fin.last T.route.length,last,length⟩
    have inside : A⊆Finset.range 15 := by
      intro k hk
      obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hk
      exact Finset.mem_range.mpr (by have := i.isLt;omega)
    have code : P.code<64 := Finset.mem_range.mp (Finset.mem_filter.mp P.exists_edge).1
    let B0 := (A.erase 0).erase 14
    have bSub : B0⊆(Finset.range 14).erase 0 := by
      intro i hi
      obtain ⟨top,rest⟩ := Finset.mem_erase.mp hi
      obtain ⟨bot,inA⟩ := Finset.mem_erase.mp rest
      have below := Finset.mem_range.mp (inside inA)
      exact Finset.mem_erase.mpr ⟨bot,Finset.mem_range.mpr (by omega)⟩
    have actual : insert 0 (insert 14 B0)=A := by
      have h14 : 14∈A.erase 0 := Finset.mem_erase.mpr ⟨by decide,endAt⟩
      rw [show B0=(A.erase 0).erase 14 from rfl,Finset.insert_erase h14,Finset.insert_erase zero]
    have budget := numeric ⟨P.code,code⟩ chosen B0 (Finset.mem_powerset.mpr bSub)
    change (∑ i∈insert 0 (insert 14 B0),weight b (insert 0 (insert 14 B0)) i)≤cap P.code at budget
    rw [actual] at budget
    have aValue : C.a.val=P.code/8 := C13Order45MaxChord.actualLeft P
    have bValue : C.b.val=14-P.code%8 := (C13Order45MaxChord.actualRight P).trans (by rw [length])
    have thresholdEq : threshold T.a=9 := by rw [tri];decide
    have cliqueEq : clique T.a=3 := by rw [tri];decide
    have weighs (i : Position T) : C13Order45AnchorProfile.fee (some C) B i=weight b A i.val := by
      have condition (j : Position T) : C13Order45AnchorProfile.sameAnchor (some C) i j =
          (C13Order45MarkedSlotFee.lengthsAt (some b) i.val j.val).any (fun e=>decide (9≤e ∧ e<14)) := by
        unfold C13Order45AnchorProfile.sameAnchor C13Order45AnchorProfile.lengths
          C13Order45MarkedSlotFee.lengthsAt
        simp only [thresholdEq,length,aValue,bValue,b]
        rfl
      have same : (B.Nonempty ∧ ∃ j∈B,C13Order45AnchorProfile.sameAnchor (some C) i j=true) ↔
          (∃ j∈A,(C13Order45MarkedSlotFee.lengthsAt (some b) i.val j).any
            (fun e=>decide (9≤e ∧ e<14))=true) := by
        constructor
        · rintro ⟨_,j,hj,h⟩
          exact ⟨j.val,Finset.mem_image.mpr ⟨j,hj,rfl⟩,(condition j).symm ▸ h⟩
        rintro ⟨j,hj,h⟩
        obtain ⟨k,hk,rfl⟩ := Finset.mem_image.mp hj
        exact ⟨⟨0,first⟩,k,hk,condition k ▸ h⟩
      unfold C13Order45AnchorProfile.fee weight
      by_cases h : B.Nonempty ∧ ∃ j∈B,C13Order45AnchorProfile.sameAnchor (some C) i j=true
      · rw [ite_eq_left h,ite_eq_left (same.mp h)]
      rw [ite_eq_right h,ite_eq_right (fun y=>h (same.mpr y))]
      omega
    have sumEq : (∑ i∈B,C13Order45AnchorProfile.fee (some C) B i)=∑ i∈A,weight b A i := by
      rw [show A=B.image Fin.val from rfl,Finset.sum_image (fun _ _ _ _ eq=>Fin.ext eq)]
      exact Finset.sum_congr rfl (fun i _=>weighs i)
    have cost := C13Order45AnchorProfile.cliqueContacts T (some C)
    rw [sumEq] at cost
    exact cost.trans budget
  · have nine : P.code≠9 := fun eq=>chosen (eq.symm ▸ (by decide : selected 9))
    simp only [cap,nine,chosen,ite_false]
    have observed := C13SmallCliqueShortContactCap.paid T avoid
    have exactCap : C13SmallCliqueShortContactCap.cap T.a T.route.length=18 := by rw [length,tri];decide
    rw [exactCap] at observed
    exact observed

#print axioms paid
end Erdos556External.C13Order46TriangleFourteenAnchors
