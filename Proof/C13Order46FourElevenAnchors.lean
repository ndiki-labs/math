module
import Mathlib.Data.Finset.Basic
import all C13Order45MarkedSlotFee
import all C13Order45TuranReturn

/-! Christian Hissibini, private. The anchor budget of the eleven-edge return to a four-clique,
using the positions of its maximal chord and its two active end slots. -/
namespace Erdos556External.C13Order46FourElevenAnchors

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

def admissibleCode (c : Nat) : Prop := c=64 ∨ c<64 ∧ C13Order45MaxChord.skip c≤6

instance (c : Nat) : Decidable (admissibleCode c) := by
  unfold admissibleCode
  infer_instance

def shape (c : Nat) : Option (Nat × Nat) := if c=64 then none else some (c/8,11-c%8)

private def weight (b : Option (Nat × Nat)) (A : Finset Nat) (i : Nat) : Nat :=
  if ∃ j∈A, (C13Order45MarkedSlotFee.lengthsAt b i j).any
       (fun d=>decide (8≤d ∧ d<11))=true then 1 else 3

private def groups : Nat → List (Finset Nat × Nat)
  | 64 => [({0,8,9,10},4), ({1,2,3,11},4), ({4},3), ({5},3), ({6},3), ({7},3)]
  | 0 => [({0,2,4},3), ({1,3,5},3), ({6,8,10},3), ({7,9,11},3)]
  | 1 => [({0,1,2},3), ({3,4,5},3), ({6,7,11},3), ({8,9,10},3)]
  | 2 => [({0,1,9},3), ({2,3,4},3), ({5,6,11},3), ({7,8,10},3)]
  | 3 => [({0,1,8,9},4), ({2,3,4,5,11},5), ({6,7,10},3)]
  | 4 => [({0,8},3), ({1,9},3), ({2,3,4,5,11},5), ({6,10},3), ({7},3)]
  | 5 => [({0,8,9},3), ({1,2,3,4,11},5), ({5,10},3), ({6},3), ({7},3)]
  | 6 => [({0,8,9},3), ({1,2,3,11},4), ({4,10},3), ({5},3), ({6},3), ({7},3)]
  | 8 => [({0,3,4},3), ({1,2,10},3), ({5,6,7},3), ({8,9,11},3)]
  | 9 => [({0,2,3},3), ({1,9,10},3), ({4,5,6},3), ({7,8,11},3)]
  | 10 => [({0,2,9},3), ({1,3,6,11},4), ({4,5},3), ({7,8,10},3)]
  | 11 => [({0,2,8,9},4), ({1,10},3), ({3,5,6,7,11},5), ({4},3)]
  | 12 => [({0,8},3), ({1,9},3), ({2,10},3), ({3,4,5,6,11},5), ({7},3)]
  | 13 => [({0,8,9},3), ({1,10},3), ({2,3,4,5,11},5), ({6},3), ({7},3)]
  | 16 => [({0,4,5},3), ({1,9,10},3), ({2,3,11},3), ({6,7,8},3)]
  | 17 => [({0,4,5},3), ({1,9,10},3), ({2,3,8,11},4), ({6,7},3)]
  | 18 => [({0,3,4,9,10},5), ({1,2,7,8,11},5), ({5},3), ({6},3)]
  | 19 => [({0,3,8,9,10},5), ({1,2,6,7,11},5), ({4},3), ({5},3)]
  | 20 => [({0,8,9},3), ({1,10},3), ({2,3,5,6,11},5), ({4},3), ({7},3)]
  | 24 => [({0,6,7,8,9},5), ({1,4,5},3), ({2,3,10,11},4)]
  | 25 => [({0,4,5,6,8},5), ({1,10},3), ({2,3,9,11},4), ({7},3)]
  | 26 => [({0,4,5,9,10},5), ({1,2,3,8,11},5), ({6},3), ({7},3)]
  | 27 => [({0,4,8,9,10},5), ({1,2,3,7,11},5), ({5},3), ({6},3)]
  | 32 => [({0,6,7,8,9},5), ({1,5},3), ({2,10},3), ({3,11},3), ({4},3)]
  | 33 => [({0,5,6,7,8},5), ({1,9},3), ({2,10},3), ({3,11},3), ({4},3)]
  | 34 => [({0,5,6,8,9},5), ({1,10},3), ({2,3,11},3), ({4},3), ({7},3)]
  | 40 => [({0,7,8,9,10},5), ({1,6},3), ({2,3,11},3), ({4},3), ({5},3)]
  | 41 => [({0,6,7,8,9},5), ({1,10},3), ({2,3,11},3), ({4},3), ({5},3)]
  | 48 => [({0,8,9,10},4), ({1,7},3), ({2,3,11},3), ({4},3), ({5},3), ({6},3)]
  | _ => []

private def groupUnion (rows : List (Finset Nat × Nat)) : Finset Nat :=
  rows.foldr (fun r s=>r.1∪s) ∅

private def bills (rows : List (Finset Nat × Nat)) : Nat :=
  rows.foldr (fun r s=>r.2+s) 0

private def admissible (b : Option (Nat × Nat)) (group : Finset Nat × Nat) : Prop :=
  ∀ A∈group.1.powerset, (0∈group.1→0∈A) → (11∈group.1→11∈A) →
    (∑ i∈A,weight b A i)≤group.2

private instance (b : Option (Nat × Nat)) (g : Finset Nat × Nat) : Decidable (admissible b g) := by
  unfold admissible
  infer_instance

def cap (c : Nat) : Nat := bills (groups c)

private theorem table : ∀ c : Fin 65, admissibleCode c.val →
    let rows := groups c.val
    rows.Pairwise (fun a b=>Disjoint a.1 b.1) ∧
    groupUnion rows=Finset.range 12 ∧
    ∀ g∈rows.toFinset, admissible (shape c.val) g := by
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

private theorem weight_mono (b : Option (Nat × Nat)) {A S : Finset Nat} (sub : S⊆A) (i : Nat) :
    weight b A i≤weight b S i := by
  unfold weight
  split <;> split
  · decide
  · decide
  · rename_i no yes
    obtain ⟨j,hj,h⟩ := yes
    exact (no ⟨j,sub hj,h⟩).elim
  · decide

private theorem groupCharge (b : Option (Nat × Nat)) (A : Finset Nat) (atZero : 0∈A) (atEnd : 11∈A)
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

private theorem numeric : ∀ c : Fin 65, admissibleCode c.val →
    ∀ B∈((Finset.range 11).erase 0).powerset,
      let A := insert 0 (insert 11 B)
      (∑ i∈A,weight (shape c.val) A i)≤cap c.val := by
  intro c hc B hB A
  obtain ⟨pair,unions,verified⟩ := table c hc
  have at0 : 0∈A := Finset.mem_insert_self _ _
  have at14 : 11∈A := Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
  have sub : A⊆Finset.range 12 := by
    intro i hi
    rcases Finset.mem_insert.mp hi with rfl|hi
    · decide
    rcases Finset.mem_insert.mp hi with rfl|hi
    · decide
    have h := (Finset.mem_powerset.mp hB) hi
    exact Finset.mem_range.mpr (Nat.lt_trans (Finset.mem_range.mp (Finset.mem_of_mem_erase h)) (by decide))
  have charge := groupCharge (shape c.val) A at0 at14 (groups c.val)
    pair (fun g hg=>verified g (List.mem_toFinset.mpr hg))
  rw [unions,Finset.inter_eq_left.mpr sub] at charge
  exact charge

theorem paid {n : Nat} {G : Graph n} {T : Triangular G} (four : T.a=1)
    (length : T.route.length=11) (C : Option (Chord T)) (c : Nat) (valid : admissibleCode c)
    (agrees : C.map (fun x=>(x.a.val,x.b.val))=shape c) :
    directed G (pathSet T) (cliqueSet T.vertices)≤cap c := by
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
  have code : c<65 := by
    rcases valid with rfl|hc
    · decide
    exact hc.1.trans (by decide)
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
  have budget := numeric ⟨c,code⟩ valid B0 (Finset.mem_powerset.mpr bSub)
  change (∑ i∈insert 0 (insert 11 B0),weight b (insert 0 (insert 11 B0)) i)≤cap c at budget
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
end Erdos556External.C13Order46FourElevenAnchors
