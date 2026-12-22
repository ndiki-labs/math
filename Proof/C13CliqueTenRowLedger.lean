module
import all C13CliqueTenLongRows
import all C13PartitionEdgeLedger

/-! Christian Hissibini, private. Local counts for the clique and the
shortest long return. Every count refers to actual incident edges. -/
namespace Erdos556External.C13CliqueTenRowLedger

open RamseyC12 C12CliqueExteriorPaths C13CliqueRestrictedEar C13CliqueTenLongGeometry
open C13PartitionEdgeLedger (directed)
open scoped BigOperators
set_option autoImplicit false
set_option maxRecDepth 16384

def row {n : Nat} (G : Graph n) (D : Finset (Fin n)) (x : Fin n) : Finset (Fin n) :=
  D.filter (fun y=>G.adj x y=true)

theorem directed_rows {n : Nat} (G : Graph n) (A B : Finset (Fin n)) :
    directed G A B=∑ x∈A,(row G B x).card := by
  unfold directed
  apply Finset.sum_congr rfl
  intro x _
  rw [row,Finset.card_eq_sum_ones,Finset.sum_filter]

theorem by_image {n m : Nat} (G : Graph n) (B : Finset (Fin m)) (f : Fin m ↪ Fin n) (x : Fin n) :
    (row G (B.map f) x).card=(B.filter (fun i=>G.adj x (f i)=true)).card := by
  have exact : row G (B.map f) x=(B.filter (fun i=>G.adj x (f i)=true)).map f := by
    ext y
    simp only [row,Finset.mem_filter,Finset.mem_map]
    constructor
    · rintro ⟨⟨i,hi,rfl⟩,edge⟩
      exact ⟨i,⟨hi,edge⟩,rfl⟩
    rintro ⟨i,⟨hi,edge⟩,rfl⟩
    exact ⟨⟨i,hi,rfl⟩,edge⟩
  rw [exact,Finset.card_map]

def ForbidsEleven {n : Nat} (G : Graph n) : Prop :=
  ¬∃ g : Fin 11 ↪ Fin n,∀ i j,i≠j→G.adj (g i) (g j)=true

theorem cap_attachments {n : Nat} (G : Graph n) (f : Fin 10 ↪ Fin n)
    (clique : ∀ i j,i≠j→G.adj (f i) (f j)=true) (noEleven : ForbidsEleven G)
    {x : Fin n} (outside : x∉Set.range f) : (attachments G f x).card≤9 := by
  classical
  by_contra! all
  have size : (attachments G f x).card=Fintype.card (Fin 10) := by
    have h := Finset.card_le_univ (attachments G f x)
    rw [Fintype.card_fin] at h ⊢
    omega
  have full := Finset.eq_univ_of_card _ size
  have adjacent (i : Fin 10) : G.adj x (f i)=true := attached (by rw [full];exact Finset.mem_univ _)
  let g : Fin 11→Fin n := Fin.lastCases x f
  have gLast : g (Fin.last 10)=x := by
    change Fin.lastCases x (⇑f) (Fin.last 10)=x
    rw [Fin.lastCases_last]
  have gCast (a : Fin 10) : g a.castSucc=f a := by simp [g]
  have one : Function.Injective g := by
    intro a b same
    induction a using Fin.lastCases with
    | last =>
      induction b using Fin.lastCases with
      | last => rfl
      | cast b => rw [gLast,gCast] at same;exact (outside ⟨b,same.symm⟩).elim
    | cast a =>
      induction b using Fin.lastCases with
      | last => rw [gLast,gCast] at same;exact (outside ⟨a,same⟩).elim
      | cast b => rw [gCast,gCast] at same;exact congrArg Fin.castSucc (f.injective same)
  apply noEleven
  refine ⟨⟨g,one⟩,?_⟩
  intro a b ne
  change G.adj (g a) (g b)=true
  induction a using Fin.lastCases with
  | last =>
    induction b using Fin.lastCases with
    | last => exact (ne rfl).elim
    | cast b => rw [gLast,gCast];exact adjacent b
  | cast a =>
    induction b using Fin.lastCases with
    | last => rw [gLast,gCast,G.symm];exact adjacent a
    | cast b => rw [gCast,gCast];exact clique a b (fun eq=>ne (congrArg Fin.castSucc eq))

theorem edge_of_small_part {n : Nat} (G : Graph n) (D : Finset (Fin n)) (size : D.card≤10) :
    G.edgeCountIn D.toList≤45 := by
  obtain ⟨g,once,eq⟩ := G.induced_from_list D.toList D.nodup_toList
  rw [←eq,←C12ShortCircumference.edge_count]
  have upper : ∀ k : Fin 11,(RamseyC9.edgePairs k.val).length≤45 := by decide +kernel
  have length : D.toList.length≤10 := by simpa using size
  exact List.countP_le_length.trans (upper ⟨D.toList.length,by omega⟩)

private theorem cut_union_right {n : Nat} (G : Graph n) (A B C : Finset (Fin n)) (away : Disjoint B C) :
    directed G A (B∪C)=directed G A B+directed G A C := by
  unfold directed
  simp only [Finset.sum_union away,Finset.sum_add_distrib]

theorem cut_union_left {n : Nat} (G : Graph n) (A B C : Finset (Fin n)) (away : Disjoint A B) :
    directed G (A∪B) C=directed G A C+directed G B C := by
  unfold directed
  rw [Finset.sum_union away]

private theorem sum_four (w : Fin 4→Nat) : (∑ i,w i)=w 0+w 1+w 2+w 3 := by
  have cover : (Finset.univ : Finset (Fin 4))={0,1,2,3} := by decide +kernel
  rw [cover,Finset.sum_insert (show (0 : Fin 4)∉{1,2,3} by decide),
    Finset.sum_insert (show (1 : Fin 4)∉{2,3} by decide),
    Finset.sum_insert (show (2 : Fin 4)∉{3} by decide),Finset.sum_singleton]
  omega

theorem quad {n : Nat} (G : Graph n) (K X P W : Finset (Fin n))
    (kx : Disjoint K X) (kp : Disjoint K P) (kw : Disjoint K W)
    (xp : Disjoint X P) (xw : Disjoint X W) (pw : Disjoint P W)
    (all : ((K∪X)∪P)∪W=Finset.univ) :
    G.edgeCount=G.edgeCountIn K.toList+G.edgeCountIn X.toList+G.edgeCountIn P.toList+G.edgeCountIn W.toList+
      (directed G X K+directed G P K+directed G W K)+
      (directed G P X+directed G W X)+directed G W P := by
  classical
  let A : Fin 4→Finset (Fin n) := ![K,X,P,W]
  have pairwise {i j : Fin 4} (ne : i≠j) : Disjoint (A i) (A j) := by
    fin_cases i <;> fin_cases j <;> simp_all [A,Disjoint.symm]
  have cover : (Finset.univ : Finset (Fin 4)).biUnion A=Finset.univ := by
    rw [←all]
    ext z
    constructor
    · intro present
      obtain ⟨i,_,hz⟩ := Finset.mem_biUnion.mp present
      fin_cases i <;> simp_all [A]
    intro present
    simp only [Finset.mem_union] at present
    rcases present with ((inK|inX)|inP)|inW
    · exact Finset.mem_biUnion.mpr ⟨0,Finset.mem_univ _,inK⟩
    · exact Finset.mem_biUnion.mpr ⟨1,Finset.mem_univ _,inX⟩
    · exact Finset.mem_biUnion.mpr ⟨2,Finset.mem_univ _,inP⟩
    exact Finset.mem_biUnion.mpr ⟨3,Finset.mem_univ _,inW⟩
  have eq := C13PartitionEdgeLedger.partition G A @pairwise cover
  simp_rw [sum_four] at eq
  change 2*G.edgeCount=
    (directed G K K+directed G K X+directed G K P+directed G K W)+
    (directed G X K+directed G X X+directed G X P+directed G X W)+
    (directed G P K+directed G P X+directed G P P+directed G P W)+
    (directed G W K+directed G W X+directed G W P+directed G W W) at eq
  rw [C13PartitionEdgeLedger.diagonal,C13PartitionEdgeLedger.diagonal,
    C13PartitionEdgeLedger.diagonal,C13PartitionEdgeLedger.diagonal,
    C13PartitionEdgeLedger.symmetric G K X,C13PartitionEdgeLedger.symmetric G K P,
    C13PartitionEdgeLedger.symmetric G K W,C13PartitionEdgeLedger.symmetric G X P,
    C13PartitionEdgeLedger.symmetric G X W,C13PartitionEdgeLedger.symmetric G P W] at eq
  omega

#print axioms directed_rows
#print axioms cap_attachments
#print axioms quad
end Erdos556External.C13CliqueTenRowLedger
