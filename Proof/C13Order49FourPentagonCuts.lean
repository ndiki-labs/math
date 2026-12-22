module
import all C13ColourAfterOrder42
import all C13Order49PairWindowSchedule

/-! Christian Hissibini, private. A budget above 25 among four pentagons
forces two disjoint cuts that each have at least two edges. -/
namespace Erdos556External.C13Order49FourPentagonCuts

open RamseyC12 C12RostaFrame C12RostaRed C13ShortestOddRim
open C13RimCutContacts (count symmetric)
open scoped BigOperators
set_option autoImplicit false

def total (w : Fin 4→Fin 4→Nat) : Nat := w 0 1+w 0 2+w 0 3+w 1 2+w 1 3+w 2 3

def Matching (w : Fin 4→Fin 4→Nat) : Prop :=
  (2≤w 0 1 ∧ 2≤w 2 3) ∨ (2≤w 0 2 ∧ 2≤w 1 3) ∨ (2≤w 0 3 ∧ 2≤w 1 2)

theorem sum4 (f : Fin 4→Nat) : (∑ i,f i)=f 0+f 1+f 2+f 3 := by
  classical
  have h : (Finset.univ : Finset (Fin 4))={0,1,2,3} := by decide +kernel
  rw [h]
  simp only [Finset.sum_insert (show (0 : Fin 4)∉({1,2,3} : Finset (Fin 4)) by decide),
    Finset.sum_insert (show (1 : Fin 4)∉({2,3} : Finset (Fin 4)) by decide),
    Finset.sum_insert (show (2 : Fin 4)∉({3} : Finset (Fin 4)) by decide),Finset.sum_singleton]
  omega

theorem directed_total (w : Fin 4→Fin 4→Nat) (symm : ∀ i j,w i j=w j i) :
    (∑ i : Fin 4, ∑ j∈Finset.univ.erase i,w i j)=2*total w := by
  classical
  have row0 : ((Finset.univ : Finset (Fin 4)).erase 0)={1,2,3} := by decide +kernel
  have row1 : ((Finset.univ : Finset (Fin 4)).erase 1)={0,2,3} := by decide +kernel
  have row2 : ((Finset.univ : Finset (Fin 4)).erase 2)={0,1,3} := by decide +kernel
  have row3 : ((Finset.univ : Finset (Fin 4)).erase 3)={0,1,2} := by decide +kernel
  rw [sum4,row0,row1,row2,row3]
  simp only [Finset.sum_insert (show (1 : Fin 4)∉({2,3} : Finset (Fin 4)) by decide),
    Finset.sum_insert (show (2 : Fin 4)∉({3} : Finset (Fin 4)) by decide),
    Finset.sum_insert (show (0 : Fin 4)∉({2,3} : Finset (Fin 4)) by decide),
    Finset.sum_insert (show (0 : Fin 4)∉({1,3} : Finset (Fin 4)) by decide),
    Finset.sum_insert (show (1 : Fin 4)∉({3} : Finset (Fin 4)) by decide),
    Finset.sum_insert (show (0 : Fin 4)∉({1,2} : Finset (Fin 4)) by decide),
    Finset.sum_insert (show (1 : Fin 4)∉({2} : Finset (Fin 4)) by decide),
    Finset.sum_singleton]
  rw [symm 1 0,symm 2 0,symm 3 0,symm 2 1,symm 3 1,symm 3 2]
  unfold total
  omega

private theorem pair_bound (x y a b : Nat) (notPair : ¬(2≤x ∧ 2≤y))
    (left : x≤a) (right : y≤b) : x+y≤1+max a b := by omega

theorem dichotomy {n : Nat} (G : Graph n) (P : Fin 4→Rim G 5)
    (short : MissingShorterOdd G 5) (avoid : ¬G.ContainsCycle 13)
    (apart : ∀ {i j : Fin 4},i≠j → Disjoint (Set.range (P i).vertices) (Set.range (P j).vertices)) :
    let w := fun i j=>count (P i) (P j)
    total w≤25 ∨ (Matching w ∧ total w≤40) := by
  intro w
  have symm (i j : Fin 4) : w i j=w j i := symmetric (P i) (P j)
  by_cases matching : Matching w
  · refine Or.inr ⟨matching,?_⟩
    have upper := C13PentagonTrianglePacking.cuts G P short avoid @apart
    rw [directed_total w symm] at upper
    change 2*total w≤80 at upper
    omega
  apply Or.inl
  have first : ¬(2≤w 0 1 ∧ 2≤w 2 3) := fun h=>matching (Or.inl h)
  have second : ¬(2≤w 0 2 ∧ 2≤w 1 3) := fun h=>matching (Or.inr (Or.inl h))
  have third : ¬(2≤w 0 3 ∧ 2≤w 1 2) := fun h=>matching (Or.inr (Or.inr h))
  have cap (i j : Fin 4) (ne : i≠j) : w i j≤10 := by
    change count (P i) (P j)≤10
    rw [←C13RimCutContacts.cut,C13PartitionEdgeLedger.rim_cross]
    exact C13PentagonCutMatching.count_at_most_ten G (P i) (P j) short (apart ne)
  have adjacent (i j k : Fin 4) (ij : i≠j) (ik : i≠k) (jk : j≠k) (big : 8≤w i j) :
      w i k≤6 := by
    by_contra! many
    change 8≤count (P i) (P j) at big
    change 7≤count (P i) (P k) at many
    rw [←C13RimCutContacts.cut,C13PartitionEdgeLedger.rim_cross] at big many
    exact jk (C13SevenEightPentagonCuts.screened G P short avoid @apart ij ik big many)
  unfold total
  by_cases big01 : 8≤w 0 1
  · have large := cap 0 1 (by decide)
    have small02 := adjacent 0 1 2 (by decide) (by decide) (by decide) big01
    have small03 := adjacent 0 1 3 (by decide) (by decide) (by decide) big01
    have small12 := adjacent 1 0 2 (by decide) (by decide) (by decide) (by rw [symm 1 0]; exact big01)
    have small13 := adjacent 1 0 3 (by decide) (by decide) (by decide) (by rw [symm 1 0]; exact big01)
    have firstBound := pair_bound _ _ 10 10 first (cap 0 1 (by decide)) (cap 2 3 (by decide))
    have secondBound := pair_bound _ _ 6 6 second small02 small13
    have thirdBound := pair_bound _ _ 6 6 third small03 small12
    omega
  by_cases big02 : 8≤w 0 2
  · have large := cap 0 2 (by decide)
    have small01 := adjacent 0 2 1 (by decide) (by decide) (by decide) big02
    have small03 := adjacent 0 2 3 (by decide) (by decide) (by decide) big02
    have small12 := adjacent 2 0 1 (by decide) (by decide) (by decide) (by rw [symm 2 0]; exact big02)
    rw [symm 2 1] at small12
    have small23 := adjacent 2 0 3 (by decide) (by decide) (by decide) (by rw [symm 2 0]; exact big02)
    have firstBound := pair_bound _ _ 6 6 first small01 small23
    have secondBound := pair_bound _ _ 10 10 second (cap 0 2 (by decide)) (cap 1 3 (by decide))
    have thirdBound := pair_bound _ _ 6 6 third small03 small12
    omega
  by_cases big03 : 8≤w 0 3
  · have large := cap 0 3 (by decide)
    have small01 := adjacent 0 3 1 (by decide) (by decide) (by decide) big03
    have small02 := adjacent 0 3 2 (by decide) (by decide) (by decide) big03
    have small13 := adjacent 3 0 1 (by decide) (by decide) (by decide) (by rw [symm 3 0]; exact big03)
    rw [symm 3 1] at small13
    have small23 := adjacent 3 0 2 (by decide) (by decide) (by decide) (by rw [symm 3 0]; exact big03)
    rw [symm 3 2] at small23
    have firstBound := pair_bound _ _ 6 6 first small01 small23
    have secondBound := pair_bound _ _ 6 6 second small02 small13
    have thirdBound := pair_bound _ _ 10 10 third (cap 0 3 (by decide)) (cap 1 2 (by decide))
    omega
  by_cases big12 : 8≤w 1 2
  · have large := cap 1 2 (by decide)
    have small01 := adjacent 1 2 0 (by decide) (by decide) (by decide) big12
    rw [symm 1 0] at small01
    have small02 := adjacent 2 1 0 (by decide) (by decide) (by decide) (by rw [symm 2 1]; exact big12)
    rw [symm 2 0] at small02
    have small13 := adjacent 1 2 3 (by decide) (by decide) (by decide) big12
    have small23 := adjacent 2 1 3 (by decide) (by decide) (by decide) (by rw [symm 2 1]; exact big12)
    have firstBound := pair_bound _ _ 6 6 first small01 small23
    have secondBound := pair_bound _ _ 6 6 second small02 small13
    have thirdBound := pair_bound _ _ 10 10 third (cap 0 3 (by decide)) (cap 1 2 (by decide))
    omega
  by_cases big13 : 8≤w 1 3
  · have large := cap 1 3 (by decide)
    have small01 := adjacent 1 3 0 (by decide) (by decide) (by decide) big13
    rw [symm 1 0] at small01
    have small03 := adjacent 3 1 0 (by decide) (by decide) (by decide) (by rw [symm 3 1]; exact big13)
    rw [symm 3 0] at small03
    have small12 := adjacent 1 3 2 (by decide) (by decide) (by decide) big13
    have small23 := adjacent 3 1 2 (by decide) (by decide) (by decide) (by rw [symm 3 1]; exact big13)
    rw [symm 3 2] at small23
    have firstBound := pair_bound _ _ 6 6 first small01 small23
    have secondBound := pair_bound _ _ 10 10 second (cap 0 2 (by decide)) (cap 1 3 (by decide))
    have thirdBound := pair_bound _ _ 6 6 third small03 small12
    omega
  by_cases big23 : 8≤w 2 3
  · have large := cap 2 3 (by decide)
    have small02 := adjacent 2 3 0 (by decide) (by decide) (by decide) big23
    rw [symm 2 0] at small02
    have small03 := adjacent 3 2 0 (by decide) (by decide) (by decide) (by rw [symm 3 2]; exact big23)
    rw [symm 3 0] at small03
    have small12 := adjacent 2 3 1 (by decide) (by decide) (by decide) big23
    rw [symm 2 1] at small12
    have small13 := adjacent 3 2 1 (by decide) (by decide) (by decide) (by rw [symm 3 2]; exact big23)
    rw [symm 3 1] at small13
    have firstBound := pair_bound _ _ 10 10 first (cap 0 1 (by decide)) (cap 2 3 (by decide))
    have secondBound := pair_bound _ _ 6 6 second small02 small13
    have thirdBound := pair_bound _ _ 6 6 third small03 small12
    omega
  have firstBound := pair_bound _ _ 7 7 first (by omega : w 0 1≤7) (by omega : w 2 3≤7)
  have secondBound := pair_bound _ _ 7 7 second (by omega : w 0 2≤7) (by omega : w 1 3≤7)
  have thirdBound := pair_bound _ _ 7 7 third (by omega : w 0 3≤7) (by omega : w 1 2≤7)
  omega

#print axioms dichotomy
end Erdos556External.C13Order49FourPentagonCuts
