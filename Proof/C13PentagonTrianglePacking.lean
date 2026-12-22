module
import all C13PentagonCutTriangle
import all C13Order47PureLedger

/-! Christian Hissibini, private. Pack the actual cuts of a pentagon
family by deleting the ends of a large cut. Each unordered cut is
charged twice to match the physical edge ledger. -/
namespace Erdos556External.C13PentagonTrianglePacking

open RamseyC12 C12RostaFrame C12RostaRed C13ShortestOddRim
open C13RimCutContacts (count)
open scoped BigOperators
set_option autoImplicit false

def medium : Nat → Nat
  | 0 | 1 => 0
  | k+2 => max (5*(k+2)*(k+1)) (14+22*k+medium k)

def general : Nat → Nat
  | 0 | 1 => 0
  | k+2 => max (medium (k+2)) (20+20*k+general k)

private def paid {ι : Type} [DecidableEq ι] (w : ι→ι→Nat) (S : Finset ι) : Nat :=
  ∑ i∈S,∑ j∈S,w i j

private theorem baseline (n : Nat) : 5*n*(n-1)≤medium n := by
  cases n with
  | zero => simp [medium]
  | succ n =>
    cases n with
    | zero => decide
    | succ n => exact Nat.le_max_left _ _

private theorem below_general (n : Nat) : medium n≤general n := by
  cases n with
  | zero => decide
  | succ n =>
    cases n with
    | zero => decide
    | succ n => exact Nat.le_max_left _ _

private theorem uniform {ι : Type} [DecidableEq ι] (w : ι→ι→Nat)
    (zero : ∀ i,w i i=0) (S : Finset ι) (s : Nat)
    (bound : ∀ i∈S,∀ j∈S,i≠j→w i j≤s) : paid w S≤s*S.card*(S.card-1) := by
  have each (i : ι) (hi : i∈S) : (∑ j∈S,w i j)≤s*(S.card-1) := by
    rw [←Finset.sum_erase_add S (w i) hi,zero,Nat.add_zero]
    have bill := Finset.sum_le_sum (s:=S.erase i)
      (fun j hj=>bound i hi j (Finset.mem_of_mem_erase hj) (Finset.ne_of_mem_erase hj).symm)
    simpa [Finset.card_erase_of_mem hi,Nat.mul_comm] using bill
  have all := Finset.sum_le_sum each
  simpa [paid,Nat.mul_left_comm,Nat.mul_assoc,Nat.mul_comm] using all

private theorem peel {ι : Type} [DecidableEq ι] (w : ι→ι→Nat)
    (zero : ∀ i,w i i=0) (symm : ∀ i j,w i j=w j i)
    (S : Finset ι) {i j : ι} (hi : i∈S) (hj : j∈S) (ne : i≠j) :
    let T := (S.erase i).erase j
    T.card+2=S.card ∧ T⊆S ∧
    paid w S=paid w T+2*w i j+2*(∑ k∈T,(w i k+w j k)) := by
  intro T
  have hji : j∈S.erase i := Finset.mem_erase.mpr ⟨ne.symm,hj⟩
  refine ⟨?_,(Finset.erase_subset _ _).trans (Finset.erase_subset _ _),?_⟩
  · have a := Finset.card_erase_add_one hi
    have b := Finset.card_erase_add_one hji
    change T.card+1=(S.erase i).card at b
    omega
  have row (k : ι) : (∑ l∈S,w k l)=(∑ l∈T,w k l)+w k j+w k i := by
    rw [←Finset.sum_erase_add S (w k) hi,←Finset.sum_erase_add (S.erase i) (w k) hji]
  unfold paid
  rw [←Finset.sum_erase_add S (fun k=>∑ l∈S,w k l) hi,
      ←Finset.sum_erase_add (S.erase i) (fun k=>∑ l∈S,w k l) hji]
  change (∑ k∈T,∑ l∈S,w k l)+(∑ l∈S,w j l)+(∑ l∈S,w i l)=_
  simp_rw [row,Finset.sum_add_distrib,zero]
  have same (r : ι) : (∑ t∈T,w t r)=(∑ t∈T,w r t) :=
    Finset.sum_congr rfl (fun t _=>symm t r)
  rw [same j,same i,symm j i]
  omega

private theorem medium_bound {ι : Type} [DecidableEq ι] (w : ι→ι→Nat)
    (zero : ∀ i,w i i=0) (symm : ∀ i j,w i j=w j i)
    (triangle : ∀ {i j k},i≠j→i≠k→j≠k→6≤w i j→
      5≤w i k→5≤w j k→False)
    (S : Finset ι) (cap : ∀ i∈S,∀ j∈S,w i j≤7) :
    paid w S≤medium S.card := by
  classical
  induction S using Finset.strongInductionOn
  · rename_i S ih
    by_cases all : ∀ i∈S,∀ j∈S,i≠j → w i j≤5
    · exact (uniform w zero S 5 all).trans (baseline _)
    push Not at all
    obtain ⟨i,hi,j,hj,ne,heavy⟩ := all
    let T := (S.erase i).erase j
    obtain ⟨size,sub,split⟩ := peel w zero symm S hi hj ne
    change paid w S=paid w T+2*w i j+2*(∑ k∈T,(w i k+w j k)) at split
    have smaller : T ⊂ S := Finset.ssubset_iff_subset_ne.mpr ⟨sub, by
      intro eq
      change T.card+2=S.card at size
      rw [eq] at size
      omega⟩
    have next := ih T smaller (fun x hx y hy=>cap x (sub hx) y (sub hy))
    have perVertex (k : ι) (hk : k∈T) : w i k+w j k≤11 := by
      have rest := Finset.mem_erase.mp hk
      have away := Finset.mem_erase.mp rest.2
      have c0 := cap i hi k (sub hk)
      have c1 := cap j hj k (sub hk)
      by_contra! tooLarge
      exact triangle ne away.1.symm rest.1.symm (by omega) (by omega) (by omega)
    have bill := Finset.sum_le_sum perVertex
    simp only [Finset.sum_const,Nat.nsmul_eq_mul,Nat.mul_comm T.card] at bill
    have ij := cap i hi j hj
    change T.card+2=S.card at size
    rw [←size,medium]
    exact (show paid w S≤14+22*T.card+medium T.card by omega).trans (Nat.le_max_right _ _)

private theorem general_bound {ι : Type} [DecidableEq ι] (w : ι→ι→Nat)
    (zero : ∀ i,w i i=0) (symm : ∀ i j,w i j=w j i)
    (triangle : ∀ {i j k},i≠j→i≠k→j≠k→6≤w i j→
      5≤w i k→5≤w j k→False)
    (noOverlap : ∀ {i j k},i≠j→i≠k→j≠k→8≤w i j→w i k≤6)
    (cap : ∀ i j,w i j≤10) (S : Finset ι) :
    paid w S≤general S.card := by
  classical
  induction S using Finset.strongInductionOn
  · rename_i S ih
    by_cases all : ∀ i∈S,∀ j∈S,w i j≤7
    · exact (medium_bound w zero symm @triangle S all).trans (below_general _)
    push Not at all
    obtain ⟨i,hi,j,hj,heavy⟩ := all
    have ne : i≠j := by intro eq;subst j;rw [zero] at heavy;omega
    let T := (S.erase i).erase j
    obtain ⟨size,sub,split⟩ := peel w zero symm S hi hj ne
    change paid w S=paid w T+2*w i j+2*(∑ k∈T,(w i k+w j k)) at split
    have smaller : T ⊂ S := Finset.ssubset_iff_subset_ne.mpr ⟨sub, by
      intro eq
      change T.card+2=S.card at size
      rw [eq] at size
      omega⟩
    have next := ih T smaller
    have perVertex (k : ι) (hk : k∈T) : w i k+w j k≤10 := by
      have rest := Finset.mem_erase.mp hk
      have away := Finset.mem_erase.mp rest.2
      have c0 := noOverlap ne away.1.symm rest.1.symm (show 8≤w i j by omega)
      have c1 := noOverlap ne.symm rest.1.symm away.1.symm (show 8≤w j i by rw [symm];omega)
      by_contra! tooLarge
      exact triangle ne away.1.symm rest.1.symm (by omega) (by omega) (by omega)
    have bill := Finset.sum_le_sum perVertex
    simp only [Finset.sum_const,Nat.nsmul_eq_mul,Nat.mul_comm T.card] at bill
    have ij := cap i j
    change T.card+2=S.card at size
    rw [←size,general]
    exact (show paid w S≤20+20*T.card+general T.card by omega).trans (Nat.le_max_right _ _)

theorem cuts {n t : Nat} (G : Graph n) (P : Fin t→Rim G 5)
    (short : MissingShorterOdd G 5) (avoid : ¬G.ContainsCycle 13)
    (apart : ∀ {i j}, i≠j → Disjoint (Set.range (P i).vertices) (Set.range (P j).vertices)) :
    (∑ i : Fin t,∑ j∈Finset.univ.erase i,count (P i) (P j))≤general t := by
  classical
  let w (i j : Fin t) := if i=j then 0 else count (P i) (P j)
  have zero (i : Fin t) : w i i=0 := by simp [w]
  have symm (i j : Fin t) : w i j=w j i := by
    by_cases eq : i=j
    · subst j;rfl
    simp [w,eq,Ne.symm eq,C13RimCutContacts.symmetric (P i) (P j)]
  have weight {i j : Fin t} (ne : i≠j) : w i j=count (P i) (P j) := by simp [w,ne]
  have triangle {i j k : Fin t} (ij : i≠j) (ik : i≠k) (jk : j≠k)
      (heavy : 6≤w i j) (a : 5≤w i k) (b : 5≤w j k) : False := by
    rw [weight ij] at heavy
    rw [weight ik] at a
    rw [weight jk] at b
    have c := C13PentagonCutTriangle.loaded G (P i) (P j) (P k)
      short avoid (apart ij) (apart ik) (apart jk) a b
    omega
  have overlap {i j k : Fin t} (ij : i≠j) (ik : i≠k) (jk : j≠k) (heavy : 8≤w i j) : w i k≤6 := by
    rw [weight ij] at heavy
    by_contra! mid
    rw [weight ik] at mid
    rw [←C13RimCutContacts.cut,C13PartitionEdgeLedger.rim_cross] at heavy mid
    exact jk (C13SevenEightPentagonCuts.screened G P short avoid @apart ij ik heavy (by omega))
  have cap (i j : Fin t) : w i j≤10 := by
    by_cases ne : i≠j
    · rw [weight ne,←C13RimCutContacts.cut,C13PartitionEdgeLedger.rim_cross]
      exact C13PentagonCutMatching.count_at_most_ten G (P i) (P j) short (apart ne)
    simp [w,Classical.byContradiction ne]
  have result := general_bound w zero symm @triangle @overlap cap Finset.univ
  rw [Finset.card_univ,Fintype.card_fin] at result
  unfold paid at result
  have row (i : Fin t) : (∑ j : Fin t,w i j)=(∑ j∈Finset.univ.erase i,count (P i) (P j)) := by
    rw [←Finset.sum_erase_add Finset.univ (w i) (Finset.mem_univ i),zero,Nat.add_zero]
    exact Finset.sum_congr rfl (fun j hj=>weight (Finset.ne_of_mem_erase hj).symm)
  simpa only [row] using result

#print axioms cuts
end Erdos556External.C13PentagonTrianglePacking
