module
import all C13NineEdgePentagonCuts

/-! Christian Hissibini, private. Account for nine- and ten-edge
cuts jointly on the actual family of disjoint pentagons. -/
namespace Erdos556External.C13NineEdgePacking

open RamseyC12 C12RostaFrame C13ShortestOddRim
open C13PentagonCutMatching (count symmetric count_at_most_ten)
open C13NineEdgePentagonCuts (unique_mate)
open scoped BigOperators
set_option autoImplicit false
set_option maxRecDepth 16384

def wideGraph {n t : Nat} {G : Graph n} (family : Fin t→Rim G 5) : Graph t where
  adj i j := decide (i≠j ∧ 9≤count (family i) (family j))
  loopless i := by simp
  symm i j := by
    rw [symmetric (family i) (family j)]
    by_cases same : i=j
    · subst j
      rfl
    simp [same,Ne.symm same]

theorem wide_cut_bound {n t : Nat} (G : Graph n) (family : Fin t→Rim G 5)
    (shorter : MissingShorterOdd G 5) (avoid : ¬G.ContainsCycle 13)
    (separate : ∀ {i j},i≠j → Disjoint (Set.range (family i).vertices) (Set.range (family j).vertices)) :
    (wideGraph family).edgeCount≤t/2 := by
  let H := wideGraph family
  have single (i : Fin t) : H.degree i≤1 := by
    let S := Finset.univ.filter (fun j=>H.adj i j=true)
    have counted : S.card=H.degree i := C12AnchorCutBudget.whole H i
    by_contra! many
    obtain ⟨j,hj,k,hk,apart⟩ := Finset.one_lt_card.mp (by omega : 1<S.card)
    have ij : i≠j ∧ 9≤count (family i) (family j) :=
      of_decide_eq_true (Finset.mem_filter.mp hj).2
    have ik : i≠k ∧ 9≤count (family i) (family k) :=
      of_decide_eq_true (Finset.mem_filter.mp hk).2
    exact apart (unique_mate G family shorter avoid separate ij.1 ik.1 ij.2 ik.2)
  have ledger := H.degree_sum (List.finRange t)
  rw [H.edgeCountIn_finRange] at ledger
  change ((List.finRange t).map H.degree).sum=2*H.edgeCount at ledger
  have pay := Finset.sum_le_sum (s:=Finset.univ) (fun i _=>single i)
  rw [Finset.sum_const,Nat.nsmul_eq_mul,Nat.mul_one,Finset.card_univ,Fintype.card_fin] at pay
  have list : (∑ i,H.degree i)=((List.finRange t).map H.degree).sum := by
    rw [←List.toFinset_finRange,List.sum_toFinset _ (List.nodup_finRange _)]
  rw [list,ledger] at pay
  change H.edgeCount≤t/2
  omega

theorem directed_budget {n t : Nat} (G : Graph n) (family : Fin t→Rim G 5)
    (shorter : MissingShorterOdd G 5) (avoid : ¬G.ContainsCycle 13)
    (separate : ∀ {i j},i≠j → Disjoint (Set.range (family i).vertices) (Set.range (family j).vertices)) :
    (∑ i : Fin t,∑ j∈Finset.univ.erase i,count (family i) (family j))≤
      8*(t*(t-1))+4*(t/2) := by
  classical
  let H := wideGraph family
  let one (i j : Fin t) : Nat := if H.adj i j=true then 1 else 0
  have atRow (i : Fin t) :
      (∑ j∈Finset.univ.erase i,count (family i) (family j))≤8*(t-1)+2*H.degree i := by
    have cap (j : Fin t) (hj : j∈Finset.univ.erase i) :
        count (family i) (family j)≤8+2*one i j := by
      have apart : i≠j := (Finset.mem_erase.mp hj).1.symm
      have fits := count_at_most_ten G (family i) (family j) shorter (separate apart)
      unfold one
      split
      · omega
      rename_i no
      have eq : ¬9≤count (family i) (family j) := fun wide=>no (decide_eq_true ⟨apart,wide⟩)
      omega
    have pay := Finset.sum_le_sum (s:=Finset.univ.erase i) cap
    rw [Finset.sum_add_distrib,Finset.sum_const,Nat.nsmul_eq_mul,
      Finset.card_erase_of_mem (Finset.mem_univ i),Finset.card_univ,Fintype.card_fin,Nat.mul_comm] at pay
    simp only [Nat.two_mul,Finset.sum_add_distrib] at pay
    have split := Finset.sum_erase_add (s:=Finset.univ) (one i) (Finset.mem_univ i)
    have loop : one i i=0 := by simp [one,H.loopless]
    rw [loop,Nat.add_zero] at split
    have deg : H.degree i=∑ j,one i j := by
      rw [←C12AnchorCutBudget.whole H i]
      unfold C12AnchorCutBudget.hits
      rw [Finset.card_eq_sum_ones,Finset.sum_filter]
    rw [split,←deg] at pay
    omega
  have total := Finset.sum_le_sum (s:=Finset.univ) (fun i _=>atRow i)
  rw [Finset.sum_add_distrib,Finset.sum_const,Nat.nsmul_eq_mul,Finset.card_univ,Fintype.card_fin] at total
  simp only [Nat.two_mul,Finset.sum_add_distrib] at total
  have ledger := H.degree_sum (List.finRange t)
  rw [H.edgeCountIn_finRange] at ledger
  change ((List.finRange t).map H.degree).sum=2*H.edgeCount at ledger
  have list : (∑ i,H.degree i)=((List.finRange t).map H.degree).sum := by
    rw [←List.toFinset_finRange,List.sum_toFinset _ (List.nodup_finRange _)]
  rw [list,ledger] at total
  have rewrite : t*(8*(t-1))=8*(t*(t-1)) := by rw [←Nat.mul_assoc,Nat.mul_comm t 8,Nat.mul_assoc]
  rw [rewrite] at total
  have w := wide_cut_bound G family shorter avoid separate
  change H.edgeCount≤t/2 at w
  omega

#print axioms directed_budget
end Erdos556External.C13NineEdgePacking
