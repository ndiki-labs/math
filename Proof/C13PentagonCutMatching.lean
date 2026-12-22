module
import all C13FullPentagonCuts
import all C12AnchorCutBudget
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-! Christian Hissibini, private. Full cuts among a family of actually
disjoint pentagons have maximum degree one, by the exact C13 splice. -/
namespace Erdos556External.C13PentagonCutMatching

open RamseyC12 C12RimSplice C12RostaFrame C12RostaRed C13ShortestOddRim C13RimExterior
open C12ShortCircumference (relation)
open C13FullPentagonCuts
open scoped BigOperators
set_option autoImplicit false
set_option maxRecDepth 16384

def count {n : Nat} {G : Graph n} (R S : Rim G 5) : Nat :=
  ∑ i,(touches R (S.vertices i)).card

private theorem as_sum {n : Nat} {G : Graph n} (R : Rim G 5) (x : Fin n) :
    (touches R x).card=∑ i : Fin 5,if G.adj (R.vertices i) x=true then 1 else 0 := by
  classical
  have contents : touches R x=Finset.univ.filter (fun i=>G.adj (R.vertices i) x=true) := by
    ext i
    rw [touches_iff,Finset.mem_filter]
    simp [relation]
  rw [contents,Finset.card_eq_sum_ones,Finset.sum_filter]

theorem symmetric {n : Nat} {G : Graph n} (R S : Rim G 5) : count R S=count S R := by
  unfold count
  simp_rw [as_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun i _=>Finset.sum_congr rfl (fun j _=>?_))
  rw [G.symm (R.vertices i) (S.vertices j)]

theorem align {n : Nat} (G : Graph n) (R S : Rim G 5) (shorter : MissingShorterOdd G 5)
    (apart : Disjoint (Set.range R.vertices) (Set.range S.vertices)) (full : count R S=10) :
    ∃ A : Aligned R,Set.range A.vertices=Set.range S.vertices := by
  classical
  obtain ⟨E,_⟩ := exists_exterior G R (by decide) shorter
  have outsideS (i : Fin 5) : outside R (S.vertices i) := by
    intro j eq
    exact Set.disjoint_left.mp apart ⟨j,eq⟩ ⟨i,rfl⟩
  choose f equals using (fun i=>E.exhaustive (S.vertices i) (outsideS i))
  have once : Function.Injective f := by
    intro i j eq
    apply S.vertices.injective
    exact (equals i).symm.trans ((congrArg E.label eq).trans (equals j))
  let T : Rim E.graph 5 := ⟨⟨f,once⟩,fun i j next=>by
    change G.adj (E.label (f i)) (E.label (f j))=true
    rw [equals,equals]
    exact S.follows i j next⟩
  let size (i : Fin 5) := (touches R (S.vertices i)).card
  have atMost (i : Fin 5) : size i≤2 :=
    at_most_two_contacts G R (by decide) (by decide) shorter _ (outsideS i)
  have all (i : Fin 5) : size i=2 := by
    have limit := atMost i
    have split := Finset.sum_erase_add (s:=Finset.univ) size (Finset.mem_univ i)
    have other := Finset.sum_le_sum (s:=Finset.univ.erase i) (fun j _=>atMost j)
    simp only [Finset.sum_const,Nat.nsmul_eq_mul,Finset.card_erase_of_mem (Finset.mem_univ i),
      Finset.card_univ,Fintype.card_fin] at other
    change (∑ j : Fin 5,size j)=10 at full
    omega
  have filled (i : Fin 5) : (touches R (E.label (T.vertices i))).card=2 := by
    change (touches R (E.label (f i))).card=2
    rw [equals]
    exact all i
  obtain ⟨A,image⟩ := C13FullPentagonCuts.recruit G R E T shorter filled
  refine ⟨A,image.trans ?_⟩
  ext x
  constructor
  · rintro ⟨i,rfl⟩
    exact ⟨i,(equals i).symm⟩
  rintro ⟨i,rfl⟩
  exact ⟨i,equals i⟩

theorem unique_mate {n t : Nat} (G : Graph n) (family : Fin t→Rim G 5)
    (shorter : MissingShorterOdd G 5) (avoid : ¬G.ContainsCycle 13)
    (separate : ∀ {i j},i≠j → Disjoint (Set.range (family i).vertices) (Set.range (family j).vertices))
    {i j k : Fin t} (ij : i≠j) (ik : i≠k)
    (fullJ : count (family i) (family j)=10) (fullK : count (family i) (family k)=10) :
    j=k := by
  by_contra different
  obtain ⟨A,ha⟩ := align G (family i) (family j) shorter (separate ij) fullJ
  obtain ⟨B,hb⟩ := align G (family i) (family k) shorter (separate ik) fullK
  exact avoid (two_full_cuts G (family i) A B (by rw [ha,hb];exact separate different))

def fullGraph {n t : Nat} {G : Graph n} (family : Fin t→Rim G 5) : Graph t where
  adj i j := decide (i≠j ∧ count (family i) (family j)=10)
  loopless i := by simp
  symm i j := by
    rw [symmetric (family i) (family j)]
    by_cases same : i=j
    · subst j
      rfl
    simp [same,Ne.symm same]

theorem full_cut_bound {n t : Nat} (G : Graph n) (family : Fin t→Rim G 5)
    (shorter : MissingShorterOdd G 5) (avoid : ¬G.ContainsCycle 13)
    (separate : ∀ {i j},i≠j → Disjoint (Set.range (family i).vertices) (Set.range (family j).vertices)) :
    (fullGraph family).edgeCount≤t/2 := by
  let H := fullGraph family
  have single (i : Fin t) : H.degree i≤1 := by
    let S := Finset.univ.filter (fun j=>H.adj i j=true)
    have count : S.card=H.degree i := C12AnchorCutBudget.whole H i
    by_contra! many
    obtain ⟨j,hj,k,hk,apart⟩ := Finset.one_lt_card.mp (by omega : 1<S.card)
    have ij : i≠j ∧ C13PentagonCutMatching.count (family i) (family j)=10 :=
      of_decide_eq_true (Finset.mem_filter.mp hj).2
    have ik : i≠k ∧ C13PentagonCutMatching.count (family i) (family k)=10 :=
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

#print axioms full_cut_bound

theorem count_at_most_ten {n : Nat} (G : Graph n) (R S : Rim G 5) (shorter : MissingShorterOdd G 5)
    (apart : Disjoint (Set.range R.vertices) (Set.range S.vertices)) : count R S≤10 := by
  have atRow (i : Fin 5) : (touches R (S.vertices i)).card≤2 := by
    apply at_most_two_contacts G R (by decide) (by decide) shorter
    intro j same
    exact Set.disjoint_left.mp apart ⟨j,same⟩ ⟨i,rfl⟩
  have total := Finset.sum_le_sum (s:=Finset.univ) (fun i _=>atRow i)
  simpa [count] using total

theorem directed_budget {n t : Nat} (G : Graph n) (family : Fin t→Rim G 5)
    (shorter : MissingShorterOdd G 5) (avoid : ¬G.ContainsCycle 13)
    (separate : ∀ {i j},i≠j → Disjoint (Set.range (family i).vertices) (Set.range (family j).vertices)) :
    (∑ i : Fin t,∑ j∈Finset.univ.erase i,count (family i) (family j))≤
      9*(t*(t-1))+2*(t/2) := by
  classical
  let H := fullGraph family
  let one (i j : Fin t) : Nat := if H.adj i j=true then 1 else 0
  have atRow (i : Fin t) :
      (∑ j∈Finset.univ.erase i,count (family i) (family j))≤9*(t-1)+H.degree i := by
    have cap (j : Fin t) (hj : j∈Finset.univ.erase i) :
        count (family i) (family j)≤9+one i j := by
      have apart : i≠j := (Finset.mem_erase.mp hj).1.symm
      have fits := count_at_most_ten G (family i) (family j) shorter (separate apart)
      unfold one
      split
      · omega
      rename_i no
      have eq : count (family i) (family j)≠10 := fun ten=>no (decide_eq_true ⟨apart,ten⟩)
      omega
    have pay := Finset.sum_le_sum (s:=Finset.univ.erase i) cap
    rw [Finset.sum_add_distrib,Finset.sum_const,Nat.nsmul_eq_mul,
      Finset.card_erase_of_mem (Finset.mem_univ i),Finset.card_univ,Fintype.card_fin,Nat.mul_comm] at pay
    have split := Finset.sum_erase_add (s:=Finset.univ) (one i) (Finset.mem_univ i)
    have loop : one i i=0 := by simp [one,H.loopless]
    rw [loop,Nat.add_zero] at split
    have deg : H.degree i=∑ j,one i j := by
      rw [←C12AnchorCutBudget.whole H i]
      unfold C12AnchorCutBudget.hits
      rw [Finset.card_eq_sum_ones,Finset.sum_filter]
    rw [split,←deg] at pay
    exact pay
  have total := Finset.sum_le_sum (s:=Finset.univ) (fun i _=>atRow i)
  rw [Finset.sum_add_distrib,Finset.sum_const,Nat.nsmul_eq_mul,Finset.card_univ,Fintype.card_fin] at total
  have ledger := H.degree_sum (List.finRange t)
  rw [H.edgeCountIn_finRange] at ledger
  change ((List.finRange t).map H.degree).sum=2*H.edgeCount at ledger
  have list : (∑ i,H.degree i)=((List.finRange t).map H.degree).sum := by
    rw [←List.toFinset_finRange,List.sum_toFinset _ (List.nodup_finRange _)]
  rw [list,ledger] at total
  have rewrite : t*(9*(t-1))=9*(t*(t-1)) := by rw [←Nat.mul_assoc,Nat.mul_comm t 9,Nat.mul_assoc]
  rw [rewrite] at total
  exact total.trans (Nat.add_le_add_left (Nat.mul_le_mul_left 2
    (full_cut_bound G family shorter avoid separate)) _)

#print axioms directed_budget

set_option pp.fullNames true in
#check @unique_mate
#print axioms align
#print axioms unique_mate

end Erdos556External.C13PentagonCutMatching
