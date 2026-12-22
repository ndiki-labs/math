module
import all EvenSeparatorDeficit
import all Erdos556External.DiracActualCycle
import all Erdos556External.ActualCoreComponents

/-! Trim the separator while retaining a Dirac subgraph of the required order. -/
namespace Erdos556External.C48DiracTruncation

open RamseyC9 Finset EvenSeparatorInsertion
open scoped BigOperators
set_option autoImplicit false

private theorem degree_missing {n : Nat} (G : Graph n) (A : List (Fin n)) (once : A.Nodup)
    (x : Fin n) : G.degreeIn A x+(missed G A.toFinset x).card=A.length := by
  classical
  change A.countP (fun y=>decide (G.Adj x y))+(missed G A.toFinset x).card=A.length
  rw [←once.card_eq_countP (P:=fun y=>G.Adj x y)]
  have covers : A.toFinset.filter (fun y=>G.Adj x y) ∪ missed G A.toFinset x=A.toFinset := by
    ext y
    simp only [mem_union,mem_filter,missed_iff]
    tauto
  have apart : Disjoint (A.toFinset.filter (fun y=>G.Adj x y)) (missed G A.toFinset x) := by
    rw [disjoint_left]
    intro y edge missing
    exact (missed_iff.mp missing).2 ((mem_filter.mp edge).2)
  rw [←card_union_of_disjoint apart,covers,List.toFinset_card_of_nodup once]

theorem cycle {n : Nat} (G : Graph n) (A S : List (Fin n)) (once : (A++S).Nodup)
    {d r half : Nat} (space : r≤S.length) (halfOrder : A.length+r=2*half)
    (three : 3≤2*half) (shore : half≤A.length) (enough : half+(S.length-r)≤d)
    (minimum : ∀ x∈A,d≤G.degreeIn (A++S) x)
    (cross : (∑ v∈S.toFinset,(missed G A.toFinset v).card)<(S.length-r+1)*(A.length+1-half)) :
    ExteriorBlockReduction.ContainsExact G (A.length+r) := by
  classical
  obtain ⟨onceA,onceS,apart⟩ := List.nodup_append.mp once
  let good := S.toFinset.filter (fun v=>(missed G A.toFinset v).card≤A.length-half)
  let bad := S.toFinset \ good
  have goodS : good⊆S.toFinset := filter_subset _ _
  have sizeS : S.toFinset.card=S.length := List.toFinset_card_of_nodup onceS
  have sizeBad : bad.card=S.length-good.card := by
    dsimp only [bad]
    rw [card_sdiff,inter_eq_left.mpr goodS,sizeS]
  have badCost (v : Fin n) (hv : v∈bad) : A.length+1-half≤(missed G A.toFinset v).card := by
    obtain ⟨hvS,hvGood⟩ := mem_sdiff.mp hv
    have missedEnough : ¬(missed G A.toFinset v).card≤A.length-half :=
      fun h=>hvGood (mem_filter.mpr ⟨hvS,h⟩)
    omega
  have bill : bad.card*(A.length+1-half)≤∑ v∈S.toFinset,(missed G A.toFinset v).card := by
    calc
      _ = ∑ _v∈bad,(A.length+1-half) := (sum_const_nat (fun _ _=>rfl)).symm
      _ ≤ ∑ v∈bad,(missed G A.toFinset v).card := sum_le_sum badCost
      _ ≤ _ := sum_le_sum_of_subset sdiff_subset
  have enoughGood : r≤good.card := by
    by_contra! few
    have manyBad : S.length-r+1≤bad.card := by omega
    exact Nat.not_lt_of_ge ((Nat.mul_le_mul_right _ manyBad).trans bill) cross
  obtain ⟨T,onGood,sizeT⟩ := exists_subset_card_eq enoughGood
  have onS := onGood.trans goodS
  let dropped := S.toFinset \ T
  have sizeDropped : dropped.card=S.length-r := by
    dsimp only [dropped]
    rw [card_sdiff,inter_eq_left.mpr onS,sizeS,sizeT]
  have noOverlap : Disjoint dropped T := by
    rw [disjoint_left]
    exact fun _ h bad=> (mem_sdiff.mp h).2 bad
  have parts : (dropped.toList++T.toList).Perm S := by
    apply (List.perm_ext_iff_of_nodup ?_ onceS).mpr
    · intro x
      rw [List.mem_append,mem_toList,mem_toList,←mem_union,sdiff_union_of_subset onS,List.mem_toFinset]
    exact List.nodup_append.mpr ⟨dropped.nodup_toList,T.nodup_toList,fun x hx y hy hxy=>
      disjoint_left.mp noOverlap (mem_toList.mp hx) (hxy.symm ▸ mem_toList.mp hy)⟩
  let family := A++T.toList
  have onceFamily : family.Nodup := List.nodup_append.mpr
    ⟨onceA,T.nodup_toList,fun x hx y hy equal=>apart x hx y (List.mem_toFinset.mp (onS (mem_toList.mp hy))) equal⟩
  have sizeFamily : family.length=2*half := by
    simp only [family,List.length_append,length_toList,sizeT,halfOrder]
  have enoughFamily (x : Fin n) (hx : x∈family) : half≤G.degreeIn family x := by
    rcases List.mem_append.mp hx with inA|inT
    · have low := minimum x inA
      have same : G.degreeIn (dropped.toList++T.toList) x=G.degreeIn S x := parts.countP_eq _
      have loss : G.degreeIn dropped.toList x≤S.length-r := by
        rw [←sizeDropped,←length_toList]
        exact List.countP_le_length
      rw [G.degreeIn_append] at same low
      rw [show family=A++T.toList by rfl,G.degreeIn_append]
      omega
    have goodX := (mem_filter.mp (onGood (mem_toList.mp inT))).2
    have mass := degree_missing G A onceA x
    rw [show family=A++T.toList by rfl,G.degreeIn_append]
    omega
  let J : SimpleGraph {v : Fin n // v∈family} :=
    (InitialCoreConnectivity.actualGraph G).induce {x | x∈family}
  have count := (ActualCoreComponents.family_order family onceFamily).trans sizeFamily
  have dense (x : {v : Fin n // v∈family}) : Fintype.card {v : Fin n // v∈family}≤
      2*TwoPathExtension.degree J.Adj x := by
    have reference := ActualCoreComponents.family_degree G family onceFamily x
    have own : TwoPathExtension.degree J.Adj x=G.degreeIn family x.val := by
      refine Eq.trans ?_ reference
      exact Fintype.card_congr (Equiv.refl _)
    rw [count,own]
    exact Nat.mul_le_mul_left 2 (enoughFamily _ x.property)
  obtain ⟨rim,distinct,links⟩ := DiracActualCycle.hamiltonian (V:={v : Fin n // v∈family}) J (by rwa [count]) dense
  let e := Fintype.equivFin {v : Fin n // v∈family}
  have exactCycle : ExteriorBlockReduction.ContainsExact G (Fintype.card {v : Fin n // v∈family}) :=
    ⟨fun i=>(e.symm (rim i)).val,fun i j same=>distinct (e.symm.injective (Subtype.ext same)), by
      intro i
      simpa only [Erdos556External.ActualOddBase.labelled,J,e,SimpleGraph.induce_adj,
        InitialCoreConnectivity.actualGraph,Erdos556.next,cycleStep,Nat.add_comm] using links i⟩
  rwa [count,←halfOrder] at exactCycle

#print axioms cycle

end Erdos556External.C48DiracTruncation
