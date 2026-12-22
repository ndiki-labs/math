module
import all C46TruncatedShore

namespace Erdos556External.C40SpliceRanking
open SimpleGraph RamseyC9 Finset ActualCoreComponents C46TruncatedShore
open EvenSeparatorInsertion (missed)
open scoped Classical BigOperators
set_option autoImplicit false

theorem degree_card {n : Nat} (G : Graph n) (A : Finset (Fin n)) (x : Fin n) :
    G.degreeIn A.toList x=(A.filter (G.Adj x)).card := by
  classical
  unfold Graph.degreeIn
  rw [List.countP_eq_length_filter,←List.toFinset_card_of_nodup (A.nodup_toList.filter _),
    List.toFinset_filter,toList_toFinset]
  simp only [decide_eq_true_eq]

theorem prepare {n r d budget : Nat} (G : Graph n) (A S : Finset (Fin n))
    (apart : Disjoint A S) (space : r≤S.card)
    (minimum : ∀ x∈A,d≤G.degreeIn (A∪S).toList x)
    (missing : (∑ v∈S,(missed G A v).card)≤budget) :
    ∃ T : Truncation A S r,
      (∀ x∈A,d-(S.card-r)≤G.degreeIn T.carrier.toList x) ∧
      (∀ i : Fin r,A.card-budget/(S.card-i.val)≤(A.filter (G.Adj (T.take i))).card) := by
  classical
  obtain ⟨sorted,onS,paid⟩ := SeparatorDeficitRank.rank S (fun v=>(missed G A v).card)
  let index (i : Fin r) : Fin S.card := ⟨S.card-1-i.val,by have h:=i.isLt;omega⟩
  let take : Fin r ↪ Fin n := ⟨fun i=>sorted (index i),fun i j same=>Fin.ext (by
    have reference := congrArg (fun x : Fin S.card=>x.val) (sorted.injective same)
    change S.card-1-i.val=S.card-1-j.val at reference
    have hi:=i.isLt
    have hj:=j.isLt
    omega)⟩
  let T : Truncation A S r := ⟨take,fun i=>onS (index i),apart⟩
  refine ⟨T,?_,?_⟩
  · intro v onA
    have low := minimum v onA
    let forgotten := S\T.picked
    have cardForgotten : forgotten.card=S.card-r := by
      unfold forgotten
      rw [card_sdiff,inter_eq_left.mpr T.picked_subset,T.picked_card]
    have decomposition : A∪S=T.carrier∪forgotten := by
      ext w
      constructor
      · intro member
        rcases mem_union.mp member with onA|onS
        · exact mem_union_left _ (mem_union_left _ onA)
        by_cases picked : w∈T.picked
        · exact mem_union_left _ (mem_union_right _ picked)
        exact mem_union_right _ (mem_sdiff.mpr ⟨onS,picked⟩)
      intro member
      rcases mem_union.mp member with old|new
      · rcases mem_union.mp old with first|second
        · exact mem_union_left _ first
        exact mem_union_right _ (T.picked_subset second)
      exact mem_union_right _ (mem_sdiff.mp new).1
    have filter := Finset.card_union_le ((T.carrier).filter (G.Adj v)) (forgotten.filter (G.Adj v))
    have cap := card_le_card (filter_subset (G.Adj v) forgotten)
    rw [decomposition,degree_card,Finset.filter_union] at low
    rw [←degree_card G T.carrier v] at filter
    omega
  · intro i
    have rank := paid (index i)
    have decr : (index i).val+1=S.card-i.val := by
      have hi:=i.isLt
      change S.card-1-i.val+1=S.card-i.val
      omega
    rw [decr] at rank
    have count : (missed G A (T.take i)).card≤budget/(S.card-i.val) := by
      have pos : 0<S.card-i.val := by have hi:=i.isLt;omega
      exact (Nat.le_div_iff_mul_le pos).mpr (by
        rw [Nat.mul_comm]
        exact rank.trans missing)
    have partition := Finset.card_filter_add_card_filter_not (s:=A) (G.Adj (T.take i))
    change (A.filter (G.Adj (T.take i))).card+(missed G A (T.take i)).card=A.card at partition
    omega

#print axioms prepare
end Erdos556External.C40SpliceRanking
