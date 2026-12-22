module
import all EvenSeparatorCycles
import all C51DeficitHamiltonRim

/-! The usual ranked insertion argument uses Hamilton closure to obtain
the initial rim when minimum degree alone does not give Ore's criterion. -/
namespace Erdos556External.C51RankedDeficitCycles

open RamseyC9 Finset EvenSeparatorInsertion
open scoped BigOperators Classical
set_option autoImplicit false

private theorem degree_card {n : Nat} (G : Graph n) (A : Finset (Fin n)) (x : Fin n) :
    G.degreeIn A.toList x=(A.filter (fun y=>G.Adj x y)).card := by
  classical
  unfold Graph.degreeIn
  rw [List.countP_eq_length_filter]
  rw [←List.toFinset_card_of_nodup (A.nodup_toList.filter _),List.toFinset_filter,
    Finset.toList_toFinset]
  simp only [decide_eq_true_eq]

private theorem anchors {n : Nat} (G : Graph n) (A : Finset (Fin n)) {delta : Nat}
    (positive : 1≤A.card) (minimum : ∀ x∈A,delta≤G.degreeIn A.toList x)
    (v : Fin n) (enough : (missed G A v).card<delta) :
    ∃ x∈A,∃ y∈A,G.Adj v x ∧ G.Adj v y ∧ G.Adj x y := by
  classical
  have someContact : ∃ x∈A,G.Adj v x := by
    by_contra! no
    have all : missed G A v=A := by
      ext u
      rw [missed_iff]
      exact ⟨And.left, fun h=>⟨h,no u h⟩⟩
    rw [all] at enough
    obtain ⟨x,inA⟩ := card_pos.mp (by omega : 0<A.card)
    have both := minimum x inA
    rw [degree_card] at both
    have cap := card_le_card (filter_subset (fun y=>G.Adj x y) A)
    omega
  obtain ⟨x,inA,vx⟩ := someContact
  refine ⟨x,inA,?_⟩
  by_contra! none
  have paid : A.filter (fun y=>G.Adj x y) ⊆ missed G A v := by
    intro y hy
    obtain ⟨hy,xy⟩ := mem_filter.mp hy
    exact missed_iff.mpr ⟨hy,fun vy=>none y hy vx vy xy⟩
  have low := card_le_card paid
  have high := minimum x inA
  rw [degree_card] at high
  omega

private theorem first_cycle {n : Nat} (G : Graph n) (A : Finset (Fin n)) {delta : Nat}
    (size : 3≤A.card) (minimum : ∀ x∈A,delta≤G.degreeIn A.toList x)
    (hamilton : A.card+1≤2*delta ∨
      (1≤delta ∧ ∀ r,delta≤r → 2*r≤A.card →
        2*(EdgeDeficitBudget.missing G).edgeCountIn A.toList < (A.card-1-r)*r)) (v : Fin n) (outside : v∉A)
    (enough : (missed G A v).card<delta) : Nonempty (RimIn G (insert v A) (A.card+1)) := by
  obtain ⟨x,hx,y,hy,vx,vy,xy⟩ := anchors G A (by omega) minimum v enough
  have rim : ∃ R : RimIn G A A.card,∃ i : Fin A.card,
      R.vertices i=y ∧ R.vertices (cycleStep i 1)=x := by
    rcases hamilton with dirac | ⟨positive,limit⟩
    · exact EvenSeparatorHamiltonian.through_edge G A size
        (EvenSeparatorHamiltonian.minimum_ore G A dirac minimum) x y hx hy xy
    · exact C51DeficitHamiltonRim.through_edge G A size positive minimum limit x y hx hy xy
  obtain ⟨R,i,whereY,whereX⟩ := rim
  have before : cycleStep (cycleStep i 1) (A.card-1)=i := by
    rw [cycleStep_add,show 1+(A.card-1)=A.card by omega,cycleStep_period]
  exact insert_at G A R (by omega) v outside (cycleStep i 1)
    (whereX.symm ▸ vx) (before.symm ▸ (whereY.symm ▸ vy))

theorem by_rank {n k : Nat} (G : Graph n) (A S : Finset (Fin n)) {delta budget : Nat}
    (size : 3≤A.card) (disjoint : Disjoint A S) (enough : k+1≤S.card)
    (minimum : ∀ x∈A,delta≤G.degreeIn A.toList x) (hamilton : A.card+1≤2*delta ∨
      (1≤delta ∧ ∀ r,delta≤r → 2*r≤A.card →
        2*(EdgeDeficitBudget.missing G).edgeCountIn A.toList < (A.card-1-r)*r))
    (ledger : (∑ v∈S,(missed G A v).card)≤budget)
    (first : budget<(S.card-(k+1)+1)*delta)
    (remaining : ∀ j,1≤j → j<k+1 →
      2*(budget/(S.card-(k+1)+j+1))+j<A.card) :
    ExteriorBlockReduction.ContainsExact G (A.card+(k+1)) := by
  classical
  let q := S.card-(k+1)
  obtain ⟨f,onS,charge⟩ := SeparatorDeficitRank.rank S (fun v=>(missed G A v).card)
  let tail : Fin (k+1)↪Fin S.card :=
    ⟨fun i=>⟨q+i.val,by have := i.isLt;dsimp [q];omega⟩,
     fun i j eq=>Fin.ext (by have h := congrArg Fin.val eq;change q+i.val=q+j.val at h;omega)⟩
  let anchor := f (tail 0)
  have outside (i : Fin (k+1)) : f (tail i)∉A :=
    fun h=>disjoint_left.mp disjoint h (onS (tail i))
  have weight (i : Fin (k+1)) :
      (q+i.val+1)*(missed G A (f (tail i))).card≤budget :=
    (charge (tail i)).trans ledger
  have atFirst : (missed G A anchor).card<delta := by
    by_contra! fail
    have cap := Nat.mul_le_mul_left (q+1) fail
    have firstWeight := weight 0
    change (q+0+1)*(missed G A anchor).card≤budget at firstWeight
    change budget<(q+1)*delta at first
    exact (Nat.not_le_of_lt first) (cap.trans (by simpa only [Nat.add_zero] using firstWeight))
  obtain ⟨R⟩ := first_cycle G A size minimum hamilton anchor (outside 0) atFirst
  let A' := insert anchor A
  have cardinal : A'.card=A.card+1 := card_insert_of_notMem (outside 0)
  let B : Fin k↪Fin n :=
    ⟨fun i=>f (tail i.succ),fun a b eq=>Fin.succ_inj.mp (tail.injective (f.injective eq))⟩
  have separate (i : Fin k) : B i∉A' := by
    intro h
    rcases mem_insert.mp h with same|h
    · exact Fin.succ_ne_zero i (tail.injective (f.injective same))
    exact outside i.succ h
  have budgetReady (i : Fin k) : 2*(missed G A' (B i)).card+i.val<A'.card := by
    have valid := i.isLt
    have paid := weight i.succ
    have nz : 0<q+(i.val+1)+1 := by omega
    have divided : (missed G A (B i)).card≤budget/(q+(i.val+1)+1) := by
      apply (Nat.le_div_iff_mul_le nz).mpr
      rw [Nat.mul_comm]
      exact paid
    have ready := remaining (i.val+1) (by omega) (by omega)
    have room := missed_union_le G A {anchor} (B i)
    rw [card_singleton,show A∪{anchor}=A' by ext z;simp [A',or_comm]] at room
    rw [cardinal]
    change 2*(budget/(q+(i.val+1)+1))+(i.val+1)<A.card at ready
    omega
  have R' : RimIn G A' A'.card := cardinal.symm ▸ R
  obtain ⟨Q⟩ := EvenOrderedSeparator.insert_ranked G A' R'
    (by rw [cardinal];omega) B separate budgetReady
  have cycle := Q.exact
  rwa [cardinal,Nat.add_assoc,show 1+k=k+1 by omega] at cycle

#print axioms by_rank
end Erdos556External.C51RankedDeficitCycles
