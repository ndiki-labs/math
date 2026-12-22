module
import all C24SpliceClose
import all EvenSeparatorDeficit
import all Erdos556External.CutEdgeBudget
import all Erdos556External.Even47GraphCaps

namespace Erdos556External.TeamC24SplicedPaid
open RamseyC9 Finset ActualCoreComponents Even47Numerics C46TruncatedShore C32SpliceFans
open scoped Classical BigOperators
set_option autoImplicit false

def Numeric (q r k t d budget : Nat) : Prop :=
  C24SplicedCycle.Shape q r k ∧ 2*k ≤ r ∧ r ≤ t ∧ 24 ≤ 2*(d-(t-r)) ∧
    ∀ i : Fin r,24 ≤ max (d-(t-r)) (q-1+i.val)+(q-budget/(t-i.val))

instance (q r k t d budget : Nat) : Decidable (Numeric q r k t d budget) := by
  unfold Numeric
  infer_instance

private theorem union_perm {n : Nat} (A S : List (Fin n)) (once : (A++S).Nodup) :
    (A.toFinset∪S.toFinset).toList.Perm (A++S) := by
  apply (List.perm_ext_iff_of_nodup (Finset.nodup_toList _) once).mpr
  intro x
  simp

theorem bound {n : Nat} (G : Graph n) (A S B : List (Fin n))
    (once : (A++S++B).Nodup) (noCross : ∀ x∈A,∀ y∈B,¬G.Adj x y)
    {d r k budget capB rawCap goal : Nat}
    (degree : ∀ x∈A,d ≤ G.degreeIn (A++S++B) x)
    (verified : Numeric A.length r k S.length d budget)
    (right : G.edgeCountIn (S++B)≤capB) (raw : G.edgeCountIn B≤rawCap)
    (price : capB+pairs (A++S).length-pairs S.length-(budget+1)≤goal)
    (sparse : pairs (A++S).length+rawCap+(S.length-r)*B.length+allowance k r B.length≤goal)
    (avoid : ¬ExteriorBlockReduction.ContainsExact G 24) : G.edgeCountIn (A++S++B)≤goal := by
  classical
  by_contra! above
  have below : EvenSeparatorDeficit.deficit G A S≤budget := by
    by_contra! excessive
    exact (not_lt_of_ge ((EvenSeparatorDeficit.bound G A S B once noCross right excessive).trans price)) above
  obtain ⟨onceSides,onceB,sideB⟩ := List.nodup_append.mp once
  obtain ⟨onceA,onceS,sideS⟩ := List.nodup_append.mp onceSides
  let U := A.toFinset
  let V := S.toFinset
  let W := B.toFinset
  have sizeU : U.card=A.length := List.toFinset_card_of_nodup onceA
  have sizeV : V.card=S.length := List.toFinset_card_of_nodup onceS
  have sizeW : W.card=B.length := List.toFinset_card_of_nodup onceB
  have apart : Disjoint U V := Finset.disjoint_left.mpr (fun x hx hy=>
    sideS x (List.mem_toFinset.mp hx) x (List.mem_toFinset.mp hy) rfl)
  have outside : Disjoint (U∪V) W := by
    apply Finset.disjoint_left.mpr
    intro x hx hy
    apply sideB x _ x (List.mem_toFinset.mp hy) rfl
    rcases mem_union.mp hx with hi|hj
    · exact List.mem_append_left _ (List.mem_toFinset.mp hi)
    exact List.mem_append_right _ (List.mem_toFinset.mp hj)
  have low (x : Fin n) (hx : x∈U) : d≤G.degreeIn (U∪V).toList x := by
    have inA : x∈A := List.mem_toFinset.mp hx
    have enough := degree x inA
    rw [G.degreeIn_append,CutEdgeBudget.degree_zero G B x (noCross x inA),Nat.add_zero] at enough
    have agree : G.degreeIn (U∪V).toList x=G.degreeIn (A++S) x :=
      (union_perm A S onceSides).countP_eq _
    rwa [agree]
  have missed : (∑ v∈V,(EvenSeparatorInsertion.missed G U v).card)≤budget := by
    change (EdgeDeficitBudget.missing G).edgeCountIn A+(∑ v∈V,(EvenSeparatorInsertion.missed G U v).card)≤budget at below
    omega
  obtain ⟨shape,room,space,big,ranked⟩ := verified
  obtain ⟨T,onA,onT⟩ := C40SpliceRanking.prepare (r:=r) (d:=d) G U V apart
    (by simpa only [sizeV] using space) low missed
  let unused := V\T.picked
  have unusedCard : unused.card=S.length-r := by
    unfold unused
    rw [card_sdiff,inter_eq_left.mpr T.picked_subset,T.picked_card,sizeV]
  have row (x : Fin n) : G.degreeIn S x≤(T.picked.filter (G.Adj x)).card+(S.length-r) := by
    have valid : V.toList.Perm S := (List.perm_ext_iff_of_nodup V.nodup_toList onceS).mpr (by simp [V])
    have agree : G.degreeIn S x=G.degreeIn V.toList x := (valid.countP_eq _).symm
    rw [agree,C40SpliceRanking.degree_card]
    have split : V.filter (G.Adj x)⊆T.picked.filter (G.Adj x)∪unused.filter (G.Adj x) := by
      intro y selected
      obtain ⟨side,adj⟩ := mem_filter.mp selected
      by_cases onT : y∈T.picked
      · exact mem_union_left _ (mem_filter.mpr ⟨onT,adj⟩)
      exact mem_union_right _ (mem_filter.mpr ⟨mem_sdiff.mpr ⟨side,onT⟩,adj⟩)
    exact (card_le_card split).trans ((card_union_le _ _).trans
      (Nat.add_le_add_left ((card_le_card (filter_subset _ _)).trans_eq unusedCard) _))
  have pay := Finset.sum_le_sum (s:=W) (fun x _=>row x)
  rw [Finset.sum_add_distrib,Finset.sum_const,Nat.nsmul_eq_mul,sizeW] at pay
  have partition := G.edgeCountIn_append (A++S) B
  rw [CutEdgeBudget.cross_symmetric] at partition
  have sameSum : (B.map (G.degreeIn (A++S))).sum=(B.map (G.degreeIn S)).sum := by
    congr 1
    apply List.map_congr_left
    intro x onB
    have noA : ∀ y∈A,¬G.Adj x y := fun y hy hit=>noCross y hy x onB (G.symmetric hit)
    rw [G.degreeIn_append,CutEdgeBudget.degree_zero G A x noA,Nat.zero_add]
  rw [sameSum,←List.sum_toFinset (G.degreeIn S) onceB] at partition
  have pairCap : G.edgeCountIn (A++S)≤pairs (A++S).length := by
    have exactCount := EdgeDeficitBudget.edges_partition G (A++S) onceSides
    rw [Even47GraphCaps.pairs_eq_choose]
    omega
  have many : allowance k T.picked.card W.card < ∑ x∈W,(T.picked.filter (G.Adj x)).card := by
    rw [T.picked_card,sizeW]
    rw [Nat.mul_comm B.length] at pay
    change (∑ x∈W,G.degreeIn S x)≤(∑ x∈W,(T.picked.filter (G.Adj x)).card)+(S.length-r)*B.length at pay
    change G.edgeCountIn (A++S++B)=G.edgeCountIn (A++S)+G.edgeCountIn B+(∑ x∈W,G.degreeIn S x) at partition
    omega
  obtain ⟨F⟩ := C32SpliceFans.recruit G T.picked W (C24SplicedCycle.insert_count shape) many
  apply avoid
  refine C24SpliceClose.cycle (t:=S.length) (budget:=budget) G T F outside (by rwa [sizeU]) room ?_ ?_ big ?_
  · simpa only [sizeV] using onA
  · simpa only [sizeV] using onT
  simpa only [sizeU] using ranked

#print axioms bound
end Erdos556External.TeamC24SplicedPaid
