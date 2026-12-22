module
import all C8BipartiteNumbers
import Mathlib.Data.Finset.Powerset
import Mathlib.Algebra.BigOperators.Ring.Finset

/-! Christian Hissibini, private. Count triples of actual neighbours
using finite subsets on the two shores of a bipartite graph. -/
namespace Erdos556External.C8BipartiteTriples
open RamseyC9 C8BipartiteNumbers
open scoped Classical BigOperators
set_option autoImplicit false

noncomputable def neighbors {n : Nat} (G : Graph n) (S : Finset (Fin n)) (x : Fin n) :
    Finset (Fin n) := S.filter (G.Adj x)

noncomputable def common {n : Nat} (G : Graph n) (S T : Finset (Fin n)) :
    Finset (Fin n) := S.filter (fun x=>∀ y∈T,G.Adj x y)

theorem neighbors_count {n : Nat} (G : Graph n) (S : Finset (Fin n)) (x : Fin n) :
    (neighbors G S x).card=G.degreeIn S.toList x := by
  let p : Fin n → Bool := fun v=>decide (G.Adj x v)
  have card : (S.toList.filter p).toFinset=neighbors G S x := by
    rw [List.toFinset_filter]
    ext v
    simp [p,neighbors]
  rw [←card,List.toFinset_card_of_nodup (S.nodup_toList.filter p)]
  exact (List.countP_eq_length_filter (p:=p) (l:=S.toList)).symm

theorem degree_into {n : Nat} (G : Graph n) (S : Finset (Fin n)) (x : Fin n)
    (only : ∀ y,G.Adj x y → y∈S) :
    (neighbors G S x).card=G.degreeIn (List.finRange n) x := by
  have same : neighbors G S x=neighbors G Finset.univ x := by
    apply Finset.Subset.antisymm
    · intro y hit
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Finset.mem_filter.mp hit).2⟩
    intro y hit
    have edge := (Finset.mem_filter.mp hit).2
    exact Finset.mem_filter.mpr ⟨only y edge,edge⟩
  have labels : ((Finset.univ : Finset (Fin n)).toList).Perm (List.finRange n) := by
    apply (List.perm_ext_iff_of_nodup Finset.univ.nodup_toList (List.nodup_finRange n)).mpr
    simp
  rw [same,neighbors_count]
  exact labels.countP_eq _

theorem sum_as_list {T : Type} (S : Finset T) (f : T → Nat) :
    (S.toList.map f).sum=∑ x∈S,f x := by
  change (S.val.toList.map f).sum=(S.val.map f).sum
  rw [←Multiset.sum_coe]
  change (Multiset.map f (↑S.val.toList)).sum = _
  rw [Multiset.coe_toList]

theorem edge_payment {n : Nat} (G : Graph n) (L R : Finset (Fin n))
    (apart : Disjoint L R) (cover : L∪R=Finset.univ)
    (left : ∀ x∈L,∀ y∈L,¬G.Adj x y) (right : ∀ x∈R,∀ y∈R,¬G.Adj x y) :
    G.edgeCount=∑ y∈R,(neighbors G L y).card := by
  have labels : (R.toList++L.toList).Perm (List.finRange n) := by
    have distinct : (R.toList++L.toList).Nodup := List.nodup_append.mpr
      ⟨R.nodup_toList,L.nodup_toList,fun _ ry _ ly same=>Finset.disjoint_left.mp apart
        (Finset.mem_toList.mp ly) (Finset.mem_toList.mp (same ▸ ry))⟩
    apply (List.perm_ext_iff_of_nodup distinct (List.nodup_finRange n)).mpr
    intro x
    have all : x∈L∪R := cover.symm ▸ Finset.mem_univ _
    simpa only [List.mem_append,Finset.mem_toList,List.mem_finRange,iff_true,or_comm] using
      (Finset.mem_union.mp all)
  have budget := G.edgeCountIn_perm labels
  rw [Graph.edgeCountIn_finRange,G.edgeCountIn_append,
    CutEdgeBudget.independent_edges_zero G _ (fun x hx y hy=>right x (Finset.mem_toList.mp hx) y (Finset.mem_toList.mp hy)),
    CutEdgeBudget.independent_edges_zero G _ (fun x hx y hy=>left x (Finset.mem_toList.mp hx) y (Finset.mem_toList.mp hy)),
    Nat.zero_add,sum_as_list] at budget
  simpa only [neighbors_count] using budget.symm

private theorem double_count {n : Nat} (G : Graph n) (L R : Finset (Fin n)) :
    (∑ y∈R,Nat.choose (neighbors G L y).card 3) =
      ∑ T∈L.powersetCard 3,(common G R T).card := by
  classical
  have byRight (y : Fin n) :
      Nat.choose (neighbors G L y).card 3 =
        ∑ T∈L.powersetCard 3,if T⊆neighbors G L y then (1:Nat) else 0 := by
    have same : (L.powersetCard 3).filter (fun T=>T⊆neighbors G L y)=
        (neighbors G L y).powersetCard 3 := by
      ext T
      simp only [Finset.mem_filter,Finset.mem_powersetCard]
      exact ⟨fun h=>⟨h.2,h.1.2⟩,fun h=>⟨⟨h.1.trans (Finset.filter_subset _ _),h.2⟩,h.1⟩⟩
    rw [←Finset.sum_filter,←Finset.card_eq_sum_ones,same,Finset.card_powersetCard]
  have byTriple (T : Finset (Fin n)) (inside : T⊆L) :
      (∑ y∈R,if T⊆neighbors G L y then (1:Nat) else 0)=(common G R T).card := by
    have same : R.filter (fun y=>T⊆neighbors G L y)=common G R T := by
      ext y
      simp only [common,Finset.mem_filter]
      refine and_congr_right (fun _=>?_ )
      constructor
      · intro subset x mem
        exact (Finset.mem_filter.mp (subset mem)).2
      intro hits x mem
      exact Finset.mem_filter.mpr ⟨inside mem,hits x mem⟩
    rw [←Finset.sum_filter,←Finset.card_eq_sum_ones,same]
  calc
    _ = ∑ y∈R,∑ T∈L.powersetCard 3,if T⊆neighbors G L y then (1:Nat) else 0 :=
        Finset.sum_congr rfl (fun y _=>byRight y)
    _ = ∑ T∈L.powersetCard 3,∑ y∈R,if T⊆neighbors G L y then (1:Nat) else 0 :=
        Finset.sum_comm
    _ = _ := Finset.sum_congr rfl (fun T hit=>byTriple T (Finset.mem_powersetCard.mp hit).1)

theorem exists_common {n : Nat} (G : Graph n) (L R : Finset (Fin n))
    (small : n≤29) (payment : G.edgeCount=∑ y∈R,(neighbors G L y).card)
    (dense : target L.card R.card≤G.edgeCount) (possible : feasible L.card R.card)
    (need : wantsTriple L.card R.card) :
    ∃ T : Finset (Fin n), T⊆L ∧ T.card=3 ∧ 4≤(common G R T).card := by
  classical
  by_contra! absent
  let q := target L.card R.card/R.card
  let s := Nat.choose q 2
  have qCap : q≤29 := by
    have room : q≤L.card := Nat.div_le_of_le_mul (by simpa only [Nat.mul_comm L.card R.card] using possible.2.2)
    exact room.trans ((Finset.card_le_univ L).trans (by simpa using small))
  have byDegrees : R.card*Nat.choose q 3+G.edgeCount*s≤
      (∑ y∈R,Nat.choose (neighbors G L y).card 3)+R.card*(q*s) := by
    have summed := Finset.sum_le_sum (s:=R) (fun y _=>
      tangent qCap ((Finset.card_le_univ (neighbors G L y)).trans (by simpa using small)))
    simp only [Finset.sum_add_distrib,Finset.sum_const,Nat.nsmul_eq_mul,←Finset.sum_mul] at summed
    change R.card*Nat.choose q 3+(∑ y∈R,(neighbors G L y).card)*s ≤ _ at summed
    rw [←payment] at summed
    exact summed
  have cap : (∑ T∈L.powersetCard 3,(common G R T).card)≤((L.powersetCard 3).card)*3 := by
    simpa only [Finset.sum_const,Nat.nsmul_eq_mul] using
      Finset.sum_le_sum (s:=L.powersetCard 3) (g:=fun _=>3) (fun T hit=>
        Nat.le_of_lt_succ (absent T (Finset.mem_powersetCard.mp hit).1 (Finset.mem_powersetCard.mp hit).2))
  rw [Finset.card_powersetCard] at cap
  rw [double_count] at byDegrees
  have strict : 3*Nat.choose L.card 3+R.card*q*s <
      R.card*Nat.choose q 3+target L.card R.card*s := need
  have multiplier := Nat.mul_le_mul_right s dense
  rw [Nat.mul_comm (Nat.choose L.card 3) 3] at cap
  rw [Nat.mul_assoc] at strict
  omega

#print axioms edge_payment
#print axioms exists_common
end Erdos556External.C8BipartiteTriples
