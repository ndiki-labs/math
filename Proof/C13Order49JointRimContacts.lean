module
import all C13Order49JointShoreRoutes
import all C13WideSuffixBudget

/-! The distinct-anchor obstruction gives a joint incidence cap and
a reserve of vertices with no retained-shore neighbour on each rim. -/
namespace Erdos556External.C13Order49JointRimContacts

open RamseyC12 C12RostaFrame C12RostaRed C13ShortestOddRim C13RimExterior
open C12ShortCircumference (relation)
open RamseyC9 (cycleStep)
open C13Order49JointShoreRoutes (Same)
open C13OddRimOppositeContacts (Opposite)
open scoped Classical BigOperators
set_option autoImplicit false
set_option maxRecDepth 32768
set_option maxHeartbeats 0

private theorem odd_arc : ∀ k : Fin 10,5≤k.val→k.val%2=1 →
    ∀ a b : Fin k.val,a≠b→∃ g : Fin k.val,g.val%2=1 ∧
      (cycleStep a g.val=b ∨ cycleStep b g.val=a) := by decide +kernel

private theorem anchors_equal {n k m : Nat} {G : Graph n} {r : Rim G k}
    (E : Exterior G r) (label : Fin m ↪ Fin (n-k)) (U : Finset (Fin m))
    (odd : k%2=1) (large : 5≤k) (small : k≤9) (avoid : ¬G.ContainsCycle 13)
    (paths : Same (relation (E.graph.induced label label.injective)) U)
    {x y : Fin m} (hx : x∈U) (hy : y∈U) (ne : x≠y) {a b : Fin k}
    (near : a∈touches r (E.label (label x))) (far : b∈touches r (E.label (label y))) : a=b := by
  by_contra different
  obtain ⟨g,parity,turn⟩ := odd_arc ⟨k,by omega⟩ large odd a b different
  have cap : g.val<k := g.isLt
  obtain ⟨P⟩ := paths x hx y hy ne (11-g.val) (by omega) (by omega) (by omega)
  let Q : (relation E.graph).SimplePath (11-g.val) (label x) (label y) :=
    RamseyC9.Graph.SimplePath.liftInduced label label.injective P
  have len : g.val+1+(11-g.val)+1=13 := by omega
  rcases turn with forwards|backwards
  · exact avoid (len ▸ C13ExteriorRimSplice.along_exterior G r E cap a Q.reverse
      (forwards.symm ▸ far) near)
  exact avoid (len ▸ C13ExteriorRimSplice.along_exterior G r E cap b Q (backwards.symm ▸ near) far)

private theorem same_anchor {n k m : Nat} {G : Graph n} {r : Rim G k}
    (E : Exterior G r) (label : Fin m ↪ Fin (n-k)) (U : Finset (Fin m))
    (odd : k%2=1) (large : 5≤k) (small : k≤9) (avoid : ¬G.ContainsCycle 13)
    (paths : Same (relation (E.graph.induced label label.injective)) U) :
    (∃ a : Fin k,∀ x∈U,touches r (E.label (label x))⊆{a}) ∨
    (∃ z∈U,∀ x∈U,x≠z→touches r (E.label (label x))=∅) := by
  classical
  by_cases someRow : ∃ x∈U,(touches r (E.label (label x))).Nonempty
  · obtain ⟨x,hx,a,ha⟩ := someRow
    by_cases second : ∃ y∈U, y≠x ∧ (touches r (E.label (label y))).Nonempty
    · obtain ⟨y,hy,yx,b,hb⟩ := second
      have same := anchors_equal E label U odd large small avoid paths hx hy yx.symm ha hb
      left
      refine ⟨a,?_⟩
      intro v hv j hj
      apply Finset.mem_singleton.mpr
      by_cases eq : v=x
      · subst v
        exact (anchors_equal E label U odd large small avoid paths hx hy yx.symm hj hb).trans same.symm
      exact anchors_equal E label U odd large small avoid paths hv hx eq hj ha
    right
    refine ⟨x,hx,fun y hy ne=>?_⟩
    exact Finset.not_nonempty_iff_eq_empty.mp (fun hn=>second ⟨y,hy,ne,hn⟩)
  left
  refine ⟨⟨0,by omega⟩,?_⟩
  intro x hx j hj
  exact (someRow ⟨x,hx,j,hj⟩).elim

theorem free_vertices {n k m : Nat} {G : Graph n} {r : Rim G k}
    (E : Exterior G r) (label : Fin m ↪ Fin (n-k)) (U : Finset (Fin m))
    (odd : k%2=1) (large : 5≤k) (small : k≤9) (short : MissingShorterOdd G k)
    (avoid : ¬G.ContainsCycle 13) (paths : Same (relation (E.graph.induced label label.injective)) U) :
    ∃ S : Finset (Fin k), k-2≤S.card ∧ ∀ i∈S,∀ x∈U,¬(relation G).Adj (r.vertices i) (E.label (label x)) := by
  classical
  obtain ⟨B,bound,sub⟩ : ∃ B : Finset (Fin k), B.card≤2 ∧
      ∀ x∈U,touches r (E.label (label x))⊆B := by
    rcases same_anchor E label U odd large small avoid paths with ⟨a,sub⟩|⟨z,hz,empty⟩
    · exact ⟨{a},by simp,sub⟩
    refine ⟨touches r (E.label (label z)),E.cap odd large short (label z),?_⟩
    intro x hx
    by_cases eq : x=z
    · subst x
      exact Finset.Subset.refl _
    rw [empty x hx eq]
    exact Finset.empty_subset _
  refine ⟨Finset.univ\B,?_,?_⟩
  · rw [Finset.card_sdiff_of_subset (Finset.subset_univ B),Finset.card_univ,Fintype.card_fin]
    omega
  intro i hi x hx edge
  exact (Finset.mem_sdiff.mp hi).2 (sub x hx ((touches_iff r _ _).mpr edge))

def oneSide (s : Nat) : Nat := min (2*s) (max 2 s)

private theorem one_side {n k m : Nat} {G : Graph n} {r : Rim G k}
    (E : Exterior G r) (label : Fin m ↪ Fin (n-k)) (U : Finset (Fin m))
    (odd : k%2=1) (large : 5≤k) (small : k≤9) (short : MissingShorterOdd G k)
    (avoid : ¬G.ContainsCycle 13) (paths : Same (relation (E.graph.induced label label.injective)) U) :
    (∑ x∈U,E.contact (label x))≤oneSide U.card := by
  classical
  have broad : (∑ x∈U,E.contact (label x))≤2*U.card := by
    have sum := Finset.sum_le_sum (s:=U) (fun x _=>E.cap odd large short (label x))
    simpa [Nat.mul_comm] using sum
  apply le_min broad
  rcases same_anchor E label U odd large small avoid paths with ⟨a,sub⟩|⟨z,hz,empty⟩
  · have each (x : Fin m) (hx : x∈U) : E.contact (label x)≤1 :=
      (Finset.card_le_card (sub x hx)).trans (by simp)
    have sum := Finset.sum_le_sum each
    rw [Finset.sum_const,Nat.nsmul_eq_mul,Nat.mul_one] at sum
    exact sum.trans (Nat.le_max_right _ _)
  have no_fee (x : Fin m) (hx : x∈U.erase z) : E.contact (label x)=0 := by
    obtain ⟨ne,mem⟩ := Finset.mem_erase.mp hx
    change (touches r (E.label (label x))).card=0
    rw [empty x mem ne,Finset.card_empty]
  have sum := Finset.sum_erase_add U (fun x=>E.contact (label x)) hz
  rw [Finset.sum_eq_zero no_fee,Nat.zero_add] at sum
  rw [←sum]
  exact (E.cap odd large short (label z)).trans (Nat.le_max_left _ _)

def fee (m u v : Nat) : Nat := max (oneSide u) (oneSide v)+2*(m-u-v)

theorem cut_charge {n k m : Nat} {G : Graph n} {r : Rim G k} (E : Exterior G r)
    (label : Fin m ↪ Fin (n-k)) (U V : Finset (Fin m)) (apart : Disjoint U V)
    (odd : k%2=1) (large : 5≤k) (small : k≤9) (shorter : MissingShorterOdd G k)
    (avoid : ¬G.ContainsCycle 13)
    (uRoutes : Same (relation (E.graph.induced label label.injective)) U)
    (vRoutes : Same (relation (E.graph.induced label label.injective)) V)
    (opposite : Opposite (relation (E.graph.induced label label.injective)) U V) :
    (∑ i,E.contact i) ≤ 2*(n-k-m)+fee m U.card V.card := by
  classical
  have uBound := one_side E label U odd large small shorter avoid uRoutes
  have vBound := one_side E label V odd large small shorter avoid vRoutes
  have paid : (∑ x∈U,E.contact (label x))+(∑ x∈V,E.contact (label x))≤
      max (oneSide U.card) (oneSide V.card) := by
    rcases C13OddRimOppositeContacts.exclusive G r E label odd large small avoid U V opposite with one|other
    · rw [Finset.sum_eq_zero one,Nat.zero_add]
      exact vBound.trans (Nat.le_max_right _ _)
    · rw [Finset.sum_eq_zero other,Nat.add_zero]
      exact uBound.trans (Nat.le_max_left _ _)
  let P := U.map label
  let Q := V.map label
  let R := Finset.univ\(P∪Q)
  have pApartQ : Disjoint P Q := by
    apply Finset.disjoint_left.mpr
    intro z hz hq
    obtain ⟨u,hu,rfl⟩ := Finset.mem_map.mp hz
    obtain ⟨v,hv,same⟩ := Finset.mem_map.mp hq
    exact Finset.disjoint_left.mp apart hu (label.injective same ▸ hv)
  have complete : (P∪Q)∪R=Finset.univ := by
    ext x
    by_cases h : x∈P∪Q <;> simp [R]
  have split : Disjoint (P∪Q) R := Finset.disjoint_left.mpr
    (fun x hx hr=>(Finset.mem_sdiff.mp hr).2 hx)
  have rCard : R.card+U.card+V.card=n-k := by
    have joined := Finset.card_union_of_disjoint pApartQ
    have all := Finset.card_union_of_disjoint split
    rw [complete,Finset.card_univ,Fintype.card_fin,joined] at all
    change n-k=(U.map label).card+(V.map label).card+R.card at all
    rw [Finset.card_map,Finset.card_map] at all
    omega
  have rBound : (∑ x∈R,E.contact x)≤R.card*2 := by
    simpa using Finset.sum_le_sum (s:=R) (fun x _=>E.cap odd large shorter x)
  have mFit : m≤n-k := by simpa using Fintype.card_le_of_injective label label.injective
  have room : U.card+V.card≤m := by
    rw [←Finset.card_union_of_disjoint apart]
    simpa using Finset.card_le_univ (U∪V)
  rw [←complete,Finset.sum_union split,Finset.sum_union pApartQ,
    show P=U.map label from rfl,show Q=V.map label from rfl,Finset.sum_map,Finset.sum_map]
  unfold fee
  omega

#print axioms free_vertices
#print axioms cut_charge
end Erdos556External.C13Order49JointRimContacts
