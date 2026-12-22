module
import all C13GirthElevenFirst
import all C13ZeroEleven
import all C13BipartiteDefects

/-! Christian Hissibini, private. In orders 47 and 48, each double
attachment pays for a missing edge in the real exterior bipartition. -/
namespace Erdos556External.C13GirthElevenMiddle

open RamseyC12 C12RostaFrame C12RostaRed C13ShortestOddRim C13RimExterior
open C13OddRimBudget C13GirthElevenFirst C13BipartiteDefects
open C12ShortCircumference (relation edge_count)
open C13BipartiteBlock (StableCap)
open scoped BigOperators
set_option autoImplicit false

private theorem sizes : ∀ a b : Fin 21,
    (a.val+b.val=36 ∨ a.val+b.val=37) → 322≤a.val*b.val →
    17≤a.val ∧ 17≤b.val ∧
      (a.val+b.val=36 → a.val*b.val≤324) ∧ (a.val+b.val=37 → a.val*b.val≤342) := by
  decide +kernel

theorem excludes47_48 {n : Nat} (G : Graph n) (r : Rim G 11)
    (orders : n=47 ∨ n=48) (shorter : MissingShorterOdd G 11)
    (avoid : ¬G.ContainsCycle 13) (stable : StableCap (relation G) 20)
    (dense : manuscriptFloor n≤G.edgeCount) : False := by
  classical
  obtain ⟨E,edges,low,⟨part,proper⟩⟩ := bipartite47_48 G r orders shorter avoid stable dense
  let H := relation E.graph
  let a := (side part false).card
  let b := (side part true).card
  have fitting := size_sum part false
  change a+b=n-11 at fitting
  have Hstable := E.stable_cap stable
  have atMost c := Hstable (side part c) (independent H part proper c)
  have A : a≤20 := atMost false
  have B : b≤20 := atMost true
  have e0 := oriented H part proper false
  have e1 := oriented H part proper true
  rw [show H.edgeCount=E.graph.edgeCount from edge_count _] at e0 e1
  change E.graph.edgeCount+(∑ x∈side part false,(defects H part false x).card)=a*b at e0
  change E.graph.edgeCount+(∑ x∈side part true,(defects H part true x).card)=b*a at e1
  rw [Nat.mul_comm b a] at e1
  have highProd : 322≤a*b := by omega
  have sizesNeeded : a+b=36 ∨ a+b=37 := by omega
  have bound := sizes ⟨a,by omega⟩ ⟨b,by omega⟩ sizesNeeded highProd
  change 17≤a ∧ 17≤b ∧ (a+b=36→a*b≤324) ∧ (a+b=37→a*b≤342) at bound
  let attached (c : Bool) := (side part c).filter (fun i=>0<E.contact i)
  let zero (c : Bool) := (side part c).filter (fun i=>E.contact i=0)
  have zeroBound (c : Bool) : (zero c).card≤15 := by
    apply C13ZeroEleven.zero_cap G r E shorter stable
    · intro i hi j hj
      exact independent H part proper c i (Finset.mem_filter.mp hi).1 j (Finset.mem_filter.mp hj).1
    exact fun i hi=>(Finset.mem_filter.mp hi).2
  have many (c : Bool) : 2≤(attached c).card := by
    have complementary : zero c=side part c \ attached c := by
      ext i
      simp only [zero,attached,Finset.mem_filter,Finset.mem_sdiff]
      constructor
      · rintro ⟨hi,eq⟩
        exact ⟨hi,fun hp=>by have positive := hp.2;omega⟩
      rintro ⟨hi,none⟩
      exact ⟨hi,Nat.eq_zero_of_not_pos (fun hp=>none ⟨hi,hp⟩)⟩
    have sum := Finset.card_sdiff_add_card_eq_card (Finset.filter_subset (fun i=>0<E.contact i) (side part c))
    rw [←complementary] at sum
    have short := zeroBound c
    cases c
    · change (zero false).card+(attached false).card=a at sum
      omega
    change (zero true).card+(attached true).card=b at sum
    omega
  let ds (c : Bool) := (side part c).filter (fun i=>i∈doubles E)
  have payment (c : Bool) : 2*(ds c).card≤∑ x∈side part c,(defects H part c x).card := by
    have rows (i : Fin (n-11)) (_hi : i∈side part c) :
        (if i∈doubles E then (2:Nat) else 0)≤(defects H part c i).card := by
      split_ifs with two
      · apply (many (!c)).trans
        apply Finset.card_le_card
        intro j hj
        obtain ⟨opp,one⟩ := Finset.mem_filter.mp hj
        have anchored : (touches r (E.label j)).Nonempty := Finset.card_pos.mp one
        have missingEdge := C13DoubleEleven.against_double_attachment G r shorter avoid
          (E.label j) (E.label i) (E.fresh j) (E.fresh i) anchored (Finset.mem_filter.mp two).2
        apply defects_spec.mpr
        refine ⟨opp,?_⟩
        intro edge
        exact Bool.false_ne_true (missingEdge.symm.trans (H.symmetric edge))
      exact Nat.zero_le _
    have sum := Finset.sum_le_sum (s:=side part c) rows
    rw [←Finset.sum_filter,Finset.sum_const,Nat.nsmul_eq_mul,Nat.mul_comm] at sum
    exact sum
  have splitCard : (ds false).card+(ds true).card=(doubles E).card := by
    have separate : Disjoint (ds false) (ds true) := Finset.disjoint_left.mpr (by
      intro i p q
      have left := (member part false i).mp (Finset.mem_filter.mp p).1
      have right := (member part true i).mp (Finset.mem_filter.mp q).1
      cases left.symm.trans right)
    have cover : ds false ∪ ds true=doubles E := by
      ext i
      cases h : part i <;> simp [ds,member,h]
    have total := Finset.card_union_of_disjoint separate
    rw [cover] at total
    exact total.symm
  have left := payment false
  have right := payment true
  have defectPays : E.graph.edgeCount+(doubles E).card≤a*b := by omega
  have across := cut_cap E shorter
  rcases orders with rfl | rfl
  · change 389≤G.edgeCount at dense
    change (∑ i,E.contact i)≤36+(doubles E).card at across
    have cap := bound.2.2.1 (by omega)
    omega
  change 391≤G.edgeCount at dense
  change (∑ i,E.contact i)≤37+(doubles E).card at across
  have cap := bound.2.2.2 (by omega)
  omega

#print axioms excludes47_48

end Erdos556External.C13GirthElevenMiddle
