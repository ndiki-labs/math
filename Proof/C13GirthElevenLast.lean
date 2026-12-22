module
public meta import Lean.PrivateName
import all C13GirthElevenFirst
import all C13ZeroEleven
import all C13DefectPacking
import all C13BipartiteThreePath
import all C13ExteriorRimSplice
import Lean

/-! Christian Hissibini, private. Exclude the 49-vertex dense
C13-free graph of odd girth eleven using actual exterior paths. -/
namespace Erdos556External.C13GirthElevenLast

open RamseyC12 C12RostaFrame C12RostaRed C12RimSplice C13ShortestOddRim C13RimExterior
open C13OddRimBudget C13GirthElevenFirst C13BipartiteDefects
open C12ShortCircumference (relation edge_count)
open C13BipartiteBlock (StableCap)
open RamseyC9 (cycleStep)
open scoped BigOperators
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 0

macro "elevenFact%" name:ident : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `C13DoubleEleven name.getId))

macro "defectFact%" name:ident : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `C13BipartiteDefects name.getId))

private theorem exterior_bipartite (G : Graph 49) (r : Rim G 11) (E : Exterior G r)
    (shorter : MissingShorterOdd G 11) (dense : 323≤E.graph.edgeCount) :
    (relation E.graph).Bipartite := by
  classical
  by_contra odd
  obtain ⟨g,basic,parity,⟨rim⟩,least⟩ := C13ActualGirth.actual_shortest_odd E.graph odd
  have eleven : 11≤g := by
    by_contra! small
    exact E.missing shorter g parity small (exactRim E.graph rim)
  have fits : g≤38 := by simpa using Fintype.card_le_of_injective rim.vertices rim.vertices.injective
  have pay := physical E.graph rim parity (by omega) least ((38-g)*(38-g)/4) fun H none=>
    ActualMantelCore.edge_bound H (triangle_free_of_no_three H (none 3 (by decide) (by omega)))
  change E.graph.edgeCount≤76-g+(38-g)*(38-g)/4 at pay
  have room : 38-g≤27 := by omega
  have squares := Nat.div_le_div_right (c := 4) (Nat.mul_le_mul room room)
  change (38-g)*(38-g)/4≤182 at squares
  omega

private theorem true_attachment_edge (G : Graph 49) (r : Rim G 11) (E : Exterior G r)
    (shorter : MissingShorterOdd G 11) (avoid : ¬G.ContainsCycle 13)
    (x y : Fin 38) (edge : (relation E.graph).Adj x y)
    (hasX : 0<E.contact x) (hasY : 0<E.contact y)
    (path : (relation E.graph).SimplePath 3 x y) : False := by
  obtain ⟨a,ha⟩ := Finset.card_pos.mp hasX
  obtain ⟨b,hb⟩ := Finset.card_pos.mp hasY
  have actual : G.adj (E.label x) (E.label y)=true := edge
  have different : E.label x≠E.label y := by
    intro eq
    rw [eq,G.loopless] at actual
    cases actual
  obtain ⟨d,forward⟩ := (C12SpokeNormalization.idx_bijection a).2 b
  change cycleStep a d.val=b at forward
  have gap := (elevenFact% Erdos556External.C13DoubleEleven.gap_of_adjacent) G r shorter avoid
    (E.label x) (E.label y) (E.fresh x) (E.fresh y) different actual a ha d.isLt (forward.symm ▸ hb)
  rcases gap with three | eight
  · have reverse := shift_reverse a b d.isLt.le forward.symm
    rw [three] at reverse
    exact avoid (C13ExteriorRimSplice.along_exterior G r E (d:=8) (by decide)
      b path (reverse ▸ ha) hb)
  rw [eight] at forward
  exact avoid (C13ExteriorRimSplice.along_exterior G r E (d:=8) (by decide)
    a path.reverse (forward.symm ▸ hb) ha)

private theorem sizes49 : ∀ a b : Fin 21,
    a.val+b.val=38 → 323≤a.val*b.val → 18≤a.val ∧ 18≤b.val ∧ a.val*b.val≤361 := by
  decide +kernel

private theorem at_most_three : ∀ p q : Fin 21,
    11*(p.val+q.val)≤38+p.val*q.val → p.val+q.val≤3 := by decide +kernel

private theorem final_pay : ∀ r s : Fin 21,∀ p q : Fin 4,
    p.val+q.val≤3 → 3≤r.val+p.val → 3≤s.val+q.val →
    2*(r.val+s.val+p.val+q.val)+p.val*q.val < 20+11*(p.val+q.val)+r.val*s.val := by
  decide +kernel

theorem excludes49 (G : Graph 49) (r : Rim G 11)
    (shorter : MissingShorterOdd G 11) (avoid : ¬G.ContainsCycle 13)
    (stable : StableCap (relation G) 20) (dense : 392≤G.edgeCount) : False := by
  classical
  obtain ⟨E,whole⟩ := exists_exterior G r (by decide) shorter
  have rawCut := cut_cap E shorter
  have boundedDouble := double_cap G r E shorter avoid stable
  change (∑ i,E.contact i)≤38+(doubles E).card at rawCut
  have outsideDense : 323≤E.graph.edgeCount := by omega
  obtain ⟨part,proper⟩ := exterior_bipartite G r E shorter outsideDense
  let H := relation E.graph
  have edgeCount : H.edgeCount=E.graph.edgeCount := edge_count _
  let a := (side part false).card
  let b := (side part true).card
  have split := size_sum part false
  change a+b=38 at split
  have Hstable := E.stable_cap stable
  have partCap c := Hstable (side part c) (independent H part proper c)
  have aCap : a≤20 := partCap false
  have bCap : b≤20 := partCap true
  have measured := oriented H part proper false
  change H.edgeCount+(∑ x∈side part false,(defects H part false x).card)=a*b at measured
  have enough : 323≤a*b := by omega
  have sizeBounds := sizes49 ⟨a,by omega⟩ ⟨b,by omega⟩ split enough
  change 18≤a ∧ 18≤b ∧ a*b≤361 at sizeBounds
  let low (c : Bool) := (side part c).filter (fun i=>¬8≤H.degreeIn (sideList part (!c)) i)
  let high (c : Bool) := (side part c).filter
    (fun i=>8≤H.degreeIn (sideList part (!c)) i ∧ 0<E.contact i)
  let p := (low false).card
  let q := (low true).card
  let u := (high false).card
  let v := (high true).card
  have insideLow (c : Bool) : low c⊆side part c := Finset.filter_subset _ _
  have insideHigh (c : Bool) : high c⊆side part c := Finset.filter_subset _ _
  have pCap : p≤20 := (Finset.card_le_card (insideLow false)).trans aCap
  have qCap : q≤20 := (Finset.card_le_card (insideLow true)).trans bCap
  have uCap : u≤20 := (Finset.card_le_card (insideHigh false)).trans aCap
  have vCap : v≤20 := (Finset.card_le_card (insideHigh true)).trans bCap
  have lowDebt (c : Bool) : 11*(low c).card≤∑ x∈low c,(defects H part c x).card := by
    have every (x : Fin 38) (hx : x∈low c) : 11≤(defects H part c x).card := by
      have small := (Finset.mem_filter.mp hx).2
      have full := (defectFact% Erdos556External.C13BipartiteDefects.row_total) H part c x
      cases c
      · change H.degreeIn (sideList part true) x+(defects H part false x).card=b at full
        change ¬8≤H.degreeIn (sideList part true) x at small
        omega
      change H.degreeIn (sideList part false) x+(defects H part true x).card=a at full
      change ¬8≤H.degreeIn (sideList part false) x at small
      omega
    have sum := Finset.sum_le_sum (s:=low c) every
    rw [Finset.sum_const,Nat.nsmul_eq_mul,Nat.mul_comm] at sum
    exact sum
  have lowLeft := lowDebt false
  have lowRight := lowDebt true
  let mLeft := ∑ x∈low false,(defects H part false x).card
  let mRight := ∑ y∈low true,(defects H part true y).card
  change 11*p≤mLeft at lowLeft
  change 11*q≤mRight at lowRight
  have base := C13DefectPacking.pays H part proper false (low false) (low true) ∅ ∅
    (insideLow false) (insideLow true) (Finset.empty_subset _) (Finset.empty_subset _)
    (Finset.disjoint_empty_right _) (Finset.disjoint_empty_right _)
    (fun x hx=>False.elim (Finset.notMem_empty x hx))
  simp only [Finset.card_empty,Nat.zero_mul,Nat.add_zero] at base
  change H.edgeCount+mLeft+mRight≤a*b+p*q at base
  have fewDebt : 11*(p+q)≤38+p*q := by omega
  have few := at_most_three ⟨p,by omega⟩ ⟨q,by omega⟩ fewDebt
  change p+q≤3 at few
  have noHighEdge (x : Fin 38) (hx : x∈high false) (y : Fin 38) (hy : y∈high true) :
      ¬H.Adj x y := by
    intro edge
    have highX := (Finset.mem_filter.mp hx).2
    have highY := (Finset.mem_filter.mp hy).2
    obtain ⟨path⟩ := C13BipartiteThreePath.path_three H part proper false x y
      (insideHigh false hx) (insideHigh true hy) edge highX.1 highY.1 (by change a*b<H.edgeCount+49;omega)
    exact true_attachment_edge G r E shorter avoid x y edge highX.2 highY.2 path
  have apart (c : Bool) : Disjoint (low c) (high c) := Finset.disjoint_left.mpr (by
    intro i lo hi
    exact (Finset.mem_filter.mp lo).2 (Finset.mem_filter.mp hi).2.1)
  have pay := C13DefectPacking.pays H part proper false (low false) (low true) (high false) (high true)
    (insideLow false) (insideLow true) (insideHigh false) (insideHigh true) (apart false) (apart true) noHighEdge
  change H.edgeCount+mLeft+mRight+u*v≤a*b+p*q at pay
  let positive (c : Bool) := (side part c).filter (fun i=>0<E.contact i)
  have posCount (c : Bool) : 3≤(positive c).card := by
    let zero := (side part c).filter (fun i=>E.contact i=0)
    have zeroCap := C13ZeroEleven.zero_cap G r E shorter stable zero
      (fun i hi j hj=>independent H part proper c i (Finset.mem_filter.mp hi).1 j (Finset.mem_filter.mp hj).1)
      (fun i hi=>(Finset.mem_filter.mp hi).2)
    have rest : zero=side part c \ positive c := by
      ext i
      simp only [zero,positive,Finset.mem_filter,Finset.mem_sdiff]
      constructor
      · rintro ⟨hi,eq⟩
        exact ⟨hi,fun hp=>by have active := hp.2;omega⟩
      rintro ⟨hi,none⟩
      exact ⟨hi,Nat.eq_zero_of_not_pos (fun hp=>none ⟨hi,hp⟩)⟩
    have count := Finset.card_sdiff_add_card_eq_card (Finset.filter_subset (fun i=>0<E.contact i) (side part c))
    rw [←rest] at count
    cases c
    · change zero.card+(positive false).card=a at count
      omega
    change zero.card+(positive true).card=b at count
    omega
  have inside (c : Bool) : positive c⊆low c∪high c := by
    intro i hi
    obtain ⟨sideOf,alive⟩ := Finset.mem_filter.mp hi
    by_cases large : 8≤H.degreeIn (sideList part (!c)) i
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨sideOf,large,alive⟩)
    exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨sideOf,large⟩)
  have largeSum (c : Bool) : 3≤(low c).card+(high c).card :=
    (posCount c).trans ((Finset.card_le_card (inside c)).trans (Finset.card_union_le _ _))
  have aliveLeft : 3≤u+p := by have h := largeSum false;change 3≤p+u at h;omega
  have aliveRight : 3≤v+q := by have h := largeSum true;change 3≤q+v at h;omega
  let live := Finset.univ.filter (fun i=>0<E.contact i)
  have liveIn : live⊆(low false∪high false)∪(low true∪high true) := by
    intro i hi
    have alive := (Finset.mem_filter.mp hi).2
    cases partAt : part i
    · exact Finset.mem_union_left _ (inside false (Finset.mem_filter.mpr ⟨(member part false i).mpr partAt,alive⟩))
    exact Finset.mem_union_right _ (inside true (Finset.mem_filter.mpr ⟨(member part true i).mpr partAt,alive⟩))
  have liveBound : live.card≤u+v+p+q := by
    have first := Finset.card_le_card liveIn
    have union := Finset.card_union_le (low false∪high false) (low true∪high true)
    have left := Finset.card_union_le (low false) (high false)
    have right := Finset.card_union_le (low true) (high true)
    change (low false∪high false).card≤p+u at left
    change (low true∪high true).card≤q+v at right
    omega
  have cutEq : (∑ i∈live,E.contact i)=∑ i,E.contact i :=
    Finset.sum_subset (Finset.filter_subset _ _) (by
      intro i _ gone
      by_contra! nonzero
      exact gone (Finset.mem_filter.mpr ⟨Finset.mem_univ _,by omega⟩))
  have cut := Finset.sum_le_sum (s:=live) (fun i _=>E.cap (by decide) (by decide) shorter i)
  rw [cutEq,Finset.sum_const,Nat.nsmul_eq_mul,Nat.mul_comm] at cut
  have all := final_pay ⟨u,by omega⟩ ⟨v,by omega⟩ ⟨p,by omega⟩ ⟨q,by omega⟩ few aliveLeft aliveRight
  change 2*(u+v+p+q)+p*q<20+11*(p+q)+u*v at all
  omega

set_option pp.fullNames true in
#check @excludes49
#print axioms excludes49

end Erdos556External.C13GirthElevenLast
