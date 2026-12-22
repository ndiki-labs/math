module
public meta import Lean.PrivateName
import all C13NineRimNumbers
import all C13DefectPacking
import Mathlib.Data.Fin.Basic
import all C13GirthNineAnchors
import all C13BipartiteThreePathVariable
import all C13BipartiteFivePath
import all C13ZeroNine
import Lean
import all C13NineOrder48Exception

/-! Christian Hissibini, private. Select only the first forbidden
number of low-degree rows, to keep the overlap charge sharp. -/
namespace Erdos556External.C13NineLowCounts

open RamseyC9 C13BipartiteDefects C13NineRimNumbers
open scoped BigOperators
set_option autoImplicit false

theorem count {m : Nat} (H : Graph m) (part : Fin m→Bool) (c : Bool)
    (proper : ∀ i j,H.Adj i j → part i≠part j)
    (low debt cap : Nat) (P Q : Finset (Fin m)) (pSide : P⊆side part c) (qSide : Q⊆side part (!c))
    (left : ∀ x∈P,debt≤(defects H part c x).card)
    (right : ∀ x∈Q,debt≤(defects H part (!c) x).card)
    (budget : (side part c).card*(side part (!c)).card≤H.edgeCount+cap)
    (threshold : cap+(low+1)*(low+1)/4<debt*(low+1)) :
    (P.card+Q.card)≤low := by
  classical
  by_contra! excess
  let a := min P.card (low+1)
  let b := low+1-a
  have aSmall : a≤P.card := Nat.min_le_left _ _
  have aLimit : a≤low+1 := Nat.min_le_right _ _
  have bSmall : b≤Q.card := by
    change low+1-min P.card (low+1)≤Q.card
    rcases le_total P.card (low+1) with le | ge
    · rw [Nat.min_eq_left le]
      omega
    rw [Nat.min_eq_right ge]
    omega
  obtain ⟨A,aSub,aEq⟩ := Finset.exists_subset_card_eq aSmall
  obtain ⟨B,bSub,bEq⟩ := Finset.exists_subset_card_eq bSmall
  have exactSize : A.card+B.card=low+1 := by rw [aEq,bEq];omega
  have leftPay : debt*A.card≤∑ x∈A,(defects H part c x).card := by
    have sum := Finset.sum_le_sum (s:=A) (fun x hx=>left x (aSub hx))
    rw [Finset.sum_const,Nat.nsmul_eq_mul,Nat.mul_comm] at sum
    exact sum
  have rightPay : debt*B.card≤∑ x∈B,(defects H part (!c) x).card := by
    have sum := Finset.sum_le_sum (s:=B) (fun x hx=>right x (bSub hx))
    rw [Finset.sum_const,Nat.nsmul_eq_mul,Nat.mul_comm] at sum
    exact sum
  have allPay : debt*(low+1)≤(∑ x∈A,(defects H part c x).card)+∑ x∈B,(defects H part (!c) x).card := by
    rw [←exactSize,Nat.mul_add]
    exact Nat.add_le_add leftPay rightPay
  have paid := C13DefectPacking.pays H part proper c A B ∅ ∅
    (aSub.trans pSide) (bSub.trans qSide) (Finset.empty_subset _) (Finset.empty_subset _)
    (Finset.disjoint_empty_right _) (Finset.disjoint_empty_right _)
    (fun x hx=>False.elim (Finset.notMem_empty x hx))
  simp only [Finset.card_empty,Nat.zero_mul,Nat.add_zero] at paid
  have intersection := product A.card B.card
  rw [exactSize] at intersection
  omega

#print axioms count

end Erdos556External.C13NineLowCounts

/-! Christian Hissibini, private. Exact arithmetic for the order-48
exterior bipartition. The four counts refer to actual vertex sets. -/
namespace Erdos556External.C13NineOrder48Numbers

set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 0

private def acceptable (p q u v : Nat) : Prop :=
    p+q≤10 → 4≤u+p → 5≤v+q →
    2+11*p+10*q+u*v≤2*(u+v+p+q)+p*q →
    p=4 ∧ q=0 ∧ u=0 ∧ 19≤v

private instance (p q u v : Nat) : Decidable (acceptable p q u v) := by
  unfold acceptable
  infer_instance

private theorem table : (List.range 11).all (fun p=>
    (List.range 11).all (fun q=>(List.range 20).all (fun u=>
      (List.range 21).all (fun v=>decide (acceptable p q u v)))))=true := by
  decide +kernel

theorem shape (p q : Fin 11) (u : Fin 20) (v : Fin 21) :
    p.val+q.val≤10 → 4≤u.val+p.val → 5≤v.val+q.val →
    2+11*p.val+10*q.val+u.val*v.val≤2*(u.val+v.val+p.val+q.val)+p.val*q.val →
    p.val=4 ∧ q.val=0 ∧ u.val=0 ∧ 19≤v.val := by
  have one := List.all_eq_true.mp table p.val (List.mem_range.mpr p.isLt)
  have two := List.all_eq_true.mp one q.val (List.mem_range.mpr q.isLt)
  have three := List.all_eq_true.mp two u.val (List.mem_range.mpr u.isLt)
  have four := List.all_eq_true.mp three v.val (List.mem_range.mpr v.isLt)
  exact of_decide_eq_true four

#print axioms shape

end Erdos556External.C13NineOrder48Numbers

/-! Christian Hissibini, private. Exclude odd girth nine in a dense
C13 block of order 44 through 47. All budgets use the labelled exterior. -/
namespace Erdos556External.C13GirthNineEarly

open RamseyC12 C12RostaFrame C13ShortestOddRim C13RimExterior
open C13OddRimBudget C13GirthNineExterior C13NineRimNumbers C13BipartiteDefects
open C12ShortCircumference (relation edge_count)
open C13BipartiteBlock (StableCap)
open scoped BigOperators
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 0

macro "rowFact%" name:ident : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `C13BipartiteDefects name.getId))

theorem excludes {n : Nat} (G : Graph n) (r : Rim G 9)
    (lo : 44≤n) (hi : n≤47) (shorter : MissingShorterOdd G 9)
    (avoid : ¬G.ContainsCycle 13) (stable : StableCap (relation G) 20)
    (dense : manuscriptFloor n≤G.edgeCount) : False := by
  classical
  obtain ⟨E,part,total,proper,parts,miss⟩ := recruit G r lo (by omega) shorter stable dense
  let H := relation E.graph
  have equality : H.edgeCount=E.graph.edgeCount := edge_count _
  let a := (side part false).card
  let b := (side part true).card
  have balance := size_sum part false
  change a+b=n-9 at balance
  have aCap : a≤20 := (parts false).2
  have bCap : b≤20 := (parts true).2
  change a*b≤E.graph.edgeCount+missingCap n at miss
  let cutLow (c : Bool) := (side part c).filter (fun x=>¬highDegree n≤H.degreeIn (sideList part (!c)) x)
  let cutHigh (c : Bool) := (side part c).filter
    (fun x=>highDegree n≤H.degreeIn (sideList part (!c)) x ∧ 0<E.contact x)
  let p := (cutLow false).card
  let q := (cutLow true).card
  let u := (cutHigh false).card
  let v := (cutHigh true).card
  have subLow (c : Bool) : cutLow c⊆side part c := Finset.filter_subset _ _
  have subHigh (c : Bool) : cutHigh c⊆side part c := Finset.filter_subset _ _
  have pCap : p≤a := Finset.card_le_card (subLow false)
  have qCap : q≤b := Finset.card_le_card (subLow true)
  have uCap : u≤a := Finset.card_le_card (subHigh false)
  have vCap : v≤b := Finset.card_le_card (subHigh true)
  have disjoint (c : Bool) : Disjoint (cutLow c) (cutHigh c) := Finset.disjoint_left.mpr (by
    intro x hx hy
    exact (Finset.mem_filter.mp hx).2 (Finset.mem_filter.mp hy).2.1)
  have each (c : Bool) (x : Fin (n-9)) (hx : x∈cutLow c) : lowDebt n≤(defects H part c x).card := by
    have small := (Finset.mem_filter.mp hx).2
    have entire := (rowFact% Erdos556External.C13BipartiteDefects.row_total) H part c x
    have capacity := (parts (!c)).1
    unfold lowDebt
    omega
  have payment (c : Bool) :
      lowDebt n*(cutLow c).card≤∑ x∈cutLow c,(defects H part c x).card := by
    have lift := Finset.sum_le_sum (s:=cutLow c) (each c)
    rw [Finset.sum_const,Nat.nsmul_eq_mul,Nat.mul_comm] at lift
    exact lift
  let leftDebt := ∑ x∈cutLow false,(defects H part false x).card
  let rightDebt := ∑ x∈cutLow true,(defects H part true x).card
  have payLeft : lowDebt n*p≤leftDebt := payment false
  have payRight : lowDebt n*q≤rightDebt := payment true
  have lowRoom : a*b≤H.edgeCount+missingCap n := by rw [equality];exact miss
  have few : p+q≤maxLow n :=
    C13NineLowCounts.count H part false proper (maxLow n) (lowDebt n) (missingCap n)
      (cutLow false) (cutLow true) (subLow false) (subLow true) (each false) (each true)
      lowRoom (stopLow ⟨n,by omega⟩ lo)
  have usable := pathRoom ⟨n,by omega⟩ lo
  change missingCap n < (highDegree n-1)*(highDegree n-1) ∧
    missingCap n < (highDegree n-1)*(n-29-(joinDegree n-1)) ∧
    missingCap n < (joinDegree n-2)*(joinDegree n-2) at usable
  have available (c : Bool) :
      missingCap n < (highDegree n-1)*((side part c).card-(joinDegree n-1)) :=
    usable.2.1.trans_le (Nat.mul_le_mul_left _ (Nat.sub_le_sub_right (parts c).1 _))
  have cutAbsent (x : Fin (n-9)) (hx : x∈cutHigh false) (y : Fin (n-9)) (hy : y∈cutHigh true) :
      ¬H.Adj x y := by
    intro adjacent
    obtain ⟨degreeX,markedX⟩ := (Finset.mem_filter.mp hx).2
    obtain ⟨degreeY,markedY⟩ := (Finset.mem_filter.mp hy).2
    obtain ⟨P3⟩ := C13BipartiteThreePathVariable.path_three_with_degree H part proper false
      x y (subHigh false hx) (subHigh true hy) adjacent (highDegree n) degreeX degreeY
      (by change a*b<H.edgeCount+(highDegree n-1)*(highDegree n-1);omega)
    have leftRoom := available false
    have rightRoom := available true
    change missingCap n<(highDegree n-1)*(a-(joinDegree n-1)) at leftRoom
    change missingCap n<(highDegree n-1)*(b-(joinDegree n-1)) at rightRoom
    obtain ⟨P5⟩ := C13BipartiteFivePath.path_five H part proper false
      x y (subHigh false hx) (subHigh true hy) (joinDegree n) (highDegree n) degreeX degreeY
      (by change a*b<H.edgeCount+(highDegree n-1)*(a-(joinDegree n-1));omega)
      (by change a*b<H.edgeCount+(highDegree n-1)*(b-(joinDegree n-1));omega)
      (by change a*b<H.edgeCount+(joinDegree n-2)*(joinDegree n-2);omega)
    exact C13GirthNineAnchors.no_edge_with_two_routes G r E shorter avoid markedX markedY P3 P5 adjacent
  have packing := C13DefectPacking.pays H part proper false (cutLow false) (cutLow true)
    (cutHigh false) (cutHigh true) (subLow false) (subLow true) (subHigh false) (subHigh true)
    (disjoint false) (disjoint true) cutAbsent
  change H.edgeCount+leftDebt+rightDebt+u*v≤a*b+p*q at packing
  let attached (c : Bool) := (side part c).filter (fun x=>0<E.contact x)
  have inside (c : Bool) : attached c⊆cutLow c∪cutHigh c := by
    intro x hx
    obtain ⟨shore,contact⟩ := Finset.mem_filter.mp hx
    by_cases large : highDegree n≤H.degreeIn (sideList part (!c)) x
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨shore,large,contact⟩)
    exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨shore,large⟩)
  have attachment_bound (c : Bool) (later : 46≤n) :
      (side part c).card-15≤(cutHigh c).card+(cutLow c).card := by
    have noOld : (attached c).Nonempty := by
      by_contra! absent
      have noContact : (side part c).card≤16 := by
        have limit := C13ZeroNine.zero_cap G r E shorter stable _ (independent H part proper c)
        have same : C13ZeroNine.withoutContacts E (side part c)=side part c := by
          ext x
          constructor
          · exact fun hx=>(Finset.mem_filter.mp hx).1
          intro hx
          have notPos : ¬0<E.contact x := by
            intro positive
            exact Finset.notMem_empty x (absent ▸ Finset.mem_filter.mpr ⟨hx,positive⟩)
          exact Finset.mem_filter.mpr ⟨hx,Nat.eq_zero_of_not_pos notPos⟩
        rwa [same] at limit
      have lower := (parts c).1
      omega
    obtain ⟨x,inAttached⟩ := noOld
    obtain ⟨inShore,mark⟩ := Finset.mem_filter.mp inAttached
    have zero := C13ZeroNine.zero_cap_of_contact G r E shorter stable _
      (independent H part proper c) x inShore mark
    have split :
        C13ZeroNine.withoutContacts E (side part c)=side part c \ attached c := by
      ext y
      simp only [C13ZeroNine.withoutContacts,attached,Finset.mem_filter,Finset.mem_sdiff]
      constructor
      · rintro ⟨inside,value⟩
        exact ⟨inside,fun ha=>by have pos := ha.2;omega⟩
      rintro ⟨inside,none⟩
      exact ⟨inside,Nat.eq_zero_of_not_pos (fun h=>none ⟨inside,h⟩)⟩
    have partition := Finset.card_sdiff_add_card_eq_card
      (Finset.filter_subset (fun x=>0<E.contact x) (side part c))
    change (side part c \ attached c).card+(attached c).card=(side part c).card at partition
    rw [←split] at partition
    have count := (Finset.card_le_card (inside c)).trans (Finset.card_union_le _ _)
    omega
  let live := Finset.univ.filter (fun x=>0<E.contact x)
  have allLive : live⊆(cutLow false∪cutHigh false)∪(cutLow true∪cutHigh true) := by
    intro x hx
    have positive := (Finset.mem_filter.mp hx).2
    cases colour : part x
    · exact Finset.mem_union_left _ (inside false (Finset.mem_filter.mpr ⟨(member part false x).mpr colour,positive⟩))
    exact Finset.mem_union_right _ (inside true (Finset.mem_filter.mpr ⟨(member part true x).mpr colour,positive⟩))
  have sizeLive : live.card≤u+v+p+q := by
    have fit := Finset.card_le_card allLive
    have total := Finset.card_union_le (cutLow false∪cutHigh false) (cutLow true∪cutHigh true)
    have l := Finset.card_union_le (cutLow false) (cutHigh false)
    have r := Finset.card_union_le (cutLow true) (cutHigh true)
    change (cutLow false∪cutHigh false).card≤p+u at l
    change (cutLow true∪cutHigh true).card≤q+v at r
    omega
  have cutEq : (∑ x∈live,E.contact x)=∑ x,E.contact x := Finset.sum_subset (Finset.filter_subset _ _) (by
    intro x _ absent
    by_contra! nonzero
    exact absent (Finset.mem_filter.mpr ⟨Finset.mem_univ _,by omega⟩))
  have cut := Finset.sum_le_sum (s:=live) (fun x _=>E.cap (by decide) (by decide) shorter x)
  rw [cutEq,Finset.sum_const,Nat.nsmul_eq_mul,Nat.mul_comm] at cut
  have fees : lowDebt n*(p+q)≤leftDebt+rightDebt := by
    rw [Nat.mul_add]
    exact Nat.add_le_add payLeft payRight
  have finalCut : (∑ x,E.contact x)≤2*(u+v+p+q) := by
    have bound : (∑ x,E.contact x)≤2*live.card := cut
    exact bound.trans (Nat.mul_le_mul_left 2 sizeLive)
  rw [←equality] at total
  have numerical := earlyBudget n a b p q u v lo hi balance aCap bCap uCap vCap few
    (attachment_bound false) (attachment_bound true)
  omega

set_option pp.fullNames true in
#check @excludes
#print axioms excludes

end Erdos556External.C13GirthNineEarly

/-! Christian Hissibini, private. Exclude odd girth nine in a dense
C13 block of order 48. All budgets use the labelled exterior. -/
namespace Erdos556External.C13GirthNineFortyEight

open RamseyC12 C12RostaFrame C13ShortestOddRim C13RimExterior
open C13OddRimBudget C13GirthNineExterior C13NineRimNumbers C13BipartiteDefects
open C12ShortCircumference (relation edge_count)
open C13BipartiteBlock (StableCap)
open scoped BigOperators
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 0

macro "rowFactAt48%" name:ident : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `C13BipartiteDefects name.getId))

private theorem oriented_excludes (G : Graph 48) (r : Rim G 9)
    (shorter : MissingShorterOdd G 9) (avoid : ¬G.ContainsCycle 13)
    (stable : StableCap (relation G) 20) (dense : 391≤G.edgeCount)
    (E : Exterior G r) (part : Fin 39→Bool) (c : Bool)
    (total : G.edgeCount≤9+(∑ i,E.contact i)+E.graph.edgeCount)
    (proper : ∀ i j,(relation E.graph).Adj i j→part i≠part j)
    (aSize : (side part c).card=19) (bSize : (side part (!c)).card=20)
    (miss : 380≤E.graph.edgeCount+76) : False := by
  classical
  let n : Nat := 48
  have parts (t : Bool) : 19≤(side part t).card ∧ (side part t).card≤20 := by
    by_cases same : t=c
    · subst t
      omega
    have other : t = !c := by cases t <;> cases c <;> simp_all
    rw [other]
    omega
  let H := relation E.graph
  have equality : H.edgeCount=E.graph.edgeCount := edge_count _
  let a := (side part c).card
  let b := (side part (!c)).card
  have aVal : a=19 := aSize
  have bVal : b=20 := bSize
  have times : a*b=380 := by rw [aVal,bVal]
  have cutFixed : 380≤H.edgeCount+76 := by rw [equality]; exact miss
  have cutBudget : a*b≤H.edgeCount+76 := by rw [times]; exact cutFixed
  let cutLow (c : Bool) := (side part c).filter (fun x=>¬highDegree n≤H.degreeIn (sideList part (!c)) x)
  let cutHigh (c : Bool) := (side part c).filter
    (fun x=>highDegree n≤H.degreeIn (sideList part (!c)) x ∧ 0<E.contact x)
  let p := (cutLow c).card
  let q := (cutLow (!c)).card
  let u := (cutHigh c).card
  let v := (cutHigh (!c)).card
  have subLow (c : Bool) : cutLow c⊆side part c := Finset.filter_subset _ _
  have subHigh (c : Bool) : cutHigh c⊆side part c := Finset.filter_subset _ _
  have pCap : p≤a := Finset.card_le_card (subLow c)
  have qCap : q≤b := Finset.card_le_card (subLow (!c))
  have uCap : u≤a := Finset.card_le_card (subHigh c)
  have vCap : v≤b := Finset.card_le_card (subHigh (!c))
  have disjoint (c : Bool) : Disjoint (cutLow c) (cutHigh c) := Finset.disjoint_left.mpr (by
    intro x hx hy
    exact (Finset.mem_filter.mp hx).2 (Finset.mem_filter.mp hy).2.1)
  have payment (t : Bool) :
      ((side part (!t)).card-9)*(cutLow t).card≤∑ x∈cutLow t,(defects H part t x).card := by
    have each (x : Fin 39) (hx : x∈cutLow t) :
        (side part (!t)).card-9≤(defects H part t x).card := by
      have small := (Finset.mem_filter.mp hx).2
      change ¬10≤H.degreeIn (sideList part (!t)) x at small
      have entire := (rowFactAt48% Erdos556External.C13BipartiteDefects.row_total) H part t x
      omega
    have lift := Finset.sum_le_sum (s:=cutLow t) each
    rw [Finset.sum_const,Nat.nsmul_eq_mul,Nat.mul_comm] at lift
    exact lift
  let leftDebt := ∑ x∈cutLow c,(defects H part c x).card
  let rightDebt := ∑ x∈cutLow (!c),(defects H part (!c) x).card
  have payLeft : 11*p≤leftDebt := by simpa only [bSize] using payment c
  have payRight : 10*q≤rightDebt := by simpa only [Bool.not_not,aSize] using payment (!c)
  have each10 (t : Bool) (x : Fin 39) (hx : x∈cutLow t) : 10≤(defects H part t x).card := by
    have small := (Finset.mem_filter.mp hx).2
    change ¬10≤H.degreeIn (sideList part (!t)) x at small
    have entire := (rowFactAt48% Erdos556External.C13BipartiteDefects.row_total) H part t x
    have floor := (parts (!t)).1
    omega
  have few : p+q≤10 :=
    C13NineLowCounts.count H part c proper 10 10 76 (cutLow c) (cutLow (!c))
      (subLow c) (subLow (!c)) (each10 c) (each10 (!c)) cutBudget (by decide)
  have cutAbsent (x : Fin 39) (hx : x∈cutHigh c) (y : Fin 39) (hy : y∈cutHigh (!c)) :
      ¬H.Adj x y := by
    intro adjacent
    obtain ⟨degreeX,markedX⟩ := (Finset.mem_filter.mp hx).2
    obtain ⟨degreeY,markedY⟩ := (Finset.mem_filter.mp hy).2
    change 10≤H.degreeIn (sideList part (!c)) x at degreeX
    have degreeY' : 10≤H.degreeIn (sideList part c) y := by
      have level : highDegree n=10 := by decide
      simpa only [Bool.not_not,level] using degreeY
    obtain ⟨P3⟩ := C13BipartiteThreePathVariable.path_three_with_degree H part proper c
      x y (subHigh c hx) (subHigh (!c) hy) adjacent 10 degreeX degreeY'
      (by rw [aSize,bSize];omega)
    obtain ⟨P5⟩ := C13BipartiteFivePath.path_five H part proper c
      x y (subHigh c hx) (subHigh (!c) hy) 11 10 degreeX degreeY'
      (by rw [aSize,bSize];omega) (by rw [aSize,bSize];omega)
      (by rw [aSize,bSize];omega)
    exact C13GirthNineAnchors.no_edge_with_two_routes G r E shorter avoid markedX markedY P3 P5 adjacent
  have packing := C13DefectPacking.pays H part proper c (cutLow c) (cutLow (!c))
    (cutHigh c) (cutHigh (!c)) (subLow c) (subLow (!c)) (subHigh c) (subHigh (!c))
    (disjoint c) (disjoint (!c)) cutAbsent
  change H.edgeCount+leftDebt+rightDebt+u*v≤a*b+p*q at packing
  let attached (c : Bool) := (side part c).filter (fun x=>0<E.contact x)
  have inside (c : Bool) : attached c⊆cutLow c∪cutHigh c := by
    intro x hx
    obtain ⟨shore,contact⟩ := Finset.mem_filter.mp hx
    by_cases large : highDegree n≤H.degreeIn (sideList part (!c)) x
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨shore,large,contact⟩)
    exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨shore,large⟩)
  have attachment_count (c : Bool) :
      (side part c).card-15≤(attached c).card := by
    have noOld : (attached c).Nonempty := by
      by_contra! absent
      have noContact : (side part c).card≤16 := by
        have limit := C13ZeroNine.zero_cap G r E shorter stable _ (independent H part proper c)
        have same : C13ZeroNine.withoutContacts E (side part c)=side part c := by
          ext x
          constructor
          · exact fun hx=>(Finset.mem_filter.mp hx).1
          intro hx
          have notPos : ¬0<E.contact x := by
            intro positive
            exact Finset.notMem_empty x (absent ▸ Finset.mem_filter.mpr ⟨hx,positive⟩)
          exact Finset.mem_filter.mpr ⟨hx,Nat.eq_zero_of_not_pos notPos⟩
        rwa [same] at limit
      have lower := (parts c).1
      omega
    obtain ⟨x,inAttached⟩ := noOld
    obtain ⟨inShore,mark⟩ := Finset.mem_filter.mp inAttached
    have zero := C13ZeroNine.zero_cap_of_contact G r E shorter stable _
      (independent H part proper c) x inShore mark
    have split :
        C13ZeroNine.withoutContacts E (side part c)=side part c \ attached c := by
      ext y
      simp only [C13ZeroNine.withoutContacts,attached,Finset.mem_filter,Finset.mem_sdiff]
      constructor
      · rintro ⟨inside,value⟩
        exact ⟨inside,fun ha=>by have pos := ha.2;omega⟩
      rintro ⟨inside,none⟩
      exact ⟨inside,Nat.eq_zero_of_not_pos (fun h=>none ⟨inside,h⟩)⟩
    have partition := Finset.card_sdiff_add_card_eq_card
      (Finset.filter_subset (fun x=>0<E.contact x) (side part c))
    change (side part c \ attached c).card+(attached c).card=(side part c).card at partition
    rw [←split] at partition
    omega
  have attachment_bound (c : Bool) :
      (side part c).card-15≤(cutHigh c).card+(cutLow c).card := by
    have count := (Finset.card_le_card (inside c)).trans (Finset.card_union_le _ _)
    have lower := attachment_count c
    omega
  let live := Finset.univ.filter (fun x=>0<E.contact x)
  have allLive : live⊆(cutLow c∪cutHigh c)∪(cutLow (!c)∪cutHigh (!c)) := by
    intro x hx
    have positive := (Finset.mem_filter.mp hx).2
    by_cases colour : part x=c
    · exact Finset.mem_union_left _ (inside c (Finset.mem_filter.mpr ⟨(member part c x).mpr colour,positive⟩))
    have flip (b c : Bool) (h : b≠c) : b= !c := by cases b <;> cases c <;> simp_all
    have other : part x= !c := flip _ _ colour
    exact Finset.mem_union_right _ (inside (!c) (Finset.mem_filter.mpr ⟨(member part (!c) x).mpr other,positive⟩))
  have sizeLive : live.card≤u+v+p+q := by
    have fit := Finset.card_le_card allLive
    have total := Finset.card_union_le (cutLow c∪cutHigh c) (cutLow (!c)∪cutHigh (!c))
    have l := Finset.card_union_le (cutLow c) (cutHigh c)
    have r := Finset.card_union_le (cutLow (!c)) (cutHigh (!c))
    change (cutLow c∪cutHigh c).card≤p+u at l
    change (cutLow (!c)∪cutHigh (!c)).card≤q+v at r
    omega
  have cutEq : (∑ x∈live,E.contact x)=∑ x,E.contact x := Finset.sum_subset (Finset.filter_subset _ _) (by
    intro x _ absent
    by_contra! nonzero
    exact absent (Finset.mem_filter.mpr ⟨Finset.mem_univ _,by omega⟩))
  have cut := Finset.sum_le_sum (s:=live) (fun x _=>E.cap (by decide) (by decide) shorter x)
  rw [cutEq,Finset.sum_const,Nat.nsmul_eq_mul,Nat.mul_comm] at cut
  have minLeft := attachment_bound c
  have minRight := attachment_bound (!c)
  change a-15≤u+p at minLeft
  change b-15≤v+q at minRight
  have arithmetic : 2+11*p+10*q+u*v≤2*(u+v+p+q)+p*q := by omega
  have leftAttached : 4≤u+p := by omega
  have rightAttached : 5≤v+q := by omega
  have shape := C13NineOrder48Numbers.shape
    ⟨p,by omega⟩ ⟨q,by omega⟩ ⟨u,by omega⟩ ⟨v,by omega⟩
    few leftAttached rightAttached arithmetic
  change p=4 ∧ q=0 ∧ u=0 ∧ 19≤v at shape
  have emptyHigh : cutHigh c=∅ := Finset.card_eq_zero.mp shape.2.2.1
  have linked : attached c⊆cutLow c := by simpa [emptyHigh] using inside c
  have attachedCount : 4≤(attached c).card := by
    have count := attachment_count c
    rw [aSize] at count
    exact count
  have exactAttached : attached c=cutLow c :=
    Finset.eq_of_subset_of_card_le linked (by change p≤(attached c).card;omega)
  have strong : 380≤H.edgeCount+46 := by
    have nothing : p*q=0 := by simp [shape.2.1]
    have none : u*v=0 := by simp [shape.2.2.1]
    omega
  refine C13NineOrder48Exception.excludes G r E shorter avoid part c proper aSize bSize
    (cutLow c) (cutHigh (!c)) (subLow c) (subHigh (!c)) shape.1 shape.2.2.2 ?_ ?_ ?_ strong
  · intro x hx
    have small := (Finset.mem_filter.mp hx).2
    change ¬10≤H.degreeIn (sideList part (!c)) x at small
    change H.degreeIn (sideList part (!c)) x≤9
    omega
  · intro x hx
    rw [←exactAttached] at hx
    exact (Finset.mem_filter.mp hx).2
  · intro y hy
    exact (Finset.mem_filter.mp hy).2.2

theorem excludes (G : Graph 48) (r : Rim G 9) (shorter : MissingShorterOdd G 9)
    (avoid : ¬G.ContainsCycle 13) (stable : StableCap (relation G) 20)
    (dense : manuscriptFloor 48≤G.edgeCount) : False := by
  obtain ⟨E,part,total,proper,widths,miss⟩ := recruit G r (by decide) (by decide) shorter stable dense
  have size := size_sum part false
  have left := widths false
  have right := widths true
  change 19≤(side part false).card ∧ (side part false).card≤20 at left
  change 19≤(side part true).card ∧ (side part true).card≤20 at right
  change (side part false).card+(side part true).card=39 at size
  have orientations : ((side part false).card=19 ∧ (side part true).card=20) ∨
    ((side part false).card=20 ∧ (side part true).card=19) := by omega
  rcases orientations with h | h
  · change (side part false).card*(side part true).card≤E.graph.edgeCount+76 at miss
    rw [h.1,h.2] at miss
    exact oriented_excludes G r shorter avoid stable dense E part false total proper h.1 h.2 miss
  change (side part false).card*(side part true).card≤E.graph.edgeCount+76 at miss
  rw [h.1,h.2] at miss
  exact oriented_excludes G r shorter avoid stable dense E part true total proper h.2 h.1 miss

set_option pp.fullNames true in
#check @excludes
#print axioms excludes

end Erdos556External.C13GirthNineFortyEight
