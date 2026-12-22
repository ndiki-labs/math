module
public meta import Lean.PrivateName
import all C13Order47AttachmentSums
import all C13FiveLeastEvenReturns

/-! Christian Hissibini, private. Recruit the order-48 same-shore
eight-edge returns from the actual missing edges. -/
namespace Erdos556External.C13Order48ShoreSaving

open RamseyC9 C13BipartiteDefects
open scoped BigOperators
set_option autoImplicit false
set_option maxRecDepth 16384

macro "lateFiveGood%" name:ident : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `C13FiveLeastDeficient name.getId))
macro "lateShoreRow%" name:ident : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `C13BipartiteDefects name.getId))
macro "lateShoreErase%" name:ident : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `C13TerminalShoreRoutes name.getId))

def saving (a b d : Nat) : Nat :=
  let h := d/(a-4)
  if 5≤a ∧ 2*h+4≤b then a-d/(b-h-1)-1 else 0

abbrev AllEight {m : Nat} (H : Graph m) (U : Finset (Fin m)) : Prop :=
  ∀ {x y},x∈U→y∈U→x≠y→Nonempty (H.SimplePath 8 x y)

private theorem routes8 {m : Nat} (H : Graph m) (part : Fin m→Bool) (c : Bool)
    (A U : Finset (Fin m)) (subA : A⊆side part c) (subU : U⊆side part c)
    (h : Nat) (margin : 2*h+4≤(side part (!c)).card)
    (helper : ∀ v∈A,(defects H part c v).card≤h)
    (endpoints : ∀ v∈U,h+2≤H.degreeIn (sideList part (!c)) v)
    (space : ∀ {x y},x∈U→y∈U→x≠y→3≤((A.erase x).erase y).card) : AllEight H U := by
  intro x y hx hy ne
  let R := (A.erase x).erase y
  have mem (v : Fin m) (hv : v∈R) : v∈A ∧ v≠x ∧ v≠y := by
    obtain ⟨hy,h⟩ := Finset.mem_erase.mp hv
    obtain ⟨hx,h⟩ := Finset.mem_erase.mp h
    exact ⟨h,hx,hy⟩
  have row (v : Fin m) (hv : v∈R) :
      (side part (!c)).card≤H.degreeIn (sideList part (!c)) v+h := by
    have h := helper v (mem v hv).1
    have exact := (lateShoreRow% Erdos556External.C13BipartiteDefects.row_total) H part c v
    omega
  apply C13TerminalEvenRoutes.from_shore_pool H part c 3 (by decide) x y (subU hx) (subU hy)
    ne R (space hx hy ne) (fun v hv=>subA (mem v hv).1) (fun v hv=>(mem v hv).2)
  · intro v hv
    have hV := row v hv
    have hX := endpoints x hx
    omega
  · intro v hv
    have hV := row v hv
    have hY := endpoints y hy
    omega
  intro u hu v hv
  have hU := row u hu
  have hV := row v hv
  omega

theorem select {m : Nat} (H : Graph m) (part : Fin m→Bool) (c : Bool) (d : Nat)
    (bill : (∑ x∈side part c,(defects H part c x).card)≤d) :
    ∃ U : Finset (Fin m),U⊆side part c ∧ AllEight H U ∧
      saving (side part c).card (side part (!c)).card d≤U.card-1 := by
  classical
  let S := side part c
  let a := S.card
  let b := (side part (!c)).card
  let h := d/(a-4)
  by_cases fit : 5≤a ∧ 2*h+4≤b
  · let A := S.filter (fun x=>(defects H part c x).card≤h)
    let U := C13TerminalMarking.retained H part c (h+2)
    let D := C13TerminalMarking.weak H part c (h+2)
    have threshold : d<(h+1)*(a-4) :=
      (Nat.div_lt_iff_lt_mul (by omega : 0<a-4)).mp (Nat.lt_succ_self _)
    have aRoom : 5≤A.card :=
      (lateFiveGood% Erdos556External.C13FiveLeastDeficient.count_good) S
        (fun x=>(defects H part c x).card) h d bill threshold
    have ASub : A⊆S := Finset.filter_subset _ _
    have USub : U⊆S := Finset.filter_subset _ _
    have DSub : D⊆S := Finset.filter_subset _ _
    have helper (v : Fin m) (hv : v∈A) : (defects H part c v).card≤h := (Finset.mem_filter.mp hv).2
    have endpoint (v : Fin m) (hv : v∈U) : h+2≤H.degreeIn (sideList part (!c)) v := (Finset.mem_filter.mp hv).2
    have room {x y : Fin m} (_ : x∈U) (_ : y∈U) (_ : x≠y) : 3≤((A.erase x).erase y).card := by
      have ex := (lateShoreErase% Erdos556External.C13TerminalShoreRoutes.erase_cost) A x
      have ey := (lateShoreErase% Erdos556External.C13TerminalShoreRoutes.erase_cost) (A.erase x) y
      omega
    have low (v : Fin m) (hv : v∈D) : b-h-1≤(defects H part c v).card := by
      have d := (Finset.mem_filter.mp hv).2
      have row := (lateShoreRow% Erdos556External.C13BipartiteDefects.row_total) H part c v
      change _+_=b at row
      omega
    have loss := Finset.sum_le_sum (s:=D) low
    rw [Finset.sum_const,Nat.nsmul_eq_mul] at loss
    have used := (loss.trans (Finset.sum_le_sum_of_subset DSub)).trans bill
    have many : D.card≤d/(b-h-1) := (Nat.le_div_iff_mul_le (by omega)).mpr used
    have uCount : U.card=a-D.card := C13TerminalMarking.retained_card H part c (h+2)
    refine ⟨U,USub,routes8 H part c A U ASub USub h fit.2 helper endpoint @room,?_⟩
    unfold saving
    change (if 5≤a ∧ 2*h+4≤b then a-d/(b-h-1)-1 else 0)≤U.card-1
    rw [ite_eq_left fit,uCount]
    omega
  refine ⟨∅,Finset.empty_subset _,(fun hx _ _=>False.elim (Finset.notMem_empty _ hx)),?_⟩
  unfold saving
  change (if 5≤a ∧ 2*h+4≤b then a-d/(b-h-1)-1 else 0)≤_
  rw [ite_eq_right fit]
  exact Nat.zero_le _

theorem last_four {m : Nat} (H : Graph m) (part : Fin m→Bool) (c : Bool)
    (a : (side part c).card=17) (b : (side part (!c)).card=11)
    (bill : (∑ x∈side part c,(defects H part c x).card)≤52) :
    ∃ U : Finset (Fin m),U⊆side part c ∧ AllEight H U ∧ 9≤U.card-1 := by
  classical
  let S := side part c
  let A := S.filter (fun x=>(defects H part c x).card≤3)
  let D := S.filter (fun x=>3<(defects H part c x).card)
  have ASub : A⊆S := Finset.filter_subset _ _
  have DSub : D⊆S := Finset.filter_subset _ _
  have exact : A.card+D.card=17 := by
    have disjoint : Disjoint A D := Finset.disjoint_left.mpr (by
      intro x hx hy
      exact Nat.not_le_of_lt (Finset.mem_filter.mp hy).2 (Finset.mem_filter.mp hx).2)
    have cover : A∪D=S := by
      ext x
      by_cases h : (defects H part c x).card≤3
      · simp [A,D,h,Nat.not_lt_of_ge h]
      simp [A,D,h,Nat.lt_of_not_ge h]
    rw [←Finset.card_union_of_disjoint disjoint,cover]
    exact a
  have help (x : Fin m) (hx : x∈A) : (defects H part c x).card≤3 := (Finset.mem_filter.mp hx).2
  by_cases five : 5≤A.card
  · let U := C13TerminalMarking.retained H part c 5
    let E := C13TerminalMarking.weak H part c 5
    have USub : U⊆S := Finset.filter_subset _ _
    have ESub : E⊆S := Finset.filter_subset _ _
    have uCount : U.card=17-E.card := by rw [C13TerminalMarking.retained_card,a]
    have low (x : Fin m) (hx : x∈E) : 7≤(defects H part c x).card := by
      have h := (Finset.mem_filter.mp hx).2
      have row := (lateShoreRow% Erdos556External.C13BipartiteDefects.row_total) H part c x
      omega
    have paid := Finset.sum_le_sum (s:=E) low
    rw [Finset.sum_const,Nat.nsmul_eq_mul] at paid
    have upper := (paid.trans (Finset.sum_le_sum_of_subset ESub)).trans bill
    refine ⟨U,USub,?_,by omega⟩
    apply routes8 H part c A U ASub USub 3 (by omega) help
      (fun x hx=>(Finset.mem_filter.mp hx).2)
    intro x y hx hy ne
    have ex := (lateShoreErase% Erdos556External.C13TerminalShoreRoutes.erase_cost) A x
    have ey := (lateShoreErase% Erdos556External.C13TerminalShoreRoutes.erase_cost) (A.erase x) y
    omega
  have debt4 (x : Fin m) (hx : x∈D) : 4≤(defects H part c x).card := (Finset.mem_filter.mp hx).2
  have paid := Finset.sum_le_sum (s:=D) debt4
  rw [Finset.sum_const,Nat.nsmul_eq_mul] at paid
  have upper := (paid.trans (Finset.sum_le_sum_of_subset DSub)).trans bill
  have dSize : D.card=13 := by omega
  have aSize : A.card=4 := by omega
  have endpoint (x : Fin m) (hx : x∈D) : 3+2≤H.degreeIn (sideList part (!c)) x := by
    have counted := Finset.sum_le_sum (s:=D.erase x) (fun y hy=>debt4 y (Finset.mem_erase.mp hy).2)
    rw [Finset.sum_const,Nat.nsmul_eq_mul,Finset.card_erase_of_mem hx,dSize] at counted
    have divided := Finset.sum_erase_add D (fun v=>(defects H part c v).card) hx
    have bound := (Finset.sum_le_sum_of_subset (f:=fun v=>(defects H part c v).card) DSub).trans bill
    have row := (lateShoreRow% Erdos556External.C13BipartiteDefects.row_total) H part c x
    omega
  refine ⟨D,DSub,?_,by omega⟩
  apply routes8 H part c A D ASub DSub 3 (by omega) help endpoint
  intro x y hx hy ne
  have invisible (v : Fin m) (hv : v∈D) : v∉A :=
    fun h=>Nat.not_le_of_lt (Finset.mem_filter.mp hv).2 (help v h)
  rw [Finset.erase_eq_of_notMem (invisible x hx),Finset.erase_eq_of_notMem (invisible y hy),aSize]
  decide

#print axioms select
#print axioms last_four
end Erdos556External.C13Order48ShoreSaving

