module
import all C13Order49ThreePentagonBudget
import all C13LateWindowSchedule
import all C13Order49ThreePentagonData
import all C13Order48ShoreSaving
import all C13Order47PureFinishes

/-! Christian Hissibini, private. Reflect the remaining three-rim ledger.
The checks range over shore sizes, edge deficits and three cut classes. -/
namespace Erdos556External.C13Order49ThreePentagonNumbers

open C13Order49ThreePentagonData (entry limit single)
open C13Order49ThreePentagonBudget (attachmentCeiling)
open C13Order48PathOrders (order)
open C13Order48ShoreSaving (saving)
set_option autoImplicit false
set_option maxRecDepth 32768
set_option maxHeartbeats 0

def path (a b e : Nat) : Nat := min 29 (order a b e)

def category (c : Nat) : Nat := min c 2

def singleShore (a b e : Nat) : Nat := 68-saving a b (a*b-e)-saving b a (a*b-e)

private def singleMarked (a b e p q : Nat) : Nat :=
  68-C13Order45PureNumbers.saving a b p (a*b-e)-C13Order45PureNumbers.saving b a q (a*b-e)

private def oneOK (a b e : Nat) : Bool :=
  decide (singleShore a b e≤single a e) ||
  (List.range (a+1)).all (fun p=>(List.range (b+1)).all (fun q=>
    decide (C13Order44PureNumbers.sidesDebt a b p q≤a*b-e→singleMarked a b e p q≤single a e)))

private def pairOK (a b e k : Nat) : Bool :=
  match entry a e k with
  | none => true
  | some (P,cap) => C13Order49ThresholdCheck.verify a b (a*b-e) k P cap

def cutCeiling (i j k : Nat) : Nat :=
  let big := (if i=2 then 1 else 0)+(if j=2 then 1 else 0)+(if k=2 then 1 else 0)
  if big=2 then 16+i+j+k-4 else min 20 ((if i=2 then 10 else i)+(if j=2 then 10 else j)+(if k=2 then 10 else k))

private def score (a b e i j k : Nat) : Nat :=
  let q := path a b e
  let raw := 204-C13LateWindowSchedule.credit 3 3 q
  if 18≤q then
    let one := min (single a e) (68-C13PentagonMotifWindows.credit 0 q)
    e+15+cutCeiling i j k+min raw (attachmentCeiling 34 q one i j k (limit a e))
  else
    e+15+cutCeiling i j k+raw

private def numerical (a b e : Nat) : Bool :=
  (List.range 3).all fun i=>(List.range 3).all fun j=>(List.range 3).all fun k=>decide (score a b e i j k<392)

private def oneRow (a : Nat) : Bool :=
  let b := 34-a
  (List.range (a*b+1)).all fun e=>if 18≤path a b e then oneOK a b e else true

private def pairRow (a : Nat) : Bool :=
  let b := 34-a
  (List.range (a*b+1)).all fun e=>(List.range 3).all fun k=>pairOK a b e k

private def totalsRow (a : Nat) : Bool :=
  let b := 34-a
  (List.range (a*b+1)).all (numerical a b)

private theorem ones : ∀ a : Fin 4,oneRow (a.val+14)=true := by decide +kernel
private theorem pairs : ∀ a : Fin 4,pairRow (a.val+14)=true := by decide +kernel
private theorem totals : ∀ a : Fin 4,totalsRow (a.val+14)=true := by decide +kernel

theorem single_limit (a b e p q : Nat) (aLow : 14≤a) (aHigh : a≤17) (sum : a+b=34)
    (fit : e≤a*b) (long : 18≤path a b e) (pFit : p≤a) (qFit : q≤b)
    (debt : C13Order44PureNumbers.sidesDebt a b p q≤a*b-e) :
    min (singleShore a b e) (singleMarked a b e p q)≤single a e := by
  have eq : a-14+14=a := by omega
  have row := ones ⟨a-14,by omega⟩
  change oneRow (a-14+14)=true at row
  rw [eq] at row
  unfold oneRow at row
  rw [show 34-a=b by omega] at row
  have paid := List.all_eq_true.mp row e (List.mem_range.mpr (by omega))
  rw [ite_eq_left long] at paid
  rcases Bool.or_eq_true_iff.mp paid with h|h
  · exact (min_le_left ..).trans (of_decide_eq_true h)
  have first := List.all_eq_true.mp h p (List.mem_range.mpr (by omega))
  have last := List.all_eq_true.mp first q (List.mem_range.mpr (by omega))
  exact (min_le_right ..).trans ((of_decide_eq_true last : _ → _) debt)

theorem pair_limit (a b e k : Nat) (aLow : 14≤a) (aHigh : a≤17) (sum : a+b=34)
    (fit : e≤a*b) (kFit : k≤2) {P : C13Order48PairNumbers.Parameters} {cap : Nat}
    (some : entry a e k=Option.some (P,cap)) :
    C13Order49ThresholdCheck.verify a b (a*b-e) k P cap=true := by
  have eq : a-14+14=a := by omega
  have row := pairs ⟨a-14,by omega⟩
  change pairRow (a-14+14)=true at row
  rw [eq] at row
  unfold pairRow at row
  rw [show 34-a=b by omega] at row
  have paid := List.all_eq_true.mp row e (List.mem_range.mpr (by omega))
  have last := List.all_eq_true.mp paid k (List.mem_range.mpr (by omega))
  simpa only [pairOK,some] using last

theorem last (a b e i j k : Nat) (aLow : 14≤a) (aHigh : a≤17) (sum : a+b=34)
    (fit : e≤a*b) (iFit : i≤2) (jFit : j≤2) (kFit : k≤2) :
    (if 18≤path a b e then
      e+15+cutCeiling i j k+min (204-C13LateWindowSchedule.credit 3 3 (path a b e))
        (attachmentCeiling 34 (path a b e)
          (min (single a e) (68-C13PentagonMotifWindows.credit 0 (path a b e))) i j k (limit a e))
     else e+15+cutCeiling i j k+(204-C13LateWindowSchedule.credit 3 3 (path a b e))) <392 := by
  have eq : a-14+14=a := by omega
  have row := totals ⟨a-14,by omega⟩
  change totalsRow (a-14+14)=true at row
  rw [eq] at row
  unfold totalsRow at row
  rw [show 34-a=b by omega] at row
  have h := List.all_eq_true.mp row e (List.mem_range.mpr (by omega))
  have I := List.all_eq_true.mp h i (List.mem_range.mpr (by omega))
  have J := List.all_eq_true.mp I j (List.mem_range.mpr (by omega))
  exact of_decide_eq_true (List.all_eq_true.mp J k (List.mem_range.mpr (by omega)))

#print axioms single_limit
#print axioms pair_limit
#print axioms last
end Erdos556External.C13Order49ThreePentagonNumbers

