module
public meta import Lean.PrivateName
import all C13SixThirtyProfiles

namespace Erdos556External.C13SixThirtyFastArithmetic

open RamseyC12 C12CliqueExteriorPaths C13CliqueRestrictedEar C13PathsOnDisjointSets
open C13CliqueSixLongBudget C13CliqueSixLongRows C13CliqueSixOffRows
open C13CliqueNineShortBudget C13SixMarkedReturnDebits C13SixChordCount C13SixChordRowLimits
open C13CliqueTenRowLedger (row directed_rows)
open C13CliqueSixPathContacts (ends)
open C12ShortCircumference (relation)
open C13PartitionEdgeLedger (directed symmetric)
open scoped Classical BigOperators
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 0

macro "closingThirtyBudget%" name:ident : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `C13SixThirtyProfiles name.getId))
macro "closingThirtyOldBudget%" name:ident : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `C13SixOrder47Budget name.getId))
abbrev fixed := (closingThirtyBudget% Erdos556External.C13SixThirtyProfiles.fixed)
abbrev markedCap := (closingThirtyBudget% Erdos556External.C13SixThirtyProfiles.markedCap)
abbrev rowLimit := (closingThirtyOldBudget% Erdos556External.C13SixOrder47Budget.rowLimit)
abbrev crossLimit := (closingThirtyOldBudget% Erdos556External.C13SixOrder47Budget.crossLimit)

def fastCap (k : Nat) : Nat :=
  (#[0,0,1,3,6,10,15,21,28,36,45,55,66,67,69,72,76,81,87,94,102,111,
    121,132,144,156,169,182,196,210,225,240] : Array Nat)[k]?.getD 0

theorem fastCap_exact : ∀ k : Fin 32,cap k.val=fastCap k.val := by decide +kernel

def lightLoss (t : Fin 6) : Nat :=
  max (6*(3-contactCap t.val 2)) (max (5*(3-contactCap t.val 3)) (4*(3-contactCap t.val 4)))

def eUpper (h active r : Nat) (rich two four big joined : Bool) : Nat :=
  let l := 30-h
  let eH := min ((RamseyC9.edgePairs h).length)
    (min (markedCap h rich two four) (if big then 5*h/2 else 9))
  let eL := min (fastCap l) (fastCap r+5*(l-r))
  let cut := min (min (min (h*l) (crossLimit 30 active)) (if two then h*l else l))
    (if joined then h*l else h*(l-r))
  min 211 (eH+eL+cut)

private def otherCost (h j : Nat) (t : Fin 6) (rich two four joined : Bool) : Nat :=
  min (rowLimit 30 j-(if rich then 18 else 0))
    (min ((4*30+4)-markLoss t h-max (if two then lengthLoss t 2 else 0) (if four then lengthLoss t 4 else 0))
      ((4*30+4)-(if joined then lightLoss t else 0)))

def costUpper (h j active : Nat) (t : Fin 6) (rich two four joined : Bool) : Nat :=
  min (otherCost h j t rich two four joined) (rowLimit 30 j-3*active)

private def totalUpper (h j r : Nat) (t : Fin 6) (rich two four big joined : Bool) : Nat :=
  let old := rowLimit 30 j
  let other := otherCost h j t rich two four joined
  let pivot := max 3 ((old-other)/3)
  let upper (a : Nat) := eUpper h a r rich two four big joined
  max (upper 0+other)
    (max (upper pivot+min other (old-3*pivot))
      (upper (pivot+1)+(old-3*(pivot+1))))

private theorem mono (h r a b : Nat) (rich two four big joined : Bool) (pos : 0<a) (ordered : a≤b) :
    eUpper h a r rich two four big joined≤eUpper h b r rich two four big joined := by
  have cut : crossLimit 30 a≤crossLimit 30 b := by
    change (if a=0 then C13CliqueSixActiveCut.emptyCap 30 else 2*30+a-6)≤
      (if b=0 then C13CliqueSixActiveCut.emptyCap 30 else 2*30+b-6)
    rw [ite_eq_right (by omega : a≠0),ite_eq_right (by omega : b≠0)]
    omega
  unfold eUpper
  refine min_le_min le_rfl (Nat.add_le_add_left ?_ _)
  exact min_le_min (min_le_min (min_le_min le_rfl cut) le_rfl) le_rfl

private theorem step (h r a b : Nat) (rich two four big joined : Bool) (pos : 0<a) (ordered : a≤b) :
    eUpper h b r rich two four big joined≤eUpper h a r rich two four big joined+(b-a) := by
  have cut : crossLimit 30 b≤crossLimit 30 a+(b-a) := by
    change (if b=0 then C13CliqueSixActiveCut.emptyCap 30 else 2*30+b-6)≤
      (if a=0 then C13CliqueSixActiveCut.emptyCap 30 else 2*30+a-6)+(b-a)
    rw [ite_eq_right (by omega : a≠0),ite_eq_right (by omega : b≠0)]
    omega
  have right (x y c : Nat) (bound : x≤y+(b-a)) :
      min c x≤min c y+(b-a) := by omega
  have left (x y c : Nat) (bound : x≤y+(b-a)) :
      min x c≤min y c+(b-a) := by omega
  unfold eUpper
  apply right
  have adj := left _ _ (if joined then h*(30-h) else h*(30-h-r))
    (left _ _ (if two then h*(30-h) else 30-h) (right _ _ (h*(30-h)) cut))
  omega

private theorem uniform (h j a r : Nat) (t : Fin 6) (rich two four big joined : Bool)
    (core : a=0 ∨ 3≤a) (canPay : 3*a≤rowLimit 30 j) : eUpper h a r rich two four big joined+costUpper h j a t rich two four joined≤
      totalUpper h j r t rich two four big joined := by
  let old := rowLimit 30 j
  let other := otherCost h j t rich two four joined
  let pivot := max 3 ((old-other)/3)
  let up (i : Nat) := eUpper h i r rich two four big joined
  let fee := costUpper h j a t rich two four joined
  change up a+fee≤max (up 0+other)
    (max (up pivot+min other (old-3*pivot)) (up (pivot+1)+(old-3*(pivot+1))))
  have feeOther : fee≤other := min_le_left _ _
  have feeOld : fee≤old-3*a := min_le_right _ _
  rcases core with rfl|live
  · exact (Nat.add_le_add_left feeOther _).trans (le_max_left _ _)
  have cap : 3≤pivot := le_max_left _ _
  by_cases lower : a≤pivot
  · have e := mono h r a pivot rich two four big joined (by omega) lower
    have priced : fee≤old-3*pivot := by
      by_cases same : pivot=3
      · have eq : a=pivot := by omega
        exact eq ▸ feeOld
      have place : pivot=(old-other)/3 := (max_eq_right (by unfold pivot at same;omega :
        3≤(old-other)/3))
      have easy : 3*pivot≤old-other := by rw [place];omega
      omega
    exact (Nat.add_le_add e (le_min feeOther priced)).trans ((le_max_left _ _).trans (le_max_right _ _))
  have late : pivot+1≤a := by omega
  have e := step h r (pivot+1) a rich two four big joined (by omega) late
  have tail : fee+(a-(pivot+1))≤old-3*(pivot+1) := by omega
  have sum : up a+fee≤up (pivot+1)+(old-3*(pivot+1)) := by
    change up a≤up (pivot+1)+(a-(pivot+1)) at e
    omega
  exact sum.trans ((le_max_right _ _).trans (le_max_right _ _))

private theorem fast_check :
    ∀ p : Fin 2,∀ h : Fin 4,∀ j : Fin 3,∀ t : Fin 6,∀ r : Fin 28,
    (r.val=0 ∨ 7≤r.val) → r.val≤27-h.val →
    ∀ rich two four big joined : Bool, (rich=true→h.val=3) →
    let length := 11+p.val
    let m := 3+h.val
    C13OddRimBudget.manuscriptFloor (length+37)≤fixed length m j.val t+
      totalUpper m j.val r.val t rich two four big joined →
    m=6 ∧ t=0 ∧ big=true ∧ joined=true := by decide +kernel

theorem estimates (p : Fin 2) (h : Fin 4) (j : Fin 3) (t : Fin 6) (active r : Fin 28)
    (core : active.val=0 ∨ (3≤active.val ∧ active.val≤27-h.val))
    (size : r.val=0 ∨ 7≤r.val) (fit : r.val≤27-h.val)
    (rich two four big joined : Bool) (richSize : rich=true→h.val=3)
    (dense : C13OddRimBudget.manuscriptFloor ((11+p.val)+37)≤fixed (11+p.val) (3+h.val) j.val t+
      eUpper (3+h.val) active.val r.val rich two four big joined+costUpper (3+h.val) j.val active.val t rich two four joined) :
    3+h.val=6 ∧ t=0 ∧ big=true ∧ joined=true := by
  have bound := uniform (3+h.val) j.val active.val r.val t rich two four big joined (core.imp id And.left)
    (by have small := active.isLt;change 3*active.val≤4*30+C13CliqueSixOffContacts.bonus 30 j.val;omega)
  exact fast_check p h j t r size fit rich two four big joined richSize
    (dense.trans (by simpa only [Nat.add_assoc] using Nat.add_le_add_left bound _))

theorem lastTable : ∀ p : Fin 2,∀ j : Fin 3,
    fixed (11+p.val) 6 j.val 0+(4*30+4-6)+211<C13OddRimBudget.manuscriptFloor (48+p.val) := by
  decide +kernel

end Erdos556External.C13SixThirtyFastArithmetic
