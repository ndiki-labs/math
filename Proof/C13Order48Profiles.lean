module
import all C13Order48PathOrders
import all C13Order48ShoreSaving
import all C13LateMixedBudget
import all C13LateOppositeRoutes

/-! Christian Hissibini, private. Check the order-48 profiles against the
selected physical cut, window and marked-shore bounds. -/
namespace Erdos556External.C13Order48Profiles

open C13TerminalChain C13TerminalCutNumbers
open C13Order46Numbers (pentagons tail)
open C13Order44PureNumbers (sidesDebt)
open C13Order45PureNumbers (saving)
open C13Order47OppositeCharge (debt ready)
open C13OppositeTerminalBudget (rate)
set_option autoImplicit false
set_option maxRecDepth 32768
set_option maxHeartbeats 0

def gain (p q a b i : Nat) : Nat :=
  5*C13LateMixedBudget.missing p a b i+2*C13LateWindowSchedule.credit p (a-b) q

def gains (p q : Nat) : List Nat :=
  (List.range (p+1)).flatMap (fun a=>(List.range (a+1)).flatMap (fun b=>
    (List.range (a+1)).filterMap (fun i =>
      if i≤p-b ∧ a+(p-b)≤p+i then some (gain p q a b i) else none)))

def leastGain (p q : Nat) : Nat := (gains p q).foldl min 10000

private theorem fold_below (xs : List Nat) (s : Nat) : xs.foldl min s≤s := by
  induction xs generalizing s with
  | nil => rfl
  | cons x rest ih => exact (ih _).trans (Nat.min_le_left _ _)

private theorem fold_member (xs : List Nat) (s x : Nat) (hx : x∈xs) : xs.foldl min s≤x := by
  induction xs generalizing s with
  | nil => simp at hx
  | cons y rest ih =>
    rcases List.mem_cons.mp hx with same|mem
    · subst x
      exact (fold_below rest _).trans (Nat.min_le_right _ _)
    exact ih _ mem

theorem least_gain (p q a b i : Nat) (aFit : a≤p) (bFit : b≤a) (iA : i≤a)
    (iB : i≤p-b) (union : a+(p-b)≤p+i) : leastGain p q≤gain p q a b i := by
  apply fold_member
  apply List.mem_flatMap.mpr
  refine ⟨a,List.mem_range.mpr (by omega),?_⟩
  apply List.mem_flatMap.mpr
  refine ⟨b,List.mem_range.mpr (by omega),?_⟩
  apply List.mem_filterMap.mpr
  refine ⟨i,List.mem_range.mpr (by omega),by simp [iB,union]⟩

def raw (f : Frame) (a b : Nat) : Nat :=
  a*b+C13Order47MixedLedger.packing (pentagons f) (tail f)+f.removed.length*(2*f.left)
def common (f : Frame) (a b d : Nat) : Nat :=
  a*b-d+C13Order47MixedLedger.packing (pentagons f) (tail f)+f.removed.length*(2*f.left)
def marked (f : Frame) (a b d p q : Nat) : Nat :=
  a*b-d+C13Order47MixedLedger.packing (pentagons f) (tail f)+
    f.removed.length*(2*f.left-saving a b p d-saving b a q d)
def prescribed (f : Frame) (a b d : Nat) : Nat :=
  a*b-d+C13Order47MixedLedger.packing (pentagons f) (tail f)+
    pentagons f*(2*f.left-C13Order48ShoreSaving.saving a b d-C13Order48ShoreSaving.saving b a d)
      +(tail f).length*(2*f.left)

def tol (f : Frame) : Nat := if pentagons f=3 then 4 else 5

abbrev Two (f : Frame) : Prop := f.removed=[5,5]
abbrev Four (f : Frame) (a b d : Nat) : Prop := f.removed=[5,5,5,5] ∧ a=11 ∧ b=17 ∧ d=52
abbrev Cross (f : Frame) : Prop := f.removed=[5,7] ∨ f.removed=[5,9] ∨ f.removed=[5,5,5]

def crossLine (f : Frame) (a b d : Nat) : Bool :=
  (List.range (a+1)).all (fun p=>(List.range (b+1)).all (fun q=>
    decide (debt 5 (tol f) p q≤d →
      ready a b 5 (tol f) (a-p) (b-q) ∧
      a*b-d+C13HeavyMixedBudget.packing (pentagons f) (tail f)+f.removed.length*rate f.left (a-p) (b-q)<391)))

abbrev End (f : Frame) (a b d : Nat) : Prop :=
  Two f ∨ Four f a b d ∨ (Cross f ∧ 5≤b ∧ tol f≤a ∧ crossLine f a b d=true)

private def gainTable : List (List Nat) :=
  (List.range 10).map (fun p=>(List.range 50).map (leastGain p))

private def settledByMark (f : Frame) (a b d : Nat) : Bool :=
  decide (4≤a) && (List.range (a+1)).all (fun p=>(List.range (b+1)).all (fun q=>
    decide (sidesDebt a b p q≤d → marked f a b d p q<391)))

private def stepTest (caps : List (List Nat)) (f : Frame) (a b d : Nat) : Bool :=
  let p := pentagons f
  let q := C13Order48PathOrders.order a b (a*b-d)
  if 4*f.left<a*b-d ∧ common f a b d-2*p<391 then true else
  if prescribed f a b d<391 then true else
  if 2*(a*b-d)+C13LateMixedBudget.packingTwice p (tail f)+4*(f.left*f.removed.length)<
    782+((caps.getD p []).getD q 0) then true else
  decide (End f a b d) || settledByMark f a b d

private def rows (caps : List (List Nat)) (f : Frame) (a : Nat) : Bool :=
  let b := f.left-a
  if a+b=f.left ∧ a≤b ∧ b≤20 ∧ f.edges≤a*b ∧ 391≤raw f a b then
    decide (0<f.left ∧ C13Order46Numbers.short f) &&
      (List.range (min (a*b-f.edges) (raw f a b-391)+1)).all (stepTest caps f a b)
  else true

private def frames : List Frame := (reachable 9 (origin 48 5)).eraseDups

private theorem checked : frames.all (fun f=>
    decide (C13Order46Numbers.shape f ∧ pentagons f≤9) &&
      (if 2≤f.removed.length then (List.range 21).all (rows gainTable f) else true))=true := by
  decide +kernel

private theorem audit (f : Frame) (seen : f∈reachable 9 (origin 48 5)) :
    (decide (C13Order46Numbers.shape f ∧ pentagons f≤9) &&
      (if 2≤f.removed.length then (List.range 21).all (rows gainTable f) else true))=true :=
  List.all_eq_true.mp checked f (List.mem_eraseDups.mpr seen)

theorem shape (f : Frame) (seen : f∈reachable 9 (origin 48 5)) :
    C13Order46Numbers.shape f ∧ pentagons f≤9 :=
  of_decide_eq_true (Bool.and_eq_true_iff.mp (audit f seen)).1

theorem row (f : Frame) (seen : f∈reachable 9 (origin 48 5)) (many : 2≤f.removed.length)
    (a b : Nat) (summed : a+b=f.left) (sorted : a≤b) (small : b≤20)
    (fit : f.edges≤a*b) (coarse : 391≤raw f a b) :
    (0<f.left ∧ C13Order46Numbers.short f) ∧ ∀ d,
      d≤a*b-f.edges → 391+d≤raw f a b →
      let p := pentagons f
      let q := C13Order48PathOrders.order a b (a*b-d)
      q≤49 →
      (4*f.left<a*b-d → 391≤common f a b d-2*p) →
      391≤prescribed f a b d →
      782+leastGain p q≤2*(a*b-d)+C13LateMixedBudget.packingTwice p (tail f)+4*(f.left*f.removed.length) →
      End f a b d ∨ (4≤a ∧ ∀ u v,u≤a→v≤b→sidesDebt a b u v≤d → marked f a b d u v<391) := by
  have all := (Bool.and_eq_true_iff.mp (audit f seen)).2
  rw [ite_eq_left many] at all
  have atA := List.all_eq_true.mp all a (List.mem_range.mpr (by omega))
  unfold rows at atA
  rw [show f.left-a=b by omega,ite_eq_left ⟨summed,sorted,small,fit,coarse⟩] at atA
  obtain ⟨pre,ranges⟩ := Bool.and_eq_true_iff.mp atA
  refine ⟨of_decide_eq_true pre,?_⟩
  intro d smallD coarseD p q qFit windows shores gain
  have rangeD : d≤min (a*b-f.edges) (raw f a b-391) := le_min smallD (by omega)
  have checkedD := List.all_eq_true.mp ranges d (List.mem_range.mpr (by omega))
  have index : (gainTable.getD p []).getD q 0=leastGain p q := by
    have pFit : p<10 := Nat.lt_succ_of_le (shape f seen).2
    simp [gainTable,List.getD_eq_getElem?_getD,List.getElem?_map,
      List.getElem?_range pFit,List.getElem?_range (by omega : q<50)]
  unfold stepTest at checkedD
  have w : ¬(4*f.left<a*b-d ∧ common f a b d-2*p<391) := fun h=>Nat.not_lt_of_ge (windows h.1) h.2
  change (if 4*f.left<a*b-d ∧ common f a b d-2*p<391 then true else
    if prescribed f a b d<391 then true else
    if 2*(a*b-d)+C13LateMixedBudget.packingTwice p (tail f)+4*(f.left*f.removed.length)<782+
      (gainTable.getD p []).getD q 0 then true else decide (End f a b d) || settledByMark f a b d)=true at checkedD
  rw [ite_eq_right w,ite_eq_right (Nat.not_lt_of_ge shores),index,ite_eq_right (Nat.not_lt_of_ge gain)] at checkedD
  rcases Bool.or_eq_true_iff.mp checkedD with final|markedOnly
  · exact Or.inl (of_decide_eq_true final)
  unfold settledByMark at markedOnly
  obtain ⟨size,checks⟩ := Bool.and_eq_true_iff.mp markedOnly
  refine Or.inr ⟨of_decide_eq_true size,fun u v hu hv paid=>?_⟩
  have atU := List.all_eq_true.mp checks u (List.mem_range.mpr (by omega))
  have atV := List.all_eq_true.mp atU v (List.mem_range.mpr (by omega))
  exact (of_decide_eq_true atV : _ → _) paid

theorem cross (f : Frame) (a b d p q : Nat) (checked : crossLine f a b d=true)
    (left : p≤a) (right : q≤b) (spent : debt 5 (tol f) p q≤d) :
    ready a b 5 (tol f) (a-p) (b-q) ∧
      a*b-d+C13HeavyMixedBudget.packing (pentagons f) (tail f)+f.removed.length*rate f.left (a-p) (b-q)<391 := by
  have hp := List.all_eq_true.mp checked p (List.mem_range.mpr (by omega))
  have hq := List.all_eq_true.mp hp q (List.mem_range.mpr (by omega))
  exact (of_decide_eq_true hq : _ → _) spent

#print axioms shape
#print axioms row
#print axioms least_gain
#print axioms cross
end Erdos556External.C13Order48Profiles

