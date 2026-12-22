module
import all C13Order48Profiles
import all C13Order49MixedLedger

/-! Christian Hissibini, private. Check the order-49 mixed profiles against the
selected physical cut, window and marked-shore bounds. -/
namespace Erdos556External.C13Order49MixedProfiles

open C13TerminalChain C13TerminalCutNumbers
open C13Order46Numbers (pentagons tail)
open C13Order44PureNumbers (sidesDebt)
open C13Order45PureNumbers (saving)
open C13Order47OppositeCharge (debt ready)
open C13OppositeTerminalBudget (rate)
set_option autoImplicit false
set_option maxRecDepth 32768
set_option maxHeartbeats 0

open C13Order48Profiles (leastGain)

def raw (f : Frame) (a b : Nat) : Nat :=
  a*b+C13Order49MixedLedger.packing (pentagons f) (tail f)+f.removed.length*(2*f.left)
def common (f : Frame) (a b d : Nat) : Nat :=
  a*b-d+C13Order49MixedLedger.packing (pentagons f) (tail f)+f.removed.length*(2*f.left)
def marked (f : Frame) (a b d p q : Nat) : Nat :=
  a*b-d+C13Order49MixedLedger.packing (pentagons f) (tail f)+
    f.removed.length*(2*f.left-saving a b p d-saving b a q d)
def prescribed (f : Frame) (a b d : Nat) : Nat :=
  a*b-d+C13Order49MixedLedger.packing (pentagons f) (tail f)+
    pentagons f*(2*f.left-C13Order48ShoreSaving.saving a b d-C13Order48ShoreSaving.saving b a d)
      +(tail f).length*(2*f.left)

abbrev Residue (f : Frame) (a d : Nat) : Prop :=
  (f.removed=[5,7] ∧ (a=17 ∧ d≤102 ∨ a=18 ∧ d≤106)) ∨
  (f.removed=[5,5,7] ∧ (a=13 ∧ 48≤d ∧ d≤73 ∨ a=14 ∧ 50≤d ∧ d≤74 ∨
    a=15 ∧ 54≤d ∧ d≤81 ∨ a=16 ∧ 60≤d ∧ d≤82)) ∨
  (f.removed=[5,5,5,7] ∧ (a=11 ∧ 49≤d ∧ d≤54 ∨ a=13 ∧ d=50))

def crossLine (f : Frame) (a b d : Nat) (t : Fin 4) : Bool :=
  decide (5≤b ∧ t.val+3≤a) &&
  (List.range (a+1)).all (fun p=>(List.range (b+1)).all (fun q=>
    decide (debt 5 (t.val+3) p q≤d →
      ready a b 5 (t.val+3) (a-p) (b-q) ∧
      a*b-d+C13HeavyMixedBudget.packing (pentagons f) (tail f)+
      f.removed.length*rate f.left (a-p) (b-q)<392)))

abbrev Cross (f : Frame) (a b d : Nat) : Prop :=
  (tail f).all (·≤9)=true ∧ ∃ t : Fin 4,crossLine f a b d t=true

abbrev End (f : Frame) (a b d : Nat) : Prop := Residue f a d ∨ Cross f a b d

private def gainTable : List (List Nat) :=
  (List.range 10).map (fun p=>(List.range 50).map (leastGain p))

private def settledByMark (f : Frame) (a b d : Nat) : Bool :=
  decide (4≤a) && (List.range (a+1)).all (fun p=>(List.range (b+1)).all (fun q=>
    decide (sidesDebt a b p q≤d → marked f a b d p q<392)))

private def stepTest (caps : List (List Nat)) (f : Frame) (a b d : Nat) : Bool :=
  let p := pentagons f
  let q := C13Order48PathOrders.order a b (a*b-d)
  if 4*f.left<a*b-d ∧ common f a b d-2*p<392 then true else
  if prescribed f a b d<392 then true else
  if 2*(a*b-d)+C13LateMixedBudget.packingTwice p (tail f)+4*(f.left*f.removed.length)<
    784+((caps.getD p []).getD q 0) then true else
  decide (End f a b d) || settledByMark f a b d

private def rows (caps : List (List Nat)) (f : Frame) (a : Nat) : Bool :=
  let b := f.left-a
  if a+b=f.left ∧ a≤b ∧ b≤20 ∧ f.edges≤a*b ∧ 392≤raw f a b then
    decide (0<f.left ∧ C13Order46Numbers.short f) &&
      (List.range (min (a*b-f.edges) (raw f a b-392)+1)).all (stepTest caps f a b)
  else true

private def frames : List Frame := (reachable 9 (origin 49 5)).eraseDups

private def candidateFrames : List Frame := [
  ⟨37,218,[5, 7]⟩,
  ⟨35,220,[5, 9]⟩,
  ⟨33,222,[5, 11]⟩,
  ⟨32,145,[5, 5, 7]⟩,
  ⟨30,147,[5, 5, 9]⟩,
  ⟨28,149,[5, 5, 11]⟩,
  ⟨30,151,[5, 7, 7]⟩,
  ⟨28,153,[5, 7, 9]⟩,
  ⟨26,155,[5, 7, 11]⟩,
  ⟨27,82,[5, 5, 5, 7]⟩,
  ⟨25,84,[5, 5, 5, 9]⟩,
  ⟨23,86,[5, 5, 5, 11]⟩,
  ⟨25,88,[5, 5, 7, 7]⟩,
  ⟨23,90,[5, 5, 7, 9]⟩,
  ⟨23,98,[5, 7, 7, 7]⟩,
  ⟨21,100,[5, 7, 7, 9]⟩,
  ⟨22,29,[5, 5, 5, 5, 7]⟩,
  ⟨20,31,[5, 5, 5, 5, 9]⟩,
  ⟨20,35,[5, 5, 5, 7, 7]⟩,
  ⟨18,37,[5, 5, 5, 7, 9]⟩,
  ⟨18,45,[5, 5, 7, 7, 7]⟩,
  ⟨16,59,[5, 7, 7, 7, 7]⟩,
  ⟨17,0,[5, 5, 5, 5, 5, 7]⟩,
  ⟨15,0,[5, 5, 5, 5, 5, 9]⟩,
  ⟨15,0,[5, 5, 5, 5, 7, 7]⟩,
  ⟨13,2,[5, 5, 5, 7, 7, 7]⟩,
  ⟨12,0,[5, 5, 5, 5, 5, 5, 7]⟩]

private def viable (f : Frame) (a : Nat) : Prop :=
  let b := f.left-a
  a+b=f.left ∧ a≤b ∧ b≤20 ∧ f.edges≤a*b ∧ 392≤raw f a b

private instance (f : Frame) (a : Nat) : Decidable (viable f a) := by unfold viable;infer_instance

private theorem shapeCheck : frames.all (fun f=>
    decide (C13Order46Numbers.shape f ∧ pentagons f≤9))=true := by
  decide +kernel

private theorem coverage : frames.all (fun f=>
    if 2≤f.removed.length ∧ tail f≠[] then
      if (List.range 21).any (fun a=>decide (viable f a)) then decide (f∈candidateFrames) else true
    else true)=true := by decide +kernel

private theorem frame0 : (List.range 21).all (rows gainTable ⟨37,218,[5, 7]⟩)=true := by decide +kernel
private theorem frame1 : (List.range 21).all (rows gainTable ⟨35,220,[5, 9]⟩)=true := by decide +kernel
private theorem frame2 : (List.range 21).all (rows gainTable ⟨33,222,[5, 11]⟩)=true := by decide +kernel
private theorem frame3 : (List.range 21).all (rows gainTable ⟨32,145,[5, 5, 7]⟩)=true := by decide +kernel
private theorem frame4 : (List.range 21).all (rows gainTable ⟨30,147,[5, 5, 9]⟩)=true := by decide +kernel
private theorem frame5 : (List.range 21).all (rows gainTable ⟨28,149,[5, 5, 11]⟩)=true := by decide +kernel
private theorem frame6 : (List.range 21).all (rows gainTable ⟨30,151,[5, 7, 7]⟩)=true := by decide +kernel
private theorem frame7 : (List.range 21).all (rows gainTable ⟨28,153,[5, 7, 9]⟩)=true := by decide +kernel
private theorem frame8 : (List.range 21).all (rows gainTable ⟨26,155,[5, 7, 11]⟩)=true := by decide +kernel
private theorem frame9 : (List.range 21).all (rows gainTable ⟨27,82,[5, 5, 5, 7]⟩)=true := by decide +kernel
private theorem frame10 : (List.range 21).all (rows gainTable ⟨25,84,[5, 5, 5, 9]⟩)=true := by decide +kernel
private theorem frame11 : (List.range 21).all (rows gainTable ⟨23,86,[5, 5, 5, 11]⟩)=true := by decide +kernel
private theorem frame12 : (List.range 21).all (rows gainTable ⟨25,88,[5, 5, 7, 7]⟩)=true := by decide +kernel
private theorem frame13 : (List.range 21).all (rows gainTable ⟨23,90,[5, 5, 7, 9]⟩)=true := by decide +kernel
private theorem frame14 : (List.range 21).all (rows gainTable ⟨23,98,[5, 7, 7, 7]⟩)=true := by decide +kernel
private theorem frame15 : (List.range 21).all (rows gainTable ⟨21,100,[5, 7, 7, 9]⟩)=true := by decide +kernel
private theorem frame16 : (List.range 21).all (rows gainTable ⟨22,29,[5, 5, 5, 5, 7]⟩)=true := by decide +kernel
private theorem frame17 : (List.range 21).all (rows gainTable ⟨20,31,[5, 5, 5, 5, 9]⟩)=true := by decide +kernel
private theorem frame18 : (List.range 21).all (rows gainTable ⟨20,35,[5, 5, 5, 7, 7]⟩)=true := by decide +kernel
private theorem frame19 : (List.range 21).all (rows gainTable ⟨18,37,[5, 5, 5, 7, 9]⟩)=true := by decide +kernel
private theorem frame20 : (List.range 21).all (rows gainTable ⟨18,45,[5, 5, 7, 7, 7]⟩)=true := by decide +kernel
private theorem frame21 : (List.range 21).all (rows gainTable ⟨16,59,[5, 7, 7, 7, 7]⟩)=true := by decide +kernel
private theorem frame22 : (List.range 21).all (rows gainTable ⟨17,0,[5, 5, 5, 5, 5, 7]⟩)=true := by decide +kernel
private theorem frame23 : (List.range 21).all (rows gainTable ⟨15,0,[5, 5, 5, 5, 5, 9]⟩)=true := by decide +kernel
private theorem frame24 : (List.range 21).all (rows gainTable ⟨15,0,[5, 5, 5, 5, 7, 7]⟩)=true := by decide +kernel
private theorem frame25 : (List.range 21).all (rows gainTable ⟨13,2,[5, 5, 5, 7, 7, 7]⟩)=true := by decide +kernel
private theorem frame26 : (List.range 21).all (rows gainTable ⟨12,0,[5, 5, 5, 5, 5, 5, 7]⟩)=true := by decide +kernel

private theorem checked (f : Frame) (found : f∈candidateFrames) :
    (List.range 21).all (rows gainTable f)=true := by
  simp only [candidateFrames,List.mem_cons,List.not_mem_nil,or_false] at found
  rcases found with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact frame0
  · exact frame1
  · exact frame2
  · exact frame3
  · exact frame4
  · exact frame5
  · exact frame6
  · exact frame7
  · exact frame8
  · exact frame9
  · exact frame10
  · exact frame11
  · exact frame12
  · exact frame13
  · exact frame14
  · exact frame15
  · exact frame16
  · exact frame17
  · exact frame18
  · exact frame19
  · exact frame20
  · exact frame21
  · exact frame22
  · exact frame23
  · exact frame24
  · exact frame25
  · exact frame26

private theorem actual_check (f : Frame) (seen : f∈reachable 9 (origin 49 5)) (many : 2≤f.removed.length)
    (mixed : tail f≠[]) (a : Nat) (fit : a<21) (live : viable f a) :
    (List.range 21).all (rows gainTable f)=true := by
  have atom := List.all_eq_true.mp coverage f (List.mem_eraseDups.mpr seen)
  have any : (List.range 21).any (fun a=>decide (viable f a))=true :=
    List.any_eq_true.mpr ⟨a,List.mem_range.mpr fit,decide_eq_true live⟩
  rw [ite_eq_left ⟨many,mixed⟩,ite_eq_left any] at atom
  exact checked f (of_decide_eq_true atom)

theorem shape (f : Frame) (seen : f∈reachable 9 (origin 49 5)) :
    C13Order46Numbers.shape f ∧ pentagons f≤9 :=
  of_decide_eq_true (List.all_eq_true.mp shapeCheck f (List.mem_eraseDups.mpr seen))

theorem row (f : Frame) (seen : f∈reachable 9 (origin 49 5)) (many : 2≤f.removed.length) (mixed : tail f≠[])
    (a b : Nat) (summed : a+b=f.left) (sorted : a≤b) (small : b≤20)
    (fit : f.edges≤a*b) (coarse : 392≤raw f a b) :
    (0<f.left ∧ C13Order46Numbers.short f) ∧ ∀ d,
      d≤a*b-f.edges → 392+d≤raw f a b →
      let p := pentagons f
      let q := C13Order48PathOrders.order a b (a*b-d)
      q≤49 →
      (4*f.left<a*b-d → 392≤common f a b d-2*p) →
      392≤prescribed f a b d →
      784+leastGain p q≤2*(a*b-d)+C13LateMixedBudget.packingTwice p (tail f)+4*(f.left*f.removed.length) →
      End f a b d ∨ (4≤a ∧ ∀ u v,u≤a→v≤b→sidesDebt a b u v≤d → marked f a b d u v<392) := by
  have live : viable f a := by
    unfold viable
    rw [show f.left-a=b by omega]
    exact ⟨summed,sorted,small,fit,coarse⟩
  have all := actual_check f seen many mixed a (by omega) live
  have atA := List.all_eq_true.mp all a (List.mem_range.mpr (by omega))
  unfold rows at atA
  rw [show f.left-a=b by omega,ite_eq_left ⟨summed,sorted,small,fit,coarse⟩] at atA
  obtain ⟨pre,ranges⟩ := Bool.and_eq_true_iff.mp atA
  refine ⟨of_decide_eq_true pre,?_⟩
  intro d smallD coarseD p q qFit windows shores gain
  have rangeD : d≤min (a*b-f.edges) (raw f a b-392) := le_min smallD (by omega)
  have checkedD := List.all_eq_true.mp ranges d (List.mem_range.mpr (by omega))
  have index : (gainTable.getD p []).getD q 0=leastGain p q := by
    have pFit : p<10 := Nat.lt_succ_of_le (shape f seen).2
    simp [gainTable,List.getD_eq_getElem?_getD,List.getElem?_map,
      List.getElem?_range pFit,List.getElem?_range (by omega : q<50)]
  unfold stepTest at checkedD
  have w : ¬(4*f.left<a*b-d ∧ common f a b d-2*p<392) := fun h=>Nat.not_lt_of_ge (windows h.1) h.2
  change (if 4*f.left<a*b-d ∧ common f a b d-2*p<392 then true else
    if prescribed f a b d<392 then true else
    if 2*(a*b-d)+C13LateMixedBudget.packingTwice p (tail f)+4*(f.left*f.removed.length)<784+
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

theorem cross (f : Frame) (a b d p q : Nat) (t : Fin 4) (checked : crossLine f a b d t=true)
    (left : p≤a) (right : q≤b) (spent : debt 5 (t.val+3) p q≤d) :
    ready a b 5 (t.val+3) (a-p) (b-q) ∧
      a*b-d+C13HeavyMixedBudget.packing (pentagons f) (tail f)+
      f.removed.length*rate f.left (a-p) (b-q)<392 := by
  have constraints := (Bool.and_eq_true_iff.mp checked).2
  have hp := List.all_eq_true.mp constraints p (List.mem_range.mpr (by omega))
  have hq := List.all_eq_true.mp hp q (List.mem_range.mpr (by omega))
  exact (of_decide_eq_true hq : _ → _) spent

#print axioms shape
#print axioms row
#print axioms cross
end Erdos556External.C13Order49MixedProfiles
