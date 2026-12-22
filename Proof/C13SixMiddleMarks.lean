module
import all C13ColourSixCoupledProfileFrontier

/-! Christian Hissibini, private. Empty-core, dense-light and
degree-five alternatives exclude the three intermediate marked counts. -/
namespace Erdos556External.C13SixMiddleMarks

open C13SixCoupledProfile C13SixThirtyFastArithmetic
open C13SixCoreRichBudget (cutCap lightCap)
open C13SixMarkedEndpointCounts (fourEdgeCap fourCredit)
open C13SixMarkedReturnDebits (markLoss lengthLoss)
open C13SixLightEndpointCounts (emptyBill edgeBill slotLoss)
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 0

private def count (i : Fin 3) : Nat := i.val+8
private def lightWidth (i : Fin 3) : Nat := 31-count i
private def threshold (i : Fin 3) : Nat := C13SixLightCircumference.cap (lightWidth i)
private def densePair (i : Fin 3) : Nat := ![175,162,121] i
private def eFloor (i : Fin 3) : Nat := threshold i-4

private theorem denseTable : ∀ i : Fin 3,∀ a : Fin 24, a.val≤lightWidth i → ∀ e : Fin 133,
    let b := lightWidth i-a.val
    threshold i<e.val→e.val≤a.val*b→e.val+C13SixDenseLight.estimate (count i) a.val b e.val≤densePair i := by
  decide +kernel

private theorem recruitTable : ∀ i : Fin 3,5≤lightWidth i ∧ emptyBill (lightWidth i) 5<eFloor i ∧
    ∀ s : Fin 24,6≤s.val→s.val≤lightWidth i→54≤count i*(lightWidth i-s.val)→
      edgeBill (lightWidth i) 5 s.val<eFloor i := by decide +kernel

def markEdges (h r q : Nat) (two : Bool) : Nat :=
  min (RamseyC9.edgePairs h).length (min (2*h+3*r)
    (min (fourEdgeCap h q) (if two then (RamseyC9.edgePairs h).length else h/2)))

private def crossEdges (i : Fin 3) (r c a : Nat) (two : Bool) : Nat :=
  min (min (count i*lightWidth i) (cutCap 31 r c a)) (if two then count i*lightWidth i else lightWidth i)

def markDebt (h r c q : Nat) (t : Fin 6) (two : Bool) : Nat :=
  max (max (18*r+3*c) (fourCredit h q t)) (markLoss t h+if two then lengthLoss t 2 else 0)

private def level (i : Fin 3) (r c a q : Nat) (t : Fin 6) (two : Bool) : Nat :=
  let h := count i
  let l := lightWidth i
  let light := min (fastCap l) (lightCap l c a)
  let plainLight := min light (threshold i)
  let cross := crossEdges i r c a two
  let H := markEdges h r q two
  let debtH := markDebt h r c q t two
  let value (pair loss : Nat) :=
    let edge := H+pair
    let debt := debtH+loss
    fixed 11 h 1 t+max (min 208 edge+(128-debt)) (min 223 edge+(124-debt))
  max (value (min (densePair i) (light+cross)) (3*a))
    (max (value (min (eFloor i-1) plainLight+cross) (3*a))
      (max (value (plainLight+min 53 cross) (3*a))
        (value (plainLight+cross) (max (3*a) (slotLoss 5 t)))))

private theorem finalTable : ∀ i : Fin 3,∀ r : Fin 2,∀ c : Fin 4,6*r.val+3*c.val≤count i →
    ∀ a : Fin 24,3*c.val≤a.val→a.val≤lightWidth i→(c.val=0↔a.val=0) →
    ∀ q : Fin 11,q.val≤count i→∀ t : Fin 6,∀ two : Bool,level i r.val c.val a.val q.val t two<392 := by
  decide +kernel

theorem end_max (h : Nat) (j : Fin 3) (t : Fin 6) : fixed 11 h j.val t≤fixed 11 h 1 t := by
  have test : ∀ j : Fin 3,C13SixEndsDebit.cap 11 j.val≤C13SixEndsDebit.cap 11 1 := by decide +kernel
  have high := test j
  change 15+11+C13SixChordCount.chordCap t+C13SixEndsDebit.cap 11 j.val+4*h≤
    15+11+C13SixChordCount.chordCap t+C13SixEndsDebit.cap 11 1+4*h
  omega

theorem excludes {h : Nat} (P : Actual h) (lower : 8≤h) (upper : h≤10) : False := by
  let i : Fin 3 := ⟨h-8,by omega⟩
  have hEq : count i=h := by change h-8+8=h;omega
  have lEq : lightWidth i=31-h := by unfold lightWidth;rw [hEq]
  have lFit : lightWidth i<24 := by rw [lEq];omega
  have shape := P.markedShape.1
  have qFit := P.markedShape.2
  have active := P.coreShape.1
  have activeUpper := P.coreShape.2.1
  have activeZero := P.coreShape.2.2
  have capCore := P.boundary.2
  have capLight := P.light
  have capH := P.inner
  obtain ⟨two,tH,tCut,tDebt⟩ : ∃ two : Bool,
      P.eH≤(if two then (RamseyC9.edgePairs h).length else h/2) ∧
      P.cut≤(if two then h*(31-h) else 31-h) ∧
      markLoss P.t h+(if two then lengthLoss P.t 2 else 0)≤P.cH := by
    rcases P.two with thin|gain
    · exact ⟨false,thin.1,thin.2,by
        have credit := P.markDebit
        unfold fourCredit at credit
        simp only [Bool.false_eq_true,ite_false,Nat.add_zero]
        omega⟩
    exact ⟨true,(le_min_iff.mp capH).1,(le_min_iff.mp capCore).1,gain⟩
  have top := finalTable i ⟨P.rich,by omega⟩ ⟨P.components,by omega⟩
    (by simpa only [hEq] using shape) ⟨P.active,by rw [lEq] at lFit;omega⟩
    active (by simpa only [lEq] using activeUpper) activeZero ⟨P.q,by omega⟩
    (by simpa only [hEq] using qFit) P.t two
  change level i P.rich P.components P.active P.q P.t two<392 at top
  let H := markEdges (count i) P.rich P.q two
  let C := crossEdges i P.rich P.components P.active two
  let L := min (fastCap (lightWidth i)) (lightCap (lightWidth i) P.components P.active)
  let N := min L (threshold i)
  let dH := markDebt (count i) P.rich P.components P.q P.t two
  have fitH : P.eH≤H := by
    unfold H markEdges
    rw [hEq]
    exact le_min (le_min_iff.mp capH).1 (le_min (le_min_iff.mp (le_min_iff.mp capH).2).1
      (le_min (le_min_iff.mp (le_min_iff.mp capH).2).2 tH))
  have fitC : P.cut≤C := by
    unfold C crossEdges
    rw [hEq,lEq]
    exact le_min capCore tCut
  have fitL : P.eL≤L := by unfold L;rw [lEq];exact capLight
  have mark : dH≤P.cH := by
    unfold dH markDebt
    rw [hEq]
    exact max_le P.markDebit tDebt
  let score (pair loss : Nat) :=
    fixed 11 (count i) 1 P.t+max (min 208 (H+pair)+(128-(dH+loss))) (min 223 (H+pair)+(124-(dH+loss)))
  have bound (pair loss : Nat) (joint : P.eL+P.cut≤pair) (credit : loss≤P.cL) : 392≤score pair loss := by
    have edges := P.split
    have cap := P.remaining
    have allFee := P.allFee
    have budget : 392≤fixed 11 (count i) P.j.val P.t+P.fee+P.total := by
      simpa only [hEq] using P.budget
    have endpoint := end_max (count i) P.j P.t
    change 392≤fixed 11 (count i) 1 P.t+
      max (min 208 (H+pair)+(128-(dH+loss))) (min 223 (H+pair)+(124-(dH+loss)))
    by_cases low : P.total≤208
    · have pick := le_max_left (min 208 (H+pair)+(128-(dH+loss))) (min 223 (H+pair)+(124-(dH+loss)))
      omega
    have paid := P.sparseFee (by omega : 208<P.total)
    have pick := le_max_right (min 208 (H+pair)+(128-(dH+loss))) (min 223 (H+pair)+(124-(dH+loss)))
    omega
  change max (score (min (densePair i) (L+C)) (3*P.active))
    (max (score (min (eFloor i-1) N+C) (3*P.active))
      (max (score (N+min 53 C) (3*P.active))
        (score (N+C) (max (3*P.active) (slotLoss 5 P.t)))))<392 at top
  by_cases dense : threshold i<P.eL
  · have thresholdLo : C13SixLightCircumference.cap (31-h)<P.eL := by simpa only [threshold,lEq] using dense
    obtain ⟨a,b,ab,eCap,cutCap⟩ := P.tightLight (by omega) thresholdLo
    have aFit : a≤lightWidth i := by rw [lEq];omega
    have eFit : P.eL<133 := by
      have eTop := (le_min_iff.mp capLight).1
      have table : ∀ i : Fin 3,fastCap (lightWidth i)≤132 := by decide +kernel
      have known := table i
      rw [lEq] at known
      omega
    have pair := denseTable i ⟨a,by omega⟩ aFit ⟨P.eL,eFit⟩ dense
      (by change P.eL≤a*(lightWidth i-a);rw [lEq,show 31-h-a=b by omega];exact eCap)
    change P.eL+C13SixDenseLight.estimate (count i) a (lightWidth i-a) P.eL≤densePair i at pair
    rw [hEq,lEq,show 31-h-a=b by omega] at pair
    have run := bound (min (densePair i) (L+C)) _ (le_min (by omega) (by omega)) P.lightDebit
    omega
  have normal : P.eL≤N := le_min fitL (by omega)
  by_cases smallEdge : P.eL<eFloor i
  · have run := bound (min (eFloor i-1) N+C) _ (by omega) P.lightDebit
    omega
  by_cases smallCut : P.cut<54
  · have run := bound (N+min 53 C) _ (by omega) P.lightDebit
    omega
  obtain ⟨fit,empty,join⟩ := recruitTable i
  have payment : slotLoss 5 P.t≤P.cL := by
    apply P.returns 5 (by decide) (lEq ▸ fit)
    · rw [←lEq];omega
    intro s low up edge
    by_contra! no
    have sFit : s<24 := by rw [lEq] at lFit;omega
    have poor := join ⟨s,sFit⟩ low (lEq.symm ▸ up)
      (by change 54≤count i*(lightWidth i-s);rw [hEq,lEq];omega)
    change edgeBill (lightWidth i) 5 s<eFloor i at poor
    rw [lEq] at poor
    omega
  have run := bound (N+C) (max (3*P.active) (slotLoss 5 P.t)) (by omega) (max_le P.lightDebit payment)
  omega

#print axioms excludes
end Erdos556External.C13SixMiddleMarks

