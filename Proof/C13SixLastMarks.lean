module
import all C13SixLargeLightCut

/-! Christian Hissibini, private. Close the last four marked counts by
combining the certified coupled profile with the large light block. -/
namespace Erdos556External.C13SixLastMarks

open C13SixCoupledProfile C13SixThirtyFastArithmetic
open C13SixCoreRichBudget (cutCap lightCap)
open C13SixMarkedEndpointCounts (fourEdgeCap fourCredit)
open C13SixMarkedReturnDebits (markLoss lengthLoss)
open C13SixLightEndpointCounts (emptyBill edgeBill slotLoss)
open C13SixMiddleMarks (markEdges markDebt end_max)
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 0

def gate (l b : Nat) : Nat :=
  max (C13SixLightLargeBlock.budget (b-1) (l-1))
    (max (C13SixDensePathShortcuts.threshold l) (3*l+l*(l-b)))

private def count (i : Fin 4) : Nat := i.val+4
private def lightWidth (i : Fin 4) : Nat := 31-count i
private def threshold (i : Fin 4) : Nat := C13SixLightCircumference.cap (lightWidth i)
private def densePair (i : Fin 4) : Nat := ![200,188,177,164] i
private def target (i : Fin 4) : Nat := ![25,25,24,23] i
private def better (i : Fin 4) : Nat := ![26,25,24,23] i
private def ceiling (i : Fin 4) : Nat := ![150,147,135,127] i
private def ceiling₂ (i : Fin 4) : Nat := ![159,147,135,127] i
private def eFloor (i : Fin 4) : Nat := ![144,137,131,125] i
private def cFloor (i : Fin 4) : Nat := ![50,48,54,56] i
private def degree (i : Fin 4) : Nat := ![5,6,5,5] i

private theorem denseTable : ∀ i : Fin 4,∀ a : Fin 28,a.val≤lightWidth i → ∀ de : Fin 12,
    let e := threshold i+1+de.val
    let b := lightWidth i-a.val
    e≤a.val*b→e+min (lightWidth i) (C13SixDenseLight.estimate (count i) a.val b e)≤densePair i := by
  decide +kernel

private theorem denseRange : ∀ i : Fin 4,fastCap (lightWidth i)≤threshold i+12 := by decide +kernel

private theorem recruitTable : ∀ i : Fin 4,3≤degree i ∧ degree i≤lightWidth i ∧
    emptyBill (lightWidth i) (degree i)<eFloor i ∧
    ∀ s : Fin 28,degree i+1≤s.val→s.val≤lightWidth i→cFloor i≤count i*(lightWidth i-s.val)→
      edgeBill (lightWidth i) (degree i) s.val<eFloor i := by decide +kernel

private theorem gates : ∀ i : Fin 4,gate (lightWidth i) (lightWidth i)≤threshold i ∧
    3≤target i ∧ count i≤target i ∧ target i≤lightWidth i ∧
    3≤better i ∧ count i≤better i ∧ better i≤lightWidth i ∧
    gate (lightWidth i) (target i)≤ceiling i ∧
    gate (lightWidth i) (better i)≤ceiling₂ i := by decide +kernel

private def crossEdges (i : Fin 4) (r c a : Nat) (two : Bool) : Nat :=
  min (min (count i*lightWidth i) (cutCap 31 r c a)) (if two then count i*lightWidth i else lightWidth i)

private def markedCap (h r : Nat) (someEnd two : Bool) : Nat :=
  min (markEdges h r h two) (if someEnd then (RamseyC9.edgePairs h).length else 3*h/2)

private def level (i : Fin 4) (r c a : Nat) (t : Fin 6) (someEnd two : Bool) : Nat :=
  let h := count i
  let l := lightWidth i
  let light := min (fastCap l) (lightCap l c a)
  let plainLight := min light (threshold i)
  let lowLight := min light (ceiling i)
  let cross := crossEdges i r c a two
  let H := markedCap h r someEnd two
  let debtH := markDebt h r c someEnd.toNat t two
  let value (pair loss : Nat) :=
    let edge := H+pair
    let debt := debtH+loss
    fixed 11 h 1 t+max (min 208 edge+(128-debt)) (min 223 edge+(124-debt))
  max (value (min (densePair i) (light+cross)) (3*a))
    (max (value (min plainLight (ceiling₂ i)+min cross (h*(l-target i)+target i)) (3*a))
      (max (value (plainLight+min cross (h*(l-better i)+better i)) (3*a))
        (max (value (min (eFloor i-1) lowLight+cross) (3*a))
          (max (value (lowLight+min (cFloor i-1) cross) (3*a))
            (value (lowLight+cross) (max (3*a) (slotLoss (degree i) t)))))))

private theorem finalTable : ∀ i : Fin 4,∀ r : Fin 2,∀ c : Fin 3,6*r.val+3*c.val≤count i →
    ∀ a : Fin 28,3*c.val≤a.val→a.val≤lightWidth i→(c.val=0↔a.val=0) →
    ∀ t : Fin 6,∀ someEnd two : Bool,level i r.val c.val a.val t someEnd two<392 := by
  decide +kernel

theorem closes {h : Nat} (P : Actual h) (upper : h≤7)
    (block : ∀ b : Nat,3≤b→h≤b→b≤31-h → gate (31-h) b<P.eL→P.cut≤h*(31-h-b)+b) : False := by
  have lower := P.hLow
  let i : Fin 4 := ⟨h-4,by omega⟩
  have hEq : count i=h := by change h-4+4=h;omega
  have lEq : lightWidth i=31-h := by unfold lightWidth;rw [hEq]
  have lFit : lightWidth i<28 := by rw [lEq];omega
  have localBlock (b : Nat) (size : 3≤b) (marks : count i≤b) (room : b≤lightWidth i)
      (cost : gate (lightWidth i) b<P.eL) : P.cut≤count i*(lightWidth i-b)+b := by
    simpa only [hEq,lEq] using block b size (hEq ▸ marks) (lEq ▸ room) (lEq ▸ cost)
  have shape := P.markedShape.1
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
  let someEnd := decide (0<P.q)
  have top := finalTable i ⟨P.rich,by omega⟩ ⟨P.components,by omega⟩
    (by simpa only [hEq] using shape) ⟨P.active,by rw [lEq] at lFit;omega⟩
    active (by simpa only [lEq] using activeUpper) activeZero P.t someEnd two
  change level i P.rich P.components P.active P.t someEnd two<392 at top
  let H := markedCap (count i) P.rich someEnd two
  let C := crossEdges i P.rich P.components P.active two
  let L := min (fastCap (lightWidth i)) (lightCap (lightWidth i) P.components P.active)
  let N := min L (threshold i)
  let small := min L (ceiling i)
  let dH := markDebt (count i) P.rich P.components someEnd.toNat P.t two
  have fitH : P.eH≤H := by
    unfold H markedCap
    rw [hEq]
    have first := (le_min_iff.mp capH).1
    have second := (le_min_iff.mp (le_min_iff.mp capH).2).1
    have third := (le_min_iff.mp (le_min_iff.mp capH).2).2
    have eq : fourEdgeCap h h=(RamseyC9.edgePairs h).length := by simp [fourEdgeCap]
    have full : P.eH≤markEdges h P.rich h two := by
      unfold markEdges
      rw [eq]
      exact le_min first (le_min second (le_min first tH))
    apply le_min full
    by_cases existsEnd : 0<P.q
    · simpa [someEnd,existsEnd] using first
    have no : P.q=0 := by omega
    rw [no] at third
    have empty : (RamseyC9.edgePairs 0).length=0 := rfl
    simpa [someEnd,existsEnd,fourEdgeCap,empty] using third
  have fitC : P.cut≤C := by unfold C crossEdges;rw [hEq,lEq];exact le_min capCore tCut
  have fitL : P.eL≤L := by unfold L;rw [lEq];exact capLight
  have mark : dH≤P.cH := by
    unfold dH markDebt
    rw [hEq]
    have qLower : someEnd.toNat≤P.q := by
      by_cases p : 0<P.q <;> simp [someEnd,p] <;> omega
    have first := (max_le_iff.mp P.markDebit).1
    have second := (max_le_iff.mp P.markDebit).2
    have changeLoss : fourCredit h someEnd.toNat P.t≤fourCredit h P.q P.t := by
      unfold fourCredit
      exact Nat.add_le_add_left (Nat.mul_le_mul_right _ qLower) _
    exact max_le (max_le first (changeLoss.trans second)) tDebt
  let score (pair loss : Nat) :=
    fixed 11 (count i) 1 P.t+max (min 208 (H+pair)+(128-(dH+loss))) (min 223 (H+pair)+(124-(dH+loss)))
  have bound (pair loss : Nat) (joint : P.eL+P.cut≤pair) (credit : loss≤P.cL) : 392≤score pair loss := by
    have edges := P.split
    have cap := P.remaining
    have allFee := P.allFee
    have budget : 392≤fixed 11 (count i) P.j.val P.t+P.fee+P.total := by
      simpa only [hEq] using P.budget
    have endpoint := end_max (count i) P.j P.t
    have totalFits : P.total≤H+pair := by clear * - edges fitH joint; omega
    have debtFits : P.cH+P.cL≥dH+loss := Nat.add_le_add mark credit
    clear * - budget endpoint allFee cap totalFits debtFits
    change 392≤fixed 11 (count i) 1 P.t+
      max (min 208 (H+pair)+(128-(dH+loss))) (min 223 (H+pair)+(124-(dH+loss)))
    by_cases low : P.total≤208
    · have pick := le_max_left (min 208 (H+pair)+(128-(dH+loss))) (min 223 (H+pair)+(124-(dH+loss)))
      have edgeFits : P.total≤min 208 (H+pair) := le_min low totalFits
      have rowFits : P.fee≤128-(dH+loss) := by clear * - allFee debtFits;omega
      clear * - budget endpoint edgeFits rowFits pick
      omega
    have paid := P.sparseFee (by omega : 208<P.total)
    have pick := le_max_right (min 208 (H+pair)+(128-(dH+loss))) (min 223 (H+pair)+(124-(dH+loss)))
    have edgeFits : P.total≤min 223 (H+pair) := le_min cap totalFits
    have rowFits : P.fee≤124-(dH+loss) := by clear * - paid debtFits;omega
    clear * - budget endpoint edgeFits rowFits pick
    omega
  change max (score (min (densePair i) (L+C)) (3*P.active))
    (max (score (min N (ceiling₂ i)+min C (count i*(lightWidth i-target i)+target i)) (3*P.active))
      (max (score (N+min C (count i*(lightWidth i-better i)+better i)) (3*P.active))
        (max (score (min (eFloor i-1) small+C) (3*P.active))
          (max (score (small+min (cFloor i-1) C) (3*P.active))
            (score (small+C) (max (3*P.active) (slotLoss (degree i) P.t)))))))<392 at top
  simp only [max_lt_iff] at top
  obtain ⟨limitDense,limitLarge,limitBetter,limitFewEdges,limitSmallCut,limitPaid⟩ := top
  obtain ⟨fullGate,targetLo,targetMarks,targetRoom,betterLo,betterMarks,betterRoom,targetGate,betterGate⟩ := gates i
  by_cases dense : threshold i<P.eL
  · have strict : C13SixLightCircumference.cap (31-h)<P.eL := by simpa only [threshold,lEq] using dense
    obtain ⟨a,b,ab,eCap,cutCap⟩ := P.tightLight (by omega) strict
    have whole := localBlock (lightWidth i) (by omega) (by omega) (by omega) (fullGate.trans_lt dense)
    have narrow : P.cut≤lightWidth i := by simpa using whole
    have aFit : a≤lightWidth i := by rw [lEq];omega
    let de := P.eL-(threshold i+1)
    have dEq : threshold i+1+de=P.eL := by dsimp [de];omega
    have eFit : de<12 := by
      have eTop := (le_min_iff.mp capLight).1
      have known := denseRange i
      rw [lEq] at known
      omega
    have pair := denseTable i ⟨a,by omega⟩ aFit ⟨de,eFit⟩
      (by change threshold i+1+de≤a*(lightWidth i-a)
          rw [dEq,lEq,show 31-h-a=b by omega]
          exact eCap)
    change threshold i+1+de+min (lightWidth i) (C13SixDenseLight.estimate (count i) a
      (lightWidth i-a) (threshold i+1+de))≤densePair i at pair
    rw [dEq,hEq,lEq,show 31-h-a=b by omega] at pair
    have denseFit : P.eL+P.cut≤densePair i := by clear * - narrow cutCap pair lEq;omega
    have ordinaryFit : P.eL+P.cut≤L+C := Nat.add_le_add fitL fitC
    have run := bound (min (densePair i) (L+C)) _ (le_min denseFit ordinaryFit) P.lightDebit
    exact (Nat.not_lt_of_ge run) limitDense
  have normal : P.eL≤N := le_min fitL (by omega)
  by_cases large : ceiling i<P.eL
  · by_cases further : ceiling₂ i<P.eL
    · have cut := localBlock (better i) betterLo betterMarks betterRoom (betterGate.trans_lt further)
      have run := bound (N+min C (count i*(lightWidth i-better i)+better i)) _ (by omega) P.lightDebit
      exact (Nat.not_lt_of_ge run) limitBetter
    have cut := localBlock (target i) targetLo targetMarks targetRoom (targetGate.trans_lt large)
    have run := bound (min N (ceiling₂ i)+min C (count i*(lightWidth i-target i)+target i)) _ (by omega) P.lightDebit
    exact (Nat.not_lt_of_ge run) limitLarge
  have low : P.eL≤small := le_min fitL (by omega)
  by_cases smallEdge : P.eL<eFloor i
  · have run := bound (min (eFloor i-1) small+C) _ (by omega) P.lightDebit
    exact (Nat.not_lt_of_ge run) limitFewEdges
  by_cases smallCut : P.cut<cFloor i
  · have run := bound (small+min (cFloor i-1) C) _ (by omega) P.lightDebit
    exact (Nat.not_lt_of_ge run) limitSmallCut
  obtain ⟨degreeLo,fit,empty,join⟩ := recruitTable i
  have payment : slotLoss (degree i) P.t≤P.cL := by
    apply P.returns (degree i) degreeLo (lEq ▸ fit)
    · rw [←lEq];omega
    intro s lowS up edge
    by_contra! no
    have sFit : s<28 := by rw [lEq] at lFit;omega
    have poor := join ⟨s,sFit⟩ lowS (lEq.symm ▸ up)
      (by change cFloor i≤count i*(lightWidth i-s);rw [hEq,lEq];omega)
    change edgeBill (lightWidth i) (degree i) s<eFloor i at poor
    rw [lEq] at poor
    omega
  have run := bound (small+C) (max (3*P.active) (slotLoss (degree i) P.t)) (Nat.add_le_add low fitC)
    (max_le P.lightDebit payment)
  exact (Nat.not_lt_of_ge run) limitPaid

#print axioms closes
end Erdos556External.C13SixLastMarks

