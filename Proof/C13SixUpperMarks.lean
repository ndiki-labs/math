module
import all C13SixMiddleMarks

/-! Christian Hissibini, private. At high marked counts a bare cut
must meet a light core of sufficient minimum degree. All other core
profiles fall below the required edge count directly. -/
namespace Erdos556External.C13SixUpperMarks

open C13SixCoupledProfile C13SixThirtyFastArithmetic
open C13SixCoreRichBudget (cutCap lightCap)
open C13SixMarkedReturnDebits (markLoss lengthLoss)
open C13SixMiddleMarks (markEdges markDebt end_max)
open C13SixLightEndpointCounts (emptyBill edgeBill slotLoss)
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 0
set_option synthInstance.maxHeartbeats 0

private def count (i : Fin 5) : Nat := i.val+17
private def lightWidth (i : Fin 5) : Nat := 31-count i
private def lightEdges (i : Fin 5) : Nat :=
  if lightWidth i=12 then 60 else fastCap (lightWidth i)

private def crossEdges (i : Fin 5) (r c a : Nat) (two : Bool) : Nat :=
  min (min (count i*lightWidth i) (cutCap 31 r c a)) (if two then count i*lightWidth i else lightWidth i)

private def degree (i : Fin 5) (e : Nat) : Nat :=
  min (lightWidth i-1) ((e-fastCap (lightWidth i-3)-1)/3+1)

private def threshold (i : Fin 5) (d : Nat) : Nat :=
  max (emptyBill (lightWidth i) d) (fastCap (lightWidth i-3)+3*(d-1))

private def guaranteed (i : Fin 5) (e : Nat) (t : Fin 6) : Nat :=
  let d := degree i e
  if 3≤d ∧ threshold i d<e then slotLoss d t else 0

private theorem evidence : ∀ i : Fin 5,∀ d : Fin 15,3≤d.val→d.val≤lightWidth i→
    ∀ s : Fin 15,d.val+1≤s.val→s.val≤lightWidth i→43≤count i*(lightWidth i-s.val) →
      edgeBill (lightWidth i) d.val s.val≤threshold i d.val := by decide +kernel

private theorem nonBare : ∀ i : Fin 5,∀ r : Fin 4,∀ c : Fin 8,6*r.val+3*c.val≤count i →
    0<r.val+c.val → ∀ a : Fin 15,3*c.val≤a.val→a.val≤lightWidth i→
    (c.val=0↔a.val=0)→∀ q : Fin 22,q.val≤count i→∀ t : Fin 6,∀ two : Bool,
    fixed 11 (count i) 1 t+
      markEdges (count i) r.val q.val two+
      min (lightEdges i) (lightCap (lightWidth i) c.val a.val)+
      crossEdges i r.val c.val a.val two+
      (128-(markDebt (count i) r.val c.val q.val t two+3*a.val))<392 := by decide +kernel

private theorem bareSmallCut : ∀ i : Fin 5,∀ q : Fin 22,q.val≤count i→∀ t : Fin 6,∀ two : Bool,
    fixed 11 (count i) 1 t+markEdges (count i) 0 q.val two+lightEdges i+
    min 42 (crossEdges i 0 0 0 two)+(128-markDebt (count i) 0 0 q.val t two)<392 := by decide +kernel

private theorem bareLargeCut : ∀ i : Fin 5,∀ q : Fin 22,q.val≤count i→∀ t : Fin 6,∀ two : Bool,
    ∀ e : Fin 70,e.val≤lightEdges i→
    fixed 11 (count i) 1 t+markEdges (count i) 0 q.val two+e.val+
    crossEdges i 0 0 0 two+(128-(markDebt (count i) 0 0 q.val t two+guaranteed i e.val t))<392 := by
  decide +kernel

theorem excludes {h : Nat} (P : Actual h) (lower : 17≤h) (upper : h≤21) : False := by
  let i : Fin 5 := ⟨h-17,by omega⟩
  have hEq : count i=h := by change h-17+17=h;omega
  have lEq : lightWidth i=31-h := by unfold lightWidth;rw [hEq]
  have lFit : lightWidth i<15 := by rw [lEq];omega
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
        unfold C13SixMarkedEndpointCounts.fourCredit at credit
        simp only [Bool.false_eq_true,ite_false,Nat.add_zero]
        omega⟩
    exact ⟨true,(le_min_iff.mp capH).1,(le_min_iff.mp capCore).1,gain⟩
  have fitH : P.eH≤markEdges (count i) P.rich P.q two := by
    unfold markEdges
    rw [hEq]
    exact le_min (le_min_iff.mp capH).1 (le_min (le_min_iff.mp (le_min_iff.mp capH).2).1
      (le_min (le_min_iff.mp (le_min_iff.mp capH).2).2 tH))
  have fitC : P.cut≤crossEdges i P.rich P.components P.active two := by
    unfold crossEdges
    rw [hEq,lEq]
    exact le_min capCore tCut
  have fitL : P.eL≤lightEdges i := by
    unfold lightEdges
    rw [lEq]
    split
    · exact P.noSeven (by assumption)
    exact (le_min_iff.mp capLight).1
  have mark : markDebt (count i) P.rich P.components P.q P.t two≤P.cH := by
    unfold markDebt
    rw [hEq]
    exact max_le P.markDebit tDebt
  have budget : 392≤fixed 11 (count i) P.j.val P.t+P.fee+P.total := by
    simpa only [hEq] using P.budget
  have endpoint := end_max (count i) P.j P.t
  have exact := P.split
  have pay := P.allFee
  let q : Fin 22 := ⟨P.q,by omega⟩
  by_cases nonzero : P.rich≠0 ∨ P.components≠0
  · have test := nonBare i ⟨P.rich,by omega⟩ ⟨P.components,by omega⟩
      (by simpa only [hEq] using shape) (by omega : 0<P.rich+P.components)
      ⟨P.active,by rw [lEq] at lFit;omega⟩ active (by simpa only [lEq] using activeUpper)
      activeZero q (by simpa only [q,hEq] using qFit) P.t two
    change fixed 11 (count i) 1 P.t+markEdges (count i) P.rich P.q two+
      min (lightEdges i) (lightCap (lightWidth i) P.components P.active)+
      crossEdges i P.rich P.components P.active two+
      (128-(markDebt (count i) P.rich P.components P.q P.t two+3*P.active))<392 at test
    have lightCore : P.eL≤lightCap (lightWidth i) P.components P.active := by
      rw [lEq];exact (le_min_iff.mp capLight).2
    have debit := P.lightDebit
    omega
  have rich : P.rich=0 := by omega
  have components : P.components=0 := by omega
  have none : P.active=0 := activeZero.mp components
  rw [rich] at fitH
  rw [rich,components] at mark
  rw [rich,components,none] at fitC
  by_cases cutLow : P.cut≤42
  · have test := bareSmallCut i q (by simpa only [q,hEq] using qFit) P.t two
    change fixed 11 (count i) 1 P.t+markEdges (count i) 0 P.q two+lightEdges i+
      min 42 (crossEdges i 0 0 0 two)+(128-markDebt (count i) 0 0 P.q P.t two)<392 at test
    omega
  have payment : guaranteed i P.eL P.t≤P.cL := by
    let d := degree i P.eL
    have dFit : d≤lightWidth i := (min_le_left _ _).trans (Nat.sub_le _ _)
    by_cases triggered : 3≤d ∧ threshold i d<P.eL
    · unfold guaranteed
      rw [ite_eq_left triggered]
      have dAvail : d≤31-h := dFit.trans_eq lEq
      have empty : emptyBill (31-h) d<P.eL := by
        have bound := (le_max_left (emptyBill (lightWidth i) d) (fastCap (lightWidth i-3)+3*(d-1))).trans_lt triggered.2
        simpa only [lEq] using bound
      apply P.returns d triggered.1 dAvail empty
      intro s sLower sUpper edge
      by_contra! notJoined
      have low : 43≤h*((31-h)-s) := by omega
      have sFit : s<15 := by rw [lEq] at lFit;omega
      have time := evidence i ⟨d,by omega⟩ triggered.1 dFit ⟨s,sFit⟩ sLower
        (by simpa only [lEq] using sUpper) (by simpa only [hEq,lEq] using low)
      change edgeBill (lightWidth i) d s≤threshold i d at time
      rw [lEq] at time
      omega
    unfold guaranteed
    simp [show ¬(3≤degree i P.eL ∧ threshold i (degree i P.eL)<P.eL) from triggered]
  have allLight : ∀ i : Fin 5,lightEdges i≤69 := by decide +kernel
  have eFit : P.eL<70 := fitL.trans_lt (Nat.lt_succ_of_le (allLight i))
  have test := bareLargeCut i q (by simpa only [q,hEq] using qFit) P.t two ⟨P.eL,eFit⟩ fitL
  change fixed 11 (count i) 1 P.t+markEdges (count i) 0 P.q two+P.eL+
    crossEdges i 0 0 0 two+(128-(markDebt (count i) 0 0 P.q P.t two+guaranteed i P.eL P.t))<392 at test
  omega

#print axioms excludes
end Erdos556External.C13SixUpperMarks

