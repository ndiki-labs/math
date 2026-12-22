module
public meta import Lean.PrivateName
import all Odd28CreditChecks

namespace Erdos556External.Odd28CreditChecks
open FiniteBooleanRows Odd28LateRows Odd28Ramp
set_option autoImplicit false

macro "lateC57CapMono%" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `Odd28LateRows
    `Erdos556External.Odd28LateRows.ceiling_mono))

theorem descend {s t last : Nat} (atMost : t≤last) (covered : row 28 s last false=true)
    (useCredit : Bool) : row 28 s t useCredit=true := by
  unfold row
  apply List.all_eq_true.mpr
  intro j admissible
  have leftRange := List.mem_range.mp admissible
  have bigger : j∈List.range ((s+last)/2+1-orderFloor 28 s) := by
    apply List.mem_range.mpr
    omega
  have checked := List.all_eq_true.mp covered j bigger
  let a := orderFloor 28 s+j
  let b := s+t-a
  let B := s+last-a
  have cap : fastCap 28 a+fastCap 28 B≤fastCap 28 s := by
    exact of_decide_eq_true (show decide (fastCap 28 a+fastCap 28 B≤fastCap 28 s)=true from checked)
  have order : fastCap 28 b≤fastCap 28 B := by
    rw [fastCap_eq (by decide : 28≤28) (by decide : 28≤28),
      fastCap_eq (by decide : 28≤28) (by decide : 28≤28)]
    exact (lateC57CapMono%) 28 (by dsimp [b,B];omega)
  have plain : fastCap 28 a+fastCap 28 b≤fastCap 28 s := (Nat.add_le_add_left order _).trans cap
  change (if useCredit then
      OddPaidCuts.reflects 57 (fastCap 28) s (minimumDegree 28 s) t a b ||
        decide (AtHybrid s (minimumDegree 28 s) t a b)
    else decide (fastCap 28 a+fastCap 28 b≤fastCap 28 s))=true
  cases useCredit
  · exact decide_eq_true plain
  apply Bool.or_eq_true_iff.mpr
  left
  unfold OddPaidCuts.reflects
  apply Bool.or_eq_true_iff.mpr
  left
  exact decide_eq_true ((Nat.sub_le _ _).trans plain)

theorem build (i : Nat)
    (test : ∀ t : Nat,15≤t → t<links (116+i) →
      row 28 (116+i) t (decide (t≠15))=true) :
    slice 990 11 creditCell i=true := by
  unfold slice
  apply List.all_eq_true.mpr
  intro k member
  have small := List.mem_range.mp member
  by_cases within : 11*i+k<990
  · rw [ite_eq_left within]
    unfold creditCell creditOrder
    have div : (11*i+k)/11=i := by omega
    have mod : (11*i+k)%11=k := by omega
    rw [div,mod]
    by_cases needed : 15+k<links (116+i)
    · have same : decide (15+k≠15)=decide (k≠0) := by
        by_cases equal : k=0
        · simp [equal]
        have different : 15+k≠15 := by omega
        simp [equal,different]
      rw [show 4*28+4+i=116+i by omega,ite_eq_left needed]
      simpa only [same] using test (15+k) (by omega) needed
    rw [show 4*28+4+i=116+i by omega,ite_eq_right needed]
  rw [ite_eq_right within]

#print axioms descend
#print axioms build
end Erdos556External.Odd28CreditChecks
