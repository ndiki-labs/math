module
public meta import Lean.PrivateName
import all Erdos556External.InitialCutBudget
import all Erdos556External.VariableHereditaryCore
import Lean

/-! Private necessary budget for the actual variable core, Christian Hissibini.
The selected consumer excludes every separator of size at most7 for m>=291,
C>=47. The existing fixed250/cut80 theorem is NOT substituted at this range.
-/
namespace Erdos556External.VariableSmallCutBudget
open InitialCutBudget VariableHereditaryCore
set_option autoImplicit false
macro "cutFact%" name:ident : term =>
 pure (Lean.mkIdent (Lean.mkPrivateNameCore `Erdos556External.InitialCutBudget name.getId))

theorem small_cut_gap (m d k a b : Int) (large : 291≤m) (positive : 1≤d)
    (separatorLower : 0≤k) (separatorUpper : k≤7)
    (sideLower : m≤a) (ordered : a≤b) (sideUpper : b≤4*m)
    (mass : a+b=4*m+d+k) :
    twiceSmall m a+twiceSmall m b<2*(m*(4*m+d)+47*d) := by
  have hm : 0≤m := by omega
  have ha0 : 0≤a := by omega
  have hb0 : 0≤b := by omega
  have ha4 : a≤4*m := by omega
  by_cases long : m≤3*d
  · have aBound := (cutFact% Erdos556External.InitialCutBudget.linear_bound) m a hm ha0 ha4
    have bBound := (cutFact% Erdos556External.InitialCutBudget.linear_bound) m b hm hb0 sideUpper
    have mk : m*k≤7*m := by
      have productCertificate := mul_nonneg hm (show 0≤7-k by omega)
      ring_nf at *
      omega
    have weighted : 2*m*a+2*m*b=2*m*(4*m+d+k) := by rw [← mul_add,mass]
    ring_nf at *
    omega
  · let r := d+k
    have hr0 : 0≤r := by dsimp [r];omega
    have hrm : r≤m := by dsimp [r];omega
    have bb : b=4*m+r-a := by dsimp [r];omega
    have hb2 : 2*m≤b := by omega
    have squareD : d*d≤m*d := by
      exact mul_le_mul_of_nonneg_right (by omega) (by omega)
    have cross : d*k≤7*d := by
      have productCertificate := mul_nonneg (show 0≤d by omega) (show 0≤7-k by omega)
      ring_nf at *
      omega
    have squareK : k*k+k≤56 := by
      have productCertificate := mul_nonneg (show 0≤7-k by omega) (show 0≤k+8 by omega)
      ring_nf at *
      omega
    have error : r*r+r≤m*d+15*d+56 := by
      dsimp [r]
      ring_nf at *
      omega
    have md : m≤m*d := by
      have productCertificate := mul_nonneg hm (show 0≤d-1 by omega)
      ring_nf at *
      omega
    have endTwo : 8*m*m-4*m+r*r+r<2*(m*(4*m+d)+47*d) := by
      ring_nf at *
      omega
    have squareR : r*r≤m*m := by
      have productCertificate := mul_nonneg (show 0≤m-r by omega) (show 0≤m+r by omega)
      ring_nf at *
      omega
    have mk : m*k≤7*m := by
      have productCertificate := mul_nonneg hm (show 0≤7-k by omega)
      ring_nf at *
      omega
    have squareM : 291*m≤m*m := by
      exact mul_le_mul_of_nonneg_right large hm
    have endOne : 6*m*m-2*m+2*m*r+r*r+r<2*(m*(4*m+d)+47*d) := by
      have ceiling : 6*m*m-2*m+2*m*r+r*r+r≤7*m*m+2*m*d+13*m := by
        dsimp [r] at *
        ring_nf at *
        omega
      ring_nf at *
      omega
    by_cases highA : 2*m≤a
    · have product := mul_nonneg (show 0≤a-2*m by omega) (show 0≤b-2*m by omega)
      have expansion : twiceSmall m a+twiceSmall m b=
          8*m*m-4*m+r*r+r-2*(a-2*m)*(b-2*m) := by
        rw [(cutFact% Erdos556External.InitialCutBudget.high) m a highA,(cutFact% Erdos556External.InitialCutBudget.high) m b hb2,bb]
        ring
      ring_nf at *
      omega
    · by_cases left : a≤m+r+1
      · have product := mul_nonneg (show 0≤a-m by omega) (show 0≤m+r+1-a by omega)
        have expansion : twiceSmall m a+twiceSmall m b=
            6*m*m-2*m+2*m*r+r*r+r-2*(a-m)*(m+r+1-a) := by
          rw [(cutFact% Erdos556External.InitialCutBudget.low) m a (by omega),(cutFact% Erdos556External.InitialCutBudget.high) m b hb2,bb]
          ring
        ring_nf at *
        omega
      · have product := mul_nonneg (show 0≤2*m-a by omega) (show 0≤a-r-1 by omega)
        have expansion : twiceSmall m a+twiceSmall m b=
            8*m*m-4*m+r*r+r-2*(2*m-a)*(a-r-1) := by
          rw [(cutFact% Erdos556External.InitialCutBudget.low) m a (by omega),(cutFact% Erdos556External.InitialCutBudget.high) m b hb2,bb]
          ring
        ring_nf at *
        omega


theorem ceiling_lower (m C s:Nat) (room:2*C+1 ≤ m) (base:4*m ≤ s):
    m*s+C*(s-4*m) ≤ ceiling m C s := by
  have grow:∀d:Nat,m*(4*m+d)+C*d ≤ ceiling m C (4*m+d) := by
    intro d
    induction d with
    | zero =>
      simp only [Nat.add_zero,Nat.mul_zero]
      rw [base_value m C room]
      exact le_of_eq (by ring)
    | succ d ih =>
      have division:m ≤ (4*m+d+4)/4:=by omega
      have step:=ceiling_step m C (4*m+d) (by omega)
      calc
        m*(4*m+(d+1))+C*(d+1)=(m*(4*m+d)+C*d)+m+C:=by ring
        _ ≤ ceiling m C (4*m+d)+(4*m+d+4)/4+C:=by omega
        _ = ceiling m C (4*m+(d+1)):=by simpa only [Nat.add_assoc] using step.symm
  have equal:4*m+(s-4*m)=s:=by omega
  simpa only [equal] using grow (s-4*m)

theorem ceiling_growth (m C a s:Nat) (base:4*m ≤ a) (ordered:a ≤ s):
    ceiling m C a+(m+C)*(s-a) ≤ ceiling m C s := by
  have grow:∀d:Nat,ceiling m C a+(m+C)*d ≤ ceiling m C (a+d) := by
    intro d
    induction d with
    | zero => simp only [Nat.add_zero,Nat.mul_zero,le_refl]
    | succ d ih =>
      have division:m ≤ (a+d+4)/4:=by omega
      have step:=ceiling_step m C (a+d) (by omega)
      calc
        ceiling m C a+(m+C)*(d+1)=(ceiling m C a+(m+C)*d)+m+C:=by ring
        _ ≤ ceiling m C (a+d)+(a+d+4)/4+C:=by omega
        _ = ceiling m C (a+(d+1)):=by simpa only [Nat.add_assoc] using step.symm
  have equal:a+(s-a)=s:=by omega
  simpa only [equal] using grow (s-a)

theorem ceiling_near_base (m C a:Nat) (room:2*C+1 ≤ m) (upper:a ≤ 4*m+4):
    ceiling m C a ≤ m*a+4*C+8 := by
  by_cases small:a ≤ 4*m
  · rw [ceiling_small m C a room small]
    omega
  have near:∀d:Nat,d ≤ 4 → ceiling m C (4*m+d) ≤ m*(4*m+d)+d*(C+1) := by
    intro d
    induction d with
    | zero =>
      intro _
      simp only [Nat.add_zero,Nat.zero_mul]
      rw [base_value m C room]
      exact le_of_eq (by ring)
    | succ d ih =>
      intro bound
      have old:=ih (by omega)
      have division:(4*m+d+4)/4 ≤ m+1:=by omega
      have step:=ceiling_step m C (4*m+d) (by omega)
      calc
        ceiling m C (4*m+(d+1))=ceiling m C (4*m+d)+(4*m+d+4)/4+C:=by
          simpa only [Nat.add_assoc] using step
        _ ≤ m*(4*m+d)+d*(C+1)+(m+1)+C:=by omega
        _ = m*(4*m+(d+1))+(d+1)*(C+1):=by ring
  have equal:4*m+(a-4*m)=a:=by omega
  have bound:=near (a-4*m) (by omega)
  rw [equal] at bound
  have error:=Nat.mul_le_mul_right (C+1) (show a-4*m ≤ 4 by omega)
  have expand:4*(C+1)=4*C+4:=by ring
  rw [expand] at error
  omega

theorem large_gap (m C a k:Int) (large:291 ≤ m) (offset:47 ≤ C)
    (stock:m+C+2 ≤ a) (lo:0 ≤ k) (hi:k ≤ 7):
    m*a+4*C+8 < (m+C)*(a-k) := by
  have p1:=mul_nonneg (show 0 ≤ C-7 by omega) (show 0 ≤ m-291 by omega)
  have p2:=mul_nonneg (show 0 ≤ C by omega) (show 0 ≤ C-47 by omega)
  have p3:=mul_le_mul_of_nonneg_left stock (show 0 ≤ C by omega)
  have p4:=mul_le_mul_of_nonneg_left hi (show 0 ≤ m+C by omega)
  ring_nf at p1 p2 p3 p4 ⊢
  omega

#print axioms small_cut_gap
#print axioms ceiling_lower
#print axioms ceiling_growth
#print axioms ceiling_near_base
#print axioms large_gap
end Erdos556External.VariableSmallCutBudget
