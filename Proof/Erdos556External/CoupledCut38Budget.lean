module
import all Erdos556External.VariableSmallCutBudget

/-! Private candidate, Christian Hissibini. Selected consumer: actual
coupled-core connectivity39. This quantitative strengthening applies only
at m>=291,C>=47, and proves every separator size<=38. It does not replace
the existing checked cut7 sources during their independent replay. -/
namespace Erdos556External.CoupledCut38Budget
open InitialCutBudget VariableHereditaryCore
set_option autoImplicit false

theorem small_cut_gap (m d k a b : Int) (large : 291≤m) (positive : 1≤d)
    (separatorLower : 0≤k) (separatorUpper : k≤38)
    (sideLower : m≤a) (ordered : a≤b) (sideUpper : b≤4*m)
    (mass : a+b=4*m+d+k) :
    twiceSmall m a+twiceSmall m b<2*(m*(4*m+d)+47*d) := by
  have hm : 0≤m := by omega
  have ha0 : 0≤a := by omega
  have hb0 : 0≤b := by omega
  have ha4 : a≤4*m := by omega
  by_cases long : 5*m≤6*d
  · have aBound := (cutFact% Erdos556External.InitialCutBudget.linear_bound) m a hm ha0 ha4
    have bBound := (cutFact% Erdos556External.InitialCutBudget.linear_bound) m b hm hb0 sideUpper
    have mk : m*k≤38*m := by
      have productCertificate := mul_nonneg hm (show 0≤38-k by omega)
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
    have squareD : d*d≤(m-12)*d := by
      exact mul_le_mul_of_nonneg_right (by omega) (by omega)
    have cross : d*k≤38*d := by
      have productCertificate := mul_nonneg (show 0≤d by omega) (show 0≤38-k by omega)
      ring_nf at *
      omega

    have squareK : k*k+k≤1482 := by
      have productCertificate := mul_nonneg (show 0≤38-k by omega) (show 0≤k+39 by omega)
      ring_nf at *
      omega
    have error : r*r+r≤m*d+65*d+1482 := by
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
    have mk : m*k≤38*m := by
      have productCertificate := mul_nonneg hm (show 0≤38-k by omega)
      ring_nf at *
      omega
    have squareM : 291*m≤m*m := by
      exact mul_le_mul_of_nonneg_right large hm
    have endOne : 6*m*m-2*m+2*m*r+r*r+r<2*(m*(4*m+d)+47*d) := by
      have ceiling : 6*m*m-2*m+2*m*r+r*r+r≤7*m*m+2*m*d+75*m := by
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

theorem ceiling_near_base (m C a:Nat) (room:2*C+1 ≤ m) (upper:a ≤ 4*m+20):
    ceiling m C a ≤ m*a+20*C+100 := by
  by_cases small:a ≤ 4*m
  · rw [ceiling_small m C a room small]
    omega
  have near:∀d:Nat,d ≤ 20 → ceiling m C (4*m+d) ≤ m*(4*m+d)+d*(C+5) := by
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
      have division:(4*m+d+4)/4 ≤ m+5:=by omega
      have step:=ceiling_step m C (4*m+d) (by omega)
      calc
        ceiling m C (4*m+(d+1))=ceiling m C (4*m+d)+(4*m+d+4)/4+C:=by
          simpa only [Nat.add_assoc] using step
        _ ≤ m*(4*m+d)+d*(C+5)+(m+5)+C:=by omega
        _ = m*(4*m+(d+1))+(d+1)*(C+5):=by ring
  have equal:4*m+(a-4*m)=a:=by omega
  have bound:=near (a-4*m) (by omega)
  rw [equal] at bound
  have error:=Nat.mul_le_mul_right (C+5) (show a-4*m ≤ 20 by omega)
  have expand:20*(C+5)=20*C+100:=by ring
  rw [expand] at error
  omega

theorem large_gap (m C a k:Int) (large:291 ≤ m) (offset:47 ≤ C)
    (stock:m+C+2 ≤ a) (lo:0 ≤ k) (hi:k ≤ 38):
    m*a+20*C+100 < (m+C)*(a-k) := by
  have p1:=mul_nonneg (show 0 ≤ C-38 by omega) (show 0 ≤ m-291 by omega)
  have p2:=mul_nonneg (show 0 ≤ C by omega) (show 0 ≤ C-47 by omega)
  have p3:=mul_le_mul_of_nonneg_left stock (show 0 ≤ C by omega)
  have p4:=mul_le_mul_of_nonneg_left hi (show 0 ≤ m+C by omega)
  ring_nf at p1 p2 p3 p4 ⊢
  omega

#check small_cut_gap
#print axioms small_cut_gap
#check ceiling_near_base
#print axioms ceiling_near_base
#check large_gap
#print axioms large_gap
end Erdos556External.CoupledCut38Budget
