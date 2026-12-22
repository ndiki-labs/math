module
import all Erdos556External.CoreBudgetTail

/-! Private candidate, Christian Hissibini. NOT YET KERNEL CHECKED.
Necessary arithmetic support for the actual-core cut argument in r85
IMPAIRS-BLOC1-RAMPE-ET-NOYAUX.md. This file proves no graph recruitment,
connectivity, bipartition or Ramsey conclusion on its own.
The small-side branch covers all admissible orders, not just endpoints.
-/
namespace Erdos556External.InitialCutBudget
set_option autoImplicit false

/-- Twice the actual one-colour small-order edge ceiling. -/
def twiceSmall (m s : Int) : Int :=
  if s≤2*m then s*(s-1) else (2*m)*(2*m-1)+(s-2*m)*(s-2*m+1)

private theorem low (m s : Int) (h : s≤2*m) :
    twiceSmall m s=s*(s-1) := if_pos h

private theorem high (m s : Int) (h : 2*m≤s) :
    twiceSmall m s=(2*m)*(2*m-1)+(s-2*m)*(s-2*m+1) := by
  by_cases equal : s≤2*m
  · have hs : s=2*m := by omega
    subst s
    simp [twiceSmall]
  · exact if_neg equal

private theorem linear_bound (m s : Int) (hm : 0≤m) (hs : 0≤s)
    (upper : s≤4*m) : twiceSmall m s≤2*m*s := by
  by_cases lower : s≤2*m
  · rw [low m s lower]
    have productCertificate := mul_nonneg hs (show 0≤2*m-s+1 by omega)
    ring_nf at *
    omega
  · rw [high m s (by omega)]
    have productCertificate := mul_nonneg (show 0≤4*m-s by omega) (show 0≤s-2*m+1 by omega)
    ring_nf at *
    omega

/-- If both separator sides have order at most 4m, their genuine edge
ceilings leave a strict gap below the ramp for every d≥1 and k≤80.
The graph-theoretic edge decomposition is a separate obligation. -/
theorem small_cut_gap (m d k a b : Int) (large : 1499≤m) (positive : 1≤d)
    (separatorLower : 0≤k) (separatorUpper : k≤80)
    (sideLower : m≤a) (ordered : a≤b) (sideUpper : b≤4*m)
    (mass : a+b=4*m+d+k) :
    twiceSmall m a+twiceSmall m b<2*(m*(4*m+d)+250*d) := by
  have hm : 0≤m := by omega
  have ha0 : 0≤a := by omega
  have hb0 : 0≤b := by omega
  have ha4 : a≤4*m := by omega
  by_cases long : m≤3*d
  · have aBound := linear_bound m a hm ha0 ha4
    have bBound := linear_bound m b hm hb0 sideUpper
    have mk : m*k≤80*m := by
      have productCertificate := mul_nonneg hm (show 0≤80-k by omega)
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
    have cross : d*k≤80*d := by
      have productCertificate := mul_nonneg (show 0≤d by omega) (show 0≤80-k by omega)
      ring_nf at *
      omega
    have squareK : k*k+k≤6480 := by
      have productCertificate := mul_nonneg (show 0≤80-k by omega) (show 0≤k+81 by omega)
      ring_nf at *
      omega
    have error : r*r+r≤m*d+161*d+6480 := by
      dsimp [r]
      ring_nf at *
      omega
    have md : m≤m*d := by
      have productCertificate := mul_nonneg hm (show 0≤d-1 by omega)
      ring_nf at *
      omega
    have endTwo : 8*m*m-4*m+r*r+r<2*(m*(4*m+d)+250*d) := by
      ring_nf at *
      omega
    have squareR : r*r≤m*m := by
      have productCertificate := mul_nonneg (show 0≤m-r by omega) (show 0≤m+r by omega)
      ring_nf at *
      omega
    have mk : m*k≤80*m := by
      have productCertificate := mul_nonneg hm (show 0≤80-k by omega)
      ring_nf at *
      omega
    have squareM : 1499*m≤m*m := by
      exact mul_le_mul_of_nonneg_right large hm
    have endOne : 6*m*m-2*m+2*m*r+r*r+r<2*(m*(4*m+d)+250*d) := by
      have ceiling : 6*m*m-2*m+2*m*r+r*r+r≤7*m*m+2*m*d+159*m := by
        dsimp [r] at *
        ring_nf at *
        omega
      ring_nf at *
      omega
    by_cases highA : 2*m≤a
    · have product := mul_nonneg (show 0≤a-2*m by omega) (show 0≤b-2*m by omega)
      have expansion : twiceSmall m a+twiceSmall m b=
          8*m*m-4*m+r*r+r-2*(a-2*m)*(b-2*m) := by
        rw [high m a highA,high m b hb2,bb]
        ring
      ring_nf at *
      omega
    · by_cases left : a≤m+r+1
      · have product := mul_nonneg (show 0≤a-m by omega) (show 0≤m+r+1-a by omega)
        have expansion : twiceSmall m a+twiceSmall m b=
            6*m*m-2*m+2*m*r+r*r+r-2*(a-m)*(m+r+1-a) := by
          rw [low m a (by omega),high m b hb2,bb]
          ring
        ring_nf at *
        omega
      · have product := mul_nonneg (show 0≤2*m-a by omega) (show 0≤a-r-1 by omega)
        have expansion : twiceSmall m a+twiceSmall m b=
            8*m*m-4*m+r*r+r-2*(2*m-a)*(a-r-1) := by
          rw [low m a (by omega),high m b hb2,bb]
          ring
        ring_nf at *
        omega

#print axioms Erdos556External.InitialCutBudget.small_cut_gap
end Erdos556External.InitialCutBudget
