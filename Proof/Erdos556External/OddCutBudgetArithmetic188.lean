module
import all Erdos556External.OddCutOverlap188
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Christian Hissibini, private. A symbolic comparison of the two defect
budgets in r85. The exterior orders are 2m+a and 2m+b. The sole joint
restriction here is a+b≤m, supplied separately by the stopping bounds. -/
namespace Erdos556External.OddCutBudgetArithmetic188

open Erdos556 OddCutGeometry188
set_option autoImplicit false

def total (m : Nat) : Nat := 32*m^2+4*m

def sumFloor (m : Nat) : Nat := (total m+(total m+2)/3+1)/2

def outsideEdges (m a : Nat) : Nat := (2*m)*(2*m-1)/2 + a*(a+1)/2

def cap (m a : Nat) : Nat := (6*m+1-a)^2/4 + (5*m+a) + outsideEdges m a

private theorem scaled (m a : Nat) (positive : 1≤m) (fits : a≤m) :
    4*(cap m a : Int) ≤ 44*(m : Int)^2+28*(m : Int)+1-
      12*(m : Int)*(a : Int)+4*(a : Int)+3*(a : Int)^2 := by
  let M : Int := m
  let A : Int := a
  let t : Nat := 6*m+1-a
  let h : Nat := (2*m)*(2*m-1)
  let r : Nat := a*(a+1)
  have castT : (t : Int)=6*M+1-A := by dsimp only [t,M,A]; omega
  have castH : (h : Int)=2*M*(2*M-1) := by
    have sub : (((2*m-1 : Nat) : Int))=2*M-1 := by dsimp only [M]; omega
    norm_num [h, Int.natCast_mul, sub, M]
  have castR : (r : Int)=A*(A+1) := by norm_num [r,A,Int.natCast_mul,Int.natCast_add]
  have first : 4*(((t^2/4 : Nat) : Int))≤(6*M+1-A)^2 := by
    rw [←castT, ←Int.natCast_pow]
    omega
  have second : 2*(((h/2 : Nat) : Int))≤2*M*(2*M-1) := by rw [←castH]; omega
  have third : 2*(((r/2 : Nat) : Int))≤A*(A+1) := by rw [←castR]; omega
  have expanded : (cap m a : Int) =
      (((t^2/4 : Nat) : Int))+(5*M+A)+(((h/2 : Nat) : Int))+(((r/2 : Nat) : Int)) := by
    norm_num [cap,outsideEdges,t,h,r,M,A,Int.natCast_add,Int.natCast_mul] <;> ring
  rw [expanded]
  change _ ≤ 44*M^2+28*M+1-12*M*A+4*A+3*A^2
  nlinarith only [first, second, third]

theorem first_colour_cap (m a : Nat) (large : 2≤m) (fits : a≤m) :
    cap m a ≤ 11*m^2+7*m := by
  let M : Int := m
  let A : Int := a
  have total := scaled m a (by omega) fits
  change _ ≤ 44*M^2+28*M+1-12*M*A+4*A+3*A^2 at total
  have diff : 0≤M-A := by dsimp only [M,A]; omega
  have nonnegative : 0≤A := by dsimp only [A]; omega
  have unit : 0≤M-1 := by dsimp only [M]; omega
  have quadratic := mul_nonneg nonnegative diff
  have linear := mul_nonneg nonnegative unit
  have upper : 4*(cap m a : Int) ≤ 4*(11*M^2+7*M)+1 := by
    nlinarith only [total, quadratic, linear, nonnegative]
  have castGoal : ((11*m^2+7*m : Nat) : Int)=11*M^2+7*M := by
    norm_num [M,Int.natCast_add,Int.natCast_mul,Int.natCast_pow]
  rw [←castGoal] at upper
  omega

theorem overlap_exceeds_defects (m a b : Nat) (large : 87≤m) (joint : a+b≤m) :
    cap m a+cap m b < (m-a-b)^2+sumFloor m := by
  let M : Int := m
  let A : Int := a
  let B : Int := b
  have capA := scaled m a (by omega) (by omega : a≤m)
  have capB := scaled m b (by omega) (by omega : b≤m)
  change _ ≤ 44*M^2+28*M+1-12*M*A+4*A+3*A^2 at capA
  change _ ≤ 44*M^2+28*M+1-12*M*B+4*B+3*B^2 at capB
  have floorScaled : 8*total m≤12*sumFloor m := by unfold sumFloor; omega
  have sum : 256*M^2+32*M ≤ 12*(sumFloor m : Int) := by
    have numerical : 256*m^2+32*m≤12*sumFloor m := by
      unfold total at floorScaled
      nlinarith only [floorScaled]
    dsimp only [M]
    exact_mod_cast numerical
  have nonnegativeM : 0≤M := by dsimp only [M]; omega
  have enough : 35≤M := by dsimp only [M]; omega
  have base := mul_nonneg nonnegativeM (show 0≤M-35 by dsimp only [M]; omega)
  have margin := mul_nonneg (show 0≤M-1 by dsimp only [M]; omega)
    (show 0≤A+B by dsimp only [A,B]; omega)
  have cross := mul_nonneg (show 0≤A by dsimp only [A]; omega)
    (show 0≤B by dsimp only [B]; omega)
  have squareA := sq_nonneg A
  have squareB := sq_nonneg B
  have strict : (cap m a : Int)+(cap m b : Int) <
      (M-A-B)^2+(sumFloor m : Int) := by
    nlinarith only [capA, capB, sum, enough, base, margin, cross, squareA, squareB]
  have size : ((m-a-b : Nat) : Int)=M-A-B := by dsimp only [M,A,B]; omega
  rw [←size] at strict
  simpa only [←Int.natCast_pow, ←Int.natCast_add, Int.ofNat_lt] using strict

#print axioms first_colour_cap
#print axioms overlap_exceeds_defects

end Erdos556External.OddCutBudgetArithmetic188
