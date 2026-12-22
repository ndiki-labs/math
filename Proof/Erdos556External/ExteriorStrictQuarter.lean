module
import all Erdos556External.KopylovOdd
import all Erdos556External.ExteriorLargeBlocks
import all Erdos556External.StrictQuarterCycles
import Mathlib.Algebra.Order.Ring.Int
import Mathlib.Tactic.Ring

/-! Private #556, Christian Hissibini.
FG exterior bound in the exact source range, with NO Brandt premise.
The strict-quarter interpolation and the general odd Kopylov theorem
are proved. Arithmetic helpers are private to this selected consumer.
The wider near-quarter Brandt theorem is not asserted or used.
-/
namespace Erdos556External.ExteriorStrictQuarter
open RamseyC9 ExteriorBlockReduction ExteriorPotential KopylovBudget StrictQuarterCycles
set_option autoImplicit false

private def cap (m p : Nat) : Nat :=
  Nat.choose (2*m) 2+Nat.choose (p-2*m+1) 2

private theorem choose_twice (r : Nat) :
    2*(Nat.choose r 2 : Int)=(r : Int)*((r : Int)-1) := by
  by_cases zero : r=0
  · simp [zero]
  · have positive : 1 ≤ r := by omega
    have raw : 2*Nat.choose r 2=r*(r-1) := by
      have h := (Nat.add_one_mul_choose_eq (r-1) 1).symm
      have pred : r-1+1=r := by omega
      simpa only [Nat.choose_one_right,pred,Nat.mul_comm] using h
    have lifted := congrArg (fun x : Nat => (x : Int)) raw
    simpa only [Nat.cast_mul,Nat.cast_ofNat,Nat.cast_sub positive,Nat.cast_one] using lifted

private theorem cap_twice (m p : Nat) (lower : 2*m ≤ p) :
    2*(cap m p : Int)=
      (2*(m : Int))*(2*(m : Int)-1)+
      ((p : Int)-2*(m : Int)+1)*((p : Int)-2*(m : Int)) := by
  unfold cap
  calc
    _ = 2*(Nat.choose (2*m) 2 : Int)+2*(Nat.choose (p-2*m+1) 2 : Int) := by
      rw [Nat.cast_add];ring
    _ = _ := by
      rw [choose_twice,choose_twice]
      simp only [Nat.cast_add,Nat.cast_sub lower,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_one]
      ring

private theorem value_twice (p r s : Nat) (room : r ≤ p) :
    2*(value p r s : Int)=(r : Int)*((r : Int)-1)+
      2*(s : Int)*((p : Int)-(r : Int)) := by
  unfold value
  rw [Nat.cast_add,Nat.cast_mul,Nat.cast_sub room]
  calc
    _ = 2*(Nat.choose r 2 : Int)+2*(s : Int)*((p : Int)-(r : Int)) := by ring
    _ = _ := by rw [choose_twice]

private theorem consecutive_product (z : Int) : 0 ≤ z*(z+1) := by
  by_cases nonnegative : 0 ≤ z
  · exact mul_nonneg nonnegative (by omega)
  · exact mul_nonneg_of_nonpos_of_nonpos (by omega) (by omega)

private theorem endpoint_caps (m p : Nat) (two : 2 ≤ m) (lower : 2*m+1 ≤ p) :
    max (value p m m) (value p (2*m-1) 2) ≤ cap m p := by
  have whole := cap_twice m p (by omega)
  have first := value_twice p m m (by omega)
  have second := value_twice p (2*m-1) 2 (by omega)
  have castR : ((2*m-1 : Nat) : Int)=2*(m : Int)-1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ 2*m)]
    simp only [Nat.cast_mul,Nat.cast_ofNat,Nat.cast_one]
  rw [castR] at second
  have difference1 : 2*(cap m p : Int)=2*(value p m m : Int)+
      ((p : Int)-3*(m : Int))*((p : Int)-3*(m : Int)+1) := by
    rw [whole,first];ring
  have nonnegative1 := consecutive_product ((p : Int)-3*(m : Int))
  have difference2 : 2*(cap m p : Int)=2*(value p (2*m-1) 2 : Int)+
      (((p : Int)-2*(m : Int)-2)*((p : Int)-2*(m : Int)-1)+4*((m : Int)-2)) := by
    rw [whole,second];ring
  have nonnegative2 := consecutive_product ((p : Int)-2*(m : Int)-2)
  have normalize : ((p : Int)-2*(m : Int)-2)+1=(p : Int)-2*(m : Int)-1 := by omega
  rw [normalize] at nonnegative2
  have constant : 0 ≤ 4*((m : Int)-2) := mul_nonneg (by decide) (by omega)
  exact Nat.max_le.mpr ⟨by omega,by omega⟩

private theorem budget_eq_cap (m p : Nat) (positive : 1 ≤ m) (lower : 2*m+1 ≤ p) :
    budget (2*m-1) (p-1)=cap m p := by
  have big : ¬ p-1 ≤ 2*m-1 := by omega
  rw [budget,ite_eq_right big]
  unfold triangle cap
  have first : 2*m-1+1=2*m := by omega
  have second : p-1-(2*m-1)+1=p-2*m+1 := by omega
  rw [first,second]


private theorem strict_density_of_excess (m p e : Nat) (lower : 2*m ≤ p)
    (excess : cap m p < e) : p*p < 4*e := by
  have whole := cap_twice m p lower
  have identity : 4*(cap m p : Int)+1=(p : Int)*(p : Int)+
      (4*(m : Int)-(p : Int)-1)*(4*(m : Int)-(p : Int)-1) := by
    calc
      _ = 2*(2*(cap m p : Int))+1 := by ring
      _ = _ := by rw [whole];ring
  have square : 0 ≤ (4*(m : Int)-(p : Int)-1)*(4*(m : Int)-(p : Int)-1) := mul_self_nonneg _
  have castSquare : ((p*p : Nat) : Int)=(p : Int)*(p : Int) := by simp
  have lifted : ((p*p : Nat) : Int) < ((4*e : Nat) : Int) := by
    simp only [Nat.cast_mul,Nat.cast_ofNat]
    omega
  omega

theorem two_connected_exterior_cap {m p : Nat} (two : 2 ≤ m) (lower : 2*m+1 ≤ p)
    (G : Graph p) (connected : G.IsTwoConnected) (avoidExact : ¬ ContainsExact G (2*m+1)) :
    G.edgeCount ≤ budget (2*m-1) (p-1) := by
  rw [budget_eq_cap m p (by omega) lower]
  apply Nat.le_of_not_lt
  intro tooMany
  have density := strict_density_of_excess m p G.edgeCount (by omega) tooMany
  have noLong : ¬ G.HasCycleAtLeast (2*m+1) :=
    fun long => avoidExact (strict_quarter_cycle_interpolation G density (2*m+1) (by omega) long)
  have kopylov := KopylovOdd.kopylov_odd G two lower connected noLong
  have remainder : p-2*m+1=p-(2*m-1) := by omega
  rw [remainder] at kopylov
  change G.edgeCount ≤ max (value p m m) (value p (2*m-1) 2) at kopylov
  have bound := Nat.le_trans kopylov (endpoint_caps m p two lower)
  omega

/-- Exact actual-graph FG exterior cap. No external mathematical
theorem remains as a supplied premise in this statement. -/
theorem source_exterior_bound {N m : Nat} (two : 2 ≤ m)
    (exterior : List (Fin N)) (distinct : exterior.Nodup)
    (lower : 2*m ≤ exterior.length) (upper : exterior.length ≤ 4*m)
    (colour : Erdos556.EdgeColouring N) (symmetric : ∀ x y,colour x y=colour y x) (c : Fin 3)
    (cycleFree : ¬ Erdos556.MonochromaticCycle (2*m+1) colour) :
    (colourGraph colour symmetric c).edgeCountIn exterior ≤
      Nat.choose (2*m) 2+Nat.choose (exterior.length-2*m+1) 2 := by
  apply ExteriorLargeBlocks.source_bound_from_large_nonbipartite two exterior distinct lower upper
    colour symmetric c cycleFree
  intro p large size G connected nonbipartite avoidExact
  exact two_connected_exterior_cap two large G connected avoidExact

#check two_connected_exterior_cap
#print axioms two_connected_exterior_cap
#check source_exterior_bound
#print axioms source_exterior_bound
end Erdos556External.ExteriorStrictQuarter
