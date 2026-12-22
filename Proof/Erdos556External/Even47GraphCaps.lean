module
public meta import Lean.PrivateName
import all Erdos556External.Even47Numerics
import all Erdos556External.EvenTriangleCutBudget
import Lean

/-! Christian Hissibini, private. Convert the two graph bounds for the
finite even recurrence to its exact natural-number expressions. -/
namespace Erdos556External.Even47GraphCaps

open RamseyC9 SimpleGraph Even47Numerics
open EvenTriangleRamp116 (coefficient variance loss linear)
open EvenTriangleCutBudget (EvenPathBudget)
open EvenEdgeNeighbourhoods116 (NoTriangle)
open scoped Classical
set_option autoImplicit false
universe u

macro "finiteEvenWoodall%" name:ident : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `Erdos556External.WoodallEven name.getId))

theorem pairs_eq_choose (s : Nat) : pairs s=Nat.choose s 2 := by
  have twice := InitialHereditaryCore.choose_twice s
  unfold pairs
  omega

theorem small_bound {n k : Nat} (G : Graph n) (three : 3≤k)
    (below : n≤base k) (avoid : ¬ExteriorBlockReduction.ContainsExact G (2*k)) :
    G.edgeCount≤smallCap k n := by
  by_cases interior : n<base k
  · have cap := ExactEvenSmallOrders.exact_cycle_free_bound G three
      (by unfold base at interior;omega) avoid
    have range : n-1≤2*(2*k-2) := by unfold base at interior;omega
    simpa only [smallCap,if_pos interior,WoodallEven.cap,if_pos range,
      pairs_eq_choose,ExteriorPotential.triangle] using cap
  have boundary : n=4*k-2 := by unfold base at below interior;omega
  rw [smallCap,if_neg interior]
  apply Nat.le_of_not_lt
  intro excess
  have density : n*n<4*G.edgeCount := by omega
  have noLong : ¬G.HasCycleAtLeast (2*k) := fun long =>
    avoid (StrictQuarterCycles.strict_quarter_cycle_interpolation G density (2*k) (by omega) long)
  have woodall := WoodallEven.small_order_circumference_bound G three (by unfold base at below;exact below)
    noLong
  have doubled := (finiteEvenWoodall% Erdos556External.WoodallEven.cap_double_base) k three
  rw [←boundary] at doubled
  have castOrder : (n : Int)=4*(k : Int)-2 := by omega
  have square : (n : Int)*(n : Int)=16*(k : Int)^2-16*(k : Int)+4 := by rw [castOrder];ring
  have gap : 0≤8*(k : Int)-8 := by omega
  have real := Int.ofNat_le.mpr woodall
  have contradiction := Int.ofNat_lt.mpr density
  push_cast at contradiction real
  nlinarith only [doubled,square,gap,real,contradiction]

private theorem pairs_cast (s : Nat) : (pairs s : ℚ)=(s : ℚ)*((s : ℚ)-1)/2 := by
  by_cases zero : s=0
  · simp [pairs,zero]
  have twice := congrArg (fun n : Nat => (n : ℚ)) (InitialHereditaryCore.choose_twice s)
  push_cast [Nat.cast_sub (show 1≤s by omega)] at twice
  rw [pairs_eq_choose]
  linarith only [twice]

theorem triangle_bound {V : Type u} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {k : Nat} (large : 2≤k) (budget : EvenPathBudget.{u} (k-2))
    (absent : NoTriangle G) (noCycle : ¬(ActualOddBase.labelled G).HasCycleLength (2*k)) :
    G.edgeFinset.card≤triangleCap k (Fintype.card V) := by
  let c := k-2
  let C : ℚ := c
  let s := Fintype.card V
  let e := G.edgeFinset.card
  have forbidden : ¬(ActualOddBase.labelled G).HasCycleLength (2*c+4) := by
    simpa only [show 2*c+4=2*k by dsimp only [c];omega] using noCycle
  have localBounds := EvenTriangleCutBudget.cut_bounds G absent c budget forbidden
  have count := EvenFourCycleInequality116.edge_coefficient G absent C (by positivity) localBounds
  change coefficient C*(e : ℚ)≤variance C*((s : ℚ)*((s : ℚ)-1)/2)+loss C*(s : ℚ) at count
  rw [←pairs_cast] at count
  have denom : ((triangleDenominator c : Nat) : ℚ)=72*coefficient C := by
    dsimp only [triangleDenominator,C,coefficient,variance,linear]
    push_cast
    ring
  have num : ((triangleNumerator c s : Nat) : ℚ)=
      72*(variance C*(pairs s : ℚ)+loss C*(s : ℚ)) := by
    dsimp only [triangleNumerator,C,variance,loss]
    push_cast
    ring
  have whole : ((e*triangleDenominator c : Nat) : ℚ)≤(triangleNumerator c s : ℚ) := by
    rw [Nat.cast_mul,denom,num]
    linarith only [count]
  have pos : 0<triangleDenominator c := by unfold triangleDenominator;positivity
  exact (Nat.le_div_iff_mul_le pos).mpr (by exact_mod_cast whole)

#print axioms small_bound
#print axioms triangle_bound

end Erdos556External.Even47GraphCaps
