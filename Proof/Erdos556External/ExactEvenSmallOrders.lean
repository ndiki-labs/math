module
public meta import Lean.PrivateName
import all Erdos556External.WoodallEven
import Lean

/-! Private selected necessary exact-even bound below the ramp base,
Christian Hissibini. Whole actual graph; absence of the exact cycle is
transported through the proved strict-quarter interpolation. The one
larger order4k-2 is NOT claimed here. DRAFT until all checks pass. -/
namespace Erdos556External.ExactEvenSmallOrders
open RamseyC9 ExteriorBlockReduction ExteriorPotential
open scoped Classical
set_option autoImplicit false

macro "woodallFact%" name:ident : term =>
 pure (Lean.mkIdent (Lean.mkPrivateNameCore `Erdos556External.WoodallEven name.getId))

private theorem strict_of_excess (k n e : Nat) (three : 3≤k) (large : 2*k≤n)
    (upper : n≤4*k-3) (excess : WoodallEven.cap (2*k-2) (n-1)<e) : n*n<4*e := by
  have doubled := (woodallFact% Erdos556External.WoodallEven.cap_double_middle) k n three large upper
  have identity : 4*(WoodallEven.cap (2*k-2) (n-1):Int)+1=
      (n:Int)*(n:Int)+((n:Int)-4*(k:Int)+3)*((n:Int)-4*(k:Int)+3) := by
    calc
      _ = 2*(2*(WoodallEven.cap (2*k-2) (n-1):Int))+1 := by ring
      _ = _ := by rw [doubled];ring
  have square := mul_self_nonneg ((n:Int)-4*(k:Int)+3)
  have over := Int.ofNat_lt.mpr excess
  have target : ((n*n:Nat):Int)<((4*e:Nat):Int) := by
    simp only [Nat.cast_mul,Nat.cast_ofNat]
    omega
  exact Int.ofNat_lt.mp target

private theorem complete_cap {n k : Nat} (G : Graph n) (three : 3≤k)
    (tiny : n≤2*k-1) : G.edgeCount≤WoodallEven.cap (2*k-2) (n-1) := by
  have complete := (kopylovFact% Erdos556External.KopylovCore.complete_list_bound) G (List.finRange n)
  rw [G.edgeCountIn_finRange,List.length_finRange] at complete
  by_cases zero : n=0
  · simpa [zero,WoodallEven.cap,triangle] using complete
  · have positive : 1≤n := by omega
    have same : WoodallEven.cap (2*k-2) (n-1)=Nat.choose n 2 := by
      rw [WoodallEven.cap,if_pos (by omega : n-1≤2*k-2)]
      simp only [triangle,Nat.sub_add_cancel positive]
    simpa only [same] using complete

theorem exact_cycle_free_bound {n k : Nat} (G : Graph n) (three : 3≤k)
    (small : n≤4*k-3) (avoid : ¬ContainsExact G (2*k)) :
    G.edgeCount≤WoodallEven.cap (2*k-2) (n-1) := by
  by_cases tiny : n≤2*k-1
  · exact complete_cap G three tiny
  · apply Nat.le_of_not_lt
    intro excess
    have density := strict_of_excess k n G.edgeCount three (by omega) small excess
    have noLong : ¬G.HasCycleAtLeast (2*k) := by
      intro long
      exact avoid (StrictQuarterCycles.strict_quarter_cycle_interpolation G density
        (2*k) (by omega) long)
    have bound := WoodallEven.small_order_circumference_bound G three (by omega) noLong
    omega

#check exact_cycle_free_bound
#print axioms exact_cycle_free_bound
end Erdos556External.ExactEvenSmallOrders
