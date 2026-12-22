module
public meta import Lean.PrivateName
import all Erdos556External.ExteriorStrictQuarter
import Lean

/-! Private necessary common structural cap for the large-even branch.
Christian Hissibini. Reuse the qualified odd-threshold circumference theorem
at ITS true type: strict-quarter interpolation at exact EVEN target2m
forbids all longer cycles>=2m+1. No odd-cycle avoidance is assumed.
DRAFT until independent checks and admission of the full consumer pass. -/
namespace Erdos556External.EvenCoarseExterior
open RamseyC9 ExteriorBlockReduction ExteriorPotential
open scoped Classical
set_option autoImplicit false

macro "evenCoarseFact%" name:ident : term =>
 pure (Lean.mkIdent (Lean.mkPrivateNameCore `Erdos556External.ExteriorStrictQuarter name.getId))
macro "evenLargeFact%" name:ident : term =>
 pure (Lean.mkIdent (Lean.mkPrivateNameCore `Erdos556External.ExteriorLargeBlocks name.getId))

private theorem two_connected_cap {m p : Nat} (two : 2≤m) (lower : 2*m+1≤p)
    (G : Graph p) (connected : G.IsTwoConnected) (avoid : ¬ContainsExact G (2*m)) :
    G.edgeCount≤budget (2*m-1) (p-1) := by
  rw [(evenCoarseFact% Erdos556External.ExteriorStrictQuarter.budget_eq_cap) m p (by omega) lower]
  apply Nat.le_of_not_lt
  intro excess
  have density:=(evenCoarseFact% Erdos556External.ExteriorStrictQuarter.strict_density_of_excess)
    m p G.edgeCount (by omega) excess
  have noLong : ¬G.HasCycleAtLeast (2*m+1) := by
    rintro ⟨length,long,cycle⟩
    exact avoid (StrictQuarterCycles.strict_quarter_cycle_interpolation G density (2*m)
      (by omega) ⟨length,by omega,cycle⟩)
  have kopylov:=KopylovOdd.kopylov_odd G two lower connected noLong
  have remainder : p-2*m+1=p-(2*m-1) := by omega
  rw [remainder] at kopylov
  change G.edgeCount≤max (KopylovBudget.value p m m) (KopylovBudget.value p (2*m-1) 2) at kopylov
  have bound:=Nat.le_trans kopylov
    ((evenCoarseFact% Erdos556External.ExteriorStrictQuarter.endpoint_caps) m p two lower)
  omega

theorem actual_list_cap {N m : Nat} (two : 2≤m)
    (xs : List (Fin N)) (distinct : xs.Nodup) (upper : xs.length≤4*m)
    (colour : Erdos556.EdgeColouring N) (symmetric : ∀x y,colour x y=colour y x)
    (blue : Fin 3) (cycleFree : ¬Erdos556.MonochromaticCycle (2*m) colour) :
    (colourGraph colour symmetric blue).edgeCountIn xs≤budget (2*m-1) (xs.length-1) := by
  obtain ⟨zero,one,mono,add⟩:=potential_laws (2*m-1) (by omega)
  apply actual_exterior_budget xs distinct colour symmetric blue cycleFree
    (budget (2*m-1)) zero one (fun a b below _=>mono a b below)
    (fun a b room=>add a b (by omega))
  intro p size G connected avoid
  by_cases small : p≤2*m
  · exact Nat.le_trans ((evenLargeFact% Erdos556External.ExteriorLargeBlocks.complete_bound) G)
      ((evenLargeFact% Erdos556External.ExteriorLargeBlocks.small_budget) two small)
  · exact two_connected_cap two (by omega) G connected avoid

#check actual_list_cap
#print axioms actual_list_cap
end Erdos556External.EvenCoarseExterior
