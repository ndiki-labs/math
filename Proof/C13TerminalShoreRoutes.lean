module
public meta import Lean.PrivateName
import all C13TerminalEvenRoutes
import Mathlib.Tactic.FinCases

/-! Christian Hissibini, private. Recruit the prescribed even routes
from the actual defect budget of the terminal bipartite graph. -/
namespace Erdos556External.C13TerminalShoreRoutes

open RamseyC9 C13BipartiteDefects C13BipartiteThreePath
open scoped BigOperators
set_option autoImplicit false

macro "terminalRow%" name:ident : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `C13BipartiteDefects name.getId))

private theorem erase_cost {V : Type} [DecidableEq V] (S : Finset V) (x : V) :
    S.card≤(S.erase x).card+1 := by
  by_cases has : x∈S
  · rw [Finset.card_erase_of_mem has]
    omega
  rw [Finset.erase_eq_of_notMem has]
  omega

private theorem short_path {n : Nat} (G : Graph n) (part : Fin n→Bool) (c : Bool)
    (x y : Fin n) (apart : x≠y)
    (large : (side part (!c)).card<
      G.degreeIn (sideList part (!c)) x+G.degreeIn (sideList part (!c)) y) :
    Nonempty (G.SimplePath 2 x y) := by
  classical
  let X := neighbors G part c x
  let Y := neighbors G part c y
  have fits : X∪Y⊆side part (!c) := by
    intro z hz
    rcases Finset.mem_union.mp hz with left | right
    · exact (neighbors_spec.mp left).1
    exact (neighbors_spec.mp right).1
  have cap := Finset.card_le_card fits
  have union := Finset.card_union_add_card_inter X Y
  have left : X.card=G.degreeIn (sideList part (!c)) x := neighbors_card G part c x
  have right : Y.card=G.degreeIn (sideList part (!c)) y := neighbors_card G part c y
  obtain ⟨z,hz⟩ := Finset.card_pos.mp (by omega : 0<(X∩Y).card)
  obtain ⟨xz,yz⟩ := Finset.mem_inter.mp hz
  have first := (neighbors_spec.mp xz).2
  have last := G.symmetric (neighbors_spec.mp yz).2
  have xz' : x≠z := fun h=>G.loopless z (h ▸ first)
  have zy' : z≠y := fun h=>G.loopless y (h ▸ last)
  let labels : Fin 3→Fin n := ![x,z,y]
  have once : Function.Injective labels := by
    intro i j same
    fin_cases i <;> fin_cases j <;> simp_all [labels,Ne.symm apart,Ne.symm xz',Ne.symm zy']
  refine ⟨⟨labels,once,rfl,rfl,?_⟩⟩
  intro i
  fin_cases i
  · exact first
  exact last

theorem routes {n : Nat} (G : Graph n) (part : Fin n→Bool)
    (proper : ∀ x y,G.Adj x y → part x≠part y) (c : Bool) (debt allowed minimum : Nat)
    (budget : (side part c).card*(side part (!c)).card≤G.edgeCount+debt)
    (large : 6+debt/(allowed+1)≤(side part c).card)
    (common : 2*allowed+5≤(side part (!c)).card) (enough : allowed+2≤minimum)
    (x y : Fin n) (xSide : x∈side part c) (ySide : y∈side part c) (apart : x≠y)
    (xDegree : minimum≤G.degreeIn (sideList part (!c)) x)
    (yDegree : minimum≤G.degreeIn (sideList part (!c)) y) :
    ∀ l : Nat,(4≤l ∨ (side part (!c)).card<2*minimum) →
      2≤l → l≤10 → l%2=0 → Nonempty (G.SimplePath l x y) := by
  classical
  let good := (side part c).filter (fun u=>(defects G part c u).card≤allowed)
  let bad := (side part c).filter (fun u=>allowed<(defects G part c u).card)
  have pay (u : Fin n) (hu : u∈bad) : allowed+1≤(defects G part c u).card := by
    have h := (Finset.mem_filter.mp hu).2
    omega
  have badCost := Finset.sum_le_sum (s:=bad) pay
  rw [Finset.sum_const,Nat.nsmul_eq_mul] at badCost
  have total := oriented G part proper c
  have subset := Finset.sum_le_sum_of_subset (f:=fun u=>(defects G part c u).card)
    (show bad⊆side part c from Finset.filter_subset _ _)
  have small : bad.card≤debt/(allowed+1) := by
    apply (Nat.le_div_iff_mul_le (by omega : 0<allowed+1)).mpr
    omega
  have partition : bad.card+good.card=(side part c).card := by
    have disjoint : Disjoint bad good := Finset.disjoint_left.mpr (by
      intro u hu hv
      exact Nat.not_le_of_lt (Finset.mem_filter.mp hu).2 (Finset.mem_filter.mp hv).2)
    have cover : bad∪good=side part c := by
      ext u
      by_cases inside : (defects G part c u).card≤allowed
      · simp [bad,good,inside,Nat.not_lt_of_ge inside]
      simp [bad,good,inside,Nat.lt_of_not_ge inside]
    rw [←Finset.card_union_of_disjoint disjoint,cover]
  let spare := (good.erase x).erase y
  have spareSize : 4≤spare.card := by
    have before := erase_cost good x
    have after := erase_cost (good.erase x) y
    change _≤spare.card+1 at after
    omega
  have memGood (v : Fin n) (hv : v∈spare) :
      v∈side part c ∧ (defects G part c v).card≤allowed :=
    Finset.mem_filter.mp (Finset.mem_erase.mp (Finset.mem_erase.mp hv).2).2
  have distinct (v : Fin n) (hv : v∈spare) : v≠x ∧ v≠y :=
    ⟨(Finset.mem_erase.mp (Finset.mem_erase.mp hv).2).1,(Finset.mem_erase.mp hv).1⟩
  intro l chosen lower higher parity
  by_cases few : l=2
  · subst l
    apply short_path G part c x y apart
    omega
  let j := l/2-1
  have exactLength : 2*(j+1)=l := by dsimp [j];omega
  have jLow : 1≤j := by dsimp [j];omega
  have jHigh : j≤4 := by dsimp [j];omega
  rw [←exactLength]
  apply C13TerminalEvenRoutes.from_shore_pool G part c j jLow x y xSide ySide apart
    spare (by omega) (fun v hv=>(memGood v hv).1) distinct
  · intro v hv
    have loss := (memGood v hv).2
    have equation := (terminalRow% Erdos556External.C13BipartiteDefects.row_total) G part c v
    omega
  · intro v hv
    have loss := (memGood v hv).2
    have equation := (terminalRow% Erdos556External.C13BipartiteDefects.row_total) G part c v
    omega
  intro u hu v hv
  have uLoss := (memGood u hu).2
  have vLoss := (memGood v hv).2
  have uEq := (terminalRow% Erdos556External.C13BipartiteDefects.row_total) G part c u
  have vEq := (terminalRow% Erdos556External.C13BipartiteDefects.row_total) G part c v
  omega

set_option pp.fullNames true in
#check @routes
#print axioms routes

end Erdos556External.C13TerminalShoreRoutes
