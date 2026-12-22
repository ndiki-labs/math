module
import all Erdos556External.FreshChainClosure

/-! Private #556, Christian Hissibini. Exterior-chain ear bound consumed
by the three-position residual. Actual cycle and chain, no existence axiom.+-/
namespace Erdos556External.ExteriorChainEar
open RamseyC9 ExteriorBlockReduction
set_option autoImplicit false

theorem length_bound {N L t : Nat} (R : Graph N)
    (cycle : Fin L → Fin N) (distinct : Function.Injective cycle)
    (rim : ∀ i,R.Adj (cycle i) (cycle (cycleStep i 1)))
    (maximal : ¬R.HasCycleAtLeast (L+1)) (base : Fin L)
    (gap : Nat) (gapPositive : 1≤gap) (gapSmall : gap<L)
    (positive : 1≤t) (chain : Fin t → Fin N) (injected : Function.Injective chain)
    (outside : ∀ i j,chain i≠cycle j)
    (first : R.Adj (cycle base) (chain ⟨0,by omega⟩))
    (edges : ∀ i : Fin (t-1),R.Adj (chain ⟨i.val,by omega⟩) (chain ⟨i.val+1,by omega⟩))
    (last : R.Adj (chain ⟨t-1,by omega⟩) (cycle (cycleStep base gap))) : t+1≤gap := by
  have turn : cycleStep (cycleStep base gap) (L-gap)=base := by
    rw [cycleStep_add,show gap+(L-gap)=L by omega,cycleStep_period]
  let arc := (R.path_along_cycle cycle distinct rim (cycleStep base gap)
    (l:=L-gap) (by omega)).reframe rfl (congrArg cycle turn)
  have avoid : ∀ i k,chain i≠arc.vertex k := by
    intro i k
    exact outside i _
  have actual := FreshChainClosure.cycle_by_adjoining_fresh_chain R arc
    (by omega) positive chain injected avoid first edges last
  apply Classical.byContradiction
  intro longer
  obtain ⟨vertices,injective,cycleEdges⟩ := actual
  apply maximal
  exact ⟨L-gap+t+1,by omega,vertices,injective,cycleEdges⟩

theorem forbid_two_exterior_vertices {N L : Nat} (four : 4≤L) (R : Graph N)
    (cycle : Fin L → Fin N) (distinct : Function.Injective cycle)
    (rim : ∀ i,R.Adj (cycle i) (cycle (cycleStep i 1)))
    (maximal : ¬R.HasCycleAtLeast (L+1)) (base : Fin L)
    (u v : Fin N) (different : u≠v) (uOutside : ∀ i,u≠cycle i) (vOutside : ∀ i,v≠cycle i)
    (first : R.Adj (cycle base) u) (middle : R.Adj u v)
    (last : R.Adj v (cycle (cycleStep base 2))) : False := by
  let chain : Fin 2 → Fin N := fun i => if i.val=0 then u else v
  have injected : Function.Injective chain := by
    intro i j equal
    dsimp only [chain] at equal
    split at equal <;> split at equal
    · exact Fin.ext (by omega)
    · exact False.elim (different equal)
    · exact False.elim (different equal.symm)
    · exact Fin.ext (show i.val=j.val by have := i.isLt;have := j.isLt;omega)
  have outside : ∀ i j,chain i≠cycle j := by
    intro i j
    dsimp only [chain]
    split
    · exact uOutside j
    · exact vOutside j
  have edges : ∀ i : Fin 1,R.Adj (chain i.castSucc) (chain i.succ) := by
    intro i
    have only : i=0 := Fin.ext (show i.val=0 by have := i.isLt;omega)
    subst i
    exact middle
  have bound := length_bound R cycle distinct rim maximal base 2
    (by omega) (by omega) (t:=2) (by decide) chain injected outside first edges last
  omega

theorem forbid_three_exterior_vertices {N L : Nat} (four : 4≤L) (R : Graph N)
    (cycle : Fin L → Fin N) (distinct : Function.Injective cycle)
    (rim : ∀ i,R.Adj (cycle i) (cycle (cycleStep i 1)))
    (maximal : ¬R.HasCycleAtLeast (L+1)) (base : Fin L)
    (x u y : Fin N) (xu : x≠u) (xy : x≠y) (uy : u≠y)
    (xOutside : ∀ i,x≠cycle i) (uOutside : ∀ i,u≠cycle i) (yOutside : ∀ i,y≠cycle i)
    (first : R.Adj (cycle base) x) (second : R.Adj x u)
    (third : R.Adj u y) (last : R.Adj y (cycle (cycleStep base 2))) : False := by
  let chain : Fin 3 → Fin N := fun i => if i.val=0 then x else if i.val=1 then u else y
  have injected : Function.Injective chain := by
    intro i j equal
    by_cases i0 : i.val=0 <;> by_cases i1 : i.val=1 <;>
      by_cases j0 : j.val=0 <;> by_cases j1 : j.val=1
    all_goals simp only [chain,i0,i1,j0,j1,ite_true,ite_false] at equal
    all_goals first
      | exact False.elim (xu equal)
      | exact False.elim (xu equal.symm)
      | exact False.elim (xy equal)
      | exact False.elim (xy equal.symm)
      | exact False.elim (uy equal)
      | exact False.elim (uy equal.symm)
      | exact Fin.ext (show i.val=j.val by have := i.isLt;have := j.isLt;omega)
  have outside : ∀ i j,chain i≠cycle j := by
    intro i j
    dsimp only [chain]
    split
    · exact xOutside j
    · split
      · exact uOutside j
      · exact yOutside j
  have edges : ∀ i : Fin 2,R.Adj (chain ⟨i.val,by omega⟩) (chain ⟨i.val+1,by omega⟩) := by
    intro i
    by_cases zero : i.val=0
    · have index : i=0 := Fin.ext zero
      subst i
      exact second
    · have index : i=1 := Fin.ext (show i.val=1 by have := i.isLt;omega)
      subst i
      exact third
  have bound := length_bound R cycle distinct rim maximal base 2
    (by omega) (by omega) (t:=3) (by decide) chain injected outside first edges last
  omega

end Erdos556External.ExteriorChainEar
