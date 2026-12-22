module
public meta import Lean.PrivateName
import all Erdos556External.OddAdjustedRamp72CutNumbers
import Lean

/-! Christian Hissibini, private. The head orders of the variable
ramp have the same graph contract as the fixed surplus-fourteen ramp. -/
namespace Erdos556External.OddAdjustedRamp72Head

open RamseyC9 OddAdjustedRamp72Cuts OddAdjustedRamp72CutNumbers
set_option autoImplicit false

macro "smallHeadFact%" name:ident : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `Erdos556External.InitialHereditaryCore name.getId))

noncomputable def to_fixed_core {m : Nat} (large : 72≤m)
    {colour : Erdos556.EdgeColouring (8*m+1)} {sym : ∀ x y,colour x y=colour y x}
    {c : Fin 3} (absence : ¬Erdos556.MonochromaticCycle (2*m+1) colour)
    (K : Core (colourGraph colour sym c)) (head : K.vertices.length<middle m) :
    VariableHereditaryCore.Core m (headSurplus m-1) colour sym c := by
  classical
  have stock := K.lower
  refine ⟨K.vertices,K.distinct,by omega,K.upper,?_,?_,?_⟩
  · rw [←cap_head (by omega : 43≤m) stock head]
    exact K.above
  · intro xs distinct proper
    by_cases small : xs.length≤4*m
    · have bounds := headSurplus_bounds m
      rw [VariableHereditaryCore.ceiling_small m (headSurplus m-1) xs.length (by omega) small]
      exact (smallHeadFact% Erdos556External.InitialHereditaryCore.small_actual_bound)
        (by omega : 2≤m) colour sym c absence xs distinct small
    rw [←cap_head (by omega : 43≤m) (Nat.lt_of_not_ge small) (proper.trans head)]
    exact K.proper xs distinct proper
  intro x hx
  have bound := K.minimum x hx
  have bounds := headSurplus_bounds m
  simpa only [degree,excess,ite_eq_left head,show headSurplus m-1+1=headSurplus m by omega] using bound

theorem vertices_preserved {m : Nat} (large : 72≤m)
    {colour : Erdos556.EdgeColouring (8*m+1)} {sym : ∀ x y,colour x y=colour y x}
    {c : Fin 3} (absence : ¬Erdos556.MonochromaticCycle (2*m+1) colour)
    (K : Core (colourGraph colour sym c)) (head : K.vertices.length<middle m) :
    (to_fixed_core large absence K head).vertices=K.vertices := rfl

#print axioms to_fixed_core
#print axioms vertices_preserved

end Erdos556External.OddAdjustedRamp72Head
