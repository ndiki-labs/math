module
public meta import Lean.PrivateName
import all Erdos556External.OddRamp83CutNumbers
import Lean

/-! Christian Hissibini, private. The first eight orders of the variable
ramp have the same graph contract as the fixed surplus-fourteen ramp. -/
namespace Erdos556External.OddRamp83Head

open RamseyC9 OddRamp83Cuts OddRamp83CutNumbers
set_option autoImplicit false

macro "smallHeadFact%" name:ident : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `Erdos556External.InitialHereditaryCore name.getId))

noncomputable def to_fixed_core {m : Nat} (large : 83≤m)
    {colour : Erdos556.EdgeColouring (8*m+1)} {sym : ∀ x y,colour x y=colour y x}
    {c : Fin 3} (absence : ¬Erdos556.MonochromaticCycle (2*m+1) colour)
    (K : Core (colourGraph colour sym c)) (head : K.vertices.length<4*m+9) :
    VariableHereditaryCore.Core m 13 colour sym c := by
  classical
  have stock := K.lower
  refine ⟨K.vertices,K.distinct,by omega,K.upper,?_,?_,?_⟩
  · rw [←cap_head (by omega : 27≤m) stock head]
    exact K.above
  · intro xs distinct proper
    by_cases small : xs.length≤4*m
    · rw [VariableHereditaryCore.ceiling_small m 13 xs.length (by omega) small]
      exact (smallHeadFact% Erdos556External.InitialHereditaryCore.small_actual_bound)
        (by omega : 2≤m) colour sym c absence xs distinct small
    rw [←cap_head (by omega : 27≤m) (Nat.lt_of_not_ge small) (proper.trans head)]
    exact K.proper xs distinct proper
  intro x hx
  have bound := K.minimum x hx
  simpa only [degree,excess,ite_eq_left head] using bound

theorem vertices_preserved {m : Nat} (large : 83≤m)
    {colour : Erdos556.EdgeColouring (8*m+1)} {sym : ∀ x y,colour x y=colour y x}
    {c : Fin 3} (absence : ¬Erdos556.MonochromaticCycle (2*m+1) colour)
    (K : Core (colourGraph colour sym c)) (head : K.vertices.length<4*m+9) :
    (to_fixed_core large absence K head).vertices=K.vertices := rfl

#print axioms to_fixed_core
#print axioms vertices_preserved

end Erdos556External.OddRamp83Head
