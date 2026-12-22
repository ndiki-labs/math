module
public meta import Lean.PrivateName
import all Odd36CycleMixed
import all Odd36PathTwelve14
import all Odd36UniformOrdinaryAdvance14
import all Odd36PaidOrdinaryAdvance20
import all Odd36TriangleAdvanceWide
import all Odd36TriangleAdvancePaid
import all OddPathEleven14
import all OddPathTen14

namespace Erdos556External.Odd36AdvanceBundle

open SimpleGraph Erdos556.OddWindows PathExtension TwoPathExtension Odd36CycleMixed
set_option autoImplicit false

macro "odd36OrdinaryVeryShort%" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `Erdos556External.OddAdaptivePathAdvance
    `Erdos556External.OddAdaptivePathAdvance.short_path_extension))

theorem build (small : Odd36CloseDetour14.ShortDetours) (six : Odd36TriangleClose12.SixDetour) :
    Advances := by
  constructor
  · intro V _ p δ G stock density ambient minimum connected P start last
    by_cases lower : p≤9
    · exact odd36OrdinaryVeryShort% G minimum (by omega) (by omega) P start
    by_cases ten : p=10
    · subst p
      exact OddPathTen14.extend G minimum (by omega) density P
    by_cases eleven : p=11
    · subst p
      exact OddPathEleven14.extend G minimum (by omega) density P
    exact Odd36PathTwelve14.extend (m:=36) G small (by decide) (Or.inl (rfl : 3=3))
      (by omega) density ambient minimum connected P (by omega) last
  · intro V _ p δ G stock density ambient minimum connected P start last
    exact Odd36UniformOrdinaryAdvance14.extend (m:=36) G small (by decide) (by decide) last
      stock density ambient minimum connected P start
  · intro V _ p δ G stock density ambient minimum connected P start last
    exact Odd36PaidOrdinaryAdvance20.extend (m:=36) G (by decide) (by decide) last
      stock density ambient minimum connected P start
  · intro V _ p δ G stock density ambient minimum connected free P start last
    exact Odd36TriangleAdvanceWide.extend (m:=36) G six (by decide) (by decide) last
      stock density ambient minimum connected free P start
  intro V _ p δ G stock density ambient minimum connected free P start last
  exact Odd36TriangleAdvancePaid.extend (m:=36) G (by decide) (by decide) last
    stock density ambient minimum connected free P start

#print axioms build
end Erdos556External.Odd36AdvanceBundle
