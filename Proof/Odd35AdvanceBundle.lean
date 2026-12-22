module
public meta import Lean.PrivateName
import all Odd35CycleMixed
import all Odd35ShortOrdinary13
import all Odd35UniformOrdinaryAdvance13
import all Odd35PaidOrdinaryAdvance20
import all Odd35TriangleAdvanceWide
import all Odd35TriangleAdvancePaid
import all Odd35NarrowOrdinaryAdvance31
import all Odd35NarrowTriangleAdvance29
import all OddPathEight12
import all OddPathNine12

namespace Erdos556External.Odd35AdvanceBundle

open SimpleGraph Erdos556.OddWindows PathExtension TwoPathExtension Odd35CycleMixed
set_option autoImplicit false

macro "odd35OrdinaryVeryShort%" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `Erdos556External.OddAdaptivePathAdvance
    `Erdos556External.OddAdaptivePathAdvance.short_path_extension))

theorem build (small : Odd35CloseDetour13.ShortDetours) (six : Odd35TriangleClose11.SixDetour) :
    Advances := by
  constructor
  · intro V _ p δ G stock density ambient minimum connected P start last
    by_cases lower : p≤7
    · exact odd35OrdinaryVeryShort% G minimum (by omega) (by omega) P start
    by_cases eight : p=8
    · subst p
      exact OddPathEight12.extend G minimum (by omega) (by omega) P
    by_cases nine : p=9
    · subst p
      exact OddPathNine12.extend G minimum (by omega) (by omega) P
    exact Odd35ShortOrdinary13.extend (m:=35) G small (by decide)
      stock density ambient minimum (fun D few=>connected D (by omega)) P (by omega) last
  · intro V _ p δ G stock density ambient minimum connected P start last
    exact Odd35UniformOrdinaryAdvance13.extend (m:=35) G small (by decide) (by decide) last
      stock density ambient minimum connected P start
  · intro V _ p δ G stock density ambient minimum connected P start last
    exact Odd35PaidOrdinaryAdvance20.extend (m:=36) G (by decide) (by decide) (by omega)
      stock density ambient minimum connected P start
  · intro V _ p δ G stock density ambient minimum connected free P start last
    exact Odd35TriangleAdvanceWide.extend (m:=35) G six (by decide) (by decide) last
      stock density ambient minimum connected free P start
  · intro V _ p δ G stock density ambient minimum connected free P start last
    exact Odd35TriangleAdvancePaid.extend (m:=36) G (by decide) (by decide) (by omega)
      stock density ambient minimum connected free P start
  · intro V _ p δ G stock density ambient minimum connected P start last
    exact Odd35NarrowOrdinaryAdvance31.extend (m:=35) G (by decide) (by decide) last
      stock density ambient minimum connected P start
  intro V _ p δ G stock density ambient minimum connected free P start last
  exact Odd35NarrowTriangleAdvance29.extend (m:=35) G (by decide) (by decide) last
    stock density ambient minimum connected free P start

#print axioms build
end Erdos556External.Odd35AdvanceBundle
