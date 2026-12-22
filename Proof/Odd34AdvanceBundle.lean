module
public meta import Lean.PrivateName
import all Odd34CycleMixed
import all Odd34ShortOrdinary12
import all Odd34UniformOrdinaryAdvance12
import all Odd34PaidOrdinaryAdvance20
import all Odd34TriangleAdvanceWide
import all Odd34TriangleAdvancePaid
import all Odd34NarrowOrdinaryAdvance34
import all Odd34NarrowTriangleAdvance32
import all OddPathEight12
import all OddPathNine12

namespace Erdos556External.Odd34AdvanceBundle

open SimpleGraph Erdos556.OddWindows PathExtension TwoPathExtension Odd34CycleMixed
set_option autoImplicit false

macro "odd35OrdinaryVeryShort%" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `Erdos556External.OddAdaptivePathAdvance
    `Erdos556External.OddAdaptivePathAdvance.short_path_extension))

theorem build (small : Odd34CloseDetour12.ShortDetours) (five : Odd34TriangleClose10.FiveDetour) (six : Odd34TriangleClose10.SixDetour) :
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
    exact Odd34ShortOrdinary12.extend (m:=34) G small (by decide)
      stock density ambient minimum (fun D few=>connected D (by omega)) P (by omega) last
  · intro V _ p δ G stock density ambient minimum connected P start last
    exact Odd34UniformOrdinaryAdvance12.extend (m:=34) G small (by decide) (by decide) last
      stock density ambient minimum connected P start
  · intro V _ p δ G stock density ambient minimum connected P start last
    exact Odd34PaidOrdinaryAdvance20.extend (m:=36) G (by decide) (by decide) (by omega)
      stock density ambient minimum connected P start
  · intro V _ p δ G stock density ambient minimum connected free P start last
    exact Odd34TriangleAdvanceWide.extend (m:=34) G five six (by decide) (by decide) last
      stock density ambient minimum connected free P start
  · intro V _ p δ G stock density ambient minimum connected free P start last
    exact Odd34TriangleAdvancePaid.extend (m:=34) G (by decide) (by decide) (by omega)
      stock density ambient minimum connected free P start
  · intro V _ p δ G stock density ambient minimum connected P start last
    exact Odd34NarrowOrdinaryAdvance34.extend (m:=35) G (by decide) (by decide) last
      stock density ambient minimum connected P start
  intro V _ p δ G stock density ambient minimum connected free P start last
  exact Odd34NarrowTriangleAdvance32.extend (m:=34) G (by decide) (by decide) last
    stock density ambient minimum connected free P start

#print axioms build
end Erdos556External.Odd34AdvanceBundle
