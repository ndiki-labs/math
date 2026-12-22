module
public meta import Lean.PrivateName
import all Odd33CycleMixed
import all Odd33ShortOrdinary11
import all Odd33WideRoutes
import all Odd33PaidOrdinaryAdvance18
import all Odd33NarrowOrdinaryAdvance19
import all Odd33TriangleAdvanceWide
import all Odd33TriangleAdvancePaid
import all Odd33TriangleAdvancePeak
import all OddPathEight11
import all OddPathSeven11

namespace Erdos556External.Odd33AdvanceBundle
open SimpleGraph Erdos556.OddWindows PathExtension TwoPathExtension Odd33CycleMixed
set_option autoImplicit false
open scoped Classical

macro "odd33OrdinaryVeryShort%" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `Erdos556External.OddAdaptivePathAdvance
    `Erdos556External.OddAdaptivePathAdvance.short_path_extension))

def Nine : Prop :=
  ∀ {V : Type} [Fintype V] {δ : Nat} (G : SimpleGraph V),
    (∀ x,δ≤degree G.Adj x) → 41≤δ → Fintype.card V+11≤4*δ →
    ∀ P : Path G.Adj 10, Extends P

theorem build (small : Odd33CloseDetour11.ShortDetours) (nine : Nine) : Advances := by
  constructor
  · intro V _ p δ G stock density ambient minimum connected P start last
    by_cases lower : p≤6
    · exact odd33OrdinaryVeryShort% G minimum (by omega) (by omega) P start
    by_cases seven : p=7
    · subst p
      exact OddPathSeven11.extend G minimum (by omega) density P
    by_cases eight : p=8
    · subst p
      exact OddPathEight11.extend G minimum (by omega) density P
    by_cases nineSteps : p=9
    · subst p
      exact nine G minimum stock density P
    exact Odd33ShortOrdinary11.extend (m:=33) G small (by decide)
      stock density (by omega) minimum (fun D few=>connected D (by omega)) P (by omega) last
  · intro V _ p δ G T B stock density ambient minimum original connected noCycle start roof
    by_contra absent
    let H := G.induce T.deletedᶜ
    let P := B.standardDeleted
    rcases Odd33WideRoutes.components_or_route G T B stock minimum original noCycle connected start roof absent with
      smallComponents | ⟨i,j,far,near,q,Qlong,Q,apart,enter,leave⟩
    · rcases BicycleLengthBound.path_length_cases H minimum P absent smallComponents with all | few
      · change Fintype.card ↥(T.deletedᶜ) ≤ p+1 at all
        omega
      · omega
    apply absent
    apply Odd33CloseDetour11.close_detour H small minimum density stock (by omega) roof
      Qlong P Q apart _ i j far near enter leave
    intro r rlo rhi R disjoint
    exact Odd33WideRoutes.extend_detour H minimum stock density P R disjoint start roof rlo rhi
  · intro V _ p δ G stock density ambient minimum connected P start last
    exact Odd33PaidOrdinaryAdvance18.extend (m:=36) G (by decide) (by decide) last
      stock density (by omega) minimum connected P start
  · intro V _ p δ G stock density ambient minimum connected free P start last
    exact Odd33TriangleAdvanceWide.extend (m:=33) G (by decide) (by decide) last
      stock density ambient minimum connected free P start
  · intro V _ p δ G stock density ambient minimum connected free P start last
    exact Odd33TriangleAdvancePaid.extend (m:=33) G (by decide) (by decide) last
      stock density ambient minimum connected free P start
  · intro V _ p δ G stock density ambient minimum connected P start last
    exact Odd33NarrowOrdinaryAdvance19.extend (m:=35) G (by decide) (by decide) last
      stock density ambient minimum connected P start
  intro V _ p δ G stock density ambient minimum connected free P start last
  exact Odd33TriangleAdvancePeak.extend (m:=33) G (by decide) (by decide) last
    stock density ambient minimum connected free P start

#print axioms build
end Erdos556External.Odd33AdvanceBundle
