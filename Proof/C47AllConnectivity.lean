module
import all TeamC47Assembly
import all Odd23HeadClosure
import all Odd23LateRows

namespace Erdos556External.C47AllConnectivity
open Erdos556 RamseyC9 SimpleGraph
set_option autoImplicit false

def Late : Prop :=
  ∀ (colour : Erdos556.EdgeColouring 185) (sym : ∀ x y, colour x y=colour y x)
    (c : Fin 3), ¬MonochromaticCycle 47 colour →
    ∀ K : Odd23Ramp.Core 23 (colourGraph colour sym c), 96≤K.vertices.length →
    ∀ D : Set {v : Fin 185 // v∈K.vertices}, D.ncard<Odd23LateRows.links K.vertices.length →
      (((InitialCoreConnectivity.actualGraph (colourGraph colour sym c)).induce
        {v | v∈K.vertices}).induce Dᶜ).Connected

theorem connected (late : Late) : TeamC47Assembly.Connectivity := by
  intro colour sym c absence K later D small
  by_cases first : K.vertices.length≤95
  · have possible : ∀ s : Fin 96, 93≤s.val → Odd23LateRows.links s.val≤16 := by decide +kernel
    have upper := possible ⟨K.vertices.length,by omega⟩ later
    exact Odd23HeadClosure.connected (by decide : 23≤23) (by decide : 23≤23)
      colour sym c absence K later first D (small.trans_le upper)
  exact late colour sym c absence K (by omega) D small

#print axioms connected
end Erdos556External.C47AllConnectivity
