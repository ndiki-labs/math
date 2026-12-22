module
import all TeamC32CutData
import all TeamC32Core
import all TeamC32LocalPaid
import all TeamC32SplitPaid
import all TeamC32Seeds

/-! Actual hereditary connectivity for the fixed 2583 cut schedule. -/
namespace Erdos556External.TeamC32CutAssembly

open Erdos556 RamseyC9 SimpleGraph Even47Numerics
open Erdos556.OddWindows
open TeamC32CutData (profile)
set_option autoImplicit false

theorem engine : TeamC32Core.CutEngine :=
  TeamC32CutCheck.actual TeamC32CutCheck.anchorEngine TeamC32SplitPaid.engine TeamC32LocalPaid.engine

theorem connected {colour : Erdos556.EdgeColouring 125} {sym : ∀ x y,colour x y=colour y x}
    {c : Fin 3} (K : TeamC32Core.Core (k:=16) colour sym c profile) :
    ∀ D : Set {v : Fin 125 // v∈K.vertices},
      D.ncard<profile.links K.vertices.length → (K.graph.induce Dᶜ).Connected :=
  TeamC32Core.Core.connected_after_deletion (by decide) engine K

theorem recruit (colour : Erdos556.EdgeColouring 125) (sym : ∀ x y,colour x y=colour y x)
    (absence : ¬MonochromaticCycle 32 colour) :
    ∃ c : Fin 3,∃ K : TeamC32Core.Core (k:=16) colour sym c profile,
      ∃ triangle : Path K.graph.Adj 3,K.graph.Adj (triangle.vertex 2) (triangle.vertex 0) :=
  TeamC32Core.recruit rfl TeamC32Seeds.order62 TeamC32Seeds.order63 profile colour sym absence

#check connected
#check recruit
#print axioms engine
#print axioms connected
#print axioms recruit
end Erdos556External.TeamC32CutAssembly
