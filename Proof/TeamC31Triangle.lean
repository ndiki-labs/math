module
import all C31Cases

namespace Erdos556External.TeamC31Triangle
open SimpleGraph Erdos556 RamseyC9 Erdos556.OddWindows
open GraphBicycles ActualOddBase ActualCoreComponents
open PathExtension TwoPathExtension
set_option autoImplicit false
set_option maxHeartbeats 3000000

theorem cycle_of_triangle {V : Type} [Fintype V] {δ : Nat} (G : SimpleGraph V)
    (minimum : ∀ v,δ≤degree G.Adj v) (lower : 61≤Fintype.card V)
    (density : Fintype.card V+7≤4*δ) (degreeFloor : 20≤δ)
    (volume : Fintype.card V-3<3*(δ-3+1+7)+7)
    (connected : ∀ S : Set V,S.ncard<11 → (G.induce Sᶜ).Connected)
    (triangle : Path G.Adj 3) (close : G.Adj (triangle.vertex 2) (triangle.vertex 0)) :
    (labelled G).HasCycleLength 31 := by
  have sound : OddFanClose.SoundGap (OddTenDeparture.Gap C31Plans.paint) := by
    intro p i j hi hj gap
    exact OddTenDeparture.gap_flip C31Plans.paint hi hj gap
  have route : OddFanEngine.Routes (OddTenDeparture.Gap C31Plans.paint) 30 20 10 :=
    by
      intro U inst p d H P minimum absent network high long roof
      exact OddTenDeparture.route C31Plans.paint H P minimum absent network (by omega) long (by omega) (by omega)
  exact OddFanEngine.triangle (k:=8) sound route C31Plans.catalogue
    (by decide) (by decide) (by decide) (by decide) (by decide)
    G minimum (by omega) density degreeFloor (by omega) connected triangle close

#print axioms cycle_of_triangle
end Erdos556External.TeamC31Triangle
