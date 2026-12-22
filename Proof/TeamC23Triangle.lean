module
import all C23Cases

namespace Erdos556External.TeamC23Triangle
open SimpleGraph Erdos556 RamseyC9 Erdos556.OddWindows
open GraphBicycles ActualOddBase ActualCoreComponents
open PathExtension TwoPathExtension
set_option autoImplicit false
set_option maxHeartbeats 3000000

theorem cycle_of_triangle {V : Type} [Fintype V] {δ : Nat} (G : SimpleGraph V)
    (minimum : ∀ v,δ≤degree G.Adj v) (lower : 45≤Fintype.card V)
    (density : Fintype.card V+3≤4*δ) (degreeFloor : 16≤δ)
    (volume : Fintype.card V-3<3*(δ-3+1+7)+7)
    (connected : ∀ S : Set V,S.ncard<10 → (G.induce Sᶜ).Connected)
    (triangle : Path G.Adj 3) (close : G.Adj (triangle.vertex 2) (triangle.vertex 0)) :
    (labelled G).HasCycleLength 23 := by
  have sound : OddFanClose.SoundGap (OddNineDeparture.Gap C23Plans.paint) := by
    intro p i j hi hj gap
    exact OddNineDeparture.gap_flip C23Plans.paint hi hj gap
  have route : OddFanEngine.Routes (OddNineDeparture.Gap C23Plans.paint) 22 16 9 :=
    by
      intro U inst p d H P minimum absent network high long roof
      exact OddNineDeparture.route C23Plans.paint H P minimum absent network (by omega) long (by omega) (by omega)
  exact OddFanEngine.triangle (k:=7) sound route C23Plans.catalogue
    (by decide) (by decide) (by decide) (by decide) (by decide)
    G minimum (by omega) density degreeFloor volume connected triangle close

#print axioms cycle_of_triangle
end Erdos556External.TeamC23Triangle
