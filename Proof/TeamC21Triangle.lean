module
import all C21Cases

namespace Erdos556External.TeamC21Triangle
open SimpleGraph Erdos556 RamseyC9 Erdos556.OddWindows
open GraphBicycles ActualOddBase ActualCoreComponents
open PathExtension TwoPathExtension
set_option autoImplicit false
set_option maxHeartbeats 3000000

theorem cycle_of_triangle {V : Type} [Fintype V] {δ : Nat} (G : SimpleGraph V)
    (minimum : ∀ v,δ≤degree G.Adj v) (lower : 41≤Fintype.card V)
    (density : Fintype.card V+3≤4*δ) (degreeFloor : 15≤δ)
    (volume : Fintype.card V-3<3*(δ-3+1+6)+6)
    (connected : ∀ S : Set V,S.ncard<9 → (G.induce Sᶜ).Connected)
    (triangle : Path G.Adj 3) (close : G.Adj (triangle.vertex 2) (triangle.vertex 0)) :
    (labelled G).HasCycleLength 21 := by
  have sound : OddFanClose.SoundGap (C21SelectEight.Gap C21Plans.paint) := by
    intro p i j hi hj gap
    exact C21SelectEight.gap_flip C21Plans.paint hi hj gap
  have route : OddFanEngine.Routes (C21SelectEight.Gap C21Plans.paint) 20 15 8 :=
    by
      intro U inst p d H P minimum absent network high long roof
      exact C21SelectEight.route C21Plans.paint H P minimum absent network (by omega) long (by omega)
  exact OddFanEngine.triangle (k:=6) sound route C21Plans.catalogue
    (by decide) (by decide) (by decide) (by decide) (by decide)
    G minimum (by omega) density degreeFloor volume connected triangle close

#print axioms cycle_of_triangle
end Erdos556External.TeamC21Triangle
