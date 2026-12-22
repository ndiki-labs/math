module
import all C19Cases

namespace Erdos556External.TeamC19Triangle
open SimpleGraph Erdos556 RamseyC9 Erdos556.OddWindows
open GraphBicycles ActualOddBase ActualCoreComponents
open PathExtension TwoPathExtension
set_option autoImplicit false
set_option maxHeartbeats 3000000

theorem cycle_of_triangle {V : Type} [Fintype V] {δ : Nat} (G : SimpleGraph V)
    (minimum : ∀ v,δ≤degree G.Adj v) (lower : 37≤Fintype.card V)
    (density : Fintype.card V+3≤4*δ) (degreeFloor : 14≤δ)
    (volume : Fintype.card V-3<3*(δ-3+1+6)+6)
    (connected : ∀ S : Set V,S.ncard<9 → (G.induce Sᶜ).Connected)
    (triangle : Path G.Adj 3) (close : G.Adj (triangle.vertex 2) (triangle.vertex 0)) :
    (labelled G).HasCycleLength 19 := by
  have sound : OddFanClose.SoundGap C19Departure.Gap := by
    intro p i j hi hj gap
    unfold C19Departure.Gap at gap ⊢
    omega
  have route : OddFanEngine.Routes C19Departure.Gap 18 14 7 :=
    @C19Departure.route
  exact OddFanEngine.triangle (k:=6) sound route C19Plans.catalogue
    (by decide) (by decide) (by decide) (by decide) (by decide)
    G minimum (by omega) density degreeFloor volume connected triangle close

#print axioms cycle_of_triangle
end Erdos556External.TeamC19Triangle
