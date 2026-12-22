module
import all Erdos556External.LowerRareBridge701

/-! Private R70 necessary actual opposed-reserve closure, Christian Hissibini.
Source r85 rare bridges. Use the same reference-neighbour class and actual
six-defect margins. Only adaptive rho/full-cut numerical margin replaces
the older constant. No new reserves, paths or side-size premise supplied.
Consumer CoupledSeparation291 -> CoupledLowCaps291 -> CoupledOddBand291.
-/
namespace Erdos556External.CoupledRareBridge291
open Erdos556 Erdos556Splices CommonNeighbourPools ReserveWindow798
set_option autoImplicit false

theorem cycle_after_rare_bridges {N a b : Nat} (m rho : Nat) (lowerM : 10≤m)
    (aTwo : 2 ≤ a) (bTwo : 2 ≤ b) (aBound : a ≤ m) (bBound : b ≤ m) (retained : m-10 ≤ a+b)
    (S T U V : List (Fin N))
    (margin : 2000*(2*m+60)+2*rho*m+6000<1000*(S++T).length) (sDistinct : S.Nodup) (tDistinct : T.Nodup)
    (uDistinct : U.Nodup) (vDistinct : V.Nodup) (enoughU : a ≤ U.length) (enoughV : b ≤ V.length)
    (apart : Disjoint S T)
    (colour : EdgeColouring N) (symmetric : ∀ x y,colour x y=colour y x) (red green : Fin 3)
    (paletteS : ∀ x ∈ S,∀ y ∈ S,x ≠ y → colour x y=red ∨ colour x y=green)
    (paletteT : ∀ x ∈ T,∀ y ∈ T,x ≠ y → colour x y=red ∨ colour x y=green)
    (cutPalette : ∀ w ∈ U++V,∀ x ∈ S++T,colour w x=red ∨ colour w x=green)
    (outside : ∀ w ∈ U++V,∀ x ∈ S++T,w ≠ x)
    (rareRed : ∀ u ∈ U,∀ v ∈ V,(common (S++T) colour red u v).length ≤ 3)
    (rareGreen : ∀ u ∈ U,∀ v ∈ V,(common (S++T) colour green u v).length ≤ 3)
    (u0 v0 : Fin N) (u0In : u0 ∈ U) (v0In : v0 ∈ V)
    (band : 1000*(S++T).length ≤ 2000*(neighbours (S++T) colour green v0).length+2*rho*m) :
    MonochromaticCycle (2*m+1) colour := by
  have allDistinct : (S++T).Nodup := List.nodup_append.mpr ⟨sDistinct,tDistinct,apart⟩
  let A := neighbours S colour red u0
  let B := neighbours T colour red u0
  have sameClass : neighbours (S++T) colour red u0=A++B := by simp [A,B,neighbours,List.filter_append]
  have aSubset : A ⊆ S := fun _ hx => (List.mem_filter.mp hx).1
  have bSubset : B ⊆ T := fun _ hx => (List.mem_filter.mp hx).1
  have classSubset : A++B ⊆ S++T := by
    intro x hx
    rcases List.mem_append.mp hx with a | b
    · exact List.mem_append_left _ (aSubset a)
    · exact List.mem_append_right _ (bSubset b)
  have degrees := RareBridgeReserves.opposed_degrees (S++T) U V allDistinct colour red green
    cutPalette 3 rareRed rareGreen u0 v0 u0In v0In
  dsimp only at degrees
  rw [sameClass] at degrees
  have opposite := RareBridgeReserves.anchor_size_from_opposite_degree (S++T) allDistinct
    colour red green u0 v0 (cutPalette u0 (List.mem_append_left _ u0In))
  rw [sameClass] at opposite
  have crossSmall := rareGreen u0 u0In v0 v0In
  have large : 2*m+60 < (A++B).length := by omega
  have sourceMargins := OpposedReserveCycle.six_defect_margins m a b (A++B).length (by omega) retained large
  exact OpposedReserveCycle.cycle_from_opposed_reserves aTwo bTwo aBound bBound A B U V
    (sDistinct.filter _) (tDistinct.filter _) uDistinct vDistinct enoughU enoughV
    (fun x hx y hy => apart x (aSubset hx) y (bSubset hy)) colour symmetric red green
    (fun x hx y hy diff => paletteS x (aSubset hx) y (aSubset hy) diff)
    (fun x hx y hy diff => paletteT x (bSubset hx) y (bSubset hy) diff)
    (fun w hw x hx => outside w hw x (classSubset hx)) degrees.1
    (by intro v hv; have degree := degrees.2 v hv; omega)
    (sourceMargins.1 a aTwo) (sourceMargins.1 b bTwo) sourceMargins.2


#check cycle_after_rare_bridges
#print axioms cycle_after_rare_bridges
end Erdos556External.CoupledRareBridge291
