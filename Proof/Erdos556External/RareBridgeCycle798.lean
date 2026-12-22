module
import all Erdos556External.RareBridgeReserves
import all Erdos556External.OpposedReserveCycle
import all Erdos556.ReserveWindow798

/-! Private #556, Christian Hissibini.
Coupled 798--1322 profile after bridge concentration and alignment.
The same real reference-neighbour class supplies both opposed reserves.
No reserves or paths are postulated. The rare cross-codegrees and the
two retained blocks of size>=2 are explicit upstream hypotheses.
-/
namespace Erdos556External.RareBridgeCycle798

open Erdos556 Erdos556Splices CommonNeighbourPools ReserveWindow798

def reserveMarginB (m : Nat) : Bool := decide
  (2000*(2*m+60)+740*m+6000 < 1000*(2*(minimumOrder m+134)))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 20000000 in
theorem reserve_margins_check : (List.range 525).all (fun i => reserveMarginB (798+i))=true := by decide

theorem reserve_margin (m total : Nat) (lower : 798 ≤ m) (upper : m ≤ 1322)
    (cutOrder : 2*(minimumOrder m+134) ≤ total) :
    2000*(2*m+60)+740*m+6000 < 1000*total := by
  have checked := (List.all_eq_true.mp reserve_margins_check) (m-798) (List.mem_range.mpr (by omega))
  have exactMargin : 2000*(2*m+60)+740*m+6000 < 1000*(2*(minimumOrder m+134)) := by
    have inequality := of_decide_eq_true checked
    simpa only [reserveMarginB,show 798+(m-798)=m by omega] using inequality
  omega

theorem cycle_after_rare_bridges {N a b : Nat} (m : Nat) (lower : 798 ≤ m) (upper : m ≤ 1322)
    (aTwo : 2 ≤ a) (bTwo : 2 ≤ b) (aBound : a ≤ m) (bBound : b ≤ m) (retained : m-10 ≤ a+b)
    (S T U V : List (Fin N)) (sDistinct : S.Nodup) (tDistinct : T.Nodup)
    (uDistinct : U.Nodup) (vDistinct : V.Nodup) (enoughU : a ≤ U.length) (enoughV : b ≤ V.length)
    (apart : Disjoint S T) (sideS : minimumOrder m+134 ≤ S.length) (sideT : minimumOrder m+134 ≤ T.length)
    (colour : EdgeColouring N) (symmetric : ∀ x y,colour x y=colour y x) (red green : Fin 3)
    (paletteS : ∀ x ∈ S,∀ y ∈ S,x ≠ y → colour x y=red ∨ colour x y=green)
    (paletteT : ∀ x ∈ T,∀ y ∈ T,x ≠ y → colour x y=red ∨ colour x y=green)
    (cutPalette : ∀ w ∈ U++V,∀ x ∈ S++T,colour w x=red ∨ colour w x=green)
    (outside : ∀ w ∈ U++V,∀ x ∈ S++T,w ≠ x)
    (rareRed : ∀ u ∈ U,∀ v ∈ V,(common (S++T) colour red u v).length ≤ 3)
    (rareGreen : ∀ u ∈ U,∀ v ∈ V,(common (S++T) colour green u v).length ≤ 3)
    (u0 v0 : Fin N) (u0In : u0 ∈ U) (v0In : v0 ∈ V)
    (band : 1000*(S++T).length ≤ 2000*(neighbours (S++T) colour green v0).length+740*m) :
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
  have cutOrder : 2*(minimumOrder m+134) ≤ (S++T).length := by
    rw [List.length_append]
    omega
  have margin := reserve_margin m (S++T).length lower upper cutOrder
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

#check reserve_margins_check
#print axioms reserve_margins_check
#check reserve_margin
#print axioms reserve_margin
#check cycle_after_rare_bridges
#print axioms cycle_after_rare_bridges

end Erdos556External.RareBridgeCycle798
