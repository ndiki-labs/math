module
import all Erdos556External.OneLargeBlockCycle
import all Erdos556External.RareBridgeCycle798
import all Erdos556External.SourceParityAttachments798

/-! Private #556, Christian Hissibini.
Produce the complementary anchor classes from actual rare cross-codegrees
on the full real cut. Their six-defect bounds and sizes are deduced, not
supplied as an independent witness view. The original cleaned side and
its monochromatic-clique ceiling remain explicit scientific premises.
-/
namespace Erdos556External.SingletonFrame798

open Erdos556 Erdos556Splices CommonNeighbourPools ReserveWindow798 SourceParityAttachments798

theorem neighbour_partition {N : Nat} (vertices : List (Fin N)) (distinct : vertices.Nodup)
    (colour : EdgeColouring N) (red green : Fin 3) (different : red ≠ green) (u : Fin N)
    (palette : ∀ x ∈ vertices,colour u x=red ∨ colour u x=green) :
    (neighbours vertices colour red u++neighbours vertices colour green u).Perm vertices := by
  have xInfo : ∀ x,x ∈ neighbours vertices colour red u ↔ x ∈ vertices ∧ colour u x=red := by
    intro x; simp [neighbours]
  have yInfo : ∀ y,y ∈ neighbours vertices colour green u ↔ y ∈ vertices ∧ colour u y=green := by
    intro y; simp [neighbours]
  have apart : Disjoint (neighbours vertices colour red u) (neighbours vertices colour green u) := by
    intro x hx y hy equal
    have r := ((xInfo x).mp hx).2
    have g := ((yInfo y).mp hy).2
    subst y
    exact different (r.symm.trans g)
  apply (List.perm_ext_iff_of_nodup
    (List.nodup_append.mpr ⟨distinct.filter _,distinct.filter _,apart⟩) distinct).mpr
  intro x
  constructor
  · intro hx
    exact (List.mem_append.mp hx).elim (fun h => ((xInfo x).mp h).1) (fun h => ((yInfo x).mp h).1)
  · intro hx
    rcases palette x hx with r | g
    · exact List.mem_append_left _ ((xInfo x).mpr ⟨hx,r⟩)
    · exact List.mem_append_right _ ((yInfo x).mpr ⟨hx,g⟩)

theorem cycle_from_rare_large_block {N m : Nat} (lower : 798 ≤ m) (upper : m ≤ 1322)
    (S T U V : List (Fin N)) (sDistinct : S.Nodup) (tDistinct : T.Nodup) (uDistinct : U.Nodup)
    (apart : Disjoint S T) (sideS : minimumOrder m+134 ≤ S.length) (sideT : minimumOrder m+134 ≤ T.length)
    (manyU : m-7 ≤ U.length) (atMostU : U.length ≤ m)
    (colour : EdgeColouring N) (symmetric : ∀ x y,colour x y=colour y x) (red green : Fin 3)
    (paletteS : ∀ x ∈ S,∀ y ∈ S,x ≠ y → colour x y=red ∨ colour x y=green)
    (cliqueBound : ∀ (xs : List (Fin N)) c,c=red ∨ c=green → xs.Nodup → xs ⊆ S →
      (∀ x ∈ xs,∀ y ∈ xs,x ≠ y → colour x y=c) → xs.length < cliqueCeiling m)
    (cutPalette : ∀ w ∈ U++V,∀ x ∈ S++T,colour w x=red ∨ colour w x=green)
    (outside : ∀ w ∈ U,∀ x ∈ S++T,w ≠ x)
    (rareRed : ∀ u ∈ U,∀ v ∈ V,(common (S++T) colour red u v).length ≤ 3)
    (rareGreen : ∀ u ∈ U,∀ v ∈ V,(common (S++T) colour green u v).length ≤ 3)
    (u0 v0 : Fin N) (u0In : u0 ∈ U) (v0In : v0 ∈ V)
    (bandU : 1000*(S++T).length ≤ 2000*(neighbours (S++T) colour green u0).length+740*m)
    (bandV : 1000*(S++T).length ≤ 2000*(neighbours (S++T) colour green v0).length+740*m) :
    MonochromaticCycle (2*m+1) colour := by
  have distinct : (S++T).Nodup := List.nodup_append.mpr ⟨sDistinct,tDistinct,apart⟩
  have cutOrder : 2*(minimumOrder m+134) ≤ (S++T).length := by
    rw [List.length_append]
    omega
  have margin := RareBridgeCycle798.reserve_margin m (S++T).length lower upper cutOrder
  have different : red ≠ green := by
    intro equal
    have all : common (S++T) colour red u0 v0=S++T := by
      apply List.filter_eq_self.mpr
      intro x hx
      have first := cutPalette u0 (List.mem_append_left _ u0In) x hx
      have second := cutPalette v0 (List.mem_append_right _ v0In) x hx
      rw [← equal] at first second
      have r1 : colour u0 x=red := first.elim id id
      have r2 : colour v0 x=red := second.elim id id
      simp [r1,r2]
    have bound := rareRed u0 u0In v0 v0In
    rw [all] at bound
    omega
  let X := neighbours (S++T) colour red u0
  let Y := neighbours (S++T) colour green u0
  have partition : (X++Y).Perm (S++T) := neighbour_partition (S++T) distinct colour red green different u0
    (cutPalette u0 (List.mem_append_left _ u0In))
  have degreesX := RareBridgeReserves.opposed_degrees (S++T) U V distinct colour red green cutPalette 3
    rareRed rareGreen u0 v0 u0In v0In
  have degreesY := RareBridgeReserves.opposed_degrees (S++T) U V distinct colour green red
    (fun w hw x hx => (cutPalette w hw x hx).symm) 3 rareGreen rareRed u0 v0 u0In v0In
  have opposite := RareBridgeReserves.anchor_size_from_opposite_degree (S++T) distinct colour red green u0 v0
    (cutPalette u0 (List.mem_append_left _ u0In))
  have rare := rareGreen u0 u0In v0 v0In
  have xLarge : 2*m+60 < X.length := by dsimp only [X]; omega
  have yLarge : 2*m+60 < Y.length := by dsimp only [Y]; omega
  have sourceSide := side_margin m lower upper
  exact OneLargeBlockCycle.cycle_from_complementary_classes (by omega) manyU atMostU
    (S++T) S X Y U distinct sDistinct uDistinct rfl (fun _ hx => List.mem_append_left _ hx)
    partition (by omega) xLarge yLarge colour symmetric red green outside paletteS cliqueBound
    degreesX.1 degreesY.1

#check neighbour_partition
#print axioms neighbour_partition
#check cycle_from_rare_large_block
#print axioms cycle_from_rare_large_block

end Erdos556External.SingletonFrame798
