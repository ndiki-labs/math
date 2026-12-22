module
import all Erdos556External.LowerParity701
import all Erdos556External.LowerRareBridge701

/-! Private necessary R66 separated-block closure. Christian Hissibini.
The generic retained-block predicate and concentration producer are reused.
Both opposed reserves or the complementary-class singleton return are
physically recruited. Intermediate singleton-only wrappers are unnecessary.
-/
namespace Erdos556External.LowerSeparated701
open Erdos556 Erdos556Splices CommonNeighbourPools ReserveWindow798
open SourceParityAttachments798 (cliqueCeiling)
open SeparatedConcentration798 (Retained)
set_option autoImplicit false
set_option maxRecDepth 16384

theorem cycle_from_rare_large_block {N m : Nat} (lower : 701 ≤ m) (upper : m ≤ 797)
    (S T U V : List (Fin N))
    (totalSize : LowerCoupledProfiles701.cutSum m≤(S++T).length) (sDistinct : S.Nodup) (tDistinct : T.Nodup) (uDistinct : U.Nodup)
    (apart : Disjoint S T) (sideS : LowerCoupledProfiles701.L m ≤ S.length) (sideT : LowerCoupledProfiles701.L m ≤ T.length)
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
    (bandU : 1000*(S++T).length ≤ 2000*(neighbours (S++T) colour green u0).length+780*m)
    (bandV : 1000*(S++T).length ≤ 2000*(neighbours (S++T) colour green v0).length+780*m) :
    MonochromaticCycle (2*m+1) colour := by
  have distinct : (S++T).Nodup := List.nodup_append.mpr ⟨sDistinct,tDistinct,apart⟩
  have cutOrder : LowerCoupledProfiles701.cutSum m ≤ (S++T).length := totalSize
  have numerical := (LowerAbsorptionProfiles701.valid_profile lower upper).1
  have margin : 2000*(2*m+60)+780*m+6000<1000*(S++T).length := by omega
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
  have partition : (X++Y).Perm (S++T) := SingletonFrame798.neighbour_partition (S++T) distinct colour red green different u0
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
  have sourceSide := ((LowerCoupledProfiles701.valid_profile lower upper).2.1).2.2.2.2
  exact OneLargeBlockCycle.cycle_from_complementary_classes (by omega) manyU atMostU
    (S++T) S X Y U distinct sDistinct uDistinct rfl (fun _ hx => List.mem_append_left _ hx)
    partition (by omega) xLarge yLarge colour symmetric red green outside paletteS cliqueBound
    degreesX.1 degreesY.1


theorem cycle_from_retained {N m : Nat} (lower : 701 ≤ m) (upper : m ≤ 797)
    (sides : Fin 2 → List (Fin N))
    (totalSize : LowerCoupledProfiles701.cutSum m≤(sides 0++sides 1).length) (A B P Q : List (Fin N))
    (sidesDistinct : ∀ i,(sides i).Nodup)
    (disjointSides : ∀ a ∈ sides 0,∀ b ∈ sides 1,a ≠ b)
    (sideSizes : ∀ i,LowerCoupledProfiles701.L m ≤ (sides i).length)
    (colour : EdgeColouring N) (symmetric : ∀ x y,colour x y=colour y x) (red green : Fin 3)
    (palette : ∀ i,∀ x ∈ sides i,∀ y ∈ sides i,x ≠ y → colour x y=red ∨ colour x y=green)
    (cliqueBound : ∀ i (xs : List (Fin N)) c,c=red ∨ c=green → xs.Nodup → xs ⊆ sides i →
      (∀ a ∈ xs,∀ b ∈ xs,a ≠ b → colour a b=c) → xs.length < cliqueCeiling m)
    (cutPalette : ∀ i,∀ x ∈ sides i,∀ w ∈ A++B,colour x w=red ∨ colour x w=green)
    (outside : ∀ i,∀ w ∈ A++B,∀ x ∈ sides i,w ≠ x)
    (band : ∀ w ∈ A++B,1000*(sides 0++sides 1).length ≤
      2000*(neighbours (sides 0++sides 1) colour green w).length+780*m)
    (retained : Retained m (sides 0++sides 1) A B colour red green P Q) :
    MonochromaticCycle (2*m+1) colour := by
  rcases retained with ⟨pd,qd,ps,qs,pp,qp,pm,qm,total,rare⟩
  have pNonempty : P ≠ [] := by intro equal; simp [equal] at pp
  have qNonempty : Q ≠ [] := by intro equal; simp [equal] at qp
  let u0 := P.head pNonempty
  let v0 := Q.head qNonempty
  have u0In : u0 ∈ P := List.head_mem _
  have v0In : v0 ∈ Q := List.head_mem _
  have subset : P++Q ⊆ A++B := by
    intro w hw
    rcases List.mem_append.mp hw with p | q
    · exact List.mem_append_left _ (ps p)
    · exact List.mem_append_right _ (qs q)
  have actualCut : ∀ w ∈ P++Q,∀ x ∈ sides 0++sides 1,colour w x=red ∨ colour w x=green := by
    intro w hw x hx
    rw [symmetric w x]
    rcases List.mem_append.mp hx with s | t
    · exact cutPalette 0 x s w (subset hw)
    · exact cutPalette 1 x t w (subset hw)
  have actualOutside : ∀ w ∈ P++Q,∀ x ∈ sides 0++sides 1,w ≠ x := by
    intro w hw x hx
    rcases List.mem_append.mp hx with s | t
    · exact outside 0 w (subset hw) x s
    · exact outside 1 w (subset hw) x t
  have bandU := band u0 (List.mem_append_left _ (ps u0In))
  have bandV := band v0 (List.mem_append_right _ (qs v0In))
  by_cases pTwo : 2 ≤ P.length
  · by_cases qTwo : 2 ≤ Q.length
    · exact LowerRareBridge701.cycle_after_rare_bridges m lower upper pTwo qTwo pm qm (by omega)
        (sides 0) (sides 1) P Q totalSize (sidesDistinct 0) (sidesDistinct 1) pd qd (by omega) (by omega)
        disjointSides (sideSizes 0) (sideSizes 1) colour symmetric red green (palette 0) (palette 1)
        actualCut actualOutside (fun u hu v hv => (rare u hu v hv).1)
        (fun u hu v hv => (rare u hu v hv).2) u0 v0 u0In v0In bandV
    · have qOne : Q.length=1 := by omega
      exact cycle_from_rare_large_block lower upper (sides 0) (sides 1) P Q totalSize
        (sidesDistinct 0) (sidesDistinct 1) pd disjointSides (sideSizes 0) (sideSizes 1)
        (by omega) pm colour symmetric red green (palette 0) (cliqueBound 0) actualCut
        (fun w hw x hx => actualOutside w (List.mem_append_left _ hw) x hx)
        (fun u hu v hv => (rare u hu v hv).1) (fun u hu v hv => (rare u hu v hv).2)
        u0 v0 u0In v0In bandU bandV
  · have pOne : P.length=1 := by omega
    have swapCut : ∀ w ∈ Q++P,∀ x ∈ sides 0++sides 1,colour w x=red ∨ colour w x=green := by
      intro w hw
      apply actualCut w
      simpa only [List.mem_append,or_comm] using hw
    exact cycle_from_rare_large_block lower upper (sides 0) (sides 1) Q P totalSize
      (sidesDistinct 0) (sidesDistinct 1) qd disjointSides (sideSizes 0) (sideSizes 1)
      (by omega) qm colour symmetric red green (palette 0) (cliqueBound 0) swapCut
      (fun w hw x hx => actualOutside w (List.mem_append_right _ hw) x hx)
      (by intro u hu v hv; simpa only [common,Bool.and_comm] using (rare v hv u hu).1)
      (by intro u hu v hv; simpa only [common,Bool.and_comm] using (rare v hv u hu).2)
      v0 u0 v0In u0In bandV bandU


#check cycle_from_retained
#print axioms cycle_from_retained
end Erdos556External.LowerSeparated701
