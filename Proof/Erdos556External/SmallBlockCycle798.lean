module
import all Erdos556External.AssignedAbsorption798
import all Erdos556External.RareBridgeReserves

/-! Private #556, Christian Hissibini.
The small initial block supplies a real weak-codegree reference. Select
m-5 witnesses in the big block. Their missing opposite degree band is
deduced from that reference on the full cut; the absorption consumer then
constructs the cycle. No anchor assignment or retained witnesses supplied.
-/
namespace Erdos556External.SmallBlockCycle798

open Erdos556 Erdos556Splices CommonNeighbourPools ReserveWindow798 SourceParityAttachments798

theorem cycle_from_big_block {N m : Nat} (lower : 798 ≤ m) (upper : m ≤ 1322)
    (sides : Fin 2 → List (Fin N)) (U V : List (Fin N))
    (sidesDistinct : ∀ i,(sides i).Nodup) (uDistinct : U.Nodup)
    (apart : Disjoint (sides 0) (sides 1)) (manyU : m-5 ≤ U.length) (vNonempty : V ≠ [])
    (sideSizes : ∀ i,minimumOrder m+134 ≤ (sides i).length)
    (cutUpper : (sides 0++sides 1).length ≤ 6*m+2)
    (colour : EdgeColouring N) (symmetric : ∀ x y,colour x y=colour y x)
    (red green : Fin 3) (different : red ≠ green)
    (outside : ∀ w ∈ U++V,∀ x ∈ sides 0++sides 1,w ≠ x)
    (palette : ∀ i,∀ x ∈ sides i,∀ y ∈ sides i,x ≠ y → colour x y=red ∨ colour x y=green)
    (cutPalette : ∀ w ∈ U++V,∀ x ∈ sides 0++sides 1,colour w x=red ∨ colour w x=green)
    (cliqueBound : ∀ i (xs : List (Fin N)) c,c=red ∨ c=green → xs.Nodup → xs ⊆ sides i →
      (∀ x ∈ xs,∀ y ∈ xs,x ≠ y → colour x y=c) → xs.length < cliqueCeiling m)
    (band : ∀ w ∈ U++V,1000*(sides 0++sides 1).length ≤
      2000*(neighbours (sides 0++sides 1) colour green w).length+740*m)
    (weak : ∀ u ∈ U,∀ v ∈ V,(common (sides 0++sides 1) colour green u v).length ≤ 305)
    (internal : ∀ u ∈ U,∀ v ∈ U,u ≠ v →
      m+8 ≤ (common (sides 0++sides 1) colour red u v).length ∧
      m+8 ≤ (common (sides 0++sides 1) colour green u v).length) :
    MonochromaticCycle (2*m+1) colour := by
  let W := U.take (m-5)
  have wDistinct : W.Nodup := uDistinct.take
  have wSubset : W ⊆ U := fun _ hw => List.mem_of_mem_take hw
  have wSize : W.length=m-5 := by simp only [W,List.length_take,Nat.min_eq_left manyU]
  let v0 := V.head vNonempty
  have v0In : v0 ∈ V := List.head_mem _
  have verticesDistinct : (sides 0++sides 1).Nodup :=
    List.nodup_append.mpr ⟨sidesDistinct 0,sidesDistinct 1,apart⟩
  have actualBands : ∀ w ∈ W,
      1000*(sides 0++sides 1).length ≤ 2000*(neighbours (sides 0++sides 1) colour red w).length+740*m+610000 ∧
      1000*(sides 0++sides 1).length ≤ 2000*(neighbours (sides 0++sides 1) colour green w).length+740*m+610000 := by
    intro w hw
    have referenceBand := band v0 (List.mem_append_right _ v0In)
    have ownBand := band w (List.mem_append_left _ (wSubset hw))
    have cross := weak w (wSubset hw) v0 v0In
    have opposite := RareBridgeReserves.anchor_size_from_opposite_degree (sides 0++sides 1)
      verticesDistinct colour red green w v0 (cutPalette w (List.mem_append_left _ (wSubset hw)))
    exact ⟨by omega,by omega⟩
  exact AssignedAbsorption798.cycle lower upper sides W sidesDistinct wDistinct apart wSize sideSizes cutUpper
    colour symmetric red green different
    (fun w hw x hx => outside w (List.mem_append_left _ (wSubset hw)) x hx) palette
    (by intro x hx w hw; rw [symmetric x w]; exact cutPalette w (List.mem_append_left _ (wSubset hw)) x hx)
    cliqueBound actualBands (fun u hu v hv diff => internal u (wSubset hu) v (wSubset hv) diff)

#check cycle_from_big_block
#print axioms cycle_from_big_block

end Erdos556External.SmallBlockCycle798
