module
import all Erdos556External.SmallBlockCycle798
import all Erdos556External.RecruitmentSmallBlock798
import all Erdos556External.LowCaps798
import all Erdos556External.TailLowBandConnected

/-! Private #556, Christian Hissibini. Development for the full J-return lot.
r85 IMPAIRS-HALL-FAMILLES-DE-FORT-DEGRE.md, low band2m/5:
505-cross-codegree separation, large blocks, retained singleton, and
initial small-block absorption. All reservoirs, assignments, parity
attachments and cycles are actual graph constructions.
The full LowFamilyCap is a conclusion under cleaned-side, palette,
clique ceiling and cycle-absence hypotheses. It is not a master proof.
Original finite-range sources are immutable; this uniform-tail variant
uses explicit inequalities for every m>=1499, not a finite range script.
-/

namespace Erdos556External.TailLowBandDichotomy
open Erdos556 LowBandDichotomy798
open CommonNeighbourPools ReserveWindow798 JWitnessRecruitment798 LowBandStructure798
set_option autoImplicit false

theorem recruitment_split {N : Nat} (m : Nat) (tail : 1499≤m)
    (vertices family : List (Fin N)) (colour : EdgeColouring N) (red green : Fin 3)
    (distinct : family.Nodup) (size : family.length=m+5)
    (band : ∀ u ∈ family, 1000*vertices.length ≤
      2000*(neighbours vertices colour green u).length+800*m)
    (cut : ∀ u ∈ family, ∀ x ∈ vertices, colour u x=red ∨ colour u x=green)
    (cutOrder : 2*TailJGeometry.sideLower m ≤ vertices.length) :
    ThreeConnected (Strong vertices colour green 506) family ∨
      ∃ removed left right : List (Fin N),
        Separation (Strong vertices colour green 506) family removed left right ∧
        m+3 ≤ left.length+right.length ∧
        (∀ u ∈ left, ∀ v ∈ left,
          m+8 ≤ (common vertices colour green u v).length ∧
          m+8 ≤ (common vertices colour red u v).length) ∧
        (∀ u ∈ right, ∀ v ∈ right,
          m+8 ≤ (common vertices colour green u v).length ∧
          m+8 ≤ (common vertices colour red u v).length) := by
  classical
  by_cases connected : ThreeConnected (Strong vertices colour green 506) family
  · exact Or.inl connected
  · have cardinal : 4 ≤ family.length := by omega
    have found : ∃ removed left right, Separation (Strong vertices colour green 506) family removed left right := by
      apply Classical.byContradiction
      intro absent
      exact connected ⟨cardinal, absent⟩
    obtain ⟨removed, left, right, sep⟩ := found
    have allDistinct := sep.2.1.symm.nodup distinct
    have tailDistinct : (left++right).Nodup :=
      (List.nodup_append.mp (by simpa only [List.append_assoc] using allDistinct)).2.1
    have apart := (List.nodup_append.mp tailDistinct).2.2
    have inFamily : (left++right) ⊆ family := by
      intro u hu
      apply sep.2.1.mem_iff.mp
      simpa only [List.append_assoc] using List.mem_append_right removed hu
    have smallCross : ∀ u ∈ left, ∀ v ∈ right,
        (common vertices colour green u v).length ≤ 505 := by
      intro u hu v hv
      apply Nat.le_of_not_lt
      intro many
      exact sep.2.2.2.2 u hu v hv ⟨apart u hu v hv, by omega⟩
    let a := left.head sep.2.2.1
    let b := right.head sep.2.2.2.1
    have internal := TailJCodegrees.separated_both_colours m tail vertices left right colour
      red green a b (List.head_mem _) (List.head_mem _) (fun u hu => by have h := band u (inFamily hu); omega)
      (fun u hu => cut u (inFamily hu)) smallCross cutOrder
    have count := sep.2.1.length_eq
    simp only [List.length_append] at count
    exact Or.inr ⟨removed, left, right, sep, by have removedFew := sep.1; omega, internal⟩

#print axioms Erdos556External.TailLowBandDichotomy.recruitment_split

end Erdos556External.TailLowBandDichotomy


namespace Erdos556External.TailRareBridgeCycle
open Erdos556 Erdos556Splices CommonNeighbourPools ReserveWindow798
set_option autoImplicit false

theorem reserve_margin (m total : Nat) (tail : 1499≤m)
    (cutOrder : 2*TailJGeometry.sideLower m≤total) :
    2000*(2*m+60)+800*m+6000<1000*total := by
  unfold TailJGeometry.sideLower at cutOrder
  omega

theorem cycle_after_rare_bridges {N a b : Nat} (m : Nat) (tail : 1499≤m)
    (aTwo : 2 ≤ a) (bTwo : 2 ≤ b) (aBound : a ≤ m) (bBound : b ≤ m) (retained : m-10 ≤ a+b)
    (S T U V : List (Fin N)) (sDistinct : S.Nodup) (tDistinct : T.Nodup)
    (uDistinct : U.Nodup) (vDistinct : V.Nodup) (enoughU : a ≤ U.length) (enoughV : b ≤ V.length)
    (apart : Disjoint S T) (sideS : TailJGeometry.sideLower m ≤ S.length) (sideT : TailJGeometry.sideLower m ≤ T.length)
    (colour : EdgeColouring N) (symmetric : ∀ x y,colour x y=colour y x) (red green : Fin 3)
    (paletteS : ∀ x ∈ S,∀ y ∈ S,x ≠ y → colour x y=red ∨ colour x y=green)
    (paletteT : ∀ x ∈ T,∀ y ∈ T,x ≠ y → colour x y=red ∨ colour x y=green)
    (cutPalette : ∀ w ∈ U++V,∀ x ∈ S++T,colour w x=red ∨ colour w x=green)
    (outside : ∀ w ∈ U++V,∀ x ∈ S++T,w ≠ x)
    (rareRed : ∀ u ∈ U,∀ v ∈ V,(common (S++T) colour red u v).length ≤ 3)
    (rareGreen : ∀ u ∈ U,∀ v ∈ V,(common (S++T) colour green u v).length ≤ 3)
    (u0 v0 : Fin N) (u0In : u0 ∈ U) (v0In : v0 ∈ V)
    (band : 1000*(S++T).length ≤ 2000*(neighbours (S++T) colour green v0).length+800*m) :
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
  have cutOrder : 2*TailJGeometry.sideLower m ≤ (S++T).length := by
    rw [List.length_append]
    omega
  have margin := reserve_margin m (S++T).length tail cutOrder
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

#print axioms Erdos556External.TailRareBridgeCycle.cycle_after_rare_bridges

end Erdos556External.TailRareBridgeCycle


namespace Erdos556External.TailSingletonFrame
open Erdos556 Erdos556Splices CommonNeighbourPools ReserveWindow798 SourceParityAttachments798
set_option autoImplicit false

theorem cycle_from_rare_large_block {N m : Nat} (tail : 1499≤m)
    (S T U V : List (Fin N)) (sDistinct : S.Nodup) (tDistinct : T.Nodup) (uDistinct : U.Nodup)
    (apart : Disjoint S T) (sideS : TailJGeometry.sideLower m ≤ S.length) (sideT : TailJGeometry.sideLower m ≤ T.length)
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
    (bandU : 1000*(S++T).length ≤ 2000*(neighbours (S++T) colour green u0).length+800*m)
    (bandV : 1000*(S++T).length ≤ 2000*(neighbours (S++T) colour green v0).length+800*m) :
    MonochromaticCycle (2*m+1) colour := by
  have distinct : (S++T).Nodup := List.nodup_append.mpr ⟨sDistinct,tDistinct,apart⟩
  have cutOrder : 2*TailJGeometry.sideLower m ≤ (S++T).length := by
    rw [List.length_append]
    omega
  have margin := TailRareBridgeCycle.reserve_margin m (S++T).length tail cutOrder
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
  have sourceSide := TailSourceParityAttachments.side_margin m tail
  exact OneLargeBlockCycle.cycle_from_complementary_classes (by omega) manyU atMostU
    (S++T) S X Y U distinct sDistinct uDistinct rfl (fun _ hx => List.mem_append_left _ hx)
    partition (by omega) xLarge yLarge colour symmetric red green outside paletteS cliqueBound
    degreesX.1 degreesY.1

#print axioms Erdos556External.TailSingletonFrame.cycle_from_rare_large_block

end Erdos556External.TailSingletonFrame


namespace Erdos556External.TailSeparatedConcentration
open SeparatedConcentration798
open Erdos556 Erdos556Splices CommonNeighbourPools ReserveWindow798
open BridgeOrders BridgeConcentration SharedParityFrames SourceParityAttachments798
set_option autoImplicit false

theorem singleton_of_retained {N m : Nat} (tail : 1499≤m)
    (sides : Fin 2 → List (Fin N)) (A B P Q : List (Fin N))
    (sidesDistinct : ∀ i,(sides i).Nodup)
    (disjointSides : ∀ a ∈ sides 0,∀ b ∈ sides 1,a ≠ b) (apart : Disjoint A B)
    (sideSizes : ∀ i,TailJGeometry.sideLower m ≤ (sides i).length)
    (colour : EdgeColouring N) (symmetric : ∀ x y,colour x y=colour y x) (red green : Fin 3)
    (palette : ∀ i,∀ x ∈ sides i,∀ y ∈ sides i,x ≠ y → colour x y=red ∨ colour x y=green)
    (cutPalette : ∀ i,∀ x ∈ sides i,∀ w ∈ A++B,colour x w=red ∨ colour x w=green)
    (outside : ∀ i,∀ w ∈ A++B,∀ x ∈ sides i,w ≠ x)
    (band : ∀ w ∈ A++B,1000*(sides 0++sides 1).length ≤
      2000*(neighbours (sides 0++sides 1) colour green w).length+800*m)
    (retained : Retained m (sides 0++sides 1) A B colour red green P Q)
    (cycleFree : ¬ MonochromaticCycle (2*m+1) colour) :
    P.length=1 ∨ Q.length=1 := by
  classical
  rcases retained with ⟨pd,qd,ps,qs,pp,qp,pm,qm,total,rare⟩
  by_cases pOne : P.length=1
  · exact Or.inl pOne
  by_cases qOne : Q.length=1
  · exact Or.inr qOne
  have pTwo : 2 ≤ P.length := by omega
  have qTwo : 2 ≤ Q.length := by omega
  have pNonempty : P ≠ [] := by intro equal; simp [equal] at pTwo
  have qNonempty : Q ≠ [] := by intro equal; simp [equal] at qTwo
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
  exact False.elim (cycleFree (TailRareBridgeCycle.cycle_after_rare_bridges m tail
    pTwo qTwo pm qm (by omega) (sides 0) (sides 1) P Q
    (sidesDistinct 0) (sidesDistinct 1) pd qd (by omega) (by omega)
    disjointSides (sideSizes 0) (sideSizes 1) colour symmetric red green
    (palette 0) (palette 1) actualCut actualOutside
    (fun u hu v hv => (rare u hu v hv).1) (fun u hu v hv => (rare u hu v hv).2)
    u0 v0 u0In v0In (band v0 (List.mem_append_right _ (qs v0In)))))

#print axioms Erdos556External.TailSeparatedConcentration.singleton_of_retained

theorem source_split_to_singleton {N m : Nat} (tail : 1499≤m)
    (sides : Fin 2 → List (Fin N)) (A B : List (Fin N))
    (sidesDistinct : ∀ i,(sides i).Nodup) (aDistinct : A.Nodup) (bDistinct : B.Nodup)
    (disjointSides : ∀ a ∈ sides 0,∀ b ∈ sides 1,a ≠ b) (apart : Disjoint A B)
    (aSeven : 7 ≤ A.length) (bSeven : 7 ≤ B.length)
    (outside : ∀ i,∀ w ∈ A++B,∀ a ∈ sides i,w ≠ a)
    (manyWitnesses : m+3 ≤ A.length+B.length)
    (sideSizes : ∀ i,TailJGeometry.sideLower m ≤ (sides i).length)
    (colour : EdgeColouring N) (symmetric : ∀ x y,colour x y=colour y x)
    (red green : Fin 3)
    (palette : ∀ i,∀ a ∈ sides i,∀ b ∈ sides i,a ≠ b → colour a b=red ∨ colour a b=green)
    (cutPalette : ∀ i,∀ a ∈ sides i,∀ w ∈ A++B,colour a w=red ∨ colour a w=green)
    (cliqueBound : ∀ i (xs : List (Fin N)) c,c=red ∨ c=green → xs.Nodup → xs ⊆ sides i →
      (∀ a ∈ xs,∀ b ∈ xs,a ≠ b → colour a b=c) → xs.length < cliqueCeiling m)
    (internal : ∀ w z,Internal A B w z →
      m+1 ≤ (common (sides 0++sides 1) colour red w z).length ∧
        m+1 ≤ (common (sides 0++sides 1) colour green w z).length)
    (band : ∀ w ∈ A++B,1000*(sides 0++sides 1).length ≤
      2000*(neighbours (sides 0++sides 1) colour green w).length+800*m)
    (cycleFree : ¬ MonochromaticCycle (2*m+1) colour) :
    ∃ P Q,Retained m (sides 0++sides 1) A B colour red green P Q ∧
      (P.length=1 ∨ Q.length=1) ∧ (m-7 ≤ P.length ∨ m-7 ≤ Q.length) := by
  obtain ⟨f,g,shared⟩ := shared_frames_from_sides (by omega) sides A B
    sidesDistinct aDistinct bDistinct disjointSides apart aSeven bSeven outside manyWitnesses
    (fun i => Nat.le_trans (TailSourceParityAttachments.side_margin m tail) (sideSizes i))
    colour symmetric red green palette cutPalette cliqueBound internal cycleFree
  obtain ⟨P,Q,retained⟩ := concentrate_shared (sides 0++sides 1) A B colour red green f g shared cycleFree
  have singleton := singleton_of_retained tail sides A B P Q sidesDistinct disjointSides apart
    sideSizes colour symmetric red green palette cutPalette outside band retained cycleFree
  refine ⟨P,Q,retained,singleton,?_⟩
  have total := retained.2.2.2.2.2.2.2.2.1
  rcases singleton with first | second
  · exact Or.inr (by omega)
  · exact Or.inl (by omega)

#print axioms Erdos556External.TailSeparatedConcentration.source_split_to_singleton

end Erdos556External.TailSeparatedConcentration


namespace Erdos556External.TailRetainedCycle
open Erdos556 Erdos556Splices CommonNeighbourPools ReserveWindow798
open SourceParityAttachments798 SeparatedConcentration798
set_option autoImplicit false

theorem cycle_from_retained {N m : Nat} (tail : 1499≤m)
    (sides : Fin 2 → List (Fin N)) (A B P Q : List (Fin N))
    (sidesDistinct : ∀ i,(sides i).Nodup)
    (disjointSides : ∀ a ∈ sides 0,∀ b ∈ sides 1,a ≠ b)
    (sideSizes : ∀ i,TailJGeometry.sideLower m ≤ (sides i).length)
    (colour : EdgeColouring N) (symmetric : ∀ x y,colour x y=colour y x) (red green : Fin 3)
    (palette : ∀ i,∀ x ∈ sides i,∀ y ∈ sides i,x ≠ y → colour x y=red ∨ colour x y=green)
    (cliqueBound : ∀ i (xs : List (Fin N)) c,c=red ∨ c=green → xs.Nodup → xs ⊆ sides i →
      (∀ a ∈ xs,∀ b ∈ xs,a ≠ b → colour a b=c) → xs.length < cliqueCeiling m)
    (cutPalette : ∀ i,∀ x ∈ sides i,∀ w ∈ A++B,colour x w=red ∨ colour x w=green)
    (outside : ∀ i,∀ w ∈ A++B,∀ x ∈ sides i,w ≠ x)
    (band : ∀ w ∈ A++B,1000*(sides 0++sides 1).length ≤
      2000*(neighbours (sides 0++sides 1) colour green w).length+800*m)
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
    · exact TailRareBridgeCycle.cycle_after_rare_bridges m tail pTwo qTwo pm qm (by omega)
        (sides 0) (sides 1) P Q (sidesDistinct 0) (sidesDistinct 1) pd qd (by omega) (by omega)
        disjointSides (sideSizes 0) (sideSizes 1) colour symmetric red green (palette 0) (palette 1)
        actualCut actualOutside (fun u hu v hv => (rare u hu v hv).1)
        (fun u hu v hv => (rare u hu v hv).2) u0 v0 u0In v0In bandV
    · have qOne : Q.length=1 := by omega
      exact TailSingletonFrame.cycle_from_rare_large_block tail (sides 0) (sides 1) P Q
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
    exact TailSingletonFrame.cycle_from_rare_large_block tail (sides 0) (sides 1) Q P
      (sidesDistinct 0) (sidesDistinct 1) qd disjointSides (sideSizes 0) (sideSizes 1)
      (by omega) qm colour symmetric red green (palette 0) (cliqueBound 0) swapCut
      (fun w hw x hx => actualOutside w (List.mem_append_right _ hw) x hx)
      (by intro u hu v hv; simpa only [common,Bool.and_comm] using (rare v hv u hu).1)
      (by intro u hu v hv; simpa only [common,Bool.and_comm] using (rare v hv u hu).2)
      v0 u0 v0In u0In bandV bandU

#print axioms Erdos556External.TailRetainedCycle.cycle_from_retained

end Erdos556External.TailRetainedCycle


namespace Erdos556External.TailRecruitmentResidual
open Erdos556 Erdos556Splices CommonNeighbourPools ReserveWindow798
open LowBandStructure798 LowBandDichotomy798 Erdos556External.BridgeOrders
open SourceParityAttachments798 SeparatedConcentration798
set_option autoImplicit false

theorem recruitment_reduction {N m : Nat} (tail : 1499≤m)
    (sides : Fin 2 → List (Fin N)) (family : List (Fin N))
    (sidesDistinct : ∀ i,(sides i).Nodup) (familyDistinct : family.Nodup)
    (disjointSides : ∀ a ∈ sides 0,∀ b ∈ sides 1,a ≠ b)
    (outside : ∀ i,∀ w ∈ family,∀ a ∈ sides i,w ≠ a)
    (familySize : family.length=m+5)
    (sideSizes : ∀ i,TailJGeometry.sideLower m ≤ (sides i).length)
    (colour : EdgeColouring N) (symmetric : ∀ x y,colour x y=colour y x)
    (red green : Fin 3)
    (palette : ∀ i,∀ a ∈ sides i,∀ b ∈ sides i,a ≠ b → colour a b=red ∨ colour a b=green)
    (cutPalette : ∀ i,∀ a ∈ sides i,∀ w ∈ family,colour a w=red ∨ colour a w=green)
    (cliqueBound : ∀ i (xs : List (Fin N)) c,c=red ∨ c=green → xs.Nodup → xs ⊆ sides i →
      (∀ a ∈ xs,∀ b ∈ xs,a ≠ b → colour a b=c) → xs.length < cliqueCeiling m)
    (band : ∀ w ∈ family,1000*(sides 0++sides 1).length ≤
      2000*(neighbours (sides 0++sides 1) colour green w).length+800*m)
    (cycleFree : ¬ MonochromaticCycle (2*m+1) colour) :
    ∃ removed A B,
      Separation (Strong (sides 0++sides 1) colour green 506) family removed A B ∧
      A.Nodup ∧ B.Nodup ∧ Disjoint A B ∧ A++B ⊆ family ∧ m+3 ≤ A.length+B.length ∧
      (∀ w z,Internal A B w z →
        m+8 ≤ (common (sides 0++sides 1) colour red w z).length ∧
          m+8 ≤ (common (sides 0++sides 1) colour green w z).length) ∧
      (A.length ≤ 6 ∨ B.length ≤ 6 ∨
        ∃ P Q,Retained m (sides 0++sides 1) A B colour red green P Q ∧
          (P.length=1 ∨ Q.length=1) ∧ (m-7 ≤ P.length ∨ m-7 ≤ Q.length)) := by
  have actualCut : ∀ w ∈ family,∀ x ∈ sides 0++sides 1,colour w x=red ∨ colour w x=green := by
    intro w hw x hx
    rw [symmetric w x]
    rcases List.mem_append.mp hx with s | t
    · exact cutPalette 0 x s w hw
    · exact cutPalette 1 x t w hw
  have cutOrder : 2*TailJGeometry.sideLower m ≤ (sides 0++sides 1).length := by
    have s := sideSizes 0
    have t := sideSizes 1
    rw [List.length_append]
    omega
  rcases TailLowBandDichotomy.recruitment_split m tail (sides 0++sides 1) family
    colour red green familyDistinct familySize band actualCut cutOrder with connected | separated
  · exact False.elim (cycleFree (TailSourceParityAttachments.cycle_from_cleaned_sides m tail sides family sidesDistinct
      familyDistinct disjointSides outside (by omega) sideSizes colour symmetric red green
      palette cutPalette cliqueBound (fun u hu => by have h := band u hu; omega) connected))
  · obtain ⟨removed,A,B,sep,many,internalA,internalB⟩ := separated
    have allDistinct := sep.2.1.symm.nodup familyDistinct
    have tailDistinct : (A++B).Nodup :=
      (List.nodup_append.mp (by simpa only [List.append_assoc] using allDistinct)).2.1
    have info := List.nodup_append.mp tailDistinct
    have subset : A++B ⊆ family := by
      intro w hw
      apply sep.2.1.mem_iff.mp
      simpa only [List.append_assoc] using List.mem_append_right removed hw
    have internal : ∀ w z,Internal A B w z →
        m+8 ≤ (common (sides 0++sides 1) colour red w z).length ∧
          m+8 ≤ (common (sides 0++sides 1) colour green w z).length := by
      intro w z h
      rcases h.2 with a | b
      · exact (internalA w a.1 z a.2).symm
      · exact (internalB w b.1 z b.2).symm
    refine ⟨removed,A,B,sep,info.1,info.2.1,info.2.2,subset,many,internal,?_⟩
    by_cases smallA : A.length ≤ 6
    · exact Or.inl smallA
    by_cases smallB : B.length ≤ 6
    · exact Or.inr (Or.inl smallB)
    apply Or.inr ∘ Or.inr
    exact TailSeparatedConcentration.source_split_to_singleton tail sides A B sidesDistinct info.1 info.2.1
      disjointSides info.2.2 (by omega) (by omega)
      (fun i w hw a ha => outside i w (subset hw) a ha) many sideSizes colour symmetric red green
      palette (fun i a ha w hw => cutPalette i a ha w (subset hw)) cliqueBound
      (by intro w z h; have both := internal w z h; constructor <;> omega)
      (fun w hw => band w (subset hw)) cycleFree

#print axioms Erdos556External.TailRecruitmentResidual.recruitment_reduction

end Erdos556External.TailRecruitmentResidual


namespace Erdos556External.TailRecruitmentSmallBlock
open Erdos556 Erdos556Splices CommonNeighbourPools ReserveWindow798
open LowBandStructure798 LowBandDichotomy798 BridgeOrders SourceParityAttachments798
set_option autoImplicit false

theorem only_initial_small_block {N m : Nat} (tail : 1499≤m)
    (sides : Fin 2 → List (Fin N)) (family : List (Fin N))
    (sidesDistinct : ∀ i,(sides i).Nodup) (familyDistinct : family.Nodup)
    (disjointSides : ∀ a ∈ sides 0,∀ b ∈ sides 1,a ≠ b)
    (outside : ∀ i,∀ w ∈ family,∀ a ∈ sides i,w ≠ a)
    (familySize : family.length=m+5)
    (sideSizes : ∀ i,TailJGeometry.sideLower m ≤ (sides i).length)
    (colour : EdgeColouring N) (symmetric : ∀ x y,colour x y=colour y x)
    (red green : Fin 3)
    (palette : ∀ i,∀ a ∈ sides i,∀ b ∈ sides i,a ≠ b → colour a b=red ∨ colour a b=green)
    (cutPalette : ∀ i,∀ a ∈ sides i,∀ w ∈ family,colour a w=red ∨ colour a w=green)
    (cliqueBound : ∀ i (xs : List (Fin N)) c,c=red ∨ c=green → xs.Nodup → xs ⊆ sides i →
      (∀ a ∈ xs,∀ b ∈ xs,a ≠ b → colour a b=c) → xs.length < cliqueCeiling m)
    (band : ∀ w ∈ family,1000*(sides 0++sides 1).length ≤
      2000*(neighbours (sides 0++sides 1) colour green w).length+800*m)
    (cycleFree : ¬ MonochromaticCycle (2*m+1) colour) :
    ∃ removed A B,
      Separation (Strong (sides 0++sides 1) colour green 506) family removed A B ∧
      A.Nodup ∧ B.Nodup ∧ Disjoint A B ∧ A++B ⊆ family ∧ m+3 ≤ A.length+B.length ∧
      (∀ w z,Internal A B w z →
        m+8 ≤ (common (sides 0++sides 1) colour red w z).length ∧
          m+8 ≤ (common (sides 0++sides 1) colour green w z).length) ∧
      (A.length ≤ 6 ∨ B.length ≤ 6) := by
  obtain ⟨removed,A,B,sep,ad,bd,apart,subset,many,internal,residual⟩ :=
    TailRecruitmentResidual.recruitment_reduction tail sides family sidesDistinct familyDistinct
      disjointSides outside familySize sideSizes colour symmetric red green palette cutPalette cliqueBound band cycleFree
  refine ⟨removed,A,B,sep,ad,bd,apart,subset,many,internal,?_⟩
  rcases residual with smallA | smallB | rest
  · exact Or.inl smallA
  · exact Or.inr smallB
  · obtain ⟨P,Q,retained,_,_⟩ := rest
    exact False.elim (cycleFree (TailRetainedCycle.cycle_from_retained tail sides A B P Q
      sidesDistinct disjointSides sideSizes colour symmetric red green palette cliqueBound
      (fun i x hx w hw => cutPalette i x hx w (subset hw))
      (fun i w hw x hx => outside i w (subset hw) x hx)
      (fun w hw => band w (subset hw)) retained))

#print axioms Erdos556External.TailRecruitmentSmallBlock.only_initial_small_block

end Erdos556External.TailRecruitmentSmallBlock


namespace Erdos556External.TailSmallBlockMargins
open Erdos556 ReserveWindow798 SourceParityAttachments798
set_option autoImplicit false

theorem margins (m : Nat) (tail : 1499≤m) :
    cliqueCeiling m+694≤TailJGeometry.sideLower m ∧
    2000*(m+111+3*(m/10))+800*m+1010000<1000*(2*TailJGeometry.sideLower m) := by
  unfold cliqueCeiling TailJGeometry.sideLower
  omega

end Erdos556External.TailSmallBlockMargins


namespace Erdos556External.TailAssignedAbsorption
open Erdos556 Erdos556Splices CommonNeighbourPools DistinctRepresentatives ReserveWindow798
open SourceParityAttachments798 AnchorAssignment TwoColourAmbiguity
set_option autoImplicit false

theorem cycle {N m : Nat} (tail : 1499≤m)
    (sides : Fin 2 → List (Fin N)) (family : List (Fin N))
    (sidesDistinct : ∀ i,(sides i).Nodup) (familyDistinct : family.Nodup)
    (apart : Disjoint (sides 0) (sides 1)) (familySize : family.length=m-5)
    (sideSizes : ∀ i,TailJGeometry.sideLower m ≤ (sides i).length)
    (cutUpper : (sides 0++sides 1).length ≤ 6*m+2)
    (colour : EdgeColouring N) (symmetric : ∀ x y,colour x y=colour y x)
    (red green : Fin 3) (different : red ≠ green)
    (outside : ∀ w ∈ family,∀ x ∈ sides 0++sides 1,w ≠ x)
    (palette : ∀ i,∀ x ∈ sides i,∀ y ∈ sides i,x ≠ y → colour x y=red ∨ colour x y=green)
    (cutPalette : ∀ x ∈ sides 0++sides 1,∀ w ∈ family,colour x w=red ∨ colour x w=green)
    (cliqueBound : ∀ i (xs : List (Fin N)) c,c=red ∨ c=green → xs.Nodup → xs ⊆ sides i →
      (∀ x ∈ xs,∀ y ∈ xs,x ≠ y → colour x y=c) → xs.length < cliqueCeiling m)
    (bands : ∀ w ∈ family,
      1000*(sides 0++sides 1).length ≤ 2000*(neighbours (sides 0++sides 1) colour red w).length+800*m+1010000 ∧
      1000*(sides 0++sides 1).length ≤ 2000*(neighbours (sides 0++sides 1) colour green w).length+800*m+1010000)
    (internal : ∀ u ∈ family,∀ v ∈ family,u ≠ v →
      m+8 ≤ (common (sides 0++sides 1) colour red u v).length ∧
      m+8 ≤ (common (sides 0++sides 1) colour green u v).length) :
    MonochromaticCycle (2*m+1) colour := by
  classical
  by_cases found : MonochromaticCycle (2*m+1) colour
  · exact found
  let vertices := sides 0++sides 1
  have verticesDistinct : vertices.Nodup := List.nodup_append.mpr ⟨sidesDistinct 0,sidesDistinct 1,apart⟩
  have sideSubset : ∀ i : Fin 2,sides i ⊆ vertices := by
    intro i x hx
    have hi := i.isLt
    have cases : i.val=0 ∨ i.val=1 := by omega
    rcases cases with first | second
    · have eq : i=0 := Fin.ext first
      subst i
      exact List.mem_append_left _ hx
    · have eq : i=1 := Fin.ext second
      subst i
      exact List.mem_append_right _ hx
  have ambiguousBounds : ∀ i,(ambiguous (sides i) family colour red green).length ≤ 22 := by
    intro i
    exact ambiguity_bound (D := 11) (k := m-5) (by omega) (by omega) (by omega)
      vertices (sides i) family verticesDistinct (sidesDistinct i) familyDistinct (by omega) (sideSubset i)
      colour symmetric red green outside (palette i)
      (by
        intro u hu v hv diff
        have both := internal u hu v hv diff
        change m+8 ≤ (common vertices colour red u v).length ∧
          m+8 ≤ (common vertices colour green u v).length at both
        constructor <;> omega) found
  let D := ambiguous vertices family colour red green
  have dBound : D.length ≤ 44 := by
    have first := ambiguousBounds 0
    have second := ambiguousBounds 1
    have split : D=ambiguous (sides 0) family colour red green++ambiguous (sides 1) family colour red green := by
      simp [D,vertices,ambiguous,List.filter_append]
    rw [split,List.length_append]
    omega
  let X := low vertices family colour green
  let Y := low vertices family colour red
  have partition : (X++Y++D).Perm vertices :=
    three_way_partition vertices family verticesDistinct (by omega) colour red green cutPalette
  have split := List.nodup_append.mp (partition.symm.nodup verticesDistinct)
  have xyDistinct : (X++Y).Nodup := split.1
  let d := m/10
  obtain ⟨kept,keptDistinct,keptSubset,keptBudget,degrees⟩ :=
    AssignedDefectPruning.prune_assigned vertices family verticesDistinct familyDistinct (by omega)
      colour symmetric red green cutPalette d 60 (SmallBlockMargins798.pruning_margin m vertices.length cutUpper)
  have keptUpper := keptDistinct.length_le_of_subset keptSubset
  have kBounds : m-65 ≤ kept.length ∧ kept.length ≤ m-5 := by omega
  have keptNonempty : kept ≠ [] := by intro empty; simp only [empty,List.length_nil] at kBounds; omega
  let w0 := kept.head keptNonempty
  have w0In : w0 ∈ kept := List.head_mem _
  have w0Bands := bands w0 (keptSubset w0In)
  change 1000*vertices.length ≤ 2000*(neighbours vertices colour red w0).length+800*m+1010000 ∧
    1000*vertices.length ≤ 2000*(neighbours vertices colour green w0).length+800*m+1010000 at w0Bands
  have w0Degrees := degrees w0 w0In
  change X.length ≤ (neighbours X colour red w0).length+d ∧
    Y.length ≤ (neighbours Y colour green w0).length+d at w0Degrees
  have classSizes := ClassSizeFromPartition.class_size_bounds vertices X Y D verticesDistinct partition
    colour red green different w0 d (800*m+1010000) (by omega) (by omega) w0Degrees.1 w0Degrees.2
  have sourceMargins := TailSmallBlockMargins.margins m tail
  have cutOrder : 2*TailJGeometry.sideLower m ≤ vertices.length := by
    have first := sideSizes 0
    have second := sideSizes 1
    change 2*TailJGeometry.sideLower m ≤ (sides 0++sides 1).length
    rw [List.length_append]
    omega
  have margin : 2000*(m+111+3*d)+800*m+1010000 < 1000*vertices.length := by dsimp only [d]; omega
  have xSize : m+67+2*d ≤ X.length := by omega
  have ySize : m+67+2*d ≤ Y.length := by omega
  let side := available (sides 0) D
  have sideInfo : ∀ x,x ∈ side ↔ x ∈ sides 0 ∧ x ∉ D := fun x => mem_available x _ _
  have sideInOriginal : side ⊆ sides 0 := fun _ hx => ((sideInfo _).mp hx).1
  have sideInXY : side ⊆ X++Y := by
    intro x hx
    have info := (sideInfo x).mp hx
    have member := partition.mem_iff.mpr (sideSubset 0 info.1)
    exact (List.mem_append.mp member).resolve_right info.2
  have sideBudget := available_budget (sides 0) D (sidesDistinct 0)
  change (sides 0).length ≤ side.length+D.length at sideBudget
  let h := 2*m+1-2*kept.length
  have hArithmetic : 1 ≤ h ∧ h ≤ 131 ∧ 2*kept.length+h=2*m+1 ∧ h+1 ≤ kept.length/2 := by dsimp [h]; omega
  have sideSize : cliqueCeiling m+4*(h-1)+max 3 (h-1) ≤ side.length := by
    have originalSize := sideSizes 0
    omega
  have xySubset : X++Y ⊆ vertices := fun _ hx => partition.mem_iff.mp (List.mem_append_left _ hx)
  exact GoodClassesCycle.cycle hArithmetic.1 hArithmetic.2.2.1 hArithmetic.2.2.2
    (X++Y) side X Y kept xyDistinct ((sidesDistinct 0).filter _) keptDistinct rfl sideInXY (List.Perm.refl _)
    sideSize (by omega) (by omega) colour symmetric red green
    (fun w hw x hx => outside w (keptSubset hw) x (xySubset hx))
    (fun x hx y hy diff => palette 0 x (sideInOriginal hx) y (sideInOriginal hy) diff)
    (fun xs c hc nd sub mono => cliqueBound 0 xs c hc nd (List.Subset.trans sub sideInOriginal) mono)
    (fun w hw => (degrees w hw).1) (fun w hw => (degrees w hw).2)
    (by intro x hx y hy
        have overlap := common_after_restriction vertices family kept keptDistinct keptSubset colour red green cutPalette x y hx hy
        omega)
    (by intro x hx y hy
        have overlap := common_after_restriction vertices family kept keptDistinct keptSubset colour green red
          (fun x hx w hw => (cutPalette x hx w hw).symm) x y hx hy
        omega)

#print axioms Erdos556External.TailAssignedAbsorption.cycle

end Erdos556External.TailAssignedAbsorption


namespace Erdos556External.TailSmallBlockCycle
open Erdos556 Erdos556Splices CommonNeighbourPools ReserveWindow798 SourceParityAttachments798
set_option autoImplicit false

theorem cycle_from_big_block {N m : Nat} (tail : 1499≤m)
    (sides : Fin 2 → List (Fin N)) (U V : List (Fin N))
    (sidesDistinct : ∀ i,(sides i).Nodup) (uDistinct : U.Nodup)
    (apart : Disjoint (sides 0) (sides 1)) (manyU : m-5 ≤ U.length) (vNonempty : V ≠ [])
    (sideSizes : ∀ i,TailJGeometry.sideLower m ≤ (sides i).length)
    (cutUpper : (sides 0++sides 1).length ≤ 6*m+2)
    (colour : EdgeColouring N) (symmetric : ∀ x y,colour x y=colour y x)
    (red green : Fin 3) (different : red ≠ green)
    (outside : ∀ w ∈ U++V,∀ x ∈ sides 0++sides 1,w ≠ x)
    (palette : ∀ i,∀ x ∈ sides i,∀ y ∈ sides i,x ≠ y → colour x y=red ∨ colour x y=green)
    (cutPalette : ∀ w ∈ U++V,∀ x ∈ sides 0++sides 1,colour w x=red ∨ colour w x=green)
    (cliqueBound : ∀ i (xs : List (Fin N)) c,c=red ∨ c=green → xs.Nodup → xs ⊆ sides i →
      (∀ x ∈ xs,∀ y ∈ xs,x ≠ y → colour x y=c) → xs.length < cliqueCeiling m)
    (band : ∀ w ∈ U++V,1000*(sides 0++sides 1).length ≤
      2000*(neighbours (sides 0++sides 1) colour green w).length+800*m)
    (weak : ∀ u ∈ U,∀ v ∈ V,(common (sides 0++sides 1) colour green u v).length ≤ 505)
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
      1000*(sides 0++sides 1).length ≤ 2000*(neighbours (sides 0++sides 1) colour red w).length+800*m+1010000 ∧
      1000*(sides 0++sides 1).length ≤ 2000*(neighbours (sides 0++sides 1) colour green w).length+800*m+1010000 := by
    intro w hw
    have referenceBand := band v0 (List.mem_append_right _ v0In)
    have ownBand := band w (List.mem_append_left _ (wSubset hw))
    have cross := weak w (wSubset hw) v0 v0In
    have opposite := RareBridgeReserves.anchor_size_from_opposite_degree (sides 0++sides 1)
      verticesDistinct colour red green w v0 (cutPalette w (List.mem_append_left _ (wSubset hw)))
    exact ⟨by omega,by omega⟩
  exact TailAssignedAbsorption.cycle tail sides W sidesDistinct wDistinct apart wSize sideSizes cutUpper
    colour symmetric red green different
    (fun w hw x hx => outside w (List.mem_append_left _ (wSubset hw)) x hx) palette
    (by intro x hx w hw; rw [symmetric x w]; exact cutPalette w (List.mem_append_left _ (wSubset hw)) x hx)
    cliqueBound actualBands (fun u hu v hv diff => internal u (wSubset hu) v (wSubset hv) diff)

#print axioms Erdos556External.TailSmallBlockCycle.cycle_from_big_block

end Erdos556External.TailSmallBlockCycle


namespace Erdos556External.TailLowCaps
open Erdos556 Erdos556Splices CommonNeighbourPools ReserveWindow798
open LowBandStructure798 LowBandDichotomy798 JWitnessRecruitment798 SourceParityAttachments798
set_option autoImplicit false

def LowFamilyCap {N : Nat} (vertices witnesses : List (Fin N)) (colour : EdgeColouring N)
    (c : Fin 3) (m : Nat) : Prop :=
  ∀ xs : List (Fin N),xs.Nodup → xs ⊆ witnesses →
    (∀ u∈xs,1000*vertices.length≤2000*(neighbours vertices colour c u).length+800*m) →
    xs.length≤m+4

theorem failure_family {N : Nat} (m : Nat) (vertices witnesses : List (Fin N))
    (colour : EdgeColouring N) (c : Fin 3)
    (failure : ¬ LowFamilyCap vertices witnesses colour c m) :
    ∃ family : List (Fin N), family.Nodup ∧ family ⊆ witnesses ∧ family.length=m+5 ∧
      ∀ u ∈ family, 1000*vertices.length ≤ 2000*(neighbours vertices colour c u).length+800*m := by
  classical
  have found : ∃ xs : List (Fin N), xs.Nodup ∧ xs ⊆ witnesses ∧
      (∀ u ∈ xs, 1000*vertices.length ≤ 2000*(neighbours vertices colour c u).length+800*m) ∧
      m+4 < xs.length := by
    apply Classical.byContradiction
    intro absent
    apply failure
    intro xs distinct subset band
    apply Nat.le_of_not_lt
    intro many
    exact absent ⟨xs, distinct, subset, band, many⟩
  obtain ⟨xs, distinct, subset, band, many⟩ := found
  refine ⟨xs.take (m+5), (List.take_sublist _ xs).nodup distinct,
    (fun _ hx => subset (List.mem_of_mem_take hx)), ?_, ?_⟩
  · simp
    omega
  · intro u hu
    exact band u (List.mem_of_mem_take hu)

#print axioms Erdos556External.TailLowCaps.failure_family

theorem cycle_from_failure_family {N m : Nat} (tail : 1499≤m)
    (sides : Fin 2 → List (Fin N)) (family : List (Fin N))
    (sidesDistinct : ∀ i,(sides i).Nodup) (familyDistinct : family.Nodup)
    (disjointSides : Disjoint (sides 0) (sides 1)) (familySize : family.length=m+5)
    (sideSizes : ∀ i,TailJGeometry.sideLower m ≤ (sides i).length)
    (cutUpper : (sides 0++sides 1).length ≤ 6*m+2)
    (colour : EdgeColouring N) (symmetric : ∀ x y,colour x y=colour y x)
    (red green : Fin 3) (different : red ≠ green)
    (outside : ∀ i,∀ w ∈ family,∀ x ∈ sides i,w ≠ x)
    (palette : ∀ i,∀ x ∈ sides i,∀ y ∈ sides i,x ≠ y → colour x y=red ∨ colour x y=green)
    (cutPalette : ∀ i,∀ x ∈ sides i,∀ w ∈ family,colour x w=red ∨ colour x w=green)
    (cliqueBound : ∀ i (xs : List (Fin N)) c,c=red ∨ c=green → xs.Nodup → xs ⊆ sides i →
      (∀ x ∈ xs,∀ y ∈ xs,x ≠ y → colour x y=c) → xs.length < cliqueCeiling m)
    (band : ∀ w ∈ family,1000*(sides 0++sides 1).length ≤
      2000*(neighbours (sides 0++sides 1) colour green w).length+800*m) :
    MonochromaticCycle (2*m+1) colour := by
  by_cases cycle : MonochromaticCycle (2*m+1) colour
  · exact cycle
  obtain ⟨removed,A,B,sep,ad,bd,apart,subset,many,internal,small⟩ :=
    TailRecruitmentSmallBlock.only_initial_small_block tail sides family sidesDistinct familyDistinct
      disjointSides outside familySize sideSizes colour symmetric red green palette cutPalette cliqueBound band cycle
  have actualCut : ∀ w ∈ family,∀ x ∈ sides 0++sides 1,colour w x=red ∨ colour w x=green := by
    intro w hw x hx
    rw [symmetric w x]
    rcases List.mem_append.mp hx with s | t
    · exact cutPalette 0 x s w hw
    · exact cutPalette 1 x t w hw
  have actualOutside : ∀ w ∈ family,∀ x ∈ sides 0++sides 1,w ≠ x := by
    intro w hw x hx
    rcases List.mem_append.mp hx with s | t
    · exact outside 0 w hw x s
    · exact outside 1 w hw x t
  have weak : ∀ u ∈ A,∀ v ∈ B,(common (sides 0++sides 1) colour green u v).length ≤ 505 := by
    intro u hu v hv
    apply Nat.le_of_not_lt
    intro strong
    exact sep.2.2.2.2 u hu v hv ⟨apart u hu v hv,by omega⟩
  rcases small with smallA | smallB
  · have swapped : B++A ⊆ family := by
      intro w hw
      apply subset
      simpa only [List.mem_append,or_comm] using hw
    exact TailSmallBlockCycle.cycle_from_big_block tail sides B A sidesDistinct bd disjointSides
      (by omega) sep.2.2.1 sideSizes cutUpper colour symmetric red green different
      (fun w hw x hx => actualOutside w (swapped hw) x hx) palette
      (fun w hw => actualCut w (swapped hw)) cliqueBound (fun w hw => band w (swapped hw))
      (by intro u hu v hv; simpa only [common,Bool.and_comm] using weak v hv u hu)
      (fun u hu v hv diff => internal u v ⟨diff,Or.inr ⟨hu,hv⟩⟩)
  · exact TailSmallBlockCycle.cycle_from_big_block tail sides A B sidesDistinct ad disjointSides
      (by omega) sep.2.2.2.1 sideSizes cutUpper colour symmetric red green different
      (fun w hw x hx => actualOutside w (subset hw) x hx) palette
      (fun w hw => actualCut w (subset hw)) cliqueBound (fun w hw => band w (subset hw)) weak
      (fun u hu v hv diff => internal u v ⟨diff,Or.inl ⟨hu,hv⟩⟩)

#print axioms Erdos556External.TailLowCaps.cycle_from_failure_family

theorem low_family_cap {N m : Nat} (tail : 1499≤m)
    (sides : Fin 2 → List (Fin N)) (witnesses : List (Fin N))
    (sidesDistinct : ∀ i,(sides i).Nodup) (disjointSides : Disjoint (sides 0) (sides 1))
    (sideSizes : ∀ i,TailJGeometry.sideLower m ≤ (sides i).length)
    (cutUpper : (sides 0++sides 1).length ≤ 6*m+2)
    (colour : EdgeColouring N) (symmetric : ∀ x y,colour x y=colour y x)
    (red green : Fin 3) (different : red ≠ green)
    (outside : ∀ i,∀ w ∈ witnesses,∀ x ∈ sides i,w ≠ x)
    (palette : ∀ i,∀ x ∈ sides i,∀ y ∈ sides i,x ≠ y → colour x y=red ∨ colour x y=green)
    (cutPalette : ∀ i,∀ x ∈ sides i,∀ w ∈ witnesses,colour x w=red ∨ colour x w=green)
    (cliqueBound : ∀ i (xs : List (Fin N)) c,c=red ∨ c=green → xs.Nodup → xs ⊆ sides i →
      (∀ x ∈ xs,∀ y ∈ xs,x ≠ y → colour x y=c) → xs.length < cliqueCeiling m)
    (cycleFree : ¬ MonochromaticCycle (2*m+1) colour) :
    LowFamilyCap (sides 0++sides 1) witnesses colour green m := by
  apply Classical.byContradiction
  intro failure
  obtain ⟨family,distinct,subset,size,band⟩ := failure_family m (sides 0++sides 1) witnesses colour green failure
  exact cycleFree (cycle_from_failure_family tail sides family sidesDistinct distinct disjointSides size
    sideSizes cutUpper colour symmetric red green different
    (fun i w hw x hx => outside i w (subset hw) x hx) palette
    (fun i x hx w hw => cutPalette i x hx w (subset hw)) cliqueBound band)

#print axioms Erdos556External.TailLowCaps.low_family_cap

theorem both_low_family_caps {N m : Nat} (tail : 1499≤m)
    (sides : Fin 2 → List (Fin N)) (witnesses : List (Fin N))
    (sidesDistinct : ∀ i,(sides i).Nodup) (disjointSides : Disjoint (sides 0) (sides 1))
    (sideSizes : ∀ i,TailJGeometry.sideLower m ≤ (sides i).length)
    (cutUpper : (sides 0++sides 1).length ≤ 6*m+2)
    (colour : EdgeColouring N) (symmetric : ∀ x y,colour x y=colour y x)
    (red green : Fin 3) (different : red ≠ green)
    (outside : ∀ i,∀ w ∈ witnesses,∀ x ∈ sides i,w ≠ x)
    (palette : ∀ i,∀ x ∈ sides i,∀ y ∈ sides i,x ≠ y → colour x y=red ∨ colour x y=green)
    (cutPalette : ∀ i,∀ x ∈ sides i,∀ w ∈ witnesses,colour x w=red ∨ colour x w=green)
    (cliqueBound : ∀ i (xs : List (Fin N)) c,c=red ∨ c=green → xs.Nodup → xs ⊆ sides i →
      (∀ x ∈ xs,∀ y ∈ xs,x ≠ y → colour x y=c) → xs.length < cliqueCeiling m)
    (cycleFree : ¬ MonochromaticCycle (2*m+1) colour) :
    LowFamilyCap (sides 0++sides 1) witnesses colour red m ∧
      LowFamilyCap (sides 0++sides 1) witnesses colour green m := by
  constructor
  · exact low_family_cap tail sides witnesses sidesDistinct disjointSides sideSizes cutUpper
      colour symmetric green red different.symm outside
      (fun i x hx y hy diff => (palette i x hx y hy diff).symm)
      (fun i x hx w hw => (cutPalette i x hx w hw).symm)
      (fun i xs c hc nd sub mono => cliqueBound i xs c hc.symm nd sub mono) cycleFree
  · exact low_family_cap tail sides witnesses sidesDistinct disjointSides sideSizes cutUpper
      colour symmetric red green different outside palette cutPalette cliqueBound cycleFree

#print axioms Erdos556External.TailLowCaps.both_low_family_caps

end Erdos556External.TailLowCaps

