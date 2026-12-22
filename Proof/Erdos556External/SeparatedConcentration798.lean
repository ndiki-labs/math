module
import all Erdos556External.SharedParityFrames
import all Erdos556External.RareBridgeCycle798

/-! Private #556, Christian Hissibini.
r85 coupled separated branch, 798--1322. The common partition and both
rare bridge bounds are now produced from recruited parity attachments.
If both retained blocks have two witnesses, the verified opposed-reserve
consumer closes the cycle. Under cycle-freeness, only a singleton can
remain in one of the two nonempty blocks. Its recruitment is not a
substitute for proving the separate one-large-block consumer.
-/
namespace Erdos556External.SeparatedConcentration798

open Erdos556 Erdos556Splices CommonNeighbourPools ReserveWindow798
open BridgeOrders BridgeConcentration SharedParityFrames SourceParityAttachments798

def Retained {N : Nat} (m : Nat) (vertices A B : List (Fin N))
    (colour : EdgeColouring N) (red green : Fin 3) (P Q : List (Fin N)) : Prop :=
  P.Nodup ∧ Q.Nodup ∧ P ⊆ A ∧ Q ⊆ B ∧ 1 ≤ P.length ∧ 1 ≤ Q.length ∧
    P.length ≤ m ∧ Q.length ≤ m ∧ m ≤ P.length+Q.length+6 ∧
    ∀ x ∈ P,∀ y ∈ Q,(common vertices colour red x y).length ≤ 3 ∧
      (common vertices colour green x y).length ≤ 3

theorem concentrate_shared {N m : Nat} (vertices A B : List (Fin N))
    (colour : EdgeColouring N) (red green : Fin 3) (f g : Frame N m)
    (shared : Shared vertices A B colour red green f g)
    (cycleFree : ¬ MonochromaticCycle (2*m+1) colour) :
    ∃ P Q,Retained m vertices A B colour red green P Q := by
  rcases shared with ⟨verticesEq,sameVertices,aSubset,bSubset,sameA,sameB,
    colourEq,sameColour,redEq,greenEq,aSeven,bSeven⟩
  obtain ⟨P,Q,pDistinct,qDistinct,pSubset,qSubset,count,aCount,bCount,rare⟩ :=
    TwoColourConcentration.concentrate_both f g sameVertices sameA sameB sameColour
      (by simpa only [colourEq] using cycleFree)
  have pBound := pDistinct.length_le_of_subset pSubset
  have qBound := qDistinct.length_le_of_subset qSubset
  have size := f.size
  refine ⟨P,Q,pDistinct,qDistinct,List.Subset.trans pSubset aSubset,List.Subset.trans qSubset bSubset,
    by omega,by omega,by omega,by omega,by omega,?_⟩
  intro x hx y hy
  simpa only [verticesEq,colourEq,redEq,greenEq] using rare x hx y hy

theorem singleton_of_retained {N m : Nat} (lower : 798 ≤ m) (upper : m ≤ 1322)
    (sides : Fin 2 → List (Fin N)) (A B P Q : List (Fin N))
    (sidesDistinct : ∀ i,(sides i).Nodup)
    (disjointSides : ∀ a ∈ sides 0,∀ b ∈ sides 1,a ≠ b) (apart : Disjoint A B)
    (sideSizes : ∀ i,minimumOrder m+134 ≤ (sides i).length)
    (colour : EdgeColouring N) (symmetric : ∀ x y,colour x y=colour y x) (red green : Fin 3)
    (palette : ∀ i,∀ x ∈ sides i,∀ y ∈ sides i,x ≠ y → colour x y=red ∨ colour x y=green)
    (cutPalette : ∀ i,∀ x ∈ sides i,∀ w ∈ A++B,colour x w=red ∨ colour x w=green)
    (outside : ∀ i,∀ w ∈ A++B,∀ x ∈ sides i,w ≠ x)
    (band : ∀ w ∈ A++B,1000*(sides 0++sides 1).length ≤
      2000*(neighbours (sides 0++sides 1) colour green w).length+740*m)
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
  exact False.elim (cycleFree (RareBridgeCycle798.cycle_after_rare_bridges m lower upper
    pTwo qTwo pm qm (by omega) (sides 0) (sides 1) P Q
    (sidesDistinct 0) (sidesDistinct 1) pd qd (by omega) (by omega)
    disjointSides (sideSizes 0) (sideSizes 1) colour symmetric red green
    (palette 0) (palette 1) actualCut actualOutside
    (fun u hu v hv => (rare u hu v hv).1) (fun u hu v hv => (rare u hu v hv).2)
    u0 v0 u0In v0In (band v0 (List.mem_append_right _ (qs v0In)))))

theorem source_split_to_singleton {N m : Nat} (lower : 798 ≤ m) (upper : m ≤ 1322)
    (sides : Fin 2 → List (Fin N)) (A B : List (Fin N))
    (sidesDistinct : ∀ i,(sides i).Nodup) (aDistinct : A.Nodup) (bDistinct : B.Nodup)
    (disjointSides : ∀ a ∈ sides 0,∀ b ∈ sides 1,a ≠ b) (apart : Disjoint A B)
    (aSeven : 7 ≤ A.length) (bSeven : 7 ≤ B.length)
    (outside : ∀ i,∀ w ∈ A++B,∀ a ∈ sides i,w ≠ a)
    (manyWitnesses : m+3 ≤ A.length+B.length)
    (sideSizes : ∀ i,minimumOrder m+134 ≤ (sides i).length)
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
      2000*(neighbours (sides 0++sides 1) colour green w).length+740*m)
    (cycleFree : ¬ MonochromaticCycle (2*m+1) colour) :
    ∃ P Q,Retained m (sides 0++sides 1) A B colour red green P Q ∧
      (P.length=1 ∨ Q.length=1) ∧ (m-7 ≤ P.length ∨ m-7 ≤ Q.length) := by
  obtain ⟨f,g,shared⟩ := shared_frames_from_sides (by omega) sides A B
    sidesDistinct aDistinct bDistinct disjointSides apart aSeven bSeven outside manyWitnesses
    (fun i => Nat.le_trans (side_margin m lower upper) (sideSizes i))
    colour symmetric red green palette cutPalette cliqueBound internal cycleFree
  obtain ⟨P,Q,retained⟩ := concentrate_shared (sides 0++sides 1) A B colour red green f g shared cycleFree
  have singleton := singleton_of_retained lower upper sides A B P Q sidesDistinct disjointSides apart
    sideSizes colour symmetric red green palette cutPalette outside band retained cycleFree
  refine ⟨P,Q,retained,singleton,?_⟩
  have total := retained.2.2.2.2.2.2.2.2.1
  rcases singleton with first | second
  · exact Or.inr (by omega)
  · exact Or.inl (by omega)

#check concentrate_shared
#print axioms concentrate_shared
#check singleton_of_retained
#print axioms singleton_of_retained
#check source_split_to_singleton
#print axioms source_split_to_singleton

end Erdos556External.SeparatedConcentration798
