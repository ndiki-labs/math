module
import all Erdos556External.SingletonFrame798
import all Erdos556External.SeparatedConcentration798

/-! Private #556, Christian Hissibini.
Close the actual retained-block conclusion in every nonempty case,
including either orientation of the singleton. No parity marks, paths,
matchings, anchor classes or reserve witnesses are supplied to this lemma.
The cleaned sides, palette and clique ceiling remain upstream.
-/
namespace Erdos556External.RetainedCycle798

open Erdos556 Erdos556Splices CommonNeighbourPools ReserveWindow798
open SourceParityAttachments798 SeparatedConcentration798

theorem cycle_from_retained {N m : Nat} (lower : 798 ≤ m) (upper : m ≤ 1322)
    (sides : Fin 2 → List (Fin N)) (A B P Q : List (Fin N))
    (sidesDistinct : ∀ i,(sides i).Nodup)
    (disjointSides : ∀ a ∈ sides 0,∀ b ∈ sides 1,a ≠ b)
    (sideSizes : ∀ i,minimumOrder m+134 ≤ (sides i).length)
    (colour : EdgeColouring N) (symmetric : ∀ x y,colour x y=colour y x) (red green : Fin 3)
    (palette : ∀ i,∀ x ∈ sides i,∀ y ∈ sides i,x ≠ y → colour x y=red ∨ colour x y=green)
    (cliqueBound : ∀ i (xs : List (Fin N)) c,c=red ∨ c=green → xs.Nodup → xs ⊆ sides i →
      (∀ a ∈ xs,∀ b ∈ xs,a ≠ b → colour a b=c) → xs.length < cliqueCeiling m)
    (cutPalette : ∀ i,∀ x ∈ sides i,∀ w ∈ A++B,colour x w=red ∨ colour x w=green)
    (outside : ∀ i,∀ w ∈ A++B,∀ x ∈ sides i,w ≠ x)
    (band : ∀ w ∈ A++B,1000*(sides 0++sides 1).length ≤
      2000*(neighbours (sides 0++sides 1) colour green w).length+740*m)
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
    · exact RareBridgeCycle798.cycle_after_rare_bridges m lower upper pTwo qTwo pm qm (by omega)
        (sides 0) (sides 1) P Q (sidesDistinct 0) (sidesDistinct 1) pd qd (by omega) (by omega)
        disjointSides (sideSizes 0) (sideSizes 1) colour symmetric red green (palette 0) (palette 1)
        actualCut actualOutside (fun u hu v hv => (rare u hu v hv).1)
        (fun u hu v hv => (rare u hu v hv).2) u0 v0 u0In v0In bandV
    · have qOne : Q.length=1 := by omega
      exact SingletonFrame798.cycle_from_rare_large_block lower upper (sides 0) (sides 1) P Q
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
    exact SingletonFrame798.cycle_from_rare_large_block lower upper (sides 0) (sides 1) Q P
      (sidesDistinct 0) (sidesDistinct 1) qd disjointSides (sideSizes 0) (sideSizes 1)
      (by omega) qm colour symmetric red green (palette 0) (cliqueBound 0) swapCut
      (fun w hw x hx => actualOutside w (List.mem_append_right _ hw) x hx)
      (by intro u hu v hv; simpa only [common,Bool.and_comm] using (rare v hv u hu).1)
      (by intro u hu v hv; simpa only [common,Bool.and_comm] using (rare v hv u hu).2)
      v0 u0 v0In u0In bandV bandU

#check cycle_from_retained
#print axioms cycle_from_retained

end Erdos556External.RetainedCycle798
