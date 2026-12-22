module
import all Erdos556External.DefectPruning
import all Erdos556External.ParityTwoCleanings

/-! Private #556, Christian Hissibini.
r85 IMPAIRS-QUATRE-RESERVOIRS-CODEGRES-COMMUNS.md, lines 15--58.
Recruit the parity edge from two actual disjoint, internally bicoloured
sides, their clique bounds, their sizes and the actual witness set.
The cleaned frame and clique bounds are explicitly supplied. They are
not deduced here from every colouring of the complete graph.
-/
namespace Erdos556External.SourceParityRecruitment

open Erdos556 CommonNeighbourPools

def low {N : Nat} (side ws : List (Fin N)) (colour : EdgeColouring N) (green : Fin 3) :=
  side.filter (fun a => decide ((neighbours ws colour green a).length ≤ 1))

def high {N : Nat} (side ws : List (Fin N)) (colour : EdgeColouring N) (green : Fin 3) :=
  side.filter (fun a => decide (2 ≤ (neighbours ws colour green a).length))

theorem low_high_partition {N : Nat} (side ws : List (Fin N)) (colour : EdgeColouring N) (green : Fin 3) :
    side.length=(low side ws colour green).length+(high side ws colour green).length := by
  induction side with
  | nil => simp [low,high]
  | cons a rest ih =>
    by_cases few : (neighbours ws colour green a).length ≤ 1
    · have notMany : ¬ 2 ≤ (neighbours ws colour green a).length := by omega
      simp [low,high,few,notMany] at * <;> omega
    · have many : 2 ≤ (neighbours ws colour green a).length := by omega
      simp [low,high,few,many] at * <;> omega

theorem exists_parity_edge {N m ceiling : Nat} (two : 2 ≤ m)
    (sides : Fin 2 → List (Fin N)) (ws : List (Fin N))
    (sidesDistinct : ∀ i,(sides i).Nodup) (wsDistinct : ws.Nodup)
    (disjointSides : ∀ a ∈ sides 0,∀ b ∈ sides 1,a ≠ b)
    (witnessesOutside : ∀ i,∀ w ∈ ws,∀ a ∈ sides i,w ≠ a)
    (manyWitnesses : m+3 ≤ ws.length)
    (manySides : ∀ i,m+ceiling+2 ≤ (sides i).length)
    (colour : EdgeColouring N) (symmetric : ∀ x y,colour x y=colour y x)
    (red green : Fin 3)
    (internalPalette : ∀ i,∀ a ∈ sides i,∀ b ∈ sides i,a ≠ b → colour a b=red ∨ colour a b=green)
    (cutPalette : ∀ i,∀ a ∈ sides i,∀ w ∈ ws,colour a w=red ∨ colour a w=green)
    (cliqueBound : ∀ i (xs : List (Fin N)) c,c=red ∨ c=green → xs.Nodup → xs ⊆ sides i →
      (∀ a ∈ xs,∀ b ∈ xs,a ≠ b → colour a b=c) → xs.length < ceiling)
    (cycleFree : ¬ MonochromaticCycle (2*m+1) colour) :
    ∃ i : Fin 2,∃ a ∈ sides i,∃ b ∈ sides i,a ≠ b ∧ colour a b=green ∧
      2 ≤ (neighbours ws colour green a).length ∧ 2 ≤ (neighbours ws colour green b).length := by
  classical
  apply Classical.byContradiction
  intro absent
  let X := fun i => low (sides i) ws colour green
  let Z := fun i => high (sides i) ws colour green
  have xMember : ∀ i a,a ∈ X i ↔ a ∈ sides i ∧ (neighbours ws colour green a).length ≤ 1 := by
    intro i a
    simp [X,low]
  have zMember : ∀ i a,a ∈ Z i ↔ a ∈ sides i ∧ 2 ≤ (neighbours ws colour green a).length := by
    intro i a
    simp [Z,high]
  have xSubset : ∀ i,X i ⊆ sides i := fun i _ h => ((xMember i _).mp h).1
  have zSubset : ∀ i,Z i ⊆ sides i := fun i _ h => ((zMember i _).mp h).1
  have xDistinct : ∀ i,(X i).Nodup := fun i => (sidesDistinct i).filter _
  have zDistinct : ∀ i,(Z i).Nodup := fun i => (sidesDistinct i).filter _
  have partition : ∀ i,(sides i).length=(X i).length+(Z i).length :=
    fun i => low_high_partition (sides i) ws colour green
  have zRed : ∀ i,∀ a ∈ Z i,∀ b ∈ Z i,a ≠ b → colour a b=red := by
    intro i a ha b hb different
    have aInfo := (zMember i a).mp ha
    have bInfo := (zMember i b).mp hb
    rcases internalPalette i a aInfo.1 b bInfo.1 different with r | g
    · exact r
    · exact False.elim (absent ⟨i,a,aInfo.1,b,bInfo.1,different,g,aInfo.2,bInfo.2⟩)
  have manyX : ∀ i,m+3 ≤ (X i).length := by
    intro i
    have fewZ := cliqueBound i (Z i) red (Or.inl rfl) (zDistinct i) (zSubset i) (zRed i)
    have split := partition i
    have size := manySides i
    omega
  have xGreen : ∀ i,∀ a ∈ X i,∀ b ∈ X i,a ≠ b → colour a b=green := by
    intro i
    exact LowOppositeClique.clique_of_no_odd_cycle (by omega) ws (X i) wsDistinct
      (xDistinct i) (by have size := manyX i; omega) (by omega)
      colour symmetric red green
      (fun a ha w hw => (witnessesOutside i w hw a (xSubset i ha)).symm)
      (fun a ha w hw => cutPalette i a (xSubset i ha) w hw)
      (fun a ha b hb diff => internalPalette i a (xSubset i ha) b (xSubset i hb) diff)
      (fun a ha => ((xMember i a).mp ha).2) cycleFree
  have manyZ : ∀ i,m+3 ≤ (Z i).length := by
    intro i
    have fewX := cliqueBound i (X i) green (Or.inr rfl) (xDistinct i) (xSubset i) (xGreen i)
    have split := partition i
    have size := manySides i
    omega
  let anchors := X 0++X 1
  have anchorsDistinct : anchors.Nodup := by
    apply List.nodup_append.mpr
    refine ⟨xDistinct 0,xDistinct 1,?_⟩
    intro a ha b hb
    exact disjointSides a (xSubset 0 ha) b (xSubset 1 hb)
  have manyAnchors : 2*m-2 < anchors.length := by
    have first := manyX 0
    have second := manyX 1
    change 2*m-2 < (X 0++X 1).length
    rw [List.length_append]
    omega
  have anchorsOutside : ∀ w ∈ ws,∀ a ∈ anchors,w ≠ a := by
    intro w hw a ha
    rcases List.mem_append.mp ha with first | second
    · exact witnessesOutside 0 w hw a (xSubset 0 first)
    · exact witnessesOutside 1 w hw a (xSubset 1 second)
  have few : ∀ a ∈ anchors,(neighbours ws colour green a).length ≤ 1 := by
    intro a ha
    rcases List.mem_append.mp ha with first | second
    · exact ((xMember 0 a).mp first).2
    · exact ((xMember 1 a).mp second).2
  have actualPalette : ∀ w ∈ ws,∀ a ∈ anchors,colour w a=red ∨ colour w a=green := by
    intro w hw a ha
    rw [symmetric w a]
    rcases List.mem_append.mp ha with first | second
    · exact cutPalette 0 a (xSubset 0 first) w hw
    · exact cutPalette 1 a (xSubset 1 second) w hw
  obtain ⟨kept,keptDistinct,keptSubset,keptEnough,codegrees⟩ :=
    DefectPruning.prune_green_defects two anchors ws wsDistinct manyAnchors manyWitnesses
      colour symmetric red green actualPalette few
  have z0OutsideAnchors : ∀ z ∈ Z 0,∀ a ∈ anchors,z ≠ a := by
    intro z hz a ha
    rcases List.mem_append.mp ha with first | second
    · intro equal
      have lowDegree := ((xMember 0 a).mp first).2
      have highDegree := ((zMember 0 z).mp hz).2
      rw [equal] at highDegree
      omega
    · exact disjointSides z (zSubset 0 hz) a (xSubset 1 second)
  have xzPalette : ∀ x ∈ X 0,∀ z ∈ Z 0,colour x z=red ∨ colour x z=green := by
    intro x hx z hz
    have diff : x ≠ z := (z0OutsideAnchors z hz x (List.mem_append_left _ hx)).symm
    exact internalPalette 0 x (xSubset 0 hx) z (zSubset 0 hz) diff
  apply cycleFree
  exact ParityTwoCleanings.cycle_of_two_cleanings two anchors kept (X 0) (Z 0)
    anchorsDistinct keptDistinct (xDistinct 0) (zDistinct 0) keptEnough
    (by have size := manyX 0; omega) (manyZ 0) (fun _ h => List.mem_append_left _ h)
    colour symmetric red green
    (fun w hw a ha => anchorsOutside w (keptSubset hw) a ha)
    (fun z hz w hw => (witnessesOutside 0 w (keptSubset hw) z (zSubset 0 hz)).symm)
    z0OutsideAnchors codegrees (xGreen 0) (zRed 0)
    (fun z hz w hw => cutPalette 0 z (zSubset 0 hz) w (keptSubset hw)) xzPalette

#check low_high_partition
#print axioms low_high_partition
#check exists_parity_edge
#print axioms exists_parity_edge

end Erdos556External.SourceParityRecruitment
