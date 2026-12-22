module
import all Erdos556External.TwoColourAmbiguity
import all Erdos556External.LowOppositeClique

/-! Private #556, Christian Hissibini.
r85 small-block absorption. Remove anchors eligible in both colours.
Every other anchor is assigned the colour with all but at most one
witness adjacent. The actual three-way partition and bad columns are
proved from the palette and at least three witnesses.
-/
namespace Erdos556External.AnchorAssignment

open Erdos556 Erdos556Splices CommonNeighbourPools TwoColourAmbiguity

def low {N : Nat} (vertices family : List (Fin N)) (colour : EdgeColouring N) (c : Fin 3) :=
  vertices.filter (fun x => decide ((neighbours family colour c x).length ≤ 1))

theorem three_way_partition {N : Nat} (vertices family : List (Fin N))
    (distinct : vertices.Nodup) (three : 3 ≤ family.length)
    (colour : EdgeColouring N) (red green : Fin 3)
    (palette : ∀ x ∈ vertices,∀ w ∈ family,colour x w=red ∨ colour x w=green) :
    (low vertices family colour green++low vertices family colour red++
      ambiguous vertices family colour red green).Perm vertices := by
  let X := low vertices family colour green
  let Y := low vertices family colour red
  let D := ambiguous vertices family colour red green
  have xInfo : ∀ x,x ∈ X ↔ x ∈ vertices ∧ (neighbours family colour green x).length ≤ 1 := by
    intro x; simp [X,low]
  have yInfo : ∀ x,x ∈ Y ↔ x ∈ vertices ∧ (neighbours family colour red x).length ≤ 1 := by
    intro x; simp [Y,low]
  have dInfo : ∀ x,x ∈ D ↔ x ∈ vertices ∧ 2 ≤ (neighbours family colour red x).length ∧
      2 ≤ (neighbours family colour green x).length := by intro x; simp [D,ambiguous,Bool.and_eq_true]
  have xy : Disjoint X Y := by
    intro x hx y hy equal
    subst y
    have first := (xInfo x).mp hx
    have second := (yInfo x).mp hy
    have cover := LowOppositeClique.palette_degree_cover family colour red green x (palette x first.1)
    omega
  have xd : Disjoint X D := by
    intro x hx y hy equal
    subst y
    have a := ((xInfo x).mp hx).2
    have b := ((dInfo x).mp hy).2.2
    omega
  have yd : Disjoint Y D := by
    intro x hx y hy equal
    subst y
    have a := ((yInfo x).mp hx).2
    have b := ((dInfo x).mp hy).2.1
    omega
  have allDistinct : (X++Y++D).Nodup := List.nodup_append.mpr
    ⟨List.nodup_append.mpr ⟨distinct.filter _,distinct.filter _,xy⟩,distinct.filter _,by
      intro x hx y hy
      exact (List.mem_append.mp hx).elim (fun h => xd x h y hy) (fun h => yd x h y hy)⟩
  apply (List.perm_ext_iff_of_nodup allDistinct distinct).mpr
  intro x
  constructor
  · intro hx
    rcases List.mem_append.mp hx with before | atD
    · exact (List.mem_append.mp before).elim (fun h => ((xInfo x).mp h).1) (fun h => ((yInfo x).mp h).1)
    · exact ((dInfo x).mp atD).1
  · intro hx
    by_cases greenFew : (neighbours family colour green x).length ≤ 1
    · exact List.mem_append_left _ (List.mem_append_left _ ((xInfo x).mpr ⟨hx,greenFew⟩))
    by_cases redFew : (neighbours family colour red x).length ≤ 1
    · exact List.mem_append_left _ (List.mem_append_right _ ((yInfo x).mpr ⟨hx,redFew⟩))
    · exact List.mem_append_right _ ((dInfo x).mpr ⟨hx,by omega,by omega⟩)

theorem bad_column_at_most_one {N : Nat} (vertices family : List (Fin N))
    (familyDistinct : family.Nodup) (colour : EdgeColouring N)
    (symmetric : ∀ x y,colour x y=colour y x) (wanted other : Fin 3)
    (palette : ∀ x ∈ vertices,∀ w ∈ family,colour x w=wanted ∨ colour x w=other)
    (x : Fin N) (assigned : x ∈ low vertices family colour other) :
    (family.filter (fun w => decide (colour w x ≠ wanted))).length ≤ 1 := by
  have info : x ∈ vertices ∧ (neighbours family colour other x).length ≤ 1 := by
    simpa [low] using assigned
  have subset : family.filter (fun w => decide (colour w x ≠ wanted)) ⊆ neighbours family colour other x := by
    intro w hw
    have member := (List.mem_filter.mp hw).1
    have bad : colour w x ≠ wanted := of_decide_eq_true (List.mem_filter.mp hw).2
    have rowBad : colour x w ≠ wanted := by simpa only [symmetric x w] using bad
    have good := (palette x info.1 w member).resolve_left rowBad
    simp [neighbours,member,good]
  have distinct : (family.filter (fun w => decide (colour w x ≠ wanted))).Nodup := familyDistinct.filter _
  exact Nat.le_trans (distinct.length_le_of_subset subset) info.2

theorem common_after_restriction {N : Nat} (vertices family kept : List (Fin N))
    (keptDistinct : kept.Nodup) (keptSubset : kept ⊆ family)
    (colour : EdgeColouring N) (wanted other : Fin 3)
    (palette : ∀ x ∈ vertices,∀ w ∈ family,colour x w=wanted ∨ colour x w=other)
    (x y : Fin N) (xIn : x ∈ low vertices family colour other) (yIn : y ∈ low vertices family colour other) :
    kept.length ≤ (common kept colour wanted x y).length+2 := by
  have info : ∀ z ∈ low vertices family colour other,z ∈ vertices ∧
      (neighbours family colour other z).length ≤ 1 := by
    intro z hz; simpa [low] using hz
  have inherited : ∀ z ∈ low vertices family colour other,(neighbours kept colour other z).length ≤ 1 := by
    intro z hz
    have subset : neighbours kept colour other z ⊆ neighbours family colour other z := by
      intro w hw
      have member : w ∈ kept ∧ colour z w=other := by simpa [neighbours] using hw
      simp [neighbours,keptSubset member.1,member.2]
    have distinct : (neighbours kept colour other z).Nodup := keptDistinct.filter _
    exact Nat.le_trans (distinct.length_le_of_subset subset) (info z hz).2
  exact LowOppositeClique.common_from_few_opposite kept colour wanted other x y
    (fun w hw => palette x (info x xIn).1 w (keptSubset hw))
    (fun w hw => palette y (info y yIn).1 w (keptSubset hw)) (inherited x xIn) (inherited y yIn)

#check three_way_partition
#print axioms three_way_partition
#check bad_column_at_most_one
#print axioms bad_column_at_most_one
#check common_after_restriction
#print axioms common_after_restriction

end Erdos556External.AnchorAssignment
