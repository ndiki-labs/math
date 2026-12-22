module
import all C13RimRuns

/-! Christian Hissibini, private. With two universal vertices the
closed twelve-rim has two five-vertex cliques on opposite arcs. -/
namespace Erdos556External.C13RimTwoBlocks

open SimpleGraph C13RimClosureStructure C13RimRuns
open scoped Classical
set_option autoImplicit false

noncomputable def block (a : Fin 12) : Finset (Fin 12) :=
  Finset.univ.image (fun j : Fin 5=>a+(j.castAdd 7+1))

theorem block_card (a : Fin 12) : (block a).card=5 := by
  unfold block
  rw [Finset.card_image_of_injective _ (by
    intro i j same
    have shifted := add_left_cancel same
    have values := add_right_cancel shifted
    exact Fin.ext (congrArg (fun k : Fin 12=>k.val) values)),Finset.card_univ,Fintype.card_fin]

private theorem block_clique (G : SimpleGraph (Fin 12)) (minimum : ∀ v,6≤G.degree v)
    (rim : ∀ i : Fin 12,G.Adj i (i+1))
    (triangles : ∀ i : Fin 12,5≤({w : Fin 12 | G.Adj i w ∧ G.Adj (i+1) w} : Set (Fin 12)).ncard)
    (a : Fin 12) (ordinary : ∀ z∈block a,z∉upper G) :
    ∀ u∈block a,∀ v∈block a,u≠v → G.Adj u v := by
  have all (j : Fin 5) : (a+1)+j.castAdd 7∉upper G := by
    apply ordinary
    exact Finset.mem_image.mpr ⟨j,Finset.mem_univ _,by simp only [add_assoc,add_left_comm,add_comm]⟩
  have shared (z : Fin 12) (member : z∈block a) : hood G z=hood G (a+1) := by
    obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp member
    have same := run_hoods G minimum rim triangles (size:=5) (by decide) (by decide) (a+1) all j
    rw [show a+(j.castAdd 7+1)=(a+1)+j.castAdd 7 by simp only [add_assoc,add_left_comm,add_comm]]
    exact same
  intro u hu v hv ne
  have self : v∈hood G v := Finset.mem_insert_self _ _
  rw [shared v hv,←shared u hu] at self
  exact (G.mem_neighborFinset u v).mp ((Finset.mem_insert.mp self).resolve_left ne.symm)

structure Split (G : SimpleGraph (Fin 12)) where
  anchor : Fin 12
  anchors : upper G={anchor,anchor+6}
  first_clique : ∀ u∈block anchor,∀ v∈block anchor,u≠v → G.Adj u v
  second_clique : ∀ u∈block (anchor+6),∀ v∈block (anchor+6),u≠v → G.Adj u v
  no_cross : ∀ u∈block anchor,∀ v∈block (anchor+6),¬G.Adj u v

theorem split (G : SimpleGraph (Fin 12)) (minimum : ∀ v,6≤G.degree v)
    (closed : ∀ x y,x≠y → ¬G.Adj x y → G.degree x+G.degree y≤12)
    (rim : ∀ i : Fin 12,G.Adj i (i+1))
    (triangles : ∀ i : Fin 12,5≤({w : Fin 12 | G.Adj i w ∧ G.Adj (i+1) w} : Set (Fin 12)).ncard)
    (two : (upper G).card=2) : Nonempty (Split G) := by
  classical
  obtain ⟨a,ha⟩ := two_are_opposite G minimum closed rim triangles two
  have outsideFirst (z : Fin 12) (member : z∈block a) : z∉upper G := by
    obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp member
    rw [ha]
    simpa only [Finset.mem_insert,Finset.mem_singleton,not_or] using C13RimPositions.opposite_blocks a j
  have swap : a+6+6=a := by
    rw [add_assoc,show (6 : Fin 12)+6=0 by decide,add_zero]
  have outsideSecond (z : Fin 12) (member : z∈block (a+6)) : z∉upper G := by
    obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp member
    have pair := C13RimPositions.opposite_blocks (a+6) j
    rw [swap] at pair
    rw [ha]
    simpa only [Finset.mem_insert,Finset.mem_singleton,not_or] using And.intro pair.2 pair.1
  have first := block_clique G minimum rim triangles a outsideFirst
  have second := block_clique G minimum rim triangles (a+6) outsideSecond
  refine ⟨⟨a,ha,first,second,?_⟩⟩
  intro u inFirst v inSecond bad
  have separate : v∉block a := by
    intro mem
    obtain ⟨j,_,atJ⟩ := Finset.mem_image.mp mem
    obtain ⟨k,_,atK⟩ := Finset.mem_image.mp inSecond
    exact C13RimPositions.blocks_disjoint a j k (atJ.trans atK.symm)
  let B := G.neighborFinset u \ upper G
  have aNear : upper G⊆G.neighborFinset u := by
    intro w high
    exact (G.mem_neighborFinset u w).mpr
      (upper_universal G minimum closed w high u (fun same=> outsideFirst u inFirst (same ▸ high))).symm
  have bCard : B.card=4 := by
    unfold B
    rw [Finset.card_sdiff_of_subset aNear,G.card_neighborFinset_eq_degree,
      lower_degree G minimum u (outsideFirst u inFirst),two]
  have exceeds : insert v ((block a).erase u)⊆B := by
    intro z member
    rcases Finset.mem_insert.mp member with same | other
    · subst z
      exact Finset.mem_sdiff.mpr ⟨(G.mem_neighborFinset u v).mpr bad,outsideSecond v inSecond⟩
    have hz := Finset.mem_erase.mp other
    exact Finset.mem_sdiff.mpr ⟨(G.mem_neighborFinset u z).mpr (first u inFirst z hz.2 hz.1.symm),
      outsideFirst z hz.2⟩
  have count := Finset.card_le_card exceeds
  rw [Finset.card_insert_of_notMem (fun mem=>separate (Finset.mem_of_mem_erase mem)),
    Finset.card_erase_of_mem inFirst,block_card,bCard] at count
  omega

#print axioms split
end Erdos556External.C13RimTwoBlocks
