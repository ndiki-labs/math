module
import all C5ExteriorSingles

/-! A double row closes its two contacts under adjacency within the
shore. The complementary shore retains the three-edge-path obstruction. -/
namespace Erdos556External.C5DoubleRowShoreBudget

open RamseyC12 C12ShortCircumference C5NeighbourhoodExterior C5NeighbourhoodEdges
open C5NeighbourhoodReserve C5NeighbourhoodBudget
set_option autoImplicit false

theorem cap (G : Graph 17) (v : Fin 17) (avoid : ¬ G.ContainsCycle 5)
    (someDouble : (twice G v).Nonempty) (degree : G.degree v=6 ∨ G.degree v=7) :
    G.edgeCountIn (near G v).toList≤G.degree v-2 := by
  classical
  let H := relation G
  let N := near G v
  let E := exterior G v
  let T := largeRows G v
  obtain ⟨x,hx⟩ := someDouble
  obtain ⟨inM,notT⟩ := Finset.mem_sdiff.mp hx
  obtain ⟨inE,many⟩ := Finset.mem_filter.mp inM
  let R := row G v x
  let U := N \ R
  have shape : E=(Finset.univ.erase v) \ N := by
    ext a
    simp [E,exterior,N,Finset.mem_sdiff,Finset.mem_erase,not_or]
  have rTwo : R.card=2 := by
    by_contra! no
    apply notT
    change x∈T
    unfold T largeRows
    rw [←shape]
    have base : 2≤R.card := many
    have large : 3≤R.card := by omega
    exact Finset.mem_filter.mpr ⟨inE,large⟩
  have inside : R⊆N := fun a ha=>
    Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Finset.mem_filter.mp ha).2.1⟩
  have cut : G.cutCount R.toList U.toList=0 := by
    apply G.cutCount_zero
    intro a ha b hb
    obtain ⟨bN,bOff⟩ := Finset.mem_sdiff.mp (Finset.mem_toList.mp hb)
    exact Bool.eq_false_of_not_eq_true (fun ab=>bOff
      (C5ExteriorSingles.row_closed G v avoid inE many (Finset.mem_toList.mp ha) bN ab))
  have sep : Disjoint R U :=
    Finset.disjoint_left.mpr (fun _ hr hu=>(Finset.mem_sdiff.mp hu).2 hr)
  have cover : R∪U=N := by
    ext a
    by_cases aR : a∈R
    · simp [aR,inside aR]
    simp [U,aR]
  have rCap := G.edgeCountIn_le_pairBudget R.toList
  rw [Finset.length_toList,rTwo] at rCap
  change G.edgeCountIn R.toList≤1 at rCap
  have uPath := C5NeighbourhoodDegree.no_three G v U
    (fun a ha=>(Finset.mem_filter.mp (Finset.mem_sdiff.mp ha).1).2) avoid
  obtain ⟨uCap,divThree⟩ := C5NeighbourhoodEdges.at_most_vertices_and_equality G U uPath
  have split := Finset.card_sdiff_add_card_eq_card inside
  change U.card+R.card=N.card at split
  have nCount : N.card=G.degree v := C12AnchorCutBudget.whole G v
  have strict : G.edgeCountIn U.toList<U.card := by
    by_contra! notStrict
    have eq : G.edgeCountIn U.toList=U.card := by omega
    have residue := divThree eq
    rcases degree with six|seven
    · have four : U.card=4 := by omega
      rw [four] at residue
      contradiction
    have five : U.card=5 := by omega
    rw [five] at residue
    contradiction
  have total := edge_split G R U sep
  rw [cover,cut,Nat.add_zero] at total
  change G.edgeCountIn N.toList≤G.degree v-2
  omega

#print axioms cap
end Erdos556External.C5DoubleRowShoreBudget
