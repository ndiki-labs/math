module
import all C13GirthElevenMiddle
import all C13GirthElevenLast

/-! Christian Hissibini, private. Close the shortest odd rim of
length eleven at every order in the dense-block proof for C13. -/
namespace Erdos556External.C13ExcludeGirthEleven

open RamseyC12 C12RostaFrame C13ShortestOddRim C13OddRimBudget
open C13BipartiteBlock (StableCap)
open C12ShortCircumference (relation)
set_option autoImplicit false

private theorem earlyNumbers : ∀ n : Fin 46,36 ≤ n.val →
    2*n.val-11+(n.val-11)*(n.val-11)/4<manuscriptFloor n.val := by decide +kernel

theorem excludes {n : Nat} (G : Graph n) (r : Rim G 11) (lo : 36≤n) (hi : n≤49)
    (shorter : MissingShorterOdd G 11) (avoid : ¬G.ContainsCycle 13)
    (stable : StableCap (relation G) 20) (dense : manuscriptFloor n≤G.edgeCount) : False := by
  by_cases small : n≤45
  · have geometry := physical G r (by decide) (by decide) shorter ((n-11)*(n-11)/4)
      (fun H missing=>ActualMantelCore.edge_bound H
        (triangle_free_of_no_three H (missing 3 (by decide) (by decide))))
    have budget := earlyNumbers ⟨n,by omega⟩ lo
    change 2*n-11+(n-11)*(n-11)/4<manuscriptFloor n at budget
    omega
  have late : n=46 ∨ (n=47 ∨ n=48) ∨ n=49 := by omega
  rcases late with rfl | mid | rfl
  · exact C13GirthElevenFirst.excludes46 G r shorter avoid stable dense
  · exact C13GirthElevenMiddle.excludes47_48 G r mid shorter avoid stable dense
  exact C13GirthElevenLast.excludes49 G r shorter avoid stable dense

theorem remaining_girth {n : Nat} (G : Graph n) (lo : 36≤n) (hi : n≤49)
    (dense : manuscriptFloor n≤G.edgeCount) (odd : ¬(relation G).Bipartite)
    (avoid : ¬G.ContainsCycle 13) (stable : StableCap (relation G) 20) :
    ∃ k, (k=3 ∨ k=5 ∨ k=7 ∨ k=9) ∧
      C13ActualGirth.Allowed n k ∧ Nonempty (Rim G k) ∧ MissingShorterOdd G k := by
  obtain ⟨k,inRange,⟨r⟩,shorter⟩ := C13ActualGirth.dense_block_girth G lo hi dense odd avoid
  refine ⟨k,?_,inRange,⟨r⟩,shorter⟩
  have notEleven : k≠11 := by
    rintro rfl
    exact excludes G r lo hi shorter avoid stable dense
  unfold C13ActualGirth.Allowed at inRange
  omega

set_option pp.fullNames true in
#check @excludes
#print axioms excludes
#print axioms remaining_girth

end Erdos556External.C13ExcludeGirthEleven
