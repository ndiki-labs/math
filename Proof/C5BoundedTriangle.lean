module
import all C5ActualTriangleBranch
import all C5NeighbourhoodBudget

/-! Christian Hissibini, private. On the actual colouring, recruit a
dense saturated colour with a triangle and a vertex of degree six
through nine. Preserve the actual four-edge saturation paths and the
nine-vertex obstruction for the next structural reduction. -/
namespace Erdos556External.C5BoundedTriangle

open Erdos556 RamseyC12 C12RimSplice C12RostaFrame C12RostaRed C5ActualColourBranches C5ArrangeMatching
open C12ShortCircumference (relation)
set_option autoImplicit false

theorem recruit (colour : Erdos556.EdgeColouring 17) (symmetric : ∀ a b,colour a b=colour b a)
    (avoid : ¬MonochromaticCycle 5 colour) :
    ∃ filled : Erdos556.EdgeColouring 17,∃ sym : ∀ a b,filled a b=filled b a,∃ c : Fin 3,
      ¬MonochromaticCycle 5 filled ∧
      let G := booleanView (RamseyC9.colourGraph filled sym c)
      46≤G.edgeCount ∧ ¬G.ContainsCycle 5 ∧ Nonempty (Rim G 3) ∧
      (∀ a b,a≠b → ¬(relation G).Adj a b → Nonempty ((relation G).SimplePath 4 a b)) ∧
      (∀ S : Finset (Fin 17),S.card=9 → ¬UniqueNeighbour (relation G) S) ∧
      (∀ v,G.degree v≤9) ∧ ∃ v,6≤G.degree v := by
  obtain ⟨filled,sym,c,noMono,dense,saturated,odd⟩ := C5NineMatchingGraph.recruit colour symmetric avoid
  let H := RamseyC9.colourGraph filled sym c
  let G := booleanView H
  have edges : 46≤G.edgeCount := (count_view H).symm ▸ dense
  have nonBip : ¬(relation G).Bipartite := by
    rintro ⟨part,proper⟩
    exact odd ⟨part,fun i j actual=>proper i j ((adj_view H i j).mpr actual)⟩
  have noFive : ¬G.ContainsCycle 5 := by
    rintro ⟨v,injective,cycle⟩
    exact noMono ⟨v,injective,c,fun i=>((adj_view H _ _).mp (cycle i (Erdos556.next i) rfl)).2⟩
  have noMatching (S : Finset (Fin 17)) (size : S.card=9) :
      ¬UniqueNeighbour (relation G) S := by
    intro links
    apply C5NoNineMatchingInColour.excludes filled sym noMono c S size
    intro x hx y hy z hz xy xz
    exact links x hx y hy z hz ((adj_view H x y).mpr xy) ((adj_view H x z).mpr xz)
  have actualPaths (a b : Fin 17) (apart : a≠b) (missing : ¬(relation G).Adj a b) :
      Nonempty ((relation G).SimplePath 4 a b) := by
    obtain ⟨⟨labels,once,first,last,steps⟩⟩ := saturated a b apart (fun edge=>missing ((adj_view H a b).mpr edge))
    exact ⟨⟨labels,once,first,last,fun i=>(adj_view H _ _).mpr (steps i)⟩⟩
  have degrees := C5NeighbourhoodBudget.excludes_high_degree G noFive edges noMatching
  have anchor : ∃ v,6≤G.degree v := by
    by_contra! low
    have cap := sum_map_le (List.finRange 17) G.degree (fun _=>5)
      (fun v _=>by have h:=low v;omega)
    have hand := G.degree_sum (List.finRange 17)
    rw [G.edgeCountIn_finRange] at hand
    change ((List.finRange 17).map G.degree).sum=2*G.edgeCount at hand
    have sumConst : ((List.finRange 17).map (fun _=>(5:Nat))).sum=85 := by decide +kernel
    rw [sumConst] at cap
    omega
  refine ⟨filled,sym,c,noMono,edges,noFive,?_,actualPaths,noMatching,degrees,anchor⟩
  rcases C5DenseShortestOdd.classify G edges nonBip noFive with tri | seven
  · exact tri
  obtain ⟨r,E,part,shorter,_,total,proper,sizes⟩ := seven
  have budgets : C5SevenRimRoot.AllBudgets := by
    intro a lo hi A B hA hB massA massB enough
    have orders : a=3 ∨ a=4 ∨ a=5 := by omega
    rcases orders with rfl | rfl | rfl
    · exact C5SevenRimVerifiedProfiles.from3 A B hA hB massA massB enough
    · exact C5SevenRimVerifiedProfiles.from4 A B hA hB massA massB enough
    exact C5SevenRimVerifiedProfiles.from5 A B hA hB massA massB enough
  exact False.elim (C5SevenRimRoot.excludes budgets G r E shorter edges total part proper sizes noMatching)

set_option pp.fullNames true in
#check @recruit
#print axioms recruit

end Erdos556External.C5BoundedTriangle
