module
import all C13ColourReductionAfterSmall
import all C13Order49ManyPentagons
import all C13Order49OneCutFrontier
import all C13Order49TwoPentagonLow

/-! Christian Hissibini, private. Apply the order-49 terminal bounds
to the actual shortest-pentagon alternative of the colour reduction. -/
namespace Erdos556External.C13ColourPentagonFrontier

open Erdos556 RamseyC12 C13ColourBlockFrontier
open C12ShortCircumference (relation)
open C13BipartiteBlock (StableCap)
open C12RostaFrame (Rim)
open C13ShortestOddRim (MissingShorterOdd)
open C13BipartiteDefects (side independent size_sum)
open C13TerminalChain (Chain origin)
open C13TerminalCutNumbers (Frame reachable)
open C13RimCutContacts (count)
set_option autoImplicit false

noncomputable local instance : Fintype (Option (Fin 2)) :=
  C13PentagonPartitionBudget.optionFintype

private abbrev NarrowRows : List Nat := [108,109,110,122,123,124,125,135]

structure Terminal {n : Nat} (G : Graph n) where
  frame : Frame
  fromOrigin : frame∈reachable 9 (origin n 5)
  countRims : 2≤frame.removed.length
  label : Fin frame.left ↪ Fin n
  chain : Chain G frame.left label frame.removed
  dense : frame.edges≤(G.induced label label.injective).edgeCount
  part : Fin frame.left→Bool
  c : Bool
  proper : ∀ x y,(relation (G.induced label label.injective)).Adj x y→part x≠part y
  sorted : (side part c).card≤(side part (!c)).card
  largest : (side part (!c)).card≤20
  few_of_pure : ∀ t, frame.removed=List.replicate t 5 → t≤6
  two_defects : frame.removed=[5,5] → 17≤380-(G.induced label label.injective).edgeCount
  one_cut_rows : frame.removed=[5,5] →
    ∀ P : Fin 2→Rim G 5,
      (∀ ⦃i j⦄,i≠j→Disjoint (Set.range (P i).vertices) (Set.range (P j).vertices)) →
      (∀ i,Disjoint (Set.range (P i).vertices) (Set.range label)) →
      (Finset.univ : Finset (Option (Fin 2))).biUnion (C13PentagonPartitionBudget.block P label)=Finset.univ →
      count (P 0) (P 1)=1 →
      380-(G.induced label label.injective).edgeCount∉NarrowRows

private theorem recover {n : Nat} (G : Graph n) (order : n=49) (r : Rim G 5)
    (short : MissingShorterOdd G 5) (avoid : ¬G.ContainsCycle 13) (dense : 392≤G.edgeCount)
    (two : (relation G).IsTwoConnected) (stable : StableCap (relation G) 20) :
    Nonempty (Terminal G) := by
  subst n
  obtain ⟨E,f,L,trail,outer,rest,seq,seen,many,edges,⟨part,proper⟩⟩ :=
    C13LatePentagonChain.recruit G r (by decide) (by decide) short dense stable avoid
  let F := L.trans E.label
  let J := G.induced F F.injective
  have chain : Chain G f.left F f.removed := seq.symm ▸ Chain.cut E (by decide) (by decide) short outer rest
  have cap (c : Bool) : (side part c).card≤20 := by
    have h := stable ((side part c).map F) (by
      intro x hx y hy edge
      obtain ⟨i,hi,rfl⟩ := Finset.mem_map.mp hx
      obtain ⟨j,hj,rfl⟩ := Finset.mem_map.mp hy
      exact independent (relation J) part proper c i hi j hj edge)
    simpa using h
  obtain ⟨c,sorted⟩ : ∃ c : Bool,(side part c).card≤(side part (!c)).card := by
    by_cases yes : (side part false).card≤(side part true).card
    · exact ⟨false,yes⟩
    exact ⟨true,by simpa only [Bool.not_true] using Nat.le_of_lt (Nat.lt_of_not_ge yes)⟩
  have shape (pair : f.removed=[5,5]) : (side part c).card=19 ∧ (side part (!c)).card=20 := by
    have C : Chain G f.left F [5,5] := pair ▸ chain
    have h := C13TerminalCharges.Chain.size C
    change 49=f.left+10 at h
    have both := size_sum part c
    have high := cap (!c)
    omega
  refine ⟨⟨f,seen,many,F,chain,edges,part,c,proper,sorted,cap (!c),?_,?_,?_⟩⟩
  · intro t pure
    by_contra! excessive
    exact C13Order49ManyPentagons.excludes G F (pure ▸ chain) excessive short avoid dense part c proper sorted
  · intro paired
    by_contra! sparse
    let C : Chain G f.left F [5,5] := paired ▸ chain
    obtain ⟨P,apart,clean,whole⟩ := C13PentagonPartitionBudget.realize (t:=2) C
    obtain ⟨left,right⟩ := shape paired
    exact C13Order49TwoPentagonLow.excludes_very_dense G F short avoid two part c proper left right P
      @apart clean whole (by omega)
  intro paired P apart clean cover only
  exact C13Order49OneCutFrontier.excludes G F (paired ▸ chain) short avoid part c proper
    (shape paired).1 (shape paired).2 dense P @apart clean cover only

theorem reduce (colour : Erdos556.EdgeColouring 49) (symm : ∀ x y,colour x y=colour y x)
    (avoid : ¬Erdos556.MonochromaticCycle 13 colour) :
    ∃ (c : Fin 3),
      let H := RamseyC9.colourGraph colour symm c
      ∃ D : C13PathBlockDecomposition.Blocks H,∃ B : RamseyC9.VertexSubset 49,
      B∈D.decomposition.blocks ∧ 38≤B.order ∧
      let G := booleanView (H.induced B.vertex)
      C13OddRimBudget.manuscriptFloor B.order≤G.edgeCount ∧
      (relation G).IsTwoConnected ∧ ¬G.ContainsCycle 13 ∧ StableCap (relation G) 20 ∧
      (Nonempty (Rim G 3) ∨ (B.order=49 ∧ Nonempty (Terminal G))) := by
  obtain ⟨c,D,B,member,large,floor,two,noCycle,stable,k,shape,⟨R⟩,short⟩ :=
    C13ColourReductionAfterSmall.reduce colour symm avoid
  refine ⟨c,D,B,member,large,floor,two,noCycle,stable,?_⟩
  rcases shape with triangle|⟨pentagon,order⟩
  · exact Or.inl ⟨triangle ▸ R⟩
  let G := booleanView ((RamseyC9.colourGraph colour symm c).induced B.vertex)
  have bound : C13OddRimBudget.manuscriptFloor B.order=392 := by rw [order];decide
  rw [bound] at floor
  exact Or.inr ⟨order,recover G order (pentagon ▸ R) (pentagon ▸ short) noCycle floor two stable⟩

#check reduce
#print axioms reduce
end Erdos556External.C13ColourPentagonFrontier
