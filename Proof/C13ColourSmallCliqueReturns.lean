module
import all C13ColourAfterSixClique
import all C13SmallCliqueLongReturns

/-! Christian Hissibini, private. A maximal clique in the real
triangular block of order at least 38 has a shortest long exterior return. -/
namespace Erdos556External.C13ColourSmallCliqueReturns

open RamseyC12 C12RostaFrame C13CliqueRestrictedEar C13ColourBlockFrontier
open C13SmallCliqueMarkedBlocks (clique threshold)
open C13BipartiteBlock (StableCap)
open C13ColourPentagonFrontier (Terminal)
open C12ShortCircumference (relation)
open RamseyC9 (cycleStep)
set_option autoImplicit false

structure Triangular {n : Nat} (G : Graph n) where
  a : Fin 3
  vertices : Fin (clique a) ↪ Fin n
  complete : ∀ i j,i≠j→G.adj (vertices i) (vertices j)=true
  maximal : ¬∃ q : Fin (clique a+1) ↪ Fin n,∀ i j,i≠j→G.adj (q i) (q j)=true
  route : Shortest G vertices (threshold a)
  long : 11≤route.length

private theorem apply_ear {n : Nat} (G : Graph n) (lo : 38≤n) (hi : n≤49)
    (floor : C13OddRimBudget.manuscriptFloor n≤G.edgeCount)
    (two : (relation G).IsTwoConnected) (avoid : ¬G.ContainsCycle 13)
    (noSix : ¬∃ q : Fin 6 ↪ Fin n,∀ i j,i≠j→G.adj (q i) (q j)=true)
    (tri : Rim G 3) : Nonempty (Triangular G) := by
  have noSeven : ¬∃ q : Fin 7 ↪ Fin n,∀ i j,i≠j→G.adj (q i) (q j)=true := by
    rintro ⟨q,h⟩
    let cast : Fin 6 ↪ Fin 7 := ⟨Fin.castSucc,Fin.castSucc_injective _⟩
    exact noSix ⟨cast.trans q,fun i j ne=>h (cast i) (cast j) (fun eq=>ne (cast.injective eq))⟩
  have deliver (a : Fin 3) (f : Fin (clique a) ↪ Fin n) (edges : ∀ i j,i≠j→G.adj (f i) (f j)=true)
      (maximal : ¬∃ q : Fin (clique a+1) ↪ Fin n,∀ i j,i≠j→G.adj (q i) (q j)=true) :
      Nonempty (Triangular G) := by
    obtain ⟨M,long⟩ := C13SmallCliqueLongReturns.recruit G lo hi floor two avoid a f edges maximal noSeven
    exact ⟨⟨a,f,edges,maximal,M,long⟩⟩
  by_cases five : ∃ q : Fin 5 ↪ Fin n,∀ i j,i≠j→G.adj (q i) (q j)=true
  · obtain ⟨q,h⟩ := five
    exact deliver 2 q h noSix
  by_cases four : ∃ q : Fin 4 ↪ Fin n,∀ i j,i≠j→G.adj (q i) (q j)=true
  · obtain ⟨q,h⟩ := four
    exact deliver 1 q h five
  have complete (i j : Fin 3) (ne : i≠j) : G.adj (tri.vertices i) (tri.vertices j)=true := by
    have geometry : ∀ i j : Fin 3,i≠j→cycleStep i 1=j ∨ cycleStep j 1=i := by decide +kernel
    rcases geometry i j ne with step|step
    · exact tri.follows i j (congrArg Fin.val step.symm)
    exact (G.symm _ _).trans (tri.follows j i (congrArg Fin.val step.symm))
  exact deliver 0 tri.vertices complete four

theorem reduce (colour : Erdos556.EdgeColouring 49) (symm : ∀ x y,colour x y=colour y x)
    (avoid : ¬Erdos556.MonochromaticCycle 13 colour) : ∃ (c : Fin 3),
      let H := RamseyC9.colourGraph colour symm c
      ∃ D : C13PathBlockDecomposition.Blocks H,∃ B : RamseyC9.VertexSubset 49,
      B∈D.decomposition.blocks ∧ 38≤B.order ∧
      let G := booleanView (H.induced B.vertex)
      C13OddRimBudget.manuscriptFloor B.order≤G.edgeCount ∧
      (relation G).IsTwoConnected ∧ ¬G.ContainsCycle 13 ∧ StableCap (relation G) 20 ∧
      (¬∃ f : Fin 6 ↪ Fin B.order,∀ i j,i≠j→G.adj (f i) (f j)=true) ∧
      (Nonempty (Triangular G) ∨ (B.order=49 ∧ Nonempty (Terminal G))) := by
  obtain ⟨c,D,B,member,lower,floor,two,noCycle,stable,noSix,shape⟩ :=
    C13ColourAfterSixClique.reduce colour symm avoid
  refine ⟨c,D,B,member,lower,floor,two,noCycle,stable,noSix,?_⟩
  rcases shape with triangle|pentagons
  · obtain ⟨triangle⟩ := triangle
    exact Or.inl (apply_ear _ lower (by have := Fintype.card_le_of_injective B.vertex B.injective;simpa using this)
      floor two noCycle noSix triangle)
  exact Or.inr pentagons

#print axioms reduce
end Erdos556External.C13ColourSmallCliqueReturns

