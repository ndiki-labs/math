module
import all C13ColourTenCliqueFrontier
import all C13CliqueTenForestBudget

/-! Christian Hissibini, private. On the actual dense block, the forest
count closes the case of a ten-clique with no long exterior return. -/
namespace Erdos556External.C13ColourAfterTenClique

open RamseyC12 C13CliqueRestrictedEar C13CliqueTenForest C13CliqueTenRowLedger
open C13CliqueTenLongPartition (cliqueSet exteriorSet size_clique size_exterior)
open C13ColourBlockFrontier C13ColourPentagonFrontier
open C12ShortCircumference (relation)
open C13BipartiteBlock (StableCap)
open C12RostaFrame (Rim)
set_option autoImplicit false
set_option maxRecDepth 16384

private theorem floor_gap : ∀ b : Fin 50,38≤b.val →
    45+5*(b.val-10)+85<C13OddRimBudget.manuscriptFloor b.val := by decide +kernel

private theorem excludes {n : Nat} (G : Graph n) (f : Fin 10 ↪ Fin n)
    (clique : ∀ i j,i≠j→G.adj (f i) (f j)=true) (noEleven : ForbidsEleven G)
    (lo : 38≤n) (hi : n≤49) (dense : C13OddRimBudget.manuscriptFloor n≤G.edgeCount)
    (two : (relation G).IsTwoConnected) (stable : StableCap (relation G) 20)
    (avoid : ¬G.ContainsCycle 13) (noLong : ¬∃ k,2≤k ∧ Nonempty (Route G f k)) : False := by
  classical
  let K := cliqueSet f
  let R := exteriorSet f
  have forest := acyclic G f two noLong
  have charge := C13CliqueTenForestBudget.paid forest stable clique noEleven avoid noLong
  have kCap := edge_of_small_part G K (by change (cliqueSet f).card≤10;rw [size_clique])
  have kApart : Disjoint K R := Finset.disjoint_left.mpr (fun {_} inside outside=>Finset.mem_compl.mp outside inside)
  have cover : ((K∪R)∪∅)∪∅=Finset.univ := by simp [R,exteriorSet,K]
  have edgeEq := quad G K R ∅ ∅ kApart (by simp) (by simp) (by simp) (by simp) (by simp) cover
  have zero : G.edgeCountIn ((∅ : Finset (Fin n)).toList)=0 := by
    simp [Graph.edgeCountIn]
  simp only [zero,C13PartitionEdgeLedger.directed,Finset.sum_empty,Finset.sum_const,Nat.nsmul_eq_mul,
    Nat.mul_zero,Nat.add_zero] at edgeEq
  change G.edgeCount=G.edgeCountIn K.toList+G.edgeCountIn R.toList+C13PartitionEdgeLedger.directed G R K at edgeEq
  have rSize : R.card=n-10 := size_exterior
  have gap := floor_gap ⟨n,by omega⟩ lo
  change G.edgeCountIn R.toList+C13PartitionEdgeLedger.directed G R K≤5*R.card+85 at charge
  change 45+5*(n-10)+85<C13OddRimBudget.manuscriptFloor n at gap
  omega

theorem reduce (colour : Erdos556.EdgeColouring 49) (symm : ∀ x y,colour x y=colour y x)
    (avoid : ¬Erdos556.MonochromaticCycle 13 colour) :
    ∃ (c : Fin 3),
      let H := RamseyC9.colourGraph colour symm c
      ∃ D : C13PathBlockDecomposition.Blocks H,∃ B : RamseyC9.VertexSubset 49,
      B∈D.decomposition.blocks ∧ 38≤B.order ∧
      let G := booleanView (H.induced B.vertex)
      C13OddRimBudget.manuscriptFloor B.order≤G.edgeCount ∧
      (relation G).IsTwoConnected ∧ ¬G.ContainsCycle 13 ∧ StableCap (relation G) 20 ∧
      (¬∃ f : Fin 10 ↪ Fin B.order,∀ i j,i≠j→G.adj (f i) (f j)=true) ∧
      (Nonempty (Rim G 3) ∨ (B.order=49 ∧ Nonempty (Terminal G))) := by
  obtain ⟨c,D,B,member,lo,floor,two,noCycle,stable,noEleven,closed,shape⟩ :=
    C13ColourTenCliqueFrontier.reduce colour symm avoid
  refine ⟨c,D,B,member,lo,floor,two,noCycle,stable,?_,shape⟩
  rintro ⟨f,clique⟩
  exact excludes _ f clique noEleven lo B.order_le floor two stable noCycle (closed f clique)

#check reduce
#print axioms reduce
end Erdos556External.C13ColourAfterTenClique
