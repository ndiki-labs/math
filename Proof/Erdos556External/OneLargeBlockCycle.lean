module
import all Erdos556External.ClassCliqueCleaning
import all Erdos556External.TwoCliqueCrossReturn
import all Erdos556External.TwoClassCounting

/-! Private #556, Christian Hissibini.
r85 opposed reserves, one large block. Actual complementary anchor
classes have six defects per witness. Matching returns produce opposite
cliques after bounded deletions. Their sizes follow from the actual side
and its clique ceiling. Two disjoint cross edges then close a real cycle.
For f=1, use a-1 witnesses and a three-edge path, as the source requires.
-/
namespace Erdos556External.OneLargeBlockCycle

open Erdos556 Erdos556Splices CommonNeighbourPools

theorem cycle_from_complementary_classes {N m a ceiling : Nat} (large : 100 ≤ m)
    (manyWitnesses : m-7 ≤ a) (atMost : a ≤ m)
    (vertices side X Y family : List (Fin N)) (verticesDistinct : vertices.Nodup)
    (sideDistinct : side.Nodup) (familyDistinct : family.Nodup) (familySize : family.length=a)
    (sideSubset : side ⊆ vertices) (partition : (X++Y).Perm vertices)
    (sideSize : ceiling+118 ≤ side.length)
    (xSize : 2*m+60 < X.length) (ySize : 2*m+60 < Y.length)
    (colour : EdgeColouring N) (symmetric : ∀ x y,colour x y=colour y x) (red green : Fin 3)
    (outside : ∀ w ∈ family,∀ x ∈ vertices,w ≠ x)
    (palette : ∀ x ∈ side,∀ y ∈ side,x ≠ y → colour x y=red ∨ colour x y=green)
    (cliqueBound : ∀ (xs : List (Fin N)) c,c=red ∨ c=green → xs.Nodup → xs ⊆ side →
      (∀ x ∈ xs,∀ y ∈ xs,x ≠ y → colour x y=c) → xs.length < ceiling)
    (redDegree : ∀ w ∈ family,X.length ≤ (neighbours X colour red w).length+6)
    (greenDegree : ∀ w ∈ family,Y.length ≤ (neighbours Y colour green w).length+6) :
    MonochromaticCycle (2*m+1) colour := by
  classical
  by_cases cycle : MonochromaticCycle (2*m+1) colour
  · exact cycle
  let f := 2*m+1-2*a
  have arithmetic : 1 ≤ f ∧ f ≤ 15 ∧ 2*a+f=2*m+1 ∧ f+1 ≤ a/2 := by dsimp [f]; omega
  have allDistinct := partition.symm.nodup verticesDistinct
  have lists := List.nodup_append.mp allDistinct
  have xSubset : X ⊆ vertices := fun _ hx => partition.mem_iff.mp (List.mem_append_left _ hx)
  have ySubset : Y ⊆ vertices := fun _ hy => partition.mem_iff.mp (List.mem_append_right _ hy)
  obtain ⟨PX,pd,ps,pBudget,pCodegree,pClique⟩ :=
    ClassCliqueCleaning.clean_class arithmetic.1 arithmetic.2.2.1 arithmetic.2.2.2 X side family
      lists.1 familyDistinct familySize colour symmetric red green
      (fun w hw x hx => outside w hw x (xSubset hx)) palette redDegree (by omega) cycle
  obtain ⟨QY,qd,qs,qBudget,qCodegree,qClique⟩ :=
    ClassCliqueCleaning.clean_class arithmetic.1 arithmetic.2.2.1 arithmetic.2.2.2 Y side family
      lists.2.1 familyDistinct familySize colour symmetric green red
      (fun w hw y hy => outside w hw y (ySubset hy))
      (fun x hx y hy different => (palette x hx y hy different).symm) greenDegree (by omega) cycle
  let P := PX.filter (fun x => decide (x ∈ side))
  let Q := QY.filter (fun x => decide (x ∈ side))
  have pInfo : ∀ x,x ∈ P ↔ x ∈ PX ∧ x ∈ side := by intro x; simp [P]
  have qInfo : ∀ x,x ∈ Q ↔ x ∈ QY ∧ x ∈ side := by intro x; simp [Q]
  have pInX : P ⊆ X := fun _ hx => ps ((pInfo _).mp hx).1
  have qInY : Q ⊆ Y := fun _ hx => qs ((qInfo _).mp hx).1
  have pInSide : P ⊆ side := fun _ hx => ((pInfo _).mp hx).2
  have qInSide : Q ⊆ side := fun _ hx => ((qInfo _).mp hx).2
  have pDistinct : P.Nodup := pd.filter _
  have qDistinct : Q.Nodup := qd.filter _
  have pGreen : ∀ x ∈ P,∀ y ∈ P,x ≠ y → colour x y=green := by
    intro x hx y hy different
    exact pClique x ((pInfo _).mp hx).1 y ((pInfo _).mp hy).1 (pInSide hx) (pInSide hy) different
  have qRed : ∀ x ∈ Q,∀ y ∈ Q,x ≠ y → colour x y=red := by
    intro x hx y hy different
    exact qClique x ((qInfo _).mp hx).1 y ((qInfo _).mp hy).1 (qInSide hx) (qInSide hy) different
  have pSmall := cliqueBound P green (Or.inr rfl) pDistinct pInSide pGreen
  have qSmall := cliqueBound Q red (Or.inl rfl) qDistinct qInSide qRed
  have sideBudget := TwoClassCounting.remaining_side_size vertices side X Y PX QY 52
    verticesDistinct sideDistinct sideSubset partition pd qd ps qs (by omega) (by omega)
  change side.length ≤ P.length+Q.length+2*52 at sideBudget
  have pMany : 14 ≤ P.length := by omega
  have qMany : 14 ≤ Q.length := by omega
  have apart : Disjoint P Q := fun x hx y hy => lists.2.2 x (pInX hx) y (qInY hy)
  obtain ⟨x,hx,z,hz,y,hy,t,ht,xz,yt,edges⟩ :=
    TwoClassCounting.two_disjoint_same_colour P Q pDistinct qDistinct (by omega) (by omega)
      colour red green (fun x hx y hy => palette x (pInSide hx) y (qInSide hy) (apart x hx y hy))
  let D := if f=1 then 3 else f
  let k := if f=1 then a-1 else a
  have returnArithmetic : 3 ≤ D ∧ D ≤ 15 ∧ 2 ≤ k ∧ k ≤ m ∧ k ≤ a ∧ D+2*k=2*m+1 := by
    by_cases one : f=1
    · dsimp [D,k]
      simp only [one,ite_true]
      omega
    · dsimp [D,k]
      simp only [one,ite_false]
      omega
  have pEndpointDegree : ∀ w ∈ P,2 ≤ (neighbours family colour red w).length := by
    intro w hw
    have common := pCodegree w ((pInfo _).mp hw).1 w ((pInfo _).mp hw).1
    have half : 2 ≤ a/2 := by omega
    simpa only [CommonNeighbourPools.common,neighbours,Bool.and_self] using Nat.le_trans half common
  have qEndpointDegree : ∀ w ∈ Q,2 ≤ (neighbours family colour green w).length := by
    intro w hw
    have common := qCodegree w ((qInfo _).mp hw).1 w ((qInfo _).mp hw).1
    have half : 2 ≤ a/2 := by omega
    simpa only [CommonNeighbourPools.common,neighbours,Bool.and_self] using Nat.le_trans half common
  rcases edges with redEdges | greenEdges
  · exact TwoCliqueCrossReturn.cycle_from_cross_edges returnArithmetic.1 returnArithmetic.2.2.1
      returnArithmetic.2.2.2.1 returnArithmetic.2.2.2.2.2 X Q family lists.1 qDistinct familyDistinct
      (by omega) (by omega) (fun u hu v hv => lists.2.2 u hu v (qInY hv)) colour symmetric red qRed
      (by intro w hw u hu; rcases List.mem_append.mp hu with inX | inQ
          · exact outside w hw u (xSubset inX)
          · exact outside w hw u (ySubset (qInY inQ))) redDegree (by omega)
      x z y t (pInX hx) (pInX hz) hy ht xz yt redEdges.1 redEdges.2
      (pEndpointDegree x hx) (pEndpointDegree z hz)
  · exact TwoCliqueCrossReturn.cycle_from_cross_edges returnArithmetic.1 returnArithmetic.2.2.1
      returnArithmetic.2.2.2.1 returnArithmetic.2.2.2.2.2 Y P family lists.2.1 pDistinct familyDistinct
      (by omega) (by omega) (fun u hu v hv => (lists.2.2 v (pInX hv) u hu).symm)
      colour symmetric green pGreen
      (by intro w hw u hu; rcases List.mem_append.mp hu with inY | inP
          · exact outside w hw u (ySubset inY)
          · exact outside w hw u (xSubset (pInX inP))) greenDegree (by omega)
      y t x z (qInY hy) (qInY ht) hx hz yt xz
      ((symmetric y x).trans greenEdges.1) ((symmetric t z).trans greenEdges.2)
      (qEndpointDegree y hy) (qEndpointDegree t ht)

#check cycle_from_complementary_classes
#print axioms cycle_from_complementary_classes

end Erdos556External.OneLargeBlockCycle
