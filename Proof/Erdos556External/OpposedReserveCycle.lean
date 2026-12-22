module
import all Erdos556External.AttachedPathFamilies
import all Erdos556External.DefectEndpointCleaning

/-! Private #556, Christian Hissibini.
r85 opposite reserves, "Application aux deux séparations compatibles".
Distinguished witnesses and endpoint cleaning, longest actual paths,
exact truncations and actual returns are all constructed. Producing the
opposed reserves from graph separators is still a separate obligation.
-/
namespace Erdos556External.OpposedReserveCycle

open Erdos556 Erdos556Splices CommonNeighbourPools

theorem cycle_from_opposed_reserves {N m a b d : Nat}
    (aTwo : 2 ≤ a) (bTwo : 2 ≤ b) (aBound : a ≤ m) (bBound : b ≤ m)
    (A B WR WG : List (Fin N)) (aDistinct : A.Nodup) (bDistinct : B.Nodup)
    (redDistinct : WR.Nodup) (greenDistinct : WG.Nodup)
    (enoughRed : a ≤ WR.length) (enoughGreen : b ≤ WG.length)
    (apart : Disjoint A B)
    (colour : EdgeColouring N) (symmetric : ∀ x y,colour x y=colour y x) (red green : Fin 3)
    (paletteA : ∀ x ∈ A,∀ y ∈ A,x ≠ y → colour x y=red ∨ colour x y=green)
    (paletteB : ∀ x ∈ B,∀ y ∈ B,x ≠ y → colour x y=red ∨ colour x y=green)
    (outside : ∀ w ∈ WR++WG,∀ x ∈ A++B,w ≠ x)
    (redDegree : ∀ w ∈ WR,(A++B).length ≤ (neighbours (A++B) colour red w).length+d)
    (greenDegree : ∀ w ∈ WG,(A++B).length ≤ (neighbours (A++B) colour green w).length+d)
    (redCapacity : 2*m+1-a+2*d ≤ (A++B).length)
    (greenCapacity : 2*m+1-b+2*d ≤ (A++B).length)
    (surplus : 4*m+6*d+4 < (A++B).length+2*(a+b)) :
    MonochromaticCycle (2*m+1) colour := by
  let marked := (WR.take (min 3 a)).map (fun w => (w,red))++
    (WG.take (min 3 b)).map (fun w => (w,green))
  have markedFew : marked.length ≤ 6 := by
    simp only [marked,List.length_append,List.length_map,List.length_take]
    omega
  have markedDefects : ∀ wc ∈ marked,(A++B).length ≤ (neighbours (A++B) colour wc.2 wc.1).length+d := by
    intro wc hwc
    rcases List.mem_append.mp hwc with r | g
    · obtain ⟨w,hw,rfl⟩ := List.mem_map.mp r
      exact redDegree w (List.mem_of_mem_take hw)
    · obtain ⟨w,hw,rfl⟩ := List.mem_map.mp g
      exact greenDegree w (List.mem_of_mem_take hw)
  obtain ⟨U,V,uDistinct,vDistinct,uSubset,vSubset,cleanBudget,complete⟩ :=
    DefectEndpointCleaning.clean_two_sides A B aDistinct bDistinct apart colour marked d markedDefects
  have cleanLoss : A.length+B.length ≤ U.length+V.length+6*d := by
    have bound := Nat.mul_le_mul_right d markedFew
    omega
  obtain ⟨R1,G1,r1Simple,r1Subset,g1Simple,g1Subset,length1,_,_⟩ :=
    MaximalReservePaths.maximal_two_colour_paths U uDistinct colour symmetric red green
      (fun x hx y hy diff => paletteA x (uSubset hx) y (uSubset hy) diff)
  obtain ⟨R2,G2,r2Simple,r2Subset,g2Simple,g2Subset,length2,_,_⟩ :=
    MaximalReservePaths.maximal_two_colour_paths V vDistinct colour symmetric red green
      (fun x hx y hy diff => paletteB x (vSubset hx) y (vSubset hy) diff)
  have verticesDistinct : (A++B).Nodup := List.nodup_append.mpr ⟨aDistinct,bDistinct,apart⟩
  have closeColour (family : List (Fin N)) (k : Nat) (two : 2 ≤ k) (atMost : k ≤ m)
      (distinct : family.Nodup) (enough : k ≤ family.length) (familySubset : family ⊆ WR++WG)
      (c : Fin 3) (P Q : List (Fin N))
      (pSimple : Simple (fun x y => colour x y=c) P)
      (qSimple : Simple (fun x y => colour x y=c) Q) (pSubset : P ⊆ U) (qSubset : Q ⊆ V)
      (degree : ∀ w ∈ family,(A++B).length ≤ (neighbours (A++B) colour c w).length+d)
      (capacity : 2*m+1-k+2*d ≤ (A++B).length)
      (marks : ∀ w ∈ family.take (min 3 k),(w,c) ∈ marked)
      (longEnough : 2*m+1-2*k ≤ (P.length-1)+(Q.length-1)) :
      MonochromaticCycle (2*m+1) colour := by
    have pOriginal : P ⊆ A := List.Subset.trans pSubset uSubset
    have qOriginal : Q ⊆ B := List.Subset.trans qSubset vSubset
    have pathInside : P++Q ⊆ A++B := by
      intro x hx
      rcases List.mem_append.mp hx with p | q
      · exact List.mem_append_left _ (pOriginal p)
      · exact List.mem_append_right _ (qOriginal q)
    have pathClean : P++Q ⊆ U++V := by
      intro x hx
      rcases List.mem_append.mp hx with p | q
      · exact List.mem_append_left _ (pSubset p)
      · exact List.mem_append_right _ (qSubset q)
    exact AttachedPathFamilies.close_from_two_available_paths two atMost (by omega)
      (A++B) family P Q verticesDistinct distinct enough colour symmetric c pSimple qSimple
      (fun x hx y hy => apart x (pOriginal hx) y (qOriginal hy)) longEnough
      (fun w hw x hx => outside w (familySubset hw) x hx)
      (fun x hx w hw => (outside w (familySubset hw) x (pathInside hx)).symm) degree capacity
      (fun w hw x hx => complete (w,c) (marks w hw) x (pathClean hx))
  by_cases redEnough : 2*m+1-2*a ≤ (R1.length-1)+(R2.length-1)
  · apply closeColour WR a aTwo aBound redDistinct enoughRed
      (fun _ hw => List.mem_append_left _ hw) red R1 R2 r1Simple r2Simple r1Subset r2Subset
      redDegree redCapacity ?_ redEnough
    intro w hw
    exact List.mem_append_left _ (List.mem_map.mpr ⟨w,hw,rfl⟩)
  · have greenEnough : 2*m+1-2*b ≤ (G1.length-1)+(G2.length-1) := by
      simp only [List.length_append] at surplus
      omega
    apply closeColour WG b bTwo bBound greenDistinct enoughGreen
      (fun _ hw => List.mem_append_right _ hw) green G1 G2 g1Simple g2Simple g1Subset g2Subset
      greenDegree greenCapacity ?_ greenEnough
    intro w hw
    exact List.mem_append_right _ (List.mem_map.mpr ⟨w,hw,rfl⟩)


theorem six_defect_margins (m a b total : Nat) (lower : 10 ≤ m)
    (manyWitnesses : m-10 ≤ a+b) (manyAnchors : 2*m+60 < total) :
    (∀ k : Nat,2 ≤ k → 2*m+1-k+2*6 ≤ total) ∧
      4*m+6*6+4 < total+2*(a+b) := by
  constructor
  · intro k two
    omega
  · omega

#check cycle_from_opposed_reserves
#print axioms cycle_from_opposed_reserves
#check six_defect_margins
#print axioms six_defect_margins

end Erdos556External.OpposedReserveCycle
