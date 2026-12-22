module
import all Erdos556External.MaximalReservePaths
import all Erdos556External.BoundedDefectReturn
import all Erdos556External.TwoPathReserveReturn

/-! Private #556, Christian Hissibini.
Opposed reserves: two actual paths with sufficiently large total length
are truncated to the exact deficit. Zero contributions are omitted. The
first min(3,k) actual witnesses provide all required endpoint attachments.
This supplies the paths to the previously verified return consumers.
-/
namespace Erdos556External.AttachedPathFamilies

open Erdos556 Erdos556Splices CommonNeighbourPools

theorem endpoints {V : Type u} (P : List V) (positive : 0 < P.length) :
    ∃ a b,a ∈ P ∧ b ∈ P ∧ P.head?=some a ∧ P.getLast?=some b := by
  refine ⟨P[0],P[P.length-1],List.getElem_mem _,List.getElem_mem _,?_,?_⟩
  · rw [List.head?_eq_getElem?,List.getElem?_eq_getElem positive]
  · rw [List.getLast?_eq_getElem?,List.getElem?_eq_getElem (by omega)]

theorem close_from_two_available_paths {N D k m d : Nat} (two : 2 ≤ k) (atMost : k ≤ m)
    (exactLength : D+2*k=2*m+1)
    (vertices family P Q : List (Fin N)) (verticesDistinct : vertices.Nodup)
    (familyDistinct : family.Nodup) (enoughFamily : k ≤ family.length)
    (colour : EdgeColouring N) (symmetric : ∀ x y,colour x y=colour y x) (c : Fin 3)
    (pSimple : Simple (fun x y => colour x y=c) P)
    (qSimple : Simple (fun x y => colour x y=c) Q) (apart : Disjoint P Q)
    (longEnough : D ≤ (P.length-1)+(Q.length-1))
    (outside : ∀ w ∈ family,∀ x ∈ vertices,w ≠ x)
    (pathFamilyFresh : ∀ x ∈ P++Q,∀ w ∈ family,x ≠ w)
    (degree : ∀ w ∈ family,vertices.length ≤ (neighbours vertices colour c w).length+d)
    (capacity : 2*m+1-k+2*d ≤ vertices.length)
    (completeMarks : ∀ w ∈ family.take (min 3 k),∀ x ∈ P++Q,colour w x=c) :
    MonochromaticCycle (2*m+1) colour := by
  have dPositive : 0 < D := by omega
  let marks := family.take (min 3 k)
  have marksLength : marks.length=min 3 k := by
    simp only [marks,List.length_take]
    exact Nat.min_eq_left (by omega)
  have marksDistinct : marks.Nodup := familyDistinct.take
  let u : Fin N := marks[0]'(by omega)
  let v : Fin N := marks[1]'(by omega)
  have uMark : u ∈ marks := List.getElem_mem _
  have vMark : v ∈ marks := List.getElem_mem _
  have uIn : u ∈ family := List.mem_of_mem_take uMark
  have vIn : v ∈ family := List.mem_of_mem_take vMark
  have uv : u ≠ v := by
    intro equal
    have indices := marksDistinct.eq_of_getElem_eq (by omega) (by omega) equal
    omega
  let x := min D (P.length-1)
  let y := D-x
  have xWithin : x ≤ P.length-1 := Nat.min_le_right _ _
  have yWithin : y ≤ Q.length-1 := by dsimp [y,x]; omega
  have split : x+y=D := by dsimp [x,y]; omega
  obtain ⟨P1,p1Simple,pSub,pLength,pSize⟩ := MaximalReservePaths.exact_truncation
    (fun a b => colour a b=c) P pSimple x xWithin
  obtain ⟨Q1,q1Simple,qSub,qLength,qSize⟩ := MaximalReservePaths.exact_truncation
    (fun a b => colour a b=c) Q qSimple y yWithin
  have pInside : P1 ⊆ P++Q := fun _ hx => List.mem_append_left _ (pSub.subset hx)
  have qInside : Q1 ⊆ P++Q := fun _ hx => List.mem_append_right _ (qSub.subset hx)
  have closeOne (R : List (Fin N)) (simple : Simple (fun a b => colour a b=c) R)
      (subset : R ⊆ P++Q) (length : R.length-1=D) : MonochromaticCycle (2*m+1) colour := by
    have size : R.length=D+1 := by omega
    let inside := IndexedPaths.ofList R simple size
    have insideMember : ∀ i,inside.vertex i ∈ P++Q := fun _ => subset (List.getElem_mem _)
    exact BoundedDefectReturn.close_single_path two atMost exactLength vertices family
      verticesDistinct familyDistinct enoughFamily colour symmetric c inside outside
      (fun i w hw => pathFamilyFresh _ (insideMember i) w hw) degree capacity u v uIn vIn uv
      ((symmetric _ u).trans (completeMarks u uMark _ (insideMember _)))
      (completeMarks v vMark _ (insideMember _))
  by_cases xZero : x=0
  · exact closeOne Q1 q1Simple qInside (by omega)
  · by_cases yZero : y=0
    · exact closeOne P1 p1Simple pInside (by omega)
    · have pPositive : 0 < P1.length := by have size := pSize (by omega); omega
      have qPositive : 0 < Q1.length := by have size := qSize (by omega); omega
      obtain ⟨p0,p1,p0In,p1In,pFirst,pLast⟩ := endpoints P1 pPositive
      obtain ⟨q0,q1,q0In,q1In,qFirst,qLast⟩ := endpoints Q1 qPositive
      have disjoint : Disjoint P1 Q1 := fun a ha b hb => apart a (pSub.subset ha) b (qSub.subset hb)
      have bothInside : P1++Q1 ⊆ P++Q := by
        intro a ha
        exact (List.mem_append.mp ha).elim (pInside (a := a)) (qInside (a := a))
      have pathLength : (P1.length-1)+(Q1.length-1)=D := by omega
      by_cases kTwo : k=2
      · exact TwoPathReserveReturn.close_two_paths_two (by omega) P1 Q1 colour c
          p1Simple q1Simple disjoint p0 p1 q0 q1 u v pFirst pLast qFirst qLast pathLength
          (fun a ha => ⟨pathFamilyFresh a (bothInside ha) u uIn,pathFamilyFresh a (bothInside ha) v vIn⟩) uv
          ((symmetric p1 u).trans (completeMarks u uMark p1 (pInside p1In)))
          (completeMarks u uMark q0 (qInside q0In))
          ((symmetric q1 v).trans (completeMarks v vMark q1 (qInside q1In)))
          (completeMarks v vMark p0 (pInside p0In))
      · have three : 3 ≤ k := by omega
        let bridge : Fin N := marks[2]'(by omega)
        have bridgeMark : bridge ∈ marks := List.getElem_mem _
        have bridgeIn : bridge ∈ family := List.mem_of_mem_take bridgeMark
        have bridgeU : bridge ≠ u := by
          intro equal
          have indices := marksDistinct.eq_of_getElem_eq (by omega) (by omega) equal
          omega
        have bridgeV : bridge ≠ v := by
          intro equal
          have indices := marksDistinct.eq_of_getElem_eq (by omega) (by omega) equal
          omega
        exact TwoPathReserveReturn.close_two_paths_many three atMost exactLength vertices family
          P1 Q1 verticesDistinct familyDistinct enoughFamily colour symmetric c p1Simple q1Simple disjoint
          p0 p1 q0 q1 bridge u v pFirst pLast qFirst qLast pathLength outside
          (fun a ha w hw => pathFamilyFresh a (bothInside ha) w hw) degree capacity
          bridgeIn uIn vIn bridgeU bridgeV uv
          ((symmetric p1 bridge).trans (completeMarks bridge bridgeMark p1 (pInside p1In)))
          (completeMarks bridge bridgeMark q0 (qInside q0In))
          ((symmetric q1 u).trans (completeMarks u uMark q1 (qInside q1In)))
          (completeMarks v vMark p0 (pInside p0In))

#check endpoints
#print axioms endpoints
#check close_from_two_available_paths
#print axioms close_from_two_available_paths

end Erdos556External.AttachedPathFamilies
