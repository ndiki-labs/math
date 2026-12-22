module
import all Erdos556External.UniformReturnBudget

/-! Private #556, Christian Hissibini.
r85 opposite-reserve return for two disjoint paths. Three distinguished
witnesses suffice when k>=3; with k=2 there are no additional anchors.
The paths and their endpoint attachments are real inputs. There is no
assumption on an edge between the two paths or between the cleaned sides.
-/
namespace Erdos556External.TwoPathReserveReturn

open Erdos556 Erdos556Splices CommonNeighbourPools DistinctRepresentatives

theorem join_through_vertex {V : Type u} (edge : V → V → Prop)
    (P Q : List V) (p0 p1 q0 q1 bridge : V)
    (pSimple : Simple edge P) (qSimple : Simple edge Q) (apart : Disjoint P Q)
    (fresh : ∀ x ∈ P++Q,x ≠ bridge)
    (pFirst : P.head?=some p0) (pLast : P.getLast?=some p1)
    (qFirst : Q.head?=some q0) (qLast : Q.getLast?=some q1)
    (one : edge p1 bridge) (two : edge bridge q0) :
    Simple edge (P++[bridge]++Q) ∧
      (P++[bridge]++Q).head?=some p0 ∧ (P++[bridge]++Q).getLast?=some q1 := by
  have pOutsideBridge : Disjoint P [bridge] := by
    intro x hx y hy
    have equal : y=bridge := by simpa using hy
    subst y
    exact fresh x (List.mem_append_left _ hx)
  have middle := joinSimple pSimple (show Simple edge [bridge] from ⟨by simp,.single bridge⟩)
    pLast rfl one pOutsideBridge
  have lastMiddle : (P++[bridge]).getLast?=some bridge := List.getLast?_concat
  have outside : Disjoint (P++[bridge]) Q := by
    intro x hx y hy
    rcases List.mem_append.mp hx with hp | hb
    · exact apart x hp y hy
    · have eq : x=bridge := by simpa using hb
      subst x
      exact (fresh y (List.mem_append_right _ hy)).symm
  refine ⟨joinSimple middle qSimple lastMiddle qFirst two outside,?_,?_⟩
  · simp [List.head?_append,pFirst]
  · obtain ⟨tail,rfl⟩ := List.head?_eq_some_iff.mp qFirst
    simpa [List.getLast?_append] using qLast

theorem mem_joined {V : Type u} (P Q : List V) (bridge x : V)
    (member : x ∈ P++[bridge]++Q) : x ∈ P++Q ∨ x=bridge := by
  rcases List.mem_append.mp member with before | after
  · rcases List.mem_append.mp before with p | b
    · exact Or.inl (List.mem_append_left _ p)
    · exact Or.inr (by simpa using b)
  · exact Or.inl (List.mem_append_right _ after)

theorem close_two_paths_many {N D k m d : Nat} (three : 3 ≤ k) (atMost : k ≤ m)
    (exactLength : D+2*k=2*m+1)
    (vertices family P Q : List (Fin N)) (verticesDistinct : vertices.Nodup)
    (familyDistinct : family.Nodup) (enoughFamily : k ≤ family.length)
    (colour : EdgeColouring N) (symmetric : ∀ x y,colour x y=colour y x) (c : Fin 3)
    (pSimple : Simple (fun u v => colour u v=c) P)
    (qSimple : Simple (fun u v => colour u v=c) Q) (apart : Disjoint P Q)
    (p0 p1 q0 q1 bridge u v : Fin N)
    (pFirst : P.head?=some p0) (pLast : P.getLast?=some p1)
    (qFirst : Q.head?=some q0) (qLast : Q.getLast?=some q1)
    (pathLength : (P.length-1)+(Q.length-1)=D)
    (outside : ∀ w ∈ family,∀ x ∈ vertices,w ≠ x)
    (pathFamilyFresh : ∀ x ∈ P++Q,∀ w ∈ family,x ≠ w)
    (degree : ∀ w ∈ family,vertices.length ≤ (neighbours vertices colour c w).length+d)
    (capacity : 2*m+1-k+2*d ≤ vertices.length)
    (bridgeIn : bridge ∈ family) (uIn : u ∈ family) (vIn : v ∈ family)
    (bridgeU : bridge ≠ u) (bridgeV : bridge ≠ v) (uv : u ≠ v)
    (attachBridgeIn : colour p1 bridge=c) (attachBridgeOut : colour bridge q0=c)
    (attachExit : colour q1 u=c) (attachEnter : colour v p0=c) :
    MonochromaticCycle (2*m+1) colour := by
  have pPositive : 0 < P.length := by
    obtain ⟨tail,eq⟩ := List.head?_eq_some_iff.mp pFirst
    simp [eq]
  have qPositive : 0 < Q.length := by
    obtain ⟨tail,eq⟩ := List.head?_eq_some_iff.mp qFirst
    simp [eq]
  obtain ⟨joinedSimple,joinedFirst,joinedLast⟩ := join_through_vertex
    (fun x y => colour x y=c) P Q p0 p1 q0 q1 bridge pSimple qSimple apart
    (fun x hx => pathFamilyFresh x hx bridge bridgeIn) pFirst pLast qFirst qLast
    attachBridgeIn attachBridgeOut
  let joined := P++[bridge]++Q
  have size : joined.length=D+3 := by simp only [joined,List.length_append,List.length_cons,List.length_nil]; omega
  let inside := IndexedPaths.ofList joined joinedSimple size
  let remaining := available family [bridge]
  have remainingDistinct : remaining.Nodup := familyDistinct.filter _
  have remainingMember : ∀ w,w ∈ remaining ↔ w ∈ family ∧ w ≠ bridge := by
    intro w
    simp [remaining,mem_available]
  have enoughRemaining : k-1 ≤ remaining.length := by
    have budget := available_budget family [bridge] familyDistinct
    change family.length ≤ remaining.length+[bridge].length at budget
    simp only [List.length_cons,List.length_nil] at budget
    omega
  have insideMember : ∀ i,inside.vertex i ∈ joined := fun _ => List.getElem_mem _
  have witnessFresh : ∀ i,∀ w ∈ remaining,inside.vertex i ≠ w := by
    intro i w hw
    have info := (remainingMember w).mp hw
    rcases mem_joined P Q bridge _ (insideMember i) with path | atBridge
    · exact pathFamilyFresh _ path w info.1
    · intro equal
      exact info.2 (equal.symm.trans atBridge)
  have supportCover : ∀ i,inside.vertex i ∈ vertices → inside.vertex i ∈ P++Q := by
    intro i hi
    rcases mem_joined P Q bridge _ (insideMember i) with path | atBridge
    · exact path
    · exact False.elim (outside bridge bridgeIn _ hi atBridge.symm)
  have budget : (P++Q).length+(k-1-1)+2*d ≤ vertices.length := by
    rw [List.length_append]
    omega
  have first : inside.vertex ⟨0,by omega⟩=p0 :=
    IndexedPaths.ofList_first joined joinedSimple size (by omega) p0 joinedFirst
  have last : inside.vertex ⟨D+2,by omega⟩=q1 := by
    have eq := IndexedPaths.ofList_last joined joinedSimple size (by omega) q1 joinedLast
    simpa only [show D+3-1=D+2 by omega] using eq
  exact UniformReturnBudget.close_from_budget (D := D+2) (k := k-1) (by omega) (by omega)
    vertices remaining (P++Q) verticesDistinct remainingDistinct enoughRemaining colour symmetric c inside
    (fun w hw x hx => outside w ((remainingMember w).mp hw).1 x hx)
    witnessFresh (fun w hw => degree w ((remainingMember w).mp hw).1) budget supportCover
    u v ((remainingMember u).mpr ⟨uIn,bridgeU.symm⟩) ((remainingMember v).mpr ⟨vIn,bridgeV.symm⟩) uv
    (by rw [last]; exact attachExit) (by rw [first]; exact attachEnter)


theorem close_two_paths_two {N D m : Nat} (exactLength : D+4=2*m+1)
    (P Q : List (Fin N)) (colour : EdgeColouring N) (c : Fin 3)
    (pSimple : Simple (fun x y => colour x y=c) P)
    (qSimple : Simple (fun x y => colour x y=c) Q) (apart : Disjoint P Q)
    (p0 p1 q0 q1 u v : Fin N)
    (pFirst : P.head?=some p0) (pLast : P.getLast?=some p1)
    (qFirst : Q.head?=some q0) (qLast : Q.getLast?=some q1)
    (pathLength : (P.length-1)+(Q.length-1)=D)
    (fresh : ∀ x ∈ P++Q,x ≠ u ∧ x ≠ v) (different : u ≠ v)
    (firstAttach : colour p1 u=c) (secondAttach : colour u q0=c)
    (thirdAttach : colour q1 v=c) (fourthAttach : colour v p0=c) :
    MonochromaticCycle (2*m+1) colour := by
  have pPositive : 0 < P.length := by
    obtain ⟨tail,eq⟩ := List.head?_eq_some_iff.mp pFirst
    simp [eq]
  have qPositive : 0 < Q.length := by
    obtain ⟨tail,eq⟩ := List.head?_eq_some_iff.mp qFirst
    simp [eq]
  obtain ⟨joinedSimple,joinedFirst,joinedLast⟩ := join_through_vertex
    (fun x y => colour x y=c) P Q p0 p1 q0 q1 u pSimple qSimple apart
    (fun x hx => (fresh x hx).1) pFirst pLast qFirst qLast firstAttach secondAttach
  let joined := P++[u]++Q
  have disjointLast : Disjoint joined [v] := by
    intro x hx y hy
    have equal : y=v := by simpa using hy
    subst y
    rcases mem_joined P Q u x hx with path | atU
    · exact (fresh x path).2
    · exact fun eq => different (atU.symm.trans eq)
  have wholeSimple : Simple (fun x y => colour x y=c) (joined++[v]) :=
    joinSimple joinedSimple ⟨by simp,.single v⟩ joinedLast rfl thirdAttach disjointLast
  have wholeFirst : (joined++[v]).head?=some p0 := by
    have first : joined.head?=some p0 := joinedFirst
    rw [List.head?_append,first]
    rfl
  have wholeLast : (joined++[v]).getLast?=some v := List.getLast?_concat
  have size : (joined++[v]).length=2*m+1 := by
    simp only [joined,List.length_append,List.length_cons,List.length_nil]
    omega
  let inside := IndexedPaths.ofList (joined++[v]) wholeSimple size
  have first := IndexedPaths.ofList_first (joined++[v]) wholeSimple size (by omega) p0 wholeFirst
  have last := IndexedPaths.ofList_last (joined++[v]) wholeSimple size (by omega) v wholeLast
  apply UniformAlternating.close_simple_path colour c (by omega) inside
  rw [last,first]
  exact fourthAttach

#check join_through_vertex
#print axioms join_through_vertex
#check mem_joined
#print axioms mem_joined
#check close_two_paths_many
#print axioms close_two_paths_many
#check close_two_paths_two
#print axioms close_two_paths_two

end Erdos556External.TwoPathReserveReturn
