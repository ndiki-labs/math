module
import all C13PentagonsFromChain
import all C13TerminalCharges

/-! Christian Hissibini, private. The actual rims and the terminal cut cover
the full graph. This permits charging a physical edge to a unique pair of
layers when applying the full-pentagon coupling bound. -/
namespace Erdos556External.C13PhysicalRimCover

open RamseyC12 C12RostaFrame C13TerminalChain C13PhysicalRims
set_option autoImplicit false
set_option maxRecDepth 16384

def vertices {n : Nat} {G : Graph n} (A : Layer G) : Finset (Fin n) :=
  Finset.univ.map A.rim.vertices

theorem member {n : Nat} {G : Graph n} {A : Layer G} {x : Fin n} :
    x∈vertices A ↔ x∈Set.range A.rim.vertices := by
  simp [vertices]

theorem distinct {n : Nat} {G : Graph n} {A B : Layer G} (h : separated A B) :
    Disjoint (vertices A) (vertices B) :=
  Finset.disjoint_left.mpr (fun _ a b=>Set.disjoint_left.mp h (member.mp a) (member.mp b))

def allVertices {n : Nat} {G : Graph n} : List (Layer G)→Finset (Fin n)
  | [] => ∅
  | A::rest => vertices A∪allVertices rest

theorem belongs {n : Nat} {G : Graph n} {rows : List (Layer G)} {x : Fin n} :
    x∈allVertices rows ↔ ∃ A∈rows,x∈vertices A := by
  induction rows with
  | nil => simp [allVertices]
  | cons A rest ih =>
    constructor
    · intro hx
      rcases Finset.mem_union.mp hx with first | later
      · exact ⟨A,List.mem_cons_self,first⟩
      obtain ⟨B,hB,contains⟩ := ih.mp later
      exact ⟨B,List.mem_cons_of_mem _ hB,contains⟩
    rintro ⟨B,hB,contains⟩
    rcases List.mem_cons.mp hB with rfl|later
    · exact Finset.mem_union_left _ contains
    exact Finset.mem_union_right _ (ih.mpr ⟨B,later,contains⟩)

theorem size_of_union {n : Nat} {G : Graph n} (rows : List (Layer G))
    (apart : rows.Pairwise separated) :
    (allVertices rows).card=(rows.map Layer.order).sum := by
  induction rows with
  | nil => simp [allVertices]
  | cons A rest ih =>
    obtain ⟨before,later⟩ := List.pairwise_cons.mp apart
    have noCross : Disjoint (vertices A) (allVertices rest) := Finset.disjoint_left.mpr (by
      intro x hx hy
      obtain ⟨B,hB,contains⟩ := belongs.mp hy
      exact Finset.disjoint_left.mp (distinct (before B hB)) hx contains)
    change (vertices A∪allVertices rest).card=A.order+(rest.map Layer.order).sum
    rw [Finset.card_union_of_disjoint noCross,ih later]
    simp [vertices]

theorem covers {n m : Nat} {G : Graph n} {label : Fin m ↪ Fin n} {lengths : List Nat}
    (chain : Chain G m label lengths) :
    ∃ rows : List (Layer G),
      rows.map Layer.order=lengths ∧ rows.Pairwise separated ∧
      (∀ A∈rows,Disjoint (Set.range A.rim.vertices) (Set.range label)) ∧
      Disjoint (allVertices rows) (Finset.univ.map label) ∧
      allVertices rows∪Finset.univ.map label=Finset.univ := by
  obtain ⟨rows,orders,apart,clean⟩ := C13PhysicalRims.layers chain
  have chosen : Disjoint (allVertices rows) (Finset.univ.map label) := by
    apply Finset.disjoint_left.mpr
    intro x hx hy
    obtain ⟨A,hA,contains⟩ := belongs.mp hx
    obtain ⟨i,_,rfl⟩ := Finset.mem_map.mp hy
    exact Set.disjoint_left.mp (clean A hA) (member.mp contains) ⟨i,rfl⟩
  have sizeUnion := Finset.card_union_of_disjoint chosen
  rw [size_of_union rows apart,orders,Finset.card_map,Finset.card_univ,Fintype.card_fin] at sizeUnion
  have sizeG := C13TerminalCharges.Chain.size chain
  have all : (allVertices rows∪Finset.univ.map label).card=n := by omega
  exact ⟨rows,orders,apart,clean,chosen,Finset.eq_of_subset_of_card_le (Finset.subset_univ _) (by simpa using all.symm.le)⟩

set_option pp.fullNames true in
#check @covers
#print axioms covers

end Erdos556External.C13PhysicalRimCover
