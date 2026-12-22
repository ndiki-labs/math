module
import all Erdos556.ThreePivotReserves798
import all Erdos556.ThreeTransitions
import all Erdos556.OddWindows

/-! Private #556, Christian Hissibini.
Extract the three actual new anchors from the common reserve. They avoid
R0, every witness and the free internal path. Two ordinary transition lists
have two choices each, the bypass list three, in the source allocation order.
-/
namespace Erdos556.ReservedReplacementAnchors

open CommonNeighbourPools SevenPivotOrder OddWindows

def Fresh {N q g : Nat} {colour : EdgeColouring N} {c : Fin 3} (banned : List (Fin N))
    (inside : Path (fun x y => colour x y=c) q) (W : Fin g → Fin N) (x : Fin N) : Prop :=
  x ∉ banned ∧ (∀ j, x ≠ W j) ∧ (∀ j, x ≠ inside.vertex j)

theorem available_fresh {N q g : Nat} (vertices banned reserve : List (Fin N))
    (colour : EdgeColouring N) (c : Fin 3) (left right : Fin N → Bool)
    (W : Fin g → Fin N) (inside : Path (fun x y => colour x y=c) q)
    (reserveSubset : reserve ⊆ freePool vertices banned left)
    (separate : ∀ x ∈ vertices, left x=true → right x=false)
    (outsideW : ∀ x ∈ vertices, ∀ j, x ≠ W j)
    (freePath : ∀ j, inside.vertex j ∈ freePool vertices banned left)
    (outsideReserve : ∀ j, inside.vertex j ∉ reserve) :
    ∀ x ∈ reserve++freePool vertices banned right, Fresh banned inside W x := by
  intro x hx
  have located : x ∈ vertices ∧ x ∉ banned ∧ (x ∈ reserve ∨ right x=true) := by
    rcases List.mem_append.mp hx with inReserve | inOther
    · have h := (mem_freePool vertices banned left x).mp (reserveSubset inReserve)
      exact ⟨h.1, h.2.1, Or.inl inReserve⟩
    · have h := (mem_freePool vertices banned right x).mp inOther
      exact ⟨h.1, h.2.1, Or.inr h.2.2⟩
  refine ⟨located.2.1, outsideW x located.1, ?_⟩
  intro j equal
  rcases located.2.2 with inReserve | inRight
  · exact outsideReserve j (by simpa [equal] using inReserve)
  · have inLeft := (mem_freePool vertices banned left (inside.vertex j)).mp (freePath j)
    have falseRight := separate _ inLeft.1 inLeft.2.2
    rw [equal, falseRight] at inRight
    contradiction

theorem replacement_anchors {N q g : Nat} (vertices banned reserve : List (Fin N))
    (colour : EdgeColouring N) (c : Fin 3) (symmetric : ∀ x y, colour x y=colour y x)
    (left right : Fin N → Bool) (W : Fin g → Fin N)
    (inside : Path (fun x y => colour x y=c) q)
    (reserveSubset : reserve ⊆ freePool vertices banned left)
    (availableDistinct : (reserve++freePool vertices banned right).Nodup)
    (separate : ∀ x ∈ vertices, left x=true → right x=false)
    (outsideW : ∀ x ∈ vertices, ∀ j, x ≠ W j)
    (freePath : ∀ j, inside.vertex j ∈ freePool vertices banned left)
    (outsideReserve : ∀ j, inside.vertex j ∉ reserve)
    (k : Nat) (room : k+7 ≤ g)
    (ordinaryQuota : ∀ (i : Fin 3) (j : Fin g), pivotIndex k room i ≠ j →
      2 ≤ (common (reserve++freePool vertices banned right) colour c (W (pivotIndex k room i)) (W j)).length)
    (bypassQuota : ∀ i : Fin 3, 3 ≤ (common (reserve++freePool vertices banned right) colour c
      (W (beforeIndex k room i)) (W (afterIndex k room i))).length)
    (i : Fin 3) (a b : Fin g) (differentA : pivotIndex k room i ≠ a)
    (differentB : pivotIndex k room i ≠ b) :
    ∃ first second bypass : Fin N,
      first ≠ second ∧ first ≠ bypass ∧ second ≠ bypass ∧
      (colour (W a) first=c ∧ colour first (W (pivotIndex k room i))=c) ∧
      (colour (W (pivotIndex k room i)) second=c ∧ colour second (W b)=c) ∧
      (colour (W (beforeIndex k room i)) bypass=c ∧ colour bypass (W (afterIndex k room i))=c) ∧
      Fresh banned inside W first ∧ Fresh banned inside W second ∧ Fresh banned inside W bypass := by
  let available := reserve++freePool vertices banned right
  let edge := fun x y => colour x y=c
  let reserved := fun x => ¬ Fresh banned inside W x
  have fresh := available_fresh vertices banned reserve colour c left right W inside reserveSubset
    separate outsideW freePath outsideReserve
  have choices (u v : Fin N) : ∀ x ∈ common available colour c u v,
      edge u x ∧ edge x v ∧ ¬ reserved x := by
    intro x hx
    have edges := common_transition available colour symmetric c u v x hx
    have good := fresh x ((mem_common available colour c u v x).mp hx).1
    exact ⟨edges.1, edges.2, fun absent => absent good⟩
  obtain ⟨first, second, bypass, differentFS, differentFB, differentSB, firstEdges, secondEdges, bypassEdges⟩ :=
    ThreeTransitions.threeTransitionAnchors edge reserved (W (pivotIndex k room i)) (W a)
      (W (pivotIndex k room i)) (W b) (W (beforeIndex k room i)) (W (afterIndex k room i))
      (common available colour c (W (pivotIndex k room i)) (W a))
      (common available colour c (W (pivotIndex k room i)) (W b))
      (common available colour c (W (beforeIndex k room i)) (W (afterIndex k room i)))
      (common_distinct available colour c _ _ availableDistinct)
      (common_distinct available colour c _ _ availableDistinct)
      (common_distinct available colour c _ _ availableDistinct)
      (ordinaryQuota i a differentA) (ordinaryQuota i b differentB) (bypassQuota i)
      (choices _ _) (choices _ _) (choices _ _)
  exact ⟨first, second, bypass, differentFS, differentFB, differentSB,
    ⟨(symmetric (W a) first).trans firstEdges.2.1,
      (symmetric first (W (pivotIndex k room i))).trans firstEdges.1⟩,
    ⟨secondEdges.1, secondEdges.2.1⟩, ⟨bypassEdges.1, bypassEdges.2.1⟩,
    Classical.byContradiction firstEdges.2.2,
    Classical.byContradiction secondEdges.2.2,
    Classical.byContradiction bypassEdges.2.2⟩

end Erdos556.ReservedReplacementAnchors
