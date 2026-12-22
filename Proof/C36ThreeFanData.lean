module
import all Odd31ThreeFanData
import all Odd29Q3Budget
import all C36Fan03Data

namespace Erdos556External.C36ThreeFanData
open Odd35LowPattern Odd34FanData Odd35LocalRoute Odd31ThreeFanData Odd29Q3ContactData
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 4096

def charged (E : Edges) (W : Cover 3) : Nat := costQ E W+costExterior E W 0+costExterior E W 1

def Numerics (E : Edges) (W : Cover 3) : Prop :=
  W.carrier.length+charged E W≤15 ∨
  (W.rows=[0,1,4,5] ∧ charged E W≤11 ∧ ∀ i j,Odd29ContactRoutes.adjacency fan02.edges i j → link E i j) ∨
  (W.rows=[1,2,4,5] ∧ charged E W≤10 ∧ ∀ i j,Odd29ContactRoutes.adjacency C36Fan03Data.roads.edges i j → link E i j) ∨
  (W.rows=[0,1,2,4] ∧ charged E W≤11 ∧ ∀ i j,Odd29ContactRoutes.adjacency fan13.edges i j → link E i j)

instance (E : Edges) (W : Cover 3) : Decidable (Numerics E W) := by
  unfold Numerics
  infer_instance

def Result (E : Edges) : Prop :=
  (∃ order,Detour (q:=3) 0 3 order (link E)) ∨
    (∃ W : Cover 3,Valid E W ∧ (W.rows.length=4 → Numerics E W))

theorem choose (mode : Fin 3) (a b c d : Bool) :
    Result (routeEdges mode a b c d) := by
  have branches : mode=0 ∨ mode=1 ∨ mode=2 := by omega
  rcases branches with rfl|rfl|rfl <;> cases a <;> cases b <;> cases c <;> cases d
  · exact Or.inr ⟨⟨[0, 1, 4, 5],[1, 0, 4, 2, 5],[((0,1),[some 0, none, some 1, some 2, some 3]), ((0,4),[some 0, none, some 4, some 2, some 3]), ((0,5),[some 0, none, some 5, some 2, some 3]), ((1,4),[some 0, some 1, none, some 4, some 2, some 3]), ((1,5),[some 0, some 1, none, some 5, some 2, some 3]), ((4,5),[some 0, some 4, none, some 5, some 2, some 3])],[]⟩,by decide +kernel,by decide +kernel⟩
  · exact Or.inl ⟨[0, 4, 5, 2, 3],by decide +kernel⟩
  · exact Or.inr ⟨⟨[0, 1, 4, 5],[1, 0, 4, 2, 5],[((0,1),[some 0, none, some 1, some 2, some 3]), ((0,4),[some 0, none, some 4, some 2, some 3]), ((0,5),[some 0, none, some 5, some 2, some 3]), ((1,4),[some 0, some 1, none, some 4, some 2, some 3]), ((1,5),[some 0, some 1, none, some 5, some 2, some 3]), ((4,5),[some 0, some 4, none, some 5, some 2, some 3])],[]⟩,by decide +kernel,by decide +kernel⟩
  · exact Or.inl ⟨[0, 4, 5, 2, 3],by decide +kernel⟩
  · exact Or.inl ⟨[0, 4, 2, 1, 3],by decide +kernel⟩
  · exact Or.inl ⟨[0, 4, 2, 1, 3],by decide +kernel⟩
  · exact Or.inl ⟨[0, 4, 2, 1, 3],by decide +kernel⟩
  · exact Or.inl ⟨[0, 4, 2, 1, 3],by decide +kernel⟩
  · exact Or.inr ⟨⟨[0, 1, 4, 5],[1, 0, 4, 2, 5],[((0,1),[some 0, none, some 1, some 2, some 3]), ((0,4),[some 0, none, some 4, some 2, some 3]), ((0,5),[some 0, none, some 5, some 2, some 3]), ((1,4),[some 0, some 1, none, some 4, some 2, some 3]), ((1,5),[some 0, some 1, none, some 5, some 2, some 3]), ((4,5),[some 0, some 4, none, some 5, some 2, some 3])],[]⟩,by decide +kernel,by decide +kernel⟩
  · exact Or.inl ⟨[0, 4, 5, 2, 3],by decide +kernel⟩
  · exact Or.inr ⟨⟨[0, 1, 4, 5],[1, 0, 4, 2, 5],[((0,1),[some 0, none, some 1, some 2, some 3]), ((0,4),[some 0, none, some 4, some 2, some 3]), ((0,5),[some 0, none, some 5, some 2, some 3]), ((1,4),[some 0, some 1, none, some 4, some 2, some 3]), ((1,5),[some 0, some 1, none, some 5, some 2, some 3]), ((4,5),[some 0, some 4, none, some 5, some 2, some 3])],[]⟩,by decide +kernel,by decide +kernel⟩
  · exact Or.inl ⟨[0, 4, 5, 2, 3],by decide +kernel⟩
  · exact Or.inl ⟨[0, 4, 2, 1, 3],by decide +kernel⟩
  · exact Or.inl ⟨[0, 4, 2, 1, 3],by decide +kernel⟩
  · exact Or.inl ⟨[0, 4, 2, 1, 3],by decide +kernel⟩
  · exact Or.inl ⟨[0, 4, 2, 1, 3],by decide +kernel⟩
  · exact Or.inr ⟨⟨[1, 2, 4, 5],[1, 2, 3, 4, 0, 5],[((1,2),[some 0, some 1, none, some 2, some 3]), ((1,4),[some 0, some 1, none, some 4, some 3]), ((1,5),[some 0, some 1, none, some 5, some 3]), ((2,4),[some 0, some 4, none, some 2, some 3]), ((2,5),[some 0, some 5, none, some 2, some 3]), ((4,5),[some 0, some 4, none, some 5, some 3])],[]⟩,by decide +kernel,by decide +kernel⟩
  · exact Or.inr ⟨⟨[0, 1, 4, 5],[1, 0, 4, 5],[((0,1),[some 0, none, some 1, some 2, some 3]), ((0,4),[some 0, none, some 4, some 5, some 3]), ((0,5),[some 0, none, some 5, some 4, some 3]), ((1,4),[some 0, some 1, none, some 4, some 3]), ((1,5),[some 0, some 1, none, some 5, some 3]), ((4,5),[some 0, some 4, none, some 5, some 3])],[]⟩,by decide +kernel,by decide +kernel⟩
  · exact Or.inr ⟨⟨[1, 2, 4, 5],[1, 2, 3, 4, 0, 5],[((1,2),[some 0, some 1, none, some 2, some 3]), ((1,4),[some 0, some 1, none, some 4, some 3]), ((1,5),[some 0, some 1, none, some 5, some 3]), ((2,4),[some 0, some 4, none, some 2, some 3]), ((2,5),[some 0, some 5, none, some 2, some 3]), ((4,5),[some 0, some 4, none, some 5, some 3])],[]⟩,by decide +kernel,by decide +kernel⟩
  · exact Or.inr ⟨⟨[1, 2, 4, 5],[1, 2, 3, 4, 5],[((1,2),[some 0, some 1, none, some 2, some 3]), ((1,4),[some 0, some 1, none, some 4, some 3]), ((1,5),[some 0, some 1, none, some 5, some 3]), ((2,4),[some 0, some 4, none, some 2, some 3]), ((2,5),[some 0, some 5, none, some 2, some 3]), ((4,5),[some 0, some 4, none, some 5, some 3])],[]⟩,by decide +kernel,by decide +kernel⟩
  · exact Or.inr ⟨⟨[1, 2, 4, 5],[1, 2, 3, 4, 0, 5],[((1,2),[some 0, some 1, none, some 2, some 3]), ((1,4),[some 0, some 1, none, some 4, some 3]), ((1,5),[some 0, some 1, none, some 5, some 3]), ((2,4),[some 0, some 4, none, some 2, some 3]), ((2,5),[some 0, some 5, none, some 2, some 3]), ((4,5),[some 0, some 4, none, some 5, some 3])],[]⟩,by decide +kernel,by decide +kernel⟩
  · exact Or.inr ⟨⟨[0, 1, 2, 4, 5],[2, 1, 0, 4, 5],[((0,1),[some 0, none, some 1, some 2, some 3]), ((0,2),[some 0, none, some 2, some 1, some 3]), ((0,4),[some 0, none, some 4, some 5, some 3]), ((0,5),[some 0, none, some 5, some 4, some 3]), ((1,2),[some 0, some 1, none, some 2, some 3]), ((1,4),[some 0, some 1, none, some 4, some 3]), ((1,5),[some 0, some 1, none, some 5, some 3]), ((2,4),[some 0, some 4, none, some 2, some 3]), ((2,5),[some 0, some 5, none, some 2, some 3]), ((4,5),[some 0, some 4, none, some 5, some 3])],[]⟩,by decide +kernel,by decide +kernel⟩
  · exact Or.inr ⟨⟨[1, 2, 4, 5],[1, 2, 3, 4, 0, 5],[((1,2),[some 0, some 1, none, some 2, some 3]), ((1,4),[some 0, some 1, none, some 4, some 3]), ((1,5),[some 0, some 1, none, some 5, some 3]), ((2,4),[some 0, some 4, none, some 2, some 3]), ((2,5),[some 0, some 5, none, some 2, some 3]), ((4,5),[some 0, some 4, none, some 5, some 3])],[]⟩,by decide +kernel,by decide +kernel⟩
  · exact Or.inr ⟨⟨[0, 1, 2, 4, 5],[2, 1, 0, 4, 5],[((0,1),[some 0, none, some 1, some 2, some 3]), ((0,2),[some 0, none, some 2, some 1, some 3]), ((0,4),[some 0, none, some 4, some 5, some 3]), ((0,5),[some 0, none, some 5, some 4, some 3]), ((1,2),[some 0, some 1, none, some 2, some 3]), ((1,4),[some 0, some 1, none, some 4, some 3]), ((1,5),[some 0, some 1, none, some 5, some 3]), ((2,4),[some 0, some 4, none, some 2, some 3]), ((2,5),[some 0, some 5, none, some 2, some 3]), ((4,5),[some 0, some 4, none, some 5, some 3])],[]⟩,by decide +kernel,by decide +kernel⟩
  · exact Or.inr ⟨⟨[1, 2, 4, 5],[1, 2, 0, 4, 3, 5],[((1,2),[some 0, some 1, none, some 2, some 3]), ((1,4),[some 0, some 1, none, some 4, some 3]), ((1,5),[some 0, some 1, none, some 5, some 3]), ((2,4),[some 0, some 2, none, some 4, some 3]), ((2,5),[some 0, some 2, none, some 5, some 3]), ((4,5),[some 0, some 4, none, some 5, some 3])],[]⟩,by decide +kernel,by decide +kernel⟩
  · exact Or.inr ⟨⟨[1, 2, 3, 4, 5],[1, 2, 3, 4, 5],[((1,2),[some 0, some 1, none, some 2, some 3]), ((1,3),[some 0, some 2, some 1, none, some 3]), ((1,4),[some 0, some 1, none, some 4, some 3]), ((1,5),[some 0, some 1, none, some 5, some 3]), ((2,3),[some 0, some 1, some 2, none, some 3]), ((2,4),[some 0, some 2, none, some 4, some 3]), ((2,5),[some 0, some 2, none, some 5, some 3]), ((3,4),[some 0, some 5, some 4, none, some 3]), ((3,5),[some 0, some 4, some 5, none, some 3]), ((4,5),[some 0, some 4, none, some 5, some 3])],[]⟩,by decide +kernel,by decide +kernel⟩
  · exact Or.inr ⟨⟨[1, 2, 4, 5],[1, 2, 0, 4, 3, 5],[((1,2),[some 0, some 1, none, some 2, some 3]), ((1,4),[some 0, some 1, none, some 4, some 3]), ((1,5),[some 0, some 1, none, some 5, some 3]), ((2,4),[some 0, some 2, none, some 4, some 3]), ((2,5),[some 0, some 2, none, some 5, some 3]), ((4,5),[some 0, some 4, none, some 5, some 3])],[]⟩,by decide +kernel,by decide +kernel⟩
  · exact Or.inr ⟨⟨[1, 2, 3, 4, 5],[1, 2, 3, 4, 5],[((1,2),[some 0, some 1, none, some 2, some 3]), ((1,3),[some 0, some 2, some 1, none, some 3]), ((1,4),[some 0, some 1, none, some 4, some 3]), ((1,5),[some 0, some 1, none, some 5, some 3]), ((2,3),[some 0, some 1, some 2, none, some 3]), ((2,4),[some 0, some 2, none, some 4, some 3]), ((2,5),[some 0, some 2, none, some 5, some 3]), ((3,4),[some 0, some 5, some 4, none, some 3]), ((3,5),[some 0, some 4, some 5, none, some 3]), ((4,5),[some 0, some 4, none, some 5, some 3])],[]⟩,by decide +kernel,by decide +kernel⟩
  · exact Or.inr ⟨⟨[1, 2, 4, 5],[1, 2, 0, 4, 3, 5],[((1,2),[some 0, some 1, none, some 2, some 3]), ((1,4),[some 0, some 1, none, some 4, some 3]), ((1,5),[some 0, some 1, none, some 5, some 3]), ((2,4),[some 0, some 2, none, some 4, some 3]), ((2,5),[some 0, some 2, none, some 5, some 3]), ((4,5),[some 0, some 4, none, some 5, some 3])],[]⟩,by decide +kernel,by decide +kernel⟩
  · exact Or.inr ⟨⟨[0, 1, 2, 4, 5],[1, 2, 0, 4, 5],[((0,1),[some 0, none, some 1, some 2, some 3]), ((0,2),[some 0, none, some 2, some 1, some 3]), ((0,4),[some 0, none, some 4, some 5, some 3]), ((0,5),[some 0, none, some 5, some 4, some 3]), ((1,2),[some 0, some 1, none, some 2, some 3]), ((1,4),[some 0, some 1, none, some 4, some 3]), ((1,5),[some 0, some 1, none, some 5, some 3]), ((2,4),[some 0, some 2, none, some 4, some 3]), ((2,5),[some 0, some 2, none, some 5, some 3]), ((4,5),[some 0, some 4, none, some 5, some 3])],[]⟩,by decide +kernel,by decide +kernel⟩
  · exact Or.inr ⟨⟨[1, 2, 4, 5],[1, 2, 0, 4, 3, 5],[((1,2),[some 0, some 1, none, some 2, some 3]), ((1,4),[some 0, some 1, none, some 4, some 3]), ((1,5),[some 0, some 1, none, some 5, some 3]), ((2,4),[some 0, some 2, none, some 4, some 3]), ((2,5),[some 0, some 2, none, some 5, some 3]), ((4,5),[some 0, some 4, none, some 5, some 3])],[]⟩,by decide +kernel,by decide +kernel⟩
  · exact Or.inr ⟨⟨[0, 1, 2, 4, 5],[1, 2, 0, 4, 5],[((0,1),[some 0, none, some 1, some 2, some 3]), ((0,2),[some 0, none, some 2, some 1, some 3]), ((0,4),[some 0, none, some 4, some 5, some 3]), ((0,5),[some 0, none, some 5, some 4, some 3]), ((1,2),[some 0, some 1, none, some 2, some 3]), ((1,4),[some 0, some 1, none, some 4, some 3]), ((1,5),[some 0, some 1, none, some 5, some 3]), ((2,4),[some 0, some 2, none, some 4, some 3]), ((2,5),[some 0, some 2, none, some 5, some 3]), ((4,5),[some 0, some 4, none, some 5, some 3])],[]⟩,by decide +kernel,by decide +kernel⟩
  · exact Or.inr ⟨⟨[0, 1, 2, 4],[0, 1, 2, 3, 4],[((0,1),[some 0, none, some 1, some 2, some 3]), ((0,2),[some 0, none, some 2, some 1, some 4, some 3]), ((0,4),[some 0, none, some 4, some 1, some 2, some 3]), ((1,2),[some 0, some 1, none, some 2, some 3]), ((1,4),[some 0, some 1, none, some 4, some 3]), ((2,4),[some 0, some 1, some 2, none, some 4, some 3])],[]⟩,by decide +kernel,by decide +kernel⟩
  · exact Or.inl ⟨[0, 1, 4, 5, 3],by decide +kernel⟩
  · exact Or.inr ⟨⟨[0, 1, 2, 4],[0, 1, 2, 3, 4],[((0,1),[some 0, none, some 1, some 2, some 3]), ((0,2),[some 0, none, some 2, some 1, some 4, some 3]), ((0,4),[some 0, none, some 4, some 1, some 2, some 3]), ((1,2),[some 0, some 1, none, some 2, some 3]), ((1,4),[some 0, some 1, none, some 4, some 3]), ((2,4),[some 0, some 1, some 2, none, some 4, some 3])],[]⟩,by decide +kernel,by decide +kernel⟩
  · exact Or.inl ⟨[0, 1, 4, 5, 3],by decide +kernel⟩
  · exact Or.inr ⟨⟨[0, 1, 2, 4],[0, 1, 2, 3, 4],[((0,1),[some 0, none, some 1, some 2, some 3]), ((0,2),[some 0, none, some 2, some 1, some 3]), ((0,4),[some 0, none, some 4, some 1, some 3]), ((1,2),[some 0, some 1, none, some 2, some 3]), ((1,4),[some 0, some 1, none, some 4, some 3]), ((2,4),[some 0, some 1, some 2, none, some 4, some 3])],[]⟩,by decide +kernel,by decide +kernel⟩
  · exact Or.inl ⟨[0, 1, 4, 5, 3],by decide +kernel⟩
  · exact Or.inr ⟨⟨[0, 1, 2, 4],[0, 1, 2, 3, 4],[((0,1),[some 0, none, some 1, some 2, some 3]), ((0,2),[some 0, none, some 2, some 1, some 3]), ((0,4),[some 0, none, some 4, some 1, some 3]), ((1,2),[some 0, some 1, none, some 2, some 3]), ((1,4),[some 0, some 1, none, some 4, some 3]), ((2,4),[some 0, some 1, some 2, none, some 4, some 3])],[]⟩,by decide +kernel,by decide +kernel⟩
  · exact Or.inl ⟨[0, 1, 4, 5, 3],by decide +kernel⟩
  · exact Or.inl ⟨[0, 2, 1, 4, 3],by decide +kernel⟩
  · exact Or.inl ⟨[0, 1, 4, 5, 3],by decide +kernel⟩
  · exact Or.inl ⟨[0, 2, 1, 4, 3],by decide +kernel⟩
  · exact Or.inl ⟨[0, 1, 4, 5, 3],by decide +kernel⟩
  · exact Or.inl ⟨[0, 2, 1, 4, 3],by decide +kernel⟩
  · exact Or.inl ⟨[0, 1, 4, 5, 3],by decide +kernel⟩
  · exact Or.inl ⟨[0, 2, 1, 4, 3],by decide +kernel⟩
  · exact Or.inl ⟨[0, 1, 4, 5, 3],by decide +kernel⟩

#print axioms choose
end Erdos556External.C36ThreeFanData
