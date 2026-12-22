module
import all Odd31ThreeFanData
import all Odd29Q3Budget

namespace Erdos556External.Odd29ThreeFanData
open Odd35LowPattern Odd34FanData Odd35LocalRoute Odd31ThreeFanData
open Odd29ContactRoutes Odd29ContactBlocks
set_option autoImplicit false

inductive Credit (E : Edges) (W : Cover 3) (budget : Nat) : Prop where
  | carrier : W.carrier.length≤budget → Credit E W budget
  | window (S : Roads 6) (width : Nat) :
      0 < width → budget≤width → W.rows=List.ofFn S.rows →
      (∀ i j,adjacency S.edges i j → link E i j) →
      S.Valid width → canChoose S.conflict (budget+1) (labels width)=false →
      Credit E W budget

def Paid (E : Edges) (W : Cover 3) (budget : Nat) : Prop :=
  W.rows.Nodup ∧
  (W.rows.all (fun i=>W.carrier.contains i)=true) ∧
  Chain 0 W.carrier (link E) ∧
  (W.rows.all (fun i=>W.rows.all (fun j=>decide (i≠j →
    Detour (q:=3) (some (0:Tag)) (some (3:Tag)) (W.openAt i j) (withOne E i j))))=true) ∧
  ((W.rows.length=5 ∧ budget≤9) ∨
    (W.rows.length=4 ∧ budget+costQ E W+costExterior E W 0+costExterior E W 1≤15))

instance (E : Edges) (W : Cover 3) (budget : Nat) : Decidable (Paid E W budget) := by
  unfold Paid
  infer_instance

def Result (E : Edges) : Prop :=
  (∃ order,Detour (q:=3) 0 3 order (link E)) ∨
    (∃ W : Cover 3,∃ budget,Paid E W budget ∧ Credit E W budget)

open Odd29Q3ContactData

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
theorem choose (mode : Fin 3) (a b c d : Bool) :
    Result (routeEdges mode a b c d) := by
  have branches : mode=0 ∨ mode=1 ∨ mode=2 := by omega
  rcases branches with rfl|rfl|rfl <;> cases a <;> cases b <;> cases c <;> cases d
  · exact Or.inr ⟨⟨[0, 1, 4, 5],[1, 0, 4, 2, 5],[((0, 1),[some 0,none,some 1,some 2,some 3]),((0, 4),[some 0,none,some 4,some 2,some 3]),((0, 5),[some 0,none,some 5,some 2,some 3]),((1, 4),[some 0,some 1,none,some 4,some 2,some 3]),((1, 5),[some 0,some 1,none,some 5,some 2,some 3]),((4, 5),[some 0,some 4,none,some 5,some 2,some 3])],[]⟩,5,by decide +kernel,Credit.carrier (by decide)⟩
  · exact Or.inl ⟨[0, 4, 5, 2, 3],by decide +kernel⟩
  · exact Or.inr ⟨⟨[0, 1, 4, 5],[1, 0, 4, 2, 5],[((0, 1),[some 0,none,some 1,some 2,some 3]),((0, 4),[some 0,none,some 4,some 2,some 3]),((0, 5),[some 0,none,some 5,some 2,some 3]),((1, 4),[some 0,some 1,none,some 4,some 2,some 3]),((1, 5),[some 0,some 1,none,some 5,some 2,some 3]),((4, 5),[some 0,some 4,none,some 5,some 2,some 3])],[]⟩,5,by decide +kernel,Credit.carrier (by decide)⟩
  · exact Or.inl ⟨[0, 4, 5, 2, 3],by decide +kernel⟩
  · exact Or.inl ⟨[0, 4, 2, 1, 3],by decide +kernel⟩
  · exact Or.inl ⟨[0, 4, 2, 1, 3],by decide +kernel⟩
  · exact Or.inl ⟨[0, 4, 2, 1, 3],by decide +kernel⟩
  · exact Or.inl ⟨[0, 4, 2, 1, 3],by decide +kernel⟩
  · exact Or.inr ⟨⟨[0, 1, 4, 5],[1, 0, 4, 2, 5],[((0, 1),[some 0,none,some 1,some 2,some 3]),((0, 4),[some 0,none,some 4,some 2,some 3]),((0, 5),[some 0,none,some 5,some 2,some 3]),((1, 4),[some 0,some 1,none,some 4,some 2,some 3]),((1, 5),[some 0,some 1,none,some 5,some 2,some 3]),((4, 5),[some 0,some 4,none,some 5,some 2,some 3])],[]⟩,5,by decide +kernel,Credit.carrier (by decide)⟩
  · exact Or.inl ⟨[0, 4, 5, 2, 3],by decide +kernel⟩
  · exact Or.inr ⟨⟨[0, 1, 4, 5],[1, 0, 4, 2, 5],[((0, 1),[some 0,none,some 1,some 2,some 3]),((0, 4),[some 0,none,some 4,some 2,some 3]),((0, 5),[some 0,none,some 5,some 2,some 3]),((1, 4),[some 0,some 1,none,some 4,some 2,some 3]),((1, 5),[some 0,some 1,none,some 5,some 2,some 3]),((4, 5),[some 0,some 4,none,some 5,some 2,some 3])],[]⟩,4,by decide +kernel,Credit.window fan02 5 (by decide) (by decide) rfl (by decide +kernel) fan02_valid5 fan02_bound5⟩
  · exact Or.inl ⟨[0, 4, 5, 2, 3],by decide +kernel⟩
  · exact Or.inl ⟨[0, 4, 2, 1, 3],by decide +kernel⟩
  · exact Or.inl ⟨[0, 4, 2, 1, 3],by decide +kernel⟩
  · exact Or.inl ⟨[0, 4, 2, 1, 3],by decide +kernel⟩
  · exact Or.inl ⟨[0, 4, 2, 1, 3],by decide +kernel⟩
  · exact Or.inr ⟨⟨[1, 2, 4, 5],[1, 2, 3, 4, 0, 5],[((1, 2),[some 0,some 1,none,some 2,some 3]),((1, 4),[some 0,some 1,none,some 4,some 3]),((1, 5),[some 0,some 1,none,some 5,some 3]),((2, 4),[some 0,some 4,none,some 2,some 3]),((2, 5),[some 0,some 5,none,some 2,some 3]),((4, 5),[some 0,some 4,none,some 5,some 3])],[]⟩,6,by decide +kernel,Credit.carrier (by decide)⟩
  · exact Or.inr ⟨⟨[0, 1, 4, 5],[1, 0, 4, 5],[((0, 1),[some 0,none,some 1,some 2,some 3]),((0, 4),[some 0,none,some 4,some 5,some 3]),((0, 5),[some 0,none,some 5,some 4,some 3]),((1, 4),[some 0,some 1,none,some 4,some 3]),((1, 5),[some 0,some 1,none,some 5,some 3]),((4, 5),[some 0,some 4,none,some 5,some 3])],[]⟩,4,by decide +kernel,Credit.carrier (by decide)⟩
  · exact Or.inr ⟨⟨[1, 2, 4, 5],[1, 2, 3, 4, 0, 5],[((1, 2),[some 0,some 1,none,some 2,some 3]),((1, 4),[some 0,some 1,none,some 4,some 3]),((1, 5),[some 0,some 1,none,some 5,some 3]),((2, 4),[some 0,some 4,none,some 2,some 3]),((2, 5),[some 0,some 5,none,some 2,some 3]),((4, 5),[some 0,some 4,none,some 5,some 3])],[]⟩,6,by decide +kernel,Credit.carrier (by decide)⟩
  · exact Or.inr ⟨⟨[1, 2, 4, 5],[1, 2, 3, 4, 5],[((1, 2),[some 0,some 1,none,some 2,some 3]),((1, 4),[some 0,some 1,none,some 4,some 3]),((1, 5),[some 0,some 1,none,some 5,some 3]),((2, 4),[some 0,some 4,none,some 2,some 3]),((2, 5),[some 0,some 5,none,some 2,some 3]),((4, 5),[some 0,some 4,none,some 5,some 3])],[]⟩,5,by decide +kernel,Credit.carrier (by decide)⟩
  · exact Or.inr ⟨⟨[1, 2, 4, 5],[1, 2, 3, 4, 0, 5],[((1, 2),[some 0,some 1,none,some 2,some 3]),((1, 4),[some 0,some 1,none,some 4,some 3]),((1, 5),[some 0,some 1,none,some 5,some 3]),((2, 4),[some 0,some 4,none,some 2,some 3]),((2, 5),[some 0,some 5,none,some 2,some 3]),((4, 5),[some 0,some 4,none,some 5,some 3])],[]⟩,6,by decide +kernel,Credit.carrier (by decide)⟩
  · exact Or.inr ⟨⟨[0, 1, 2, 4, 5],[2, 1, 0, 4, 5],[((0, 1),[some 0,none,some 1,some 2,some 3]),((0, 2),[some 0,none,some 2,some 1,some 3]),((0, 4),[some 0,none,some 4,some 5,some 3]),((0, 5),[some 0,none,some 5,some 4,some 3]),((1, 2),[some 0,some 1,none,some 2,some 3]),((1, 4),[some 0,some 1,none,some 4,some 3]),((1, 5),[some 0,some 1,none,some 5,some 3]),((2, 4),[some 0,some 4,none,some 2,some 3]),((2, 5),[some 0,some 5,none,some 2,some 3]),((4, 5),[some 0,some 4,none,some 5,some 3])],[]⟩,5,by decide +kernel,Credit.carrier (by decide)⟩
  · exact Or.inr ⟨⟨[1, 2, 4, 5],[1, 2, 3, 4, 0, 5],[((1, 2),[some 0,some 1,none,some 2,some 3]),((1, 4),[some 0,some 1,none,some 4,some 3]),((1, 5),[some 0,some 1,none,some 5,some 3]),((2, 4),[some 0,some 4,none,some 2,some 3]),((2, 5),[some 0,some 5,none,some 2,some 3]),((4, 5),[some 0,some 4,none,some 5,some 3])],[]⟩,6,by decide +kernel,Credit.carrier (by decide)⟩
  · exact Or.inr ⟨⟨[0, 1, 2, 4, 5],[2, 1, 0, 4, 5],[((0, 1),[some 0,none,some 1,some 2,some 3]),((0, 2),[some 0,none,some 2,some 1,some 3]),((0, 4),[some 0,none,some 4,some 5,some 3]),((0, 5),[some 0,none,some 5,some 4,some 3]),((1, 2),[some 0,some 1,none,some 2,some 3]),((1, 4),[some 0,some 1,none,some 4,some 3]),((1, 5),[some 0,some 1,none,some 5,some 3]),((2, 4),[some 0,some 4,none,some 2,some 3]),((2, 5),[some 0,some 5,none,some 2,some 3]),((4, 5),[some 0,some 4,none,some 5,some 3])],[]⟩,5,by decide +kernel,Credit.carrier (by decide)⟩
  · exact Or.inr ⟨⟨[1, 2, 4, 5],[1, 2, 0, 4, 3, 5],[((1, 2),[some 0,some 1,none,some 2,some 3]),((1, 4),[some 0,some 1,none,some 4,some 3]),((1, 5),[some 0,some 1,none,some 5,some 3]),((2, 4),[some 0,some 2,none,some 4,some 3]),((2, 5),[some 0,some 2,none,some 5,some 3]),((4, 5),[some 0,some 4,none,some 5,some 3])],[]⟩,6,by decide +kernel,Credit.carrier (by decide)⟩
  · exact Or.inr ⟨⟨[1, 2, 3, 4, 5],[1, 2, 3, 4, 5],[((1, 2),[some 0,some 1,none,some 2,some 3]),((1, 3),[some 0,some 2,some 1,none,some 3]),((1, 4),[some 0,some 1,none,some 4,some 3]),((1, 5),[some 0,some 1,none,some 5,some 3]),((2, 3),[some 0,some 1,some 2,none,some 3]),((2, 4),[some 0,some 2,none,some 4,some 3]),((2, 5),[some 0,some 2,none,some 5,some 3]),((3, 4),[some 0,some 5,some 4,none,some 3]),((3, 5),[some 0,some 4,some 5,none,some 3]),((4, 5),[some 0,some 4,none,some 5,some 3])],[]⟩,5,by decide +kernel,Credit.carrier (by decide)⟩
  · exact Or.inr ⟨⟨[1, 2, 4, 5],[1, 2, 0, 4, 3, 5],[((1, 2),[some 0,some 1,none,some 2,some 3]),((1, 4),[some 0,some 1,none,some 4,some 3]),((1, 5),[some 0,some 1,none,some 5,some 3]),((2, 4),[some 0,some 2,none,some 4,some 3]),((2, 5),[some 0,some 2,none,some 5,some 3]),((4, 5),[some 0,some 4,none,some 5,some 3])],[]⟩,6,by decide +kernel,Credit.carrier (by decide)⟩
  · exact Or.inr ⟨⟨[1, 2, 3, 4, 5],[1, 2, 3, 4, 5],[((1, 2),[some 0,some 1,none,some 2,some 3]),((1, 3),[some 0,some 2,some 1,none,some 3]),((1, 4),[some 0,some 1,none,some 4,some 3]),((1, 5),[some 0,some 1,none,some 5,some 3]),((2, 3),[some 0,some 1,some 2,none,some 3]),((2, 4),[some 0,some 2,none,some 4,some 3]),((2, 5),[some 0,some 2,none,some 5,some 3]),((3, 4),[some 0,some 5,some 4,none,some 3]),((3, 5),[some 0,some 4,some 5,none,some 3]),((4, 5),[some 0,some 4,none,some 5,some 3])],[]⟩,5,by decide +kernel,Credit.carrier (by decide)⟩
  · exact Or.inr ⟨⟨[1, 2, 4, 5],[1, 2, 0, 4, 3, 5],[((1, 2),[some 0,some 1,none,some 2,some 3]),((1, 4),[some 0,some 1,none,some 4,some 3]),((1, 5),[some 0,some 1,none,some 5,some 3]),((2, 4),[some 0,some 2,none,some 4,some 3]),((2, 5),[some 0,some 2,none,some 5,some 3]),((4, 5),[some 0,some 4,none,some 5,some 3])],[]⟩,5,by decide +kernel,Credit.window fan03 6 (by decide) (by decide) rfl (by decide +kernel) fan03_valid6 fan03_bound6⟩
  · exact Or.inr ⟨⟨[0, 1, 2, 4, 5],[1, 2, 0, 4, 5],[((0, 1),[some 0,none,some 1,some 2,some 3]),((0, 2),[some 0,none,some 2,some 1,some 3]),((0, 4),[some 0,none,some 4,some 5,some 3]),((0, 5),[some 0,none,some 5,some 4,some 3]),((1, 2),[some 0,some 1,none,some 2,some 3]),((1, 4),[some 0,some 1,none,some 4,some 3]),((1, 5),[some 0,some 1,none,some 5,some 3]),((2, 4),[some 0,some 2,none,some 4,some 3]),((2, 5),[some 0,some 2,none,some 5,some 3]),((4, 5),[some 0,some 4,none,some 5,some 3])],[]⟩,5,by decide +kernel,Credit.carrier (by decide)⟩
  · exact Or.inr ⟨⟨[1, 2, 4, 5],[1, 2, 0, 4, 3, 5],[((1, 2),[some 0,some 1,none,some 2,some 3]),((1, 4),[some 0,some 1,none,some 4,some 3]),((1, 5),[some 0,some 1,none,some 5,some 3]),((2, 4),[some 0,some 2,none,some 4,some 3]),((2, 5),[some 0,some 2,none,some 5,some 3]),((4, 5),[some 0,some 4,none,some 5,some 3])],[]⟩,5,by decide +kernel,Credit.window fan03 6 (by decide) (by decide) rfl (by decide +kernel) fan03_valid6 fan03_bound6⟩
  · exact Or.inr ⟨⟨[0, 1, 2, 4, 5],[1, 2, 0, 4, 5],[((0, 1),[some 0,none,some 1,some 2,some 3]),((0, 2),[some 0,none,some 2,some 1,some 3]),((0, 4),[some 0,none,some 4,some 5,some 3]),((0, 5),[some 0,none,some 5,some 4,some 3]),((1, 2),[some 0,some 1,none,some 2,some 3]),((1, 4),[some 0,some 1,none,some 4,some 3]),((1, 5),[some 0,some 1,none,some 5,some 3]),((2, 4),[some 0,some 2,none,some 4,some 3]),((2, 5),[some 0,some 2,none,some 5,some 3]),((4, 5),[some 0,some 4,none,some 5,some 3])],[]⟩,5,by decide +kernel,Credit.carrier (by decide)⟩
  · exact Or.inr ⟨⟨[0, 1, 2, 4],[0, 1, 2, 3, 4],[((0, 1),[some 0,none,some 1,some 2,some 3]),((0, 2),[some 0,none,some 2,some 1,some 4,some 3]),((0, 4),[some 0,none,some 4,some 1,some 2,some 3]),((1, 2),[some 0,some 1,none,some 2,some 3]),((1, 4),[some 0,some 1,none,some 4,some 3]),((2, 4),[some 0,some 1,some 2,none,some 4,some 3])],[]⟩,5,by decide +kernel,Credit.carrier (by decide)⟩
  · exact Or.inl ⟨[0, 1, 4, 5, 3],by decide +kernel⟩
  · exact Or.inr ⟨⟨[0, 1, 2, 4],[0, 1, 2, 3, 4],[((0, 1),[some 0,none,some 1,some 2,some 3]),((0, 2),[some 0,none,some 2,some 1,some 4,some 3]),((0, 4),[some 0,none,some 4,some 1,some 2,some 3]),((1, 2),[some 0,some 1,none,some 2,some 3]),((1, 4),[some 0,some 1,none,some 4,some 3]),((2, 4),[some 0,some 1,some 2,none,some 4,some 3])],[]⟩,5,by decide +kernel,Credit.carrier (by decide)⟩
  · exact Or.inl ⟨[0, 1, 4, 5, 3],by decide +kernel⟩
  · exact Or.inr ⟨⟨[0, 1, 2, 4],[0, 1, 2, 3, 4],[((0, 1),[some 0,none,some 1,some 2,some 3]),((0, 2),[some 0,none,some 2,some 1,some 3]),((0, 4),[some 0,none,some 4,some 1,some 3]),((1, 2),[some 0,some 1,none,some 2,some 3]),((1, 4),[some 0,some 1,none,some 4,some 3]),((2, 4),[some 0,some 1,some 2,none,some 4,some 3])],[]⟩,5,by decide +kernel,Credit.carrier (by decide)⟩
  · exact Or.inl ⟨[0, 1, 4, 5, 3],by decide +kernel⟩
  · exact Or.inr ⟨⟨[0, 1, 2, 4],[0, 1, 2, 3, 4],[((0, 1),[some 0,none,some 1,some 2,some 3]),((0, 2),[some 0,none,some 2,some 1,some 3]),((0, 4),[some 0,none,some 4,some 1,some 3]),((1, 2),[some 0,some 1,none,some 2,some 3]),((1, 4),[some 0,some 1,none,some 4,some 3]),((2, 4),[some 0,some 1,some 2,none,some 4,some 3])],[]⟩,4,by decide +kernel,Credit.window fan13 5 (by decide) (by decide) rfl (by decide +kernel) fan13_valid5 fan13_bound5⟩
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
end Erdos556External.Odd29ThreeFanData
