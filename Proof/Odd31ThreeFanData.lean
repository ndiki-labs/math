module
import all Odd34FanPhysical

namespace Erdos556External.Odd31ThreeFanData
open Odd35LowPattern Odd34FanData Odd35LocalRoute
open scoped BigOperators
set_option autoImplicit false

abbrev Tag := Label 3
abbrev Edges := List (Tag × Tag)

def routeEdges (mode : Fin 3) (a b c d : Bool) : Edges :=
  let (i,j) := ends (q:=3) 0 mode
  [(0,1),(1,2),(2,3),(Fin.castAdd 2 i,4),(Fin.castAdd 2 j,4),
    (Fin.castAdd 2 i,5),(Fin.castAdd 2 j,5)] ++
    (if a then [(0,2)] else []) ++ (if b then [(1,3)] else []) ++
    (if c then [(0,3)] else []) ++ (if d then [(4,5)] else [])

def link (E : Edges) (i j : Tag) : Prop := (i,j)∈E ∨ (j,i)∈E

instance (E : Edges) (i j : Tag) : Decidable (link E i j) := by
  unfold link
  infer_instance

def withOne (E : Edges) (i j : Tag) : Option Tag → Option Tag → Prop
  | some x, some y => link E x y
  | none, some x | some x, none => x=i ∨ x=j
  | none, none => False

instance (E : Edges) (i j : Tag) (x y : Option Tag) : Decidable (withOne E i j x y) := by
  cases x <;> cases y <;> simp only [withOne] <;> infer_instance

def costQ (E : Edges) (W : Cover 3) : Nat :=
  ∑ i : Fin W.rows.length, Fintype.card {j : Core 3 // link E (W.atRow i) (Fin.castAdd 2 j)}

def costExterior (E : Edges) (W : Cover 3) (j : Fin 2) : Nat :=
  Fintype.card {i : Fin W.rows.length // link E (W.atRow i) (extTag 3 j)}

def Valid (E : Edges) (W : Cover 3) : Prop :=
  W.rows.Nodup ∧
  (W.rows.all (fun i=>W.carrier.contains i)=true) ∧
  Chain 0 W.carrier (link E) ∧
  (W.rows.all (fun i=>W.rows.all (fun j=>decide (i≠j →
    Detour (q:=3) (some (0:Tag)) (some (3:Tag)) (W.openAt i j) (withOne E i j))))=true) ∧
  ((W.rows.length=5 ∧ W.carrier.length≤9) ∨
    (W.rows.length=4 ∧ W.carrier.length+costQ E W+costExterior E W 0+costExterior E W 1≤16))

instance (E : Edges) (W : Cover 3) : Decidable (Valid E W) := by
  unfold Valid
  infer_instance

def Result (E : Edges) : Prop :=
  (∃ order,Detour (q:=3) 0 3 order (link E)) ∨ (∃ W : Cover 3,Valid E W)

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
theorem choose (mode : Fin 3) (a b c d : Bool) (rich : a=true ∨ b=true) :
    Result (routeEdges mode a b c d) := by
  have branches : mode=0 ∨ mode=1 ∨ mode=2 := by omega
  rcases branches with rfl|rfl|rfl <;> cases a <;> cases b <;> cases c <;> cases d
  all_goals try solve | simp at rich
  · exact Or.inl ⟨[0, 4, 2, 1, 3],by decide +kernel⟩
  · exact Or.inl ⟨[0, 4, 2, 1, 3],by decide +kernel⟩
  · exact Or.inl ⟨[0, 4, 2, 1, 3],by decide +kernel⟩
  · exact Or.inl ⟨[0, 4, 2, 1, 3],by decide +kernel⟩
  · exact Or.inr ⟨⟨[0, 1, 4, 5],[1, 0, 4, 2, 5],[((0, 1),[some 0,none,some 1,some 2,some 3]),((0, 4),[some 0,none,some 4,some 2,some 3]),((0, 5),[some 0,none,some 5,some 2,some 3]),((1, 4),[some 0,some 1,none,some 4,some 2,some 3]),((1, 5),[some 0,some 1,none,some 5,some 2,some 3]),((4, 5),[some 0,some 4,none,some 5,some 2,some 3])],[]⟩,by decide +kernel⟩
  · exact Or.inl ⟨[0, 4, 5, 2, 3],by decide +kernel⟩
  · exact Or.inr ⟨⟨[0, 1, 4, 5],[1, 0, 4, 2, 5],[((0, 1),[some 0,none,some 1,some 2,some 3]),((0, 4),[some 0,none,some 4,some 2,some 3]),((0, 5),[some 0,none,some 5,some 2,some 3]),((1, 4),[some 0,some 1,none,some 4,some 2,some 3]),((1, 5),[some 0,some 1,none,some 5,some 2,some 3]),((4, 5),[some 0,some 4,none,some 5,some 2,some 3])],[]⟩,by decide +kernel⟩
  · exact Or.inl ⟨[0, 4, 5, 2, 3],by decide +kernel⟩
  · exact Or.inl ⟨[0, 4, 2, 1, 3],by decide +kernel⟩
  · exact Or.inl ⟨[0, 4, 2, 1, 3],by decide +kernel⟩
  · exact Or.inl ⟨[0, 4, 2, 1, 3],by decide +kernel⟩
  · exact Or.inl ⟨[0, 4, 2, 1, 3],by decide +kernel⟩
  · exact Or.inr ⟨⟨[1, 2, 4, 5],[1, 2, 3, 4, 0, 5],[((1, 2),[some 0,some 1,none,some 2,some 3]),((1, 4),[some 0,some 1,none,some 4,some 3]),((1, 5),[some 0,some 1,none,some 5,some 3]),((2, 4),[some 0,some 4,none,some 2,some 3]),((2, 5),[some 0,some 5,none,some 2,some 3]),((4, 5),[some 0,some 4,none,some 5,some 3])],[]⟩,by decide +kernel⟩
  · exact Or.inr ⟨⟨[0, 1, 2, 4, 5],[2, 1, 0, 4, 5],[((0, 1),[some 0,none,some 1,some 2,some 3]),((0, 2),[some 0,none,some 2,some 1,some 3]),((0, 4),[some 0,none,some 4,some 5,some 3]),((0, 5),[some 0,none,some 5,some 4,some 3]),((1, 2),[some 0,some 1,none,some 2,some 3]),((1, 4),[some 0,some 1,none,some 4,some 3]),((1, 5),[some 0,some 1,none,some 5,some 3]),((2, 4),[some 0,some 4,none,some 2,some 3]),((2, 5),[some 0,some 5,none,some 2,some 3]),((4, 5),[some 0,some 4,none,some 5,some 3])],[]⟩,by decide +kernel⟩
  · exact Or.inr ⟨⟨[1, 2, 4, 5],[1, 2, 3, 4, 0, 5],[((1, 2),[some 0,some 1,none,some 2,some 3]),((1, 4),[some 0,some 1,none,some 4,some 3]),((1, 5),[some 0,some 1,none,some 5,some 3]),((2, 4),[some 0,some 4,none,some 2,some 3]),((2, 5),[some 0,some 5,none,some 2,some 3]),((4, 5),[some 0,some 4,none,some 5,some 3])],[]⟩,by decide +kernel⟩
  · exact Or.inr ⟨⟨[0, 1, 2, 4, 5],[2, 1, 0, 4, 5],[((0, 1),[some 0,none,some 1,some 2,some 3]),((0, 2),[some 0,none,some 2,some 1,some 3]),((0, 4),[some 0,none,some 4,some 5,some 3]),((0, 5),[some 0,none,some 5,some 4,some 3]),((1, 2),[some 0,some 1,none,some 2,some 3]),((1, 4),[some 0,some 1,none,some 4,some 3]),((1, 5),[some 0,some 1,none,some 5,some 3]),((2, 4),[some 0,some 4,none,some 2,some 3]),((2, 5),[some 0,some 5,none,some 2,some 3]),((4, 5),[some 0,some 4,none,some 5,some 3])],[]⟩,by decide +kernel⟩
  · exact Or.inr ⟨⟨[1, 2, 4, 5],[1, 2, 0, 4, 3, 5],[((1, 2),[some 0,some 1,none,some 2,some 3]),((1, 4),[some 0,some 1,none,some 4,some 3]),((1, 5),[some 0,some 1,none,some 5,some 3]),((2, 4),[some 0,some 2,none,some 4,some 3]),((2, 5),[some 0,some 2,none,some 5,some 3]),((4, 5),[some 0,some 4,none,some 5,some 3])],[]⟩,by decide +kernel⟩
  · exact Or.inr ⟨⟨[1, 2, 3, 4, 5],[1, 2, 3, 4, 5],[((1, 2),[some 0,some 1,none,some 2,some 3]),((1, 3),[some 0,some 2,some 1,none,some 3]),((1, 4),[some 0,some 1,none,some 4,some 3]),((1, 5),[some 0,some 1,none,some 5,some 3]),((2, 3),[some 0,some 1,some 2,none,some 3]),((2, 4),[some 0,some 2,none,some 4,some 3]),((2, 5),[some 0,some 2,none,some 5,some 3]),((3, 4),[some 0,some 5,some 4,none,some 3]),((3, 5),[some 0,some 4,some 5,none,some 3]),((4, 5),[some 0,some 4,none,some 5,some 3])],[]⟩,by decide +kernel⟩
  · exact Or.inr ⟨⟨[1, 2, 4, 5],[1, 2, 0, 4, 3, 5],[((1, 2),[some 0,some 1,none,some 2,some 3]),((1, 4),[some 0,some 1,none,some 4,some 3]),((1, 5),[some 0,some 1,none,some 5,some 3]),((2, 4),[some 0,some 2,none,some 4,some 3]),((2, 5),[some 0,some 2,none,some 5,some 3]),((4, 5),[some 0,some 4,none,some 5,some 3])],[]⟩,by decide +kernel⟩
  · exact Or.inr ⟨⟨[1, 2, 3, 4, 5],[1, 2, 3, 4, 5],[((1, 2),[some 0,some 1,none,some 2,some 3]),((1, 3),[some 0,some 2,some 1,none,some 3]),((1, 4),[some 0,some 1,none,some 4,some 3]),((1, 5),[some 0,some 1,none,some 5,some 3]),((2, 3),[some 0,some 1,some 2,none,some 3]),((2, 4),[some 0,some 2,none,some 4,some 3]),((2, 5),[some 0,some 2,none,some 5,some 3]),((3, 4),[some 0,some 5,some 4,none,some 3]),((3, 5),[some 0,some 4,some 5,none,some 3]),((4, 5),[some 0,some 4,none,some 5,some 3])],[]⟩,by decide +kernel⟩
  · exact Or.inr ⟨⟨[1, 2, 4, 5],[1, 2, 0, 4, 3, 5],[((1, 2),[some 0,some 1,none,some 2,some 3]),((1, 4),[some 0,some 1,none,some 4,some 3]),((1, 5),[some 0,some 1,none,some 5,some 3]),((2, 4),[some 0,some 2,none,some 4,some 3]),((2, 5),[some 0,some 2,none,some 5,some 3]),((4, 5),[some 0,some 4,none,some 5,some 3])],[]⟩,by decide +kernel⟩
  · exact Or.inr ⟨⟨[0, 1, 2, 4, 5],[1, 2, 0, 4, 5],[((0, 1),[some 0,none,some 1,some 2,some 3]),((0, 2),[some 0,none,some 2,some 1,some 3]),((0, 4),[some 0,none,some 4,some 5,some 3]),((0, 5),[some 0,none,some 5,some 4,some 3]),((1, 2),[some 0,some 1,none,some 2,some 3]),((1, 4),[some 0,some 1,none,some 4,some 3]),((1, 5),[some 0,some 1,none,some 5,some 3]),((2, 4),[some 0,some 2,none,some 4,some 3]),((2, 5),[some 0,some 2,none,some 5,some 3]),((4, 5),[some 0,some 4,none,some 5,some 3])],[]⟩,by decide +kernel⟩
  · exact Or.inr ⟨⟨[1, 2, 4, 5],[1, 2, 0, 4, 3, 5],[((1, 2),[some 0,some 1,none,some 2,some 3]),((1, 4),[some 0,some 1,none,some 4,some 3]),((1, 5),[some 0,some 1,none,some 5,some 3]),((2, 4),[some 0,some 2,none,some 4,some 3]),((2, 5),[some 0,some 2,none,some 5,some 3]),((4, 5),[some 0,some 4,none,some 5,some 3])],[]⟩,by decide +kernel⟩
  · exact Or.inr ⟨⟨[0, 1, 2, 4, 5],[1, 2, 0, 4, 5],[((0, 1),[some 0,none,some 1,some 2,some 3]),((0, 2),[some 0,none,some 2,some 1,some 3]),((0, 4),[some 0,none,some 4,some 5,some 3]),((0, 5),[some 0,none,some 5,some 4,some 3]),((1, 2),[some 0,some 1,none,some 2,some 3]),((1, 4),[some 0,some 1,none,some 4,some 3]),((1, 5),[some 0,some 1,none,some 5,some 3]),((2, 4),[some 0,some 2,none,some 4,some 3]),((2, 5),[some 0,some 2,none,some 5,some 3]),((4, 5),[some 0,some 4,none,some 5,some 3])],[]⟩,by decide +kernel⟩
  · exact Or.inr ⟨⟨[0, 1, 2, 4],[0, 1, 2, 3, 4],[((0, 1),[some 0,none,some 1,some 2,some 3]),((0, 2),[some 0,none,some 2,some 1,some 3]),((0, 4),[some 0,none,some 4,some 1,some 3]),((1, 2),[some 0,some 1,none,some 2,some 3]),((1, 4),[some 0,some 1,none,some 4,some 3]),((2, 4),[some 0,some 1,some 2,none,some 4,some 3])],[]⟩,by decide +kernel⟩
  · exact Or.inl ⟨[0, 1, 4, 5, 3],by decide +kernel⟩
  · exact Or.inr ⟨⟨[0, 1, 2, 4],[0, 1, 2, 3, 4],[((0, 1),[some 0,none,some 1,some 2,some 3]),((0, 2),[some 0,none,some 2,some 1,some 3]),((0, 4),[some 0,none,some 4,some 1,some 3]),((1, 2),[some 0,some 1,none,some 2,some 3]),((1, 4),[some 0,some 1,none,some 4,some 3]),((2, 4),[some 0,some 1,some 2,none,some 4,some 3])],[]⟩,by decide +kernel⟩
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
end Erdos556External.Odd31ThreeFanData
