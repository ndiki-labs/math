module
import all Odd34FourFanData

namespace Erdos556External.Odd31FourFanData10
open Odd35LocalRoute Odd35LowData
open Odd34FourFanData (Model Shape graph)
open scoped BigOperators
set_option autoImplicit false

def known (M : Model) (i j : Fin 8) : Bool :=
  if h : i.val<7 ∧ j.val<7 then graph M ⟨i.val,h.1⟩ ⟨j.val,h.2⟩
  else sameEdge i j 1 7

def upper (M : Model) (i j : Fin 8) : Bool :=
  if h : i.val<7 ∧ j.val<7 then graph M ⟨i.val,h.1⟩ ⟨j.val,h.2⟩
  else decide (i≠j)

structure Rule where
  need : List (Fin 8×Fin 8)
  payload : Cover 5

def allowed (R : Rule) (i j : Fin 8) : Bool :=
  R.need.any fun p=>sameEdge i j p.1 p.2

def gain (R : Rule) (x y : Fin 8) : Option (Fin 8)→Option (Fin 8)→Prop
  | some i,some j => allowed R i j=true
  | some i,none | none,some i => i=x ∨ i=y
  | none,none => False

instance (R : Rule) (x y : Fin 8) (i j : Option (Fin 8)) : Decidable (gain R x y i j) := by
  cases i <;> cases j <;> unfold gain <;> infer_instance

def Verified (R : Rule) : Prop :=
  R.payload.rows.Nodup ∧
  (R.payload.rows.all (fun i=>R.payload.carrier.contains i)=true) ∧
  Chain 0 R.payload.carrier (fun i j=>allowed R i j=true) ∧
  (R.payload.rows.all (fun i=>R.payload.rows.all (fun j=>decide (i≠j →
    Detour (q:=4) (some (0:Fin 8)) (some 4) (R.payload.openAt i j) (gain R i j))))=true) ∧
  (R.payload.absent.all fun r=>decide (Detour (q:=4) (0:Fin 8) 4 r.2
    (fun i j=>allowed R i j=true ∨ sameEdge i j r.1.1 r.1.2=true)))=true

instance (R : Rule) : Decidable (Verified R) := by unfold Verified; infer_instance

def counted (M : Model) (R : Rule) (i j : Fin 8) : Bool :=
  upper M i j && !(R.payload.absent.any fun r=>sameEdge i j r.1.1 r.1.2)

def costQ (M : Model) (R : Rule) : Nat :=
  ∑ i : Fin R.payload.rows.length,
    Fintype.card {j : Fin 5 // counted M R (R.payload.atRow i) (Fin.castAdd 3 j)=true}

def costExtra (M : Model) (R : Rule) (j : Fin 3) : Nat :=
  Fintype.card {i : Fin R.payload.rows.length // counted M R (R.payload.atRow i) (Fin.natAdd 5 j)=true}

def Fits (M : Model) (R : Rule) : Prop :=
  (R.need.all fun e=>known M e.1 e.2)=true ∧
  ((R.payload.rows.length=5 ∧ R.payload.carrier.length≤8) ∨
  (R.payload.rows.length=4 ∧ R.payload.carrier.length+costQ M R+∑ j : Fin 3,costExtra M R j≤18))

instance (M : Model) (R : Rule) : Decidable (Fits M R) := by unfold Fits; infer_instance

private def directCatalog : List (List (Fin 8)) := [[0, 1, 2, 5, 6, 4], [0, 6, 2, 1, 3, 4], [0, 1, 3, 2, 5, 4], [0, 5, 6, 2, 3, 4], [0, 1, 5, 3, 2, 4], [0, 3, 2, 1, 5, 4], [0, 5, 3, 2, 1, 4], [0, 1, 5, 6, 3, 4], [0, 2, 1, 5, 3, 4], [0, 2, 1, 5, 6, 4], [0, 5, 3, 1, 2, 4], [0, 2, 3, 1, 5, 4], [0, 5, 6, 3, 2, 4]]
set_option maxHeartbeats 0 in
private def paidCatalog : List Rule := [
  ⟨[(0, 1), (0, 5), (1, 2), (1, 7), (2, 3), (2, 5), (2, 6), (3, 4)],⟨[0, 1, 5, 6],[1, 0, 5, 2, 6],[((0,1),[some 0,none,some 1,some 2,some 3,some 4]),((0,5),[some 0,none,some 5,some 2,some 3,some 4]),((0,6),[some 0,none,some 6,some 2,some 3,some 4]),((1,5),[some 0,some 1,none,some 5,some 2,some 3,some 4]),((1,6),[some 0,some 1,none,some 6,some 2,some 3,some 4]),((5,6),[some 0,some 5,none,some 6,some 2,some 3,some 4])],[((0,7),[0, 7, 1, 2, 3, 4]),((5,7),[0, 1, 7, 5, 2, 3, 4]),((6,7),[0, 1, 7, 6, 2, 3, 4])]⟩⟩,
  ⟨[(0, 1), (0, 3), (1, 2), (2, 3), (2, 6), (4, 5), (4, 6)],⟨[1, 2, 3, 5, 6],[1, 0, 3, 2, 6, 4, 5],[((1,2),[some 0,some 1,none,some 2,some 6,some 4]),((1,3),[some 0,some 1,none,some 3,some 2,some 6,some 4]),((1,5),[some 0,some 3,some 2,some 1,none,some 5,some 4]),((1,6),[some 0,some 3,some 2,some 1,none,some 6,some 4]),((2,3),[some 0,some 3,none,some 2,some 6,some 4]),((2,5),[some 0,some 1,some 2,none,some 5,some 4]),((2,6),[some 0,some 1,some 2,none,some 6,some 4]),((3,5),[some 0,some 1,some 2,some 3,none,some 5,some 4]),((3,6),[some 0,some 1,some 2,some 3,none,some 6,some 4]),((5,6),[some 0,some 1,some 2,some 6,none,some 5,some 4])],[]⟩⟩,
  ⟨[(0, 1), (0, 5), (1, 2), (2, 3), (2, 5), (3, 4), (4, 5), (4, 6)],⟨[1, 2, 3, 5, 6],[1, 0, 5, 2, 3, 4, 6],[((1,2),[some 0,some 1,none,some 2,some 3,some 4]),((1,3),[some 0,some 1,none,some 3,some 2,some 5,some 4]),((1,5),[some 0,some 1,none,some 5,some 2,some 3,some 4]),((1,6),[some 0,some 5,some 2,some 1,none,some 6,some 4]),((2,3),[some 0,some 1,some 2,none,some 3,some 4]),((2,5),[some 0,some 1,some 2,none,some 5,some 4]),((2,6),[some 0,some 1,some 2,none,some 6,some 4]),((3,5),[some 0,some 1,some 2,some 3,none,some 5,some 4]),((3,6),[some 0,some 1,some 2,some 3,none,some 6,some 4]),((5,6),[some 0,some 1,some 2,some 5,none,some 6,some 4])],[]⟩⟩,
  ⟨[(0, 1), (1, 2), (1, 7), (2, 3), (3, 4), (4, 5), (4, 6), (5, 6)],⟨[2, 3, 5, 7],[5, 4, 3, 2, 1, 7],[((2,3),[some 0,some 1,some 2,none,some 3,some 4]),((2,5),[some 0,some 1,some 2,none,some 5,some 4]),((2,7),[some 0,some 1,some 7,none,some 2,some 3,some 4]),((3,5),[some 0,some 1,some 2,some 3,none,some 5,some 4]),((3,7),[some 0,some 1,some 7,none,some 3,some 4]),((5,7),[some 0,some 1,some 7,none,some 5,some 4])],[((2,7),[0, 1, 7, 2, 3, 4]),((5,7),[0, 1, 7, 5, 6, 4]),((6,7),[0, 1, 7, 6, 5, 4]),((0,7),[0, 7, 1, 2, 3, 4])]⟩⟩,
  ⟨[(0, 1), (0, 5), (1, 2), (1, 7), (2, 3), (2, 4), (3, 4), (4, 5)],⟨[1, 2, 3, 5],[1, 2, 3, 4, 5],[((1,2),[some 0,some 1,none,some 2,some 3,some 4]),((1,3),[some 0,some 1,none,some 3,some 2,some 4]),((1,5),[some 0,some 5,none,some 1,some 2,some 4]),((2,3),[some 0,some 1,some 2,none,some 3,some 4]),((2,5),[some 0,some 1,some 2,none,some 5,some 4]),((3,5),[some 0,some 5,none,some 3,some 2,some 4])],[((2,7),[0, 1, 7, 2, 3, 4]),((3,7),[0, 1, 7, 3, 2, 4])]⟩⟩,
  ⟨[(0, 1), (0, 6), (1, 2), (2, 3), (2, 5), (2, 6), (3, 4), (4, 5)],⟨[0, 1, 3, 5, 6],[1, 0, 6, 2, 3, 4, 5],[((0,1),[some 0,none,some 1,some 2,some 3,some 4]),((0,3),[some 0,none,some 3,some 2,some 5,some 4]),((0,5),[some 0,none,some 5,some 2,some 3,some 4]),((0,6),[some 0,none,some 6,some 2,some 3,some 4]),((1,3),[some 0,some 1,none,some 3,some 2,some 5,some 4]),((1,5),[some 0,some 1,none,some 5,some 2,some 3,some 4]),((1,6),[some 0,some 1,none,some 6,some 2,some 3,some 4]),((3,5),[some 0,some 1,some 2,some 3,none,some 5,some 4]),((3,6),[some 0,some 1,some 2,some 6,none,some 3,some 4]),((5,6),[some 0,some 1,some 2,some 6,none,some 5,some 4])],[]⟩⟩,
  ⟨[(0, 1), (0, 5), (1, 2), (1, 7), (2, 3), (3, 4), (4, 5)],⟨[2, 3, 5, 7],[5, 4, 3, 2, 1, 7],[((2,3),[some 0,some 1,some 2,none,some 3,some 4]),((2,5),[some 0,some 1,some 2,none,some 5,some 4]),((2,7),[some 0,some 1,some 7,none,some 2,some 3,some 4]),((3,5),[some 0,some 1,some 2,some 3,none,some 5,some 4]),((3,7),[some 0,some 1,some 7,none,some 3,some 4]),((5,7),[some 0,some 1,some 7,none,some 5,some 4])],[((2,7),[0, 1, 7, 2, 3, 4]),((0,7),[0, 7, 1, 2, 3, 4]),((5,7),[0, 5, 7, 1, 2, 3, 4])]⟩⟩,
  ⟨[(0, 1), (0, 5), (1, 2), (2, 3), (3, 4), (3, 5), (3, 6), (5, 6)],⟨[1, 2, 4, 5, 6],[2, 1, 0, 5, 6, 3, 4],[((1,2),[some 0,some 1,none,some 2,some 3,some 4]),((1,4),[some 0,some 5,some 3,some 2,some 1,none,some 4]),((1,5),[some 0,some 1,none,some 5,some 3,some 4]),((1,6),[some 0,some 1,none,some 6,some 3,some 4]),((2,4),[some 0,some 5,some 3,some 2,none,some 4]),((2,5),[some 0,some 5,none,some 2,some 3,some 4]),((2,6),[some 0,some 1,some 2,none,some 6,some 3,some 4]),((4,5),[some 0,some 1,some 2,some 3,some 5,none,some 4]),((4,6),[some 0,some 5,some 3,some 6,none,some 4]),((5,6),[some 0,some 5,none,some 6,some 3,some 4])],[]⟩⟩,
  ⟨[(0, 1), (1, 2), (1, 5), (1, 7), (2, 3), (3, 4), (3, 5), (3, 6)],⟨[1, 2, 5, 6],[2, 1, 5, 3, 6],[((1,2),[some 0,some 1,none,some 2,some 3,some 4]),((1,5),[some 0,some 1,none,some 5,some 3,some 4]),((1,6),[some 0,some 1,none,some 6,some 3,some 4]),((2,5),[some 0,some 1,some 2,none,some 5,some 3,some 4]),((2,6),[some 0,some 1,some 2,none,some 6,some 3,some 4]),((5,6),[some 0,some 1,some 5,none,some 6,some 3,some 4])],[((2,7),[0, 1, 7, 2, 3, 4]),((5,7),[0, 1, 7, 5, 3, 4]),((6,7),[0, 1, 7, 6, 3, 4])]⟩⟩,
  ⟨[(0, 1), (0, 2), (0, 3), (0, 5), (1, 2), (1, 7), (2, 3), (3, 4), (4, 5)],⟨[1, 2, 3, 5],[1, 2, 3, 0, 5],[((1,2),[some 0,some 1,none,some 2,some 3,some 4]),((1,3),[some 0,some 2,some 1,none,some 3,some 4]),((1,5),[some 0,some 5,none,some 1,some 2,some 3,some 4]),((2,3),[some 0,some 1,some 2,none,some 3,some 4]),((2,5),[some 0,some 5,none,some 2,some 3,some 4]),((3,5),[some 0,some 2,some 3,none,some 5,some 4])],[((2,7),[0, 1, 7, 2, 3, 4]),((3,7),[0, 2, 1, 7, 3, 4]),((5,7),[0, 2, 1, 7, 5, 4])]⟩⟩,
  ⟨[(0, 1), (0, 2), (0, 5), (1, 2), (1, 3), (1, 7), (2, 3), (2, 4), (3, 4), (4, 5), (4, 6)],⟨[2, 3, 5, 7],[5, 0, 2, 3, 1, 7],[((2,3),[some 0,some 1,some 3,none,some 2,some 4]),((2,5),[some 0,some 5,none,some 2,some 3,some 4]),((2,7),[some 0,some 1,some 7,none,some 2,some 4]),((3,5),[some 0,some 5,none,some 3,some 2,some 4]),((3,7),[some 0,some 1,some 7,none,some 3,some 4]),((5,7),[some 0,some 5,none,some 7,some 1,some 3,some 4])],[((2,7),[0, 1, 7, 2, 3, 4]),((3,7),[0, 1, 7, 3, 2, 4]),((5,7),[0, 2, 1, 7, 5, 4]),((6,7),[0, 2, 1, 7, 6, 4]),((4,7),[0, 2, 3, 1, 7, 4])]⟩⟩,
  ⟨[(0, 5), (0, 6), (1, 2), (1, 4), (2, 3), (2, 5), (2, 6), (3, 4)],⟨[0, 1, 3, 5, 6],[1, 4, 3, 2, 5, 0, 6],[((0,1),[some 0,none,some 1,some 2,some 3,some 4]),((0,3),[some 0,none,some 3,some 2,some 1,some 4]),((0,5),[some 0,none,some 5,some 2,some 1,some 4]),((0,6),[some 0,none,some 6,some 2,some 1,some 4]),((1,3),[some 0,some 5,some 2,some 1,none,some 3,some 4]),((1,5),[some 0,some 5,none,some 1,some 2,some 3,some 4]),((1,6),[some 0,some 5,some 2,some 6,none,some 1,some 4]),((3,5),[some 0,some 5,none,some 3,some 2,some 1,some 4]),((3,6),[some 0,some 5,some 2,some 6,none,some 3,some 4]),((5,6),[some 0,some 5,none,some 6,some 2,some 1,some 4])],[]⟩⟩,
  ⟨[(0, 1), (1, 2), (1, 3), (1, 7), (2, 3), (2, 4), (3, 4)],⟨[0, 1, 2, 3],[0, 1, 2, 3],[((0,1),[some 0,none,some 1,some 2,some 3,some 4]),((0,2),[some 0,none,some 2,some 1,some 3,some 4]),((0,3),[some 0,none,some 3,some 1,some 2,some 4]),((1,2),[some 0,some 1,none,some 2,some 3,some 4]),((1,3),[some 0,some 1,none,some 3,some 2,some 4]),((2,3),[some 0,some 1,some 2,none,some 3,some 4])],[((2,7),[0, 1, 7, 2, 3, 4]),((3,7),[0, 1, 7, 3, 2, 4]),((0,7),[0, 7, 1, 2, 3, 4])]⟩⟩,
  ⟨[(0, 1), (0, 5), (1, 2), (2, 3), (3, 4), (3, 5)],⟨[1, 2, 4, 5],[2, 1, 0, 5, 3, 4],[((1,2),[some 0,some 1,none,some 2,some 3,some 4]),((1,4),[some 0,some 5,some 3,some 2,some 1,none,some 4]),((1,5),[some 0,some 1,none,some 5,some 3,some 4]),((2,4),[some 0,some 5,some 3,some 2,none,some 4]),((2,5),[some 0,some 5,none,some 2,some 3,some 4]),((4,5),[some 0,some 1,some 2,some 3,some 5,none,some 4])],[]⟩⟩,
  ⟨[(0, 1), (0, 2), (1, 2), (1, 3), (1, 7), (2, 3), (3, 4)],⟨[1, 2, 3, 4],[1, 2, 3, 4],[((1,2),[some 0,some 1,none,some 2,some 3,some 4]),((1,3),[some 0,some 2,some 1,none,some 3,some 4]),((1,4),[some 0,some 2,some 3,some 1,none,some 4]),((2,3),[some 0,some 1,some 2,none,some 3,some 4]),((2,4),[some 0,some 1,some 3,some 2,none,some 4]),((3,4),[some 0,some 1,some 2,some 3,none,some 4])],[((2,7),[0, 1, 7, 2, 3, 4]),((3,7),[0, 2, 1, 7, 3, 4]),((4,7),[0, 2, 3, 1, 7, 4])]⟩⟩,
  ⟨[(0, 1), (0, 5), (1, 2), (2, 3), (2, 4), (3, 4), (3, 5)],⟨[1, 2, 3, 4, 5],[1, 2, 4, 3, 5],[((1,2),[some 0,some 1,none,some 2,some 3,some 4]),((1,3),[some 0,some 1,none,some 3,some 2,some 4]),((1,4),[some 0,some 5,some 3,some 2,some 1,none,some 4]),((1,5),[some 0,some 1,none,some 5,some 3,some 4]),((2,3),[some 0,some 1,some 2,none,some 3,some 4]),((2,4),[some 0,some 5,some 3,some 2,none,some 4]),((2,5),[some 0,some 5,none,some 2,some 3,some 4]),((3,4),[some 0,some 1,some 2,some 3,none,some 4]),((3,5),[some 0,some 5,none,some 3,some 2,some 4]),((4,5),[some 0,some 1,some 2,some 3,some 5,none,some 4])],[]⟩⟩,
  ⟨[(0, 1), (0, 2), (1, 2), (1, 3), (1, 4), (1, 7), (2, 3), (3, 4), (4, 5), (4, 6)],⟨[2, 3, 4, 7],[2, 3, 4, 1, 7],[((2,3),[some 0,some 1,some 2,none,some 3,some 4]),((2,4),[some 0,some 1,some 3,some 2,none,some 4]),((2,7),[some 0,some 1,some 7,none,some 2,some 3,some 4]),((3,4),[some 0,some 1,some 2,some 3,none,some 4]),((3,7),[some 0,some 1,some 7,none,some 3,some 4]),((4,7),[some 0,some 2,some 1,some 7,none,some 4])],[((2,7),[0, 1, 7, 2, 3, 4]),((3,7),[0, 2, 1, 7, 3, 4]),((5,7),[0, 2, 1, 7, 5, 4]),((6,7),[0, 2, 1, 7, 6, 4]),((4,7),[0, 2, 3, 1, 7, 4]),((0,7),[0, 7, 1, 2, 3, 4])]⟩⟩,
  ⟨[(0, 1), (0, 3), (1, 2), (1, 3), (1, 7), (2, 3), (2, 4), (3, 4), (4, 5), (4, 6)],⟨[0, 2, 3, 7],[0, 3, 2, 1, 7],[((0,2),[some 0,none,some 2,some 1,some 3,some 4]),((0,3),[some 0,none,some 3,some 1,some 2,some 4]),((0,7),[some 0,none,some 7,some 1,some 2,some 4]),((2,3),[some 0,some 1,some 2,none,some 3,some 4]),((2,7),[some 0,some 1,some 7,none,some 2,some 4]),((3,7),[some 0,some 1,some 7,none,some 3,some 4])],[((2,7),[0, 1, 7, 2, 3, 4]),((3,7),[0, 1, 7, 3, 2, 4]),((5,7),[0, 3, 1, 7, 5, 4]),((6,7),[0, 3, 1, 7, 6, 4]),((4,7),[0, 3, 2, 1, 7, 4]),((0,7),[0, 7, 1, 2, 3, 4])]⟩⟩,
  ⟨[(0, 1), (1, 2), (1, 5), (2, 3), (3, 4), (4, 5)],⟨[0, 2, 3, 5],[0, 1, 2, 3, 4, 5],[((0,2),[some 0,none,some 2,some 1,some 5,some 4]),((0,3),[some 0,none,some 3,some 2,some 1,some 5,some 4]),((0,5),[some 0,none,some 5,some 1,some 2,some 3,some 4]),((2,3),[some 0,some 1,some 2,none,some 3,some 4]),((2,5),[some 0,some 1,some 2,none,some 5,some 4]),((3,5),[some 0,some 1,some 5,none,some 3,some 4])],[]⟩⟩,
  ⟨[(0, 1), (0, 2), (1, 2), (1, 5), (2, 3), (3, 4), (4, 5)],⟨[0, 1, 2, 3, 5],[3, 2, 0, 1, 5],[((0,1),[some 0,none,some 1,some 2,some 3,some 4]),((0,2),[some 0,none,some 2,some 1,some 5,some 4]),((0,3),[some 0,none,some 3,some 2,some 1,some 5,some 4]),((0,5),[some 0,none,some 5,some 1,some 2,some 3,some 4]),((1,2),[some 0,some 1,none,some 2,some 3,some 4]),((1,3),[some 0,some 2,some 1,none,some 3,some 4]),((1,5),[some 0,some 2,some 1,none,some 5,some 4]),((2,3),[some 0,some 1,some 2,none,some 3,some 4]),((2,5),[some 0,some 1,some 2,none,some 5,some 4]),((3,5),[some 0,some 1,some 5,none,some 3,some 4])],[]⟩⟩,
  ⟨[(0, 1), (1, 2), (2, 3), (2, 5), (3, 4), (4, 5)],⟨[0, 1, 3, 5],[0, 1, 2, 3, 4, 5],[((0,1),[some 0,none,some 1,some 2,some 3,some 4]),((0,3),[some 0,none,some 3,some 2,some 5,some 4]),((0,5),[some 0,none,some 5,some 2,some 3,some 4]),((1,3),[some 0,some 1,none,some 3,some 2,some 5,some 4]),((1,5),[some 0,some 1,none,some 5,some 2,some 3,some 4]),((3,5),[some 0,some 1,some 2,some 3,none,some 5,some 4])],[]⟩⟩,
  ⟨[(0, 1), (0, 3), (1, 2), (1, 3), (1, 7), (2, 3), (3, 4), (4, 5), (4, 6)],⟨[2, 3, 4, 7],[4, 3, 2, 1, 7],[((2,3),[some 0,some 1,some 2,none,some 3,some 4]),((2,4),[some 0,some 1,some 3,some 2,none,some 4]),((2,7),[some 0,some 1,some 7,none,some 2,some 3,some 4]),((3,4),[some 0,some 1,some 2,some 3,none,some 4]),((3,7),[some 0,some 1,some 7,none,some 3,some 4]),((4,7),[some 0,some 3,some 1,some 7,none,some 4])],[((2,7),[0, 1, 7, 2, 3, 4]),((5,7),[0, 3, 1, 7, 5, 4]),((6,7),[0, 3, 1, 7, 6, 4]),((4,7),[0, 3, 2, 1, 7, 4]),((0,7),[0, 7, 1, 2, 3, 4])]⟩⟩,
  ⟨[(0, 1), (0, 5), (1, 2), (2, 3), (2, 6), (3, 4), (4, 5), (4, 6)],⟨[1, 2, 3, 5, 6],[1, 0, 5, 4, 3, 2, 6],[((1,2),[some 0,some 1,none,some 2,some 3,some 4]),((1,3),[some 0,some 1,none,some 3,some 2,some 6,some 4]),((1,5),[some 0,some 5,none,some 1,some 2,some 3,some 4]),((1,6),[some 0,some 1,none,some 6,some 2,some 3,some 4]),((2,3),[some 0,some 1,some 2,none,some 3,some 4]),((2,5),[some 0,some 1,some 2,none,some 5,some 4]),((2,6),[some 0,some 1,some 2,none,some 6,some 4]),((3,5),[some 0,some 1,some 2,some 3,none,some 5,some 4]),((3,6),[some 0,some 1,some 2,some 3,none,some 6,some 4]),((5,6),[some 0,some 1,some 2,some 6,none,some 5,some 4])],[]⟩⟩,
  ⟨[(0, 1), (0, 4), (0, 5), (1, 2), (1, 7), (2, 3), (3, 4), (3, 5)],⟨[1, 2, 4, 5],[1, 2, 3, 4, 0, 5],[((1,2),[some 0,some 1,none,some 2,some 3,some 4]),((1,4),[some 0,some 5,some 3,some 2,some 1,none,some 4]),((1,5),[some 0,some 1,none,some 5,some 3,some 4]),((2,4),[some 0,some 5,some 3,some 2,none,some 4]),((2,5),[some 0,some 5,none,some 2,some 3,some 4]),((4,5),[some 0,some 1,some 2,some 3,some 5,none,some 4])],[((2,7),[0, 1, 7, 2, 3, 4])]⟩⟩,
  ⟨[(0, 1), (0, 2), (0, 5), (1, 2), (1, 3), (1, 7), (2, 3), (2, 4), (3, 4), (4, 5), (4, 6), (5, 6)],⟨[2, 3, 5, 7],[5, 0, 2, 3, 1, 7],[((2,3),[some 0,some 1,some 3,none,some 2,some 4]),((2,5),[some 0,some 5,none,some 2,some 3,some 4]),((2,7),[some 0,some 1,some 7,none,some 2,some 4]),((3,5),[some 0,some 5,none,some 3,some 2,some 4]),((3,7),[some 0,some 1,some 7,none,some 3,some 4]),((5,7),[some 0,some 5,none,some 7,some 1,some 3,some 4])],[((2,7),[0, 1, 7, 2, 3, 4]),((3,7),[0, 1, 7, 3, 2, 4]),((5,7),[0, 1, 7, 5, 6, 4]),((6,7),[0, 1, 7, 6, 5, 4]),((4,7),[0, 2, 3, 1, 7, 4]),((0,7),[0, 7, 1, 2, 3, 4])]⟩⟩,
  ⟨[(0, 1), (0, 3), (0, 5), (1, 2), (1, 4), (1, 7), (2, 3), (2, 4), (3, 4), (4, 5), (4, 6), (5, 6)],⟨[2, 3, 5, 7],[5, 0, 3, 2, 1, 7],[((2,3),[some 0,some 3,none,some 2,some 1,some 4]),((2,5),[some 0,some 5,none,some 2,some 1,some 4]),((2,7),[some 0,some 3,some 2,none,some 7,some 1,some 4]),((3,5),[some 0,some 5,none,some 3,some 2,some 1,some 4]),((3,7),[some 0,some 3,none,some 7,some 1,some 4]),((5,7),[some 0,some 5,none,some 7,some 1,some 4])],[((2,7),[0, 1, 7, 2, 3, 4]),((3,7),[0, 1, 7, 3, 2, 4]),((5,7),[0, 1, 7, 5, 6, 4]),((6,7),[0, 1, 7, 6, 5, 4]),((4,7),[0, 3, 2, 1, 7, 4])]⟩⟩,
  ⟨[(0, 1), (0, 2), (1, 2), (1, 7), (2, 3), (2, 5), (3, 4), (4, 5)],⟨[0, 1, 3, 5],[0, 1, 2, 3, 4, 5],[((0,1),[some 0,none,some 1,some 2,some 3,some 4]),((0,3),[some 0,none,some 3,some 2,some 5,some 4]),((0,5),[some 0,none,some 5,some 2,some 3,some 4]),((1,3),[some 0,some 1,none,some 3,some 2,some 5,some 4]),((1,5),[some 0,some 1,none,some 5,some 2,some 3,some 4]),((3,5),[some 0,some 1,some 2,some 3,none,some 5,some 4])],[((3,7),[0, 2, 1, 7, 3, 4])]⟩⟩,
  ⟨[(0, 1), (0, 5), (1, 2), (2, 3), (2, 5), (2, 6), (3, 4), (4, 6)],⟨[0, 1, 3, 5, 6],[1, 0, 5, 2, 3, 4, 6],[((0,1),[some 0,none,some 1,some 2,some 3,some 4]),((0,3),[some 0,none,some 3,some 2,some 6,some 4]),((0,5),[some 0,none,some 5,some 2,some 3,some 4]),((0,6),[some 0,none,some 6,some 2,some 3,some 4]),((1,3),[some 0,some 1,none,some 3,some 2,some 6,some 4]),((1,5),[some 0,some 1,none,some 5,some 2,some 3,some 4]),((1,6),[some 0,some 1,none,some 6,some 2,some 3,some 4]),((3,5),[some 0,some 1,some 2,some 5,none,some 3,some 4]),((3,6),[some 0,some 1,some 2,some 3,none,some 6,some 4]),((5,6),[some 0,some 1,some 2,some 5,none,some 6,some 4])],[]⟩⟩,
  ⟨[(0, 1), (0, 2), (1, 2), (1, 7), (2, 3), (2, 4), (3, 4), (4, 5), (4, 6), (5, 6)],⟨[1, 2, 3, 5],[1, 2, 3, 4, 5],[((1,2),[some 0,some 1,none,some 2,some 3,some 4]),((1,3),[some 0,some 1,none,some 3,some 2,some 4]),((1,5),[some 0,some 2,some 1,none,some 5,some 4]),((2,3),[some 0,some 1,some 2,none,some 3,some 4]),((2,5),[some 0,some 1,some 2,none,some 5,some 4]),((3,5),[some 0,some 2,some 3,none,some 5,some 4])],[((2,7),[0, 1, 7, 2, 3, 4]),((3,7),[0, 1, 7, 3, 2, 4]),((5,7),[0, 1, 7, 5, 6, 4])]⟩⟩,
  ⟨[(0, 1), (0, 4), (0, 5), (0, 6), (1, 2), (1, 3), (1, 4), (1, 7), (2, 3), (2, 4), (3, 4)],⟨[0, 2, 3, 7],[0, 4, 2, 3, 1, 7],[((0,2),[some 0,none,some 2,some 3,some 1,some 4]),((0,3),[some 0,none,some 3,some 1,some 2,some 4]),((0,7),[some 0,none,some 7,some 1,some 2,some 4]),((2,3),[some 0,some 1,some 3,none,some 2,some 4]),((2,7),[some 0,some 1,some 7,none,some 2,some 4]),((3,7),[some 0,some 1,some 7,none,some 3,some 2,some 4])],[((2,7),[0, 1, 7, 2, 3, 4]),((3,7),[0, 1, 7, 3, 2, 4]),((5,7),[0, 5, 7, 1, 2, 4]),((6,7),[0, 6, 7, 1, 2, 4]),((0,7),[0, 7, 1, 2, 3, 4])]⟩⟩,
  ⟨[(0, 1), (1, 2), (1, 3), (1, 5), (1, 7), (2, 3), (3, 4), (4, 5)],⟨[0, 2, 3, 5],[0, 1, 2, 3, 4, 5],[((0,2),[some 0,none,some 2,some 1,some 3,some 4]),((0,3),[some 0,none,some 3,some 1,some 5,some 4]),((0,5),[some 0,none,some 5,some 1,some 3,some 4]),((2,3),[some 0,some 1,some 2,none,some 3,some 4]),((2,5),[some 0,some 1,some 2,none,some 5,some 4]),((3,5),[some 0,some 1,some 3,none,some 5,some 4])],[((2,7),[0, 1, 7, 2, 3, 4])]⟩⟩,
  ⟨[(0, 1), (1, 2), (1, 5), (1, 7), (2, 3), (2, 4), (3, 4), (4, 5)],⟨[0, 1, 2, 3],[0, 1, 2, 3],[((0,1),[some 0,none,some 1,some 2,some 3,some 4]),((0,2),[some 0,none,some 2,some 1,some 5,some 4]),((0,3),[some 0,none,some 3,some 2,some 1,some 5,some 4]),((1,2),[some 0,some 1,none,some 2,some 3,some 4]),((1,3),[some 0,some 1,none,some 3,some 2,some 4]),((2,3),[some 0,some 1,some 2,none,some 3,some 4])],[((2,7),[0, 1, 7, 2, 3, 4]),((3,7),[0, 1, 7, 3, 2, 4])]⟩⟩,
  ⟨[(0, 1), (1, 2), (1, 4), (1, 7), (2, 3), (2, 5), (3, 4), (4, 5)],⟨[0, 1, 3, 5],[0, 1, 2, 3, 4, 5],[((0,1),[some 0,none,some 1,some 2,some 3,some 4]),((0,3),[some 0,none,some 3,some 2,some 1,some 4]),((0,5),[some 0,none,some 5,some 2,some 1,some 4]),((1,3),[some 0,some 1,none,some 3,some 2,some 5,some 4]),((1,5),[some 0,some 1,none,some 5,some 2,some 3,some 4]),((3,5),[some 0,some 1,some 2,some 3,none,some 5,some 4])],[((0,7),[0, 7, 1, 2, 3, 4])]⟩⟩,
  ⟨[(0, 1), (0, 2), (1, 2), (1, 4), (1, 7), (2, 3), (2, 5), (3, 4), (4, 5)],⟨[0, 1, 3, 5],[0, 1, 2, 3, 4, 5],[((0,1),[some 0,none,some 1,some 2,some 3,some 4]),((0,3),[some 0,none,some 3,some 2,some 1,some 4]),((0,5),[some 0,none,some 5,some 2,some 1,some 4]),((1,3),[some 0,some 1,none,some 3,some 2,some 5,some 4]),((1,5),[some 0,some 1,none,some 5,some 2,some 3,some 4]),((3,5),[some 0,some 1,some 2,some 3,none,some 5,some 4])],[((3,7),[0, 2, 1, 7, 3, 4]),((5,7),[0, 2, 1, 7, 5, 4])]⟩⟩,
  ⟨[(0, 1), (0, 2), (0, 4), (1, 2), (1, 3), (1, 7), (2, 3), (3, 4), (3, 5)],⟨[1, 2, 4, 5],[1, 2, 0, 4, 3, 5],[((1,2),[some 0,some 2,none,some 1,some 3,some 4]),((1,4),[some 0,some 2,some 3,some 1,none,some 4]),((1,5),[some 0,some 2,some 1,none,some 5,some 3,some 4]),((2,4),[some 0,some 1,some 3,some 2,none,some 4]),((2,5),[some 0,some 2,none,some 5,some 3,some 4]),((4,5),[some 0,some 1,some 3,some 5,none,some 4])],[((2,7),[0, 1, 7, 2, 3, 4]),((5,7),[0, 1, 7, 5, 3, 4])]⟩⟩,
  ⟨[(0, 1), (0, 3), (0, 5), (1, 2), (1, 7), (2, 3), (3, 4), (4, 5)],⟨[2, 3, 5, 7],[5, 0, 3, 2, 1, 7],[((2,3),[some 0,some 1,some 2,none,some 3,some 4]),((2,5),[some 0,some 5,none,some 2,some 3,some 4]),((2,7),[some 0,some 1,some 7,none,some 2,some 3,some 4]),((3,5),[some 0,some 1,some 2,some 3,none,some 5,some 4]),((3,7),[some 0,some 1,some 7,none,some 3,some 4]),((5,7),[some 0,some 1,some 7,none,some 5,some 4])],[((2,7),[0, 1, 7, 2, 3, 4]),((4,7),[0, 3, 2, 1, 7, 4]),((0,7),[0, 7, 1, 2, 3, 4]),((5,7),[0, 3, 2, 1, 7, 5, 4])]⟩⟩,
  ⟨[(0, 1), (0, 2), (1, 2), (1, 3), (1, 7), (2, 3), (3, 4), (4, 5), (4, 6), (5, 6)],⟨[2, 3, 4, 7],[4, 3, 2, 1, 7],[((2,3),[some 0,some 1,some 2,none,some 3,some 4]),((2,4),[some 0,some 1,some 3,some 2,none,some 4]),((2,7),[some 0,some 1,some 7,none,some 2,some 3,some 4]),((3,4),[some 0,some 1,some 2,some 3,none,some 4]),((3,7),[some 0,some 1,some 7,none,some 3,some 4]),((4,7),[some 0,some 2,some 1,some 7,none,some 4])],[((2,7),[0, 1, 7, 2, 3, 4]),((5,7),[0, 1, 7, 5, 6, 4]),((6,7),[0, 1, 7, 6, 5, 4]),((3,7),[0, 2, 1, 7, 3, 4]),((4,7),[0, 2, 3, 1, 7, 4])]⟩⟩,
  ⟨[(0, 1), (0, 3), (0, 5), (1, 2), (1, 4), (1, 7), (2, 3), (3, 4), (4, 5), (4, 6), (5, 6)],⟨[2, 3, 5, 7],[5, 0, 3, 2, 1, 7],[((2,3),[some 0,some 3,none,some 2,some 1,some 4]),((2,5),[some 0,some 5,none,some 2,some 1,some 4]),((2,7),[some 0,some 3,some 2,none,some 7,some 1,some 4]),((3,5),[some 0,some 5,none,some 3,some 2,some 1,some 4]),((3,7),[some 0,some 3,none,some 7,some 1,some 4]),((5,7),[some 0,some 5,none,some 7,some 1,some 4])],[((2,7),[0, 1, 7, 2, 3, 4]),((5,7),[0, 1, 7, 5, 6, 4]),((6,7),[0, 1, 7, 6, 5, 4]),((4,7),[0, 3, 2, 1, 7, 4]),((0,7),[0, 7, 1, 2, 3, 4])]⟩⟩,
  ⟨[(0, 1), (0, 4), (1, 2), (1, 3), (1, 4), (1, 7), (2, 3), (2, 4), (3, 4), (4, 5), (4, 6), (5, 6)],⟨[0, 2, 3, 7],[0, 4, 2, 3, 1, 7],[((0,2),[some 0,none,some 2,some 3,some 1,some 4]),((0,3),[some 0,none,some 3,some 1,some 2,some 4]),((0,7),[some 0,none,some 7,some 1,some 2,some 4]),((2,3),[some 0,some 1,some 3,none,some 2,some 4]),((2,7),[some 0,some 1,some 7,none,some 2,some 4]),((3,7),[some 0,some 1,some 7,none,some 3,some 2,some 4])],[((2,7),[0, 1, 7, 2, 3, 4]),((3,7),[0, 1, 7, 3, 2, 4]),((5,7),[0, 1, 7, 5, 6, 4]),((6,7),[0, 1, 7, 6, 5, 4]),((0,7),[0, 7, 1, 2, 3, 4])]⟩⟩,
  ⟨[(0, 1), (1, 2), (1, 3), (1, 5), (1, 7), (2, 3), (2, 4), (3, 4), (4, 5)],⟨[0, 2, 3, 5],[0, 1, 2, 3, 4, 5],[((0,2),[some 0,none,some 2,some 1,some 3,some 4]),((0,3),[some 0,none,some 3,some 1,some 2,some 4]),((0,5),[some 0,none,some 5,some 1,some 2,some 4]),((2,3),[some 0,some 1,some 2,none,some 3,some 4]),((2,5),[some 0,some 1,some 2,none,some 5,some 4]),((3,5),[some 0,some 1,some 3,none,some 5,some 4])],[((2,7),[0, 1, 7, 2, 3, 4]),((3,7),[0, 1, 7, 3, 2, 4])]⟩⟩
]

def Direct (M : Model) (order : List (Fin 8)) : Prop :=
  Detour (q:=4) 0 4 order (fun i j=>known M i j=true)

instance (M : Model) (order : List (Fin 8)) : Decidable (Direct M order) := by
  unfold Direct
  infer_instance

private def found (M : Model) : Prop :=
  (∃ order∈directCatalog,Direct M order) ∨ (∃ R∈paidCatalog,Fits M R)

private instance (M : Model) : Decidable (found M) := by unfold found; infer_instance

private def checks (n : Nat) (b : Fin 7) : Bool :=
  (Odd35StockSets.enumerate n (List.finRange 6)).all fun row =>
    decide (∀ (c : Fin 7) (cross : Bool),
      let M : Model := ⟨row.toFinset,b,c,cross⟩
      Shape M → found M)

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private theorem audit (n : Nat) (h : n≤6) (b : Fin 7) : checks n b=true := by
  have sizes : n=0 ∨ n=1 ∨ n=2 ∨ n=3 ∨ n=4 ∨ n=5 ∨ n=6 := by omega
  have cases : b=0 ∨ b=1 ∨ b=2 ∨ b=3 ∨ b=4 ∨ b=5 ∨ b=6 := by omega
  rcases sizes with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    rcases cases with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide +kernel

theorem choose (M : Model) (shape : Shape M) :
    (∃ order,Direct M order) ∨ (∃ R,Verified R ∧ Fits M R) := by
  obtain ⟨row,inEnum,eq⟩ := Odd35StockSets.covers M.chords.card (List.finRange 6) M.chords rfl
    (fun i _=>List.mem_finRange i)
  have small := M.chords.card_le_univ
  rw [Fintype.card_fin] at small
  have done := of_decide_eq_true (List.all_eq_true.mp (audit M.chords.card small M.b) row inEnum)
  have result := done M.c M.cross (by cases M; simpa only [eq] using shape)
  cases M with
  | mk chords b c cross =>
    change row.toFinset=chords at eq
    rcases result with ⟨order,_,r⟩|⟨R,inCat,fit⟩
    · exact .inl ⟨order,by simpa only [eq] using r⟩
    · have verified : (paidCatalog.all fun R=>decide (Verified R))=true := by decide +kernel
      exact .inr ⟨R,of_decide_eq_true (List.all_eq_true.mp verified R inCat),by simpa only [eq] using fit⟩

#print axioms choose
end Erdos556External.Odd31FourFanData10
