module
import all Odd36SixDetourMissing
import all Odd29SixFiveLineCharge9
import all Odd32OrdinaryFarNeighbor
import all Odd35LowData
import all Odd35LocalAccounting

namespace Erdos556External.Odd29SixRecruitLeaf9
open SimpleGraph Erdos556.OddWindows PathExtension TwoPathExtension Even47DetourIncidence
open PathDoubleSweep (contacts)
open ThreeSegmentFan (Exterior)
open Odd35LocalRoute
open Odd35LowData (sameEdge)
open scoped Classical BigOperators
set_option autoImplicit false
universe u

structure Plan where
  omitted : Finset (Fin 16)
  anchor : Fin 7
  rows : List (Fin 8)
  carrier : List (Fin 8)
  gains : List ((Fin 8×Fin 8)×List (Option (Fin 8)))

private def graph (M : Finset (Fin 16)) (i j : Fin 7) : Prop :=
  i.val+1=j.val ∨ j.val+1=i.val ∨
    (i≠j ∧ ∃ e : Fin 16,e∉M ∧ Odd39TripleFanOrders.edge e=s(i,j))

private instance (M : Finset (Fin 16)) (i j : Fin 7) : Decidable (graph M i j) := by
  unfold graph
  infer_instance

private theorem graph_sound {V : Type u} (G : SimpleGraph V) (Q : Path G.Adj 7)
    (i j : Fin 7) (edge : graph (Odd36SixDetourMissing.missing G Q) i j) :
    G.Adj (Q.vertex i) (Q.vertex j) := by
  rcases edge with next|prior|⟨ne,e,free,same⟩
  · let k : Fin 6 := ⟨i.val,by have h:=j.isLt;omega⟩
    have left : k.castSucc=i := Fin.ext rfl
    have right : k.succ=j := Fin.ext next
    rw [←left,←right]
    exact Q.step k
  · let k : Fin 6 := ⟨j.val,by have h:=i.isLt;omega⟩
    have left : k.castSucc=j := Fin.ext rfl
    have right : k.succ=i := Fin.ext prior
    rw [←right,←left]
    exact (Q.step k).symm
  exact Odd37SixDetourMissing.physical G Q free ne same

private def known (D : Plan) (i j : Fin 8) : Prop :=
  if h : i.val<7 ∧ j.val<7 then graph D.omitted ⟨i.val,h.1⟩ ⟨j.val,h.2⟩
  else sameEdge i j (Fin.castAdd 1 D.anchor) 7=true

private instance (D : Plan) (i j : Fin 8) : Decidable (known D i j) := by
  unfold known
  split <;> infer_instance

private def withContact (D : Plan) (x y : Fin 8) : Option (Fin 8)→Option (Fin 8)→Prop
  | some a,some b => known D a b
  | none,some a | some a,none => a=x ∨ a=y
  | none,none => False

private instance (D : Plan) (x y : Fin 8) (i j : Option (Fin 8)) : Decidable (withContact D x y i j) := by
  cases i <;> cases j <;> unfold withContact <;> infer_instance

private def row (D : Plan) (i : Fin 5) : Fin 8 := D.rows[i.val]?.getD 0

private def gain (D : Plan) (i j : Fin 8) : List (Option (Fin 8)) :=
  ((D.gains.find? fun r=>sameEdge i j r.1.1 r.1.2).map Prod.snd).getD []

private def PairValid (D : Plan) (i j : Fin 5) : Prop :=
  ((row D j).val<7 ∧ (row D j).val≤(row D i).val+3) ∨
  Detour (q:=6) (some (0:Fin 8)) (some 6) (gain D (row D i) (row D j))
    (withContact D (row D i) (row D j))

private instance (D : Plan) (i j : Fin 5) : Decidable (PairValid D i j) := by
  unfold PairValid
  infer_instance

private def Valid (D : Plan) : Prop :=
  StrictMono (row D) ∧ (∀ i,row D i∈D.carrier) ∧ D.carrier.length≤8 ∧
    Chain 0 D.carrier (known D) ∧ ∀ i j,i<j → PairValid D i j

private instance (D : Plan) : Decidable (Valid D) := by unfold Valid StrictMono; infer_instance


set_option maxHeartbeats 0 in
def leafPlans : List Plan := [
  ⟨{1,3,6,8,10,12,13,15}, 0, [1, 2, 3, 4, 7], [2, 1, 4, 3, 0, 7], [((1,7),[some 0,some 7,none,some 1,some 2,some 3,some 4,some 5,some 6]),((2,7),[some 0,some 7,none,some 2,some 1,some 4,some 3,some 6]),((3,7),[some 0,some 7,none,some 3,some 2,some 1,some 4,some 5,some 6]),((4,7),[some 0,some 7,none,some 4,some 1,some 2,some 3,some 6])]⟩,
  ⟨{1,2,3,4,8,10,11,12,13}, 0, [1, 2, 3, 4, 7], [2, 3, 4, 1, 0, 7], [((1,7),[some 0,some 7,none,some 1,some 2,some 3,some 4,some 6]),((2,7),[some 0,some 7,none,some 2,some 1,some 3,some 4,some 6]),((3,7),[some 0,some 7,none,some 3,some 1,some 4,some 5,some 6]),((4,7),[some 0,some 7,none,some 4,some 1,some 2,some 3,some 6])]⟩,
  ⟨{1,2,3,4,8,11,12,13,14}, 0, [1, 2, 3, 4, 7], [2, 3, 4, 1, 0, 7], [((1,7),[some 0,some 7,none,some 1,some 2,some 3,some 4,some 6]),((2,7),[some 0,some 7,none,some 2,some 1,some 3,some 4,some 6]),((3,7),[some 0,some 7,none,some 3,some 1,some 2,some 4,some 6]),((4,7),[some 0,some 7,none,some 4,some 2,some 3,some 1,some 6])]⟩,
  ⟨{1,2,3,6,8,10,12,13,15}, 0, [1, 2, 3, 4, 7], [2, 3, 4, 1, 0, 7], [((1,7),[some 0,some 7,none,some 1,some 2,some 3,some 4,some 5,some 6]),((2,7),[some 0,some 7,none,some 2,some 1,some 4,some 3,some 6]),((3,7),[some 0,some 7,none,some 3,some 2,some 1,some 4,some 5,some 6]),((4,7),[some 0,some 7,none,some 4,some 1,some 2,some 3,some 6])]⟩,
  ⟨{1,2,3,6,8,12,13,14,15}, 0, [1, 2, 3, 4, 7], [2, 3, 4, 1, 0, 7], [((1,7),[some 0,some 7,none,some 1,some 2,some 4,some 5,some 6]),((2,7),[some 0,some 7,none,some 2,some 1,some 4,some 5,some 6]),((3,7),[some 0,some 7,none,some 3,some 2,some 4,some 1,some 6]),((4,7),[some 0,some 7,none,some 4,some 1,some 2,some 5,some 6])]⟩,
  ⟨{1,3,4,6,8,10,12,13,15}, 0, [1, 2, 3, 4, 7], [2, 1, 4, 3, 0, 7], [((1,7),[some 0,some 7,none,some 1,some 2,some 3,some 4,some 5,some 6]),((2,7),[some 0,some 7,none,some 2,some 1,some 4,some 3,some 6]),((3,7),[some 0,some 7,none,some 3,some 2,some 1,some 4,some 5,some 6]),((4,7),[some 0,some 7,none,some 4,some 1,some 2,some 3,some 6])]⟩,
  ⟨{1,3,4,8,10,11,12,13,15}, 0, [1, 2, 3, 4, 7], [2, 1, 4, 3, 0, 7], [((1,7),[some 0,some 7,none,some 1,some 3,some 4,some 5,some 6]),((2,7),[some 0,some 7,none,some 2,some 1,some 4,some 3,some 6]),((3,7),[some 0,some 7,none,some 3,some 1,some 4,some 5,some 6]),((4,7),[some 0,some 7,none,some 4,some 1,some 2,some 3,some 6])]⟩,
  ⟨{1,3,5,6,8,10,12,13,15}, 0, [1, 2, 3, 4, 7], [2, 1, 4, 3, 0, 7], [((1,7),[some 0,some 7,none,some 1,some 2,some 3,some 4,some 5,some 6]),((2,7),[some 0,some 7,none,some 2,some 1,some 4,some 3,some 6]),((3,7),[some 0,some 7,none,some 3,some 2,some 1,some 4,some 5,some 6]),((4,7),[some 0,some 7,none,some 4,some 1,some 2,some 3,some 6])]⟩,
  ⟨{1,3,6,7,8,9,10,12,15}, 1, [2, 3, 4, 5, 7], [3, 4, 5, 2, 1, 7], [((2,7),[some 0,some 1,some 7,none,some 2,some 3,some 5,some 6]),((3,7),[some 0,some 1,some 7,none,some 3,some 2,some 5,some 6]),((4,7),[some 0,some 1,some 7,none,some 4,some 3,some 5,some 6]),((5,7),[some 0,some 1,some 7,none,some 5,some 2,some 3,some 6])]⟩,
  ⟨{1,3,6,7,8,10,12,13,15}, 0, [1, 2, 3, 4, 7], [4, 3, 2, 1, 0, 7], [((1,7),[some 0,some 7,none,some 1,some 2,some 3,some 4,some 5,some 6]),((2,7),[some 0,some 7,none,some 2,some 3,some 4,some 5,some 6]),((3,7),[some 0,some 7,none,some 3,some 4,some 5,some 2,some 1,some 6]),((4,7),[some 0,some 7,none,some 4,some 3,some 2,some 1,some 6])]⟩,
  ⟨{1,3,6,8,9,10,12,13,15}, 0, [1, 2, 3, 4, 7], [2, 1, 4, 3, 0, 7], [((1,7),[some 0,some 7,none,some 1,some 2,some 3,some 4,some 5,some 6]),((2,7),[some 0,some 7,none,some 2,some 1,some 4,some 3,some 6]),((3,7),[some 0,some 7,none,some 3,some 2,some 1,some 4,some 5,some 6]),((4,7),[some 0,some 7,none,some 4,some 1,some 2,some 3,some 6])]⟩,
  ⟨{1,3,6,8,10,11,12,13,15}, 0, [1, 2, 3, 4, 7], [2, 1, 4, 3, 0, 7], [((1,7),[some 0,some 7,none,some 1,some 2,some 3,some 4,some 5,some 6]),((2,7),[some 0,some 7,none,some 2,some 1,some 4,some 3,some 6]),((3,7),[some 0,some 7,none,some 3,some 2,some 1,some 4,some 5,some 6]),((4,7),[some 0,some 7,none,some 4,some 1,some 2,some 3,some 6])]⟩,
  ⟨{1,3,6,8,10,12,13,14,15}, 0, [1, 2, 3, 4, 7], [2, 1, 4, 3, 0, 7], [((1,7),[some 0,some 7,none,some 1,some 2,some 3,some 4,some 5,some 6]),((2,7),[some 0,some 7,none,some 2,some 1,some 4,some 5,some 6]),((3,7),[some 0,some 7,none,some 3,some 2,some 1,some 4,some 5,some 6]),((4,7),[some 0,some 7,none,some 4,some 1,some 2,some 5,some 6])]⟩,
  ⟨{2,3,6,7,8,9,12,14,15}, 0, [1, 2, 3, 4, 7], [3, 4, 2, 1, 0, 7], [((1,7),[some 0,some 7,none,some 1,some 2,some 3,some 5,some 6]),((2,7),[some 0,some 7,none,some 2,some 3,some 4,some 5,some 6]),((3,7),[some 0,some 7,none,some 3,some 2,some 4,some 5,some 6]),((4,7),[some 0,some 7,none,some 4,some 2,some 3,some 5,some 6])]⟩,
  ⟨{3,6,7,8,9,10,12,14,15}, 1, [2, 3, 4, 5, 7], [3, 4, 5, 2, 1, 7], [((2,7),[some 0,some 1,some 7,none,some 2,some 3,some 5,some 6]),((3,7),[some 0,some 1,some 7,none,some 3,some 2,some 5,some 6]),((4,7),[some 0,some 1,some 7,none,some 4,some 3,some 5,some 6]),((5,7),[some 0,some 3,some 2,some 1,some 7,none,some 5,some 6])]⟩,
  ⟨{1,2,3,4,5,8,10,11,12,13}, 0, [1, 2, 3, 4, 7], [2, 3, 4, 1, 0, 7], [((1,7),[some 0,some 7,none,some 1,some 2,some 3,some 4,some 6]),((2,7),[some 0,some 7,none,some 2,some 1,some 3,some 4,some 6]),((3,7),[some 0,some 7,none,some 3,some 1,some 4,some 5,some 6]),((4,7),[some 0,some 7,none,some 4,some 1,some 2,some 3,some 6])]⟩,
  ⟨{1,2,3,4,5,8,11,12,13,14}, 0, [1, 2, 3, 4, 7], [2, 3, 4, 1, 0, 7], [((1,7),[some 0,some 7,none,some 1,some 2,some 3,some 4,some 6]),((2,7),[some 0,some 7,none,some 2,some 1,some 3,some 4,some 6]),((3,7),[some 0,some 7,none,some 3,some 1,some 2,some 4,some 6]),((4,7),[some 0,some 7,none,some 4,some 2,some 3,some 1,some 6])]⟩,
  ⟨{1,2,3,4,6,8,10,11,12,13}, 0, [1, 2, 3, 4, 7], [2, 3, 4, 1, 0, 7], [((1,7),[some 0,some 7,none,some 1,some 2,some 3,some 4,some 6]),((2,7),[some 0,some 7,none,some 2,some 1,some 4,some 3,some 6]),((3,7),[some 0,some 7,none,some 3,some 2,some 1,some 4,some 6]),((4,7),[some 0,some 7,none,some 4,some 1,some 2,some 3,some 6])]⟩,
  ⟨{1,2,3,4,6,8,10,12,13,15}, 0, [1, 2, 3, 4, 7], [2, 3, 4, 1, 0, 7], [((1,7),[some 0,some 7,none,some 1,some 2,some 3,some 4,some 5,some 6]),((2,7),[some 0,some 7,none,some 2,some 1,some 4,some 3,some 6]),((3,7),[some 0,some 7,none,some 3,some 2,some 1,some 4,some 5,some 6]),((4,7),[some 0,some 7,none,some 4,some 1,some 2,some 3,some 6])]⟩,
  ⟨{1,2,3,4,7,8,9,10,11,12}, 1, [2, 3, 4, 5, 7], [4, 5, 3, 2, 1, 7], [((2,7),[some 0,some 1,some 7,none,some 2,some 3,some 4,some 6]),((3,7),[some 0,some 1,some 7,none,some 3,some 4,some 5,some 6]),((4,7),[some 0,some 1,some 7,none,some 4,some 3,some 5,some 6]),((5,7),[some 0,some 1,some 7,none,some 5,some 3,some 4,some 6])]⟩,
  ⟨{1,2,3,4,7,8,10,11,12,13}, 1, [0, 2, 3, 5, 7], [0, 6, 5, 4, 3, 2, 1, 7], [((0,5),[some 0,none,some 5,some 4,some 3,some 2,some 1,some 6]),((0,7),[some 0,none,some 7,some 1,some 2,some 3,some 4,some 6]),((2,7),[some 0,some 1,some 7,none,some 2,some 3,some 4,some 6]),((3,7),[some 0,some 1,some 7,none,some 3,some 4,some 5,some 6]),((5,7),[some 0,some 1,some 7,none,some 5,some 4,some 3,some 6])]⟩,
  ⟨{1,2,3,4,7,8,11,12,13,14}, 0, [1, 2, 3, 4, 7], [2, 4, 3, 1, 0, 7], [((1,7),[some 0,some 7,none,some 1,some 2,some 3,some 4,some 6]),((2,7),[some 0,some 7,none,some 2,some 1,some 3,some 4,some 6]),((3,7),[some 0,some 7,none,some 3,some 1,some 2,some 4,some 6]),((4,7),[some 0,some 7,none,some 4,some 2,some 3,some 1,some 6])]⟩,
  ⟨{1,2,3,4,8,9,10,11,12,13}, 0, [1, 2, 3, 4, 7], [2, 3, 4, 1, 0, 7], [((1,7),[some 0,some 7,none,some 1,some 2,some 3,some 4,some 6]),((2,7),[some 0,some 7,none,some 2,some 1,some 3,some 4,some 6]),((3,7),[some 0,some 7,none,some 3,some 1,some 4,some 5,some 6]),((4,7),[some 0,some 7,none,some 4,some 1,some 2,some 3,some 6])]⟩,
  ⟨{1,2,3,4,8,9,11,12,13,14}, 2, [3, 4, 5, 6, 7], [5, 6, 4, 3, 2, 7], [((3,7),[some 0,some 1,some 2,some 7,none,some 3,some 4,some 6]),((4,7),[some 0,some 1,some 2,some 7,none,some 4,some 5,some 6]),((5,7),[some 0,some 1,some 2,some 7,none,some 5,some 4,some 6]),((6,7),[some 0,some 1,some 3,some 4,some 2,some 7,none,some 6])]⟩,
  ⟨{1,2,3,4,8,10,11,12,13,14}, 0, [1, 2, 3, 4, 7], [2, 3, 4, 1, 0, 7], [((1,7),[some 0,some 7,none,some 1,some 2,some 3,some 4,some 6]),((2,7),[some 0,some 7,none,some 2,some 1,some 3,some 4,some 6]),((3,7),[some 0,some 7,none,some 3,some 1,some 4,some 5,some 6]),((4,7),[some 0,some 7,none,some 4,some 3,some 2,some 1,some 6])]⟩,
  ⟨{1,2,3,4,8,10,11,12,13,15}, 0, [1, 2, 3, 4, 7], [2, 3, 4, 1, 0, 7], [((1,7),[some 0,some 7,none,some 1,some 3,some 4,some 5,some 6]),((2,7),[some 0,some 7,none,some 2,some 1,some 4,some 3,some 6]),((3,7),[some 0,some 7,none,some 3,some 1,some 4,some 5,some 6]),((4,7),[some 0,some 7,none,some 4,some 1,some 2,some 3,some 6])]⟩,
  ⟨{1,2,3,4,8,11,12,13,14,15}, 0, [1, 2, 3, 4, 7], [2, 3, 4, 1, 0, 7], [((1,7),[some 0,some 7,none,some 1,some 2,some 4,some 5,some 6]),((2,7),[some 0,some 7,none,some 2,some 1,some 4,some 5,some 6]),((3,7),[some 0,some 7,none,some 3,some 1,some 4,some 5,some 6]),((4,7),[some 0,some 7,none,some 4,some 2,some 3,some 1,some 6])]⟩,
  ⟨{1,2,3,5,6,8,10,12,13,15}, 0, [1, 2, 3, 4, 7], [2, 3, 4, 1, 0, 7], [((1,7),[some 0,some 7,none,some 1,some 2,some 3,some 4,some 5,some 6]),((2,7),[some 0,some 7,none,some 2,some 1,some 4,some 3,some 6]),((3,7),[some 0,some 7,none,some 3,some 2,some 1,some 4,some 5,some 6]),((4,7),[some 0,some 7,none,some 4,some 1,some 2,some 3,some 6])]⟩,
  ⟨{1,2,3,6,7,8,9,10,12,15}, 1, [2, 3, 4, 5, 7], [3, 4, 5, 2, 1, 7], [((2,7),[some 0,some 1,some 7,none,some 2,some 3,some 5,some 6]),((3,7),[some 0,some 1,some 7,none,some 3,some 2,some 5,some 6]),((4,7),[some 0,some 1,some 7,none,some 4,some 3,some 5,some 6]),((5,7),[some 0,some 1,some 7,none,some 5,some 2,some 3,some 6])]⟩,
  ⟨{1,2,3,6,7,8,9,12,14,15}, 0, [1, 2, 3, 4, 7], [3, 4, 2, 1, 0, 7], [((1,7),[some 0,some 7,none,some 1,some 2,some 3,some 5,some 6]),((2,7),[some 0,some 7,none,some 2,some 3,some 4,some 5,some 6]),((3,7),[some 0,some 7,none,some 3,some 2,some 4,some 5,some 6]),((4,7),[some 0,some 7,none,some 4,some 2,some 3,some 5,some 6])]⟩,
  ⟨{1,2,3,6,7,8,10,12,13,15}, 0, [1, 2, 3, 4, 7], [4, 3, 2, 1, 0, 7], [((1,7),[some 0,some 7,none,some 1,some 2,some 3,some 4,some 5,some 6]),((2,7),[some 0,some 7,none,some 2,some 3,some 4,some 5,some 6]),((3,7),[some 0,some 7,none,some 3,some 4,some 5,some 2,some 1,some 6]),((4,7),[some 0,some 7,none,some 4,some 3,some 2,some 1,some 6])]⟩,
  ⟨{1,2,3,6,8,9,10,12,13,15}, 0, [1, 2, 3, 4, 7], [2, 3, 4, 1, 0, 7], [((1,7),[some 0,some 7,none,some 1,some 2,some 3,some 4,some 5,some 6]),((2,7),[some 0,some 7,none,some 2,some 1,some 4,some 3,some 6]),((3,7),[some 0,some 7,none,some 3,some 2,some 1,some 4,some 5,some 6]),((4,7),[some 0,some 7,none,some 4,some 1,some 2,some 3,some 6])]⟩,
  ⟨{1,2,3,6,8,10,11,12,13,15}, 0, [1, 2, 3, 4, 7], [2, 3, 4, 1, 0, 7], [((1,7),[some 0,some 7,none,some 1,some 2,some 3,some 4,some 5,some 6]),((2,7),[some 0,some 7,none,some 2,some 1,some 4,some 3,some 6]),((3,7),[some 0,some 7,none,some 3,some 2,some 1,some 4,some 5,some 6]),((4,7),[some 0,some 7,none,some 4,some 1,some 2,some 3,some 6])]⟩,
  ⟨{1,3,4,5,6,8,10,12,13,15}, 0, [1, 2, 3, 4, 7], [2, 1, 4, 3, 0, 7], [((1,7),[some 0,some 7,none,some 1,some 2,some 3,some 4,some 5,some 6]),((2,7),[some 0,some 7,none,some 2,some 1,some 4,some 3,some 6]),((3,7),[some 0,some 7,none,some 3,some 2,some 1,some 4,some 5,some 6]),((4,7),[some 0,some 7,none,some 4,some 1,some 2,some 3,some 6])]⟩,
  ⟨{1,3,4,5,8,10,11,12,13,15}, 0, [1, 2, 3, 4, 7], [2, 1, 4, 3, 0, 7], [((1,7),[some 0,some 7,none,some 1,some 3,some 4,some 5,some 6]),((2,7),[some 0,some 7,none,some 2,some 1,some 4,some 3,some 6]),((3,7),[some 0,some 7,none,some 3,some 1,some 4,some 5,some 6]),((4,7),[some 0,some 7,none,some 4,some 1,some 2,some 3,some 6])]⟩,
  ⟨{1,3,4,6,7,8,9,10,12,15}, 1, [2, 3, 4, 5, 7], [3, 4, 5, 2, 1, 7], [((2,7),[some 0,some 1,some 7,none,some 2,some 3,some 5,some 6]),((3,7),[some 0,some 1,some 7,none,some 3,some 2,some 5,some 6]),((4,7),[some 0,some 1,some 7,none,some 4,some 3,some 5,some 6]),((5,7),[some 0,some 1,some 7,none,some 5,some 2,some 3,some 6])]⟩,
  ⟨{1,3,4,6,7,8,10,12,13,15}, 0, [1, 2, 3, 4, 7], [4, 3, 2, 1, 0, 7], [((1,7),[some 0,some 7,none,some 1,some 2,some 3,some 4,some 5,some 6]),((2,7),[some 0,some 7,none,some 2,some 3,some 4,some 5,some 6]),((3,7),[some 0,some 7,none,some 3,some 4,some 5,some 2,some 1,some 6]),((4,7),[some 0,some 7,none,some 4,some 3,some 2,some 1,some 6])]⟩,
  ⟨{1,3,4,6,8,9,10,12,13,15}, 0, [1, 2, 3, 4, 7], [2, 1, 4, 3, 0, 7], [((1,7),[some 0,some 7,none,some 1,some 2,some 3,some 4,some 5,some 6]),((2,7),[some 0,some 7,none,some 2,some 1,some 4,some 3,some 6]),((3,7),[some 0,some 7,none,some 3,some 2,some 1,some 4,some 5,some 6]),((4,7),[some 0,some 7,none,some 4,some 1,some 2,some 3,some 6])]⟩,
  ⟨{1,3,4,6,8,10,11,12,13,15}, 0, [1, 2, 3, 4, 7], [2, 1, 4, 3, 0, 7], [((1,7),[some 0,some 7,none,some 1,some 2,some 3,some 4,some 5,some 6]),((2,7),[some 0,some 7,none,some 2,some 1,some 4,some 3,some 6]),((3,7),[some 0,some 7,none,some 3,some 2,some 1,some 4,some 5,some 6]),((4,7),[some 0,some 7,none,some 4,some 1,some 2,some 3,some 6])]⟩,
  ⟨{1,3,4,6,8,10,12,13,14,15}, 0, [1, 2, 3, 4, 7], [2, 1, 4, 3, 0, 7], [((1,7),[some 0,some 7,none,some 1,some 2,some 3,some 4,some 5,some 6]),((2,7),[some 0,some 7,none,some 2,some 1,some 4,some 5,some 6]),((3,7),[some 0,some 7,none,some 3,some 2,some 1,some 4,some 5,some 6]),((4,7),[some 0,some 7,none,some 4,some 1,some 2,some 5,some 6])]⟩,
  ⟨{1,3,4,7,8,9,10,11,12,15}, 1, [2, 3, 4, 5, 7], [4, 5, 3, 2, 1, 7], [((2,7),[some 0,some 1,some 7,none,some 2,some 3,some 5,some 6]),((3,7),[some 0,some 1,some 7,none,some 3,some 4,some 5,some 6]),((4,7),[some 0,some 1,some 7,none,some 4,some 3,some 5,some 6]),((5,7),[some 0,some 1,some 7,none,some 5,some 4,some 3,some 6])]⟩,
  ⟨{1,3,4,7,8,10,11,12,13,15}, 1, [0, 2, 3, 5, 7], [5, 6, 0, 3, 2, 1, 7], [((0,5),[some 0,none,some 5,some 4,some 3,some 2,some 1,some 6]),((0,7),[some 0,none,some 7,some 1,some 3,some 4,some 5,some 6]),((2,7),[some 0,some 1,some 7,none,some 2,some 3,some 4,some 5,some 6]),((3,7),[some 0,some 1,some 7,none,some 3,some 4,some 5,some 6]),((5,7),[some 0,some 1,some 7,none,some 5,some 4,some 3,some 6])]⟩,
  ⟨{1,3,4,8,9,10,11,12,13,15}, 0, [1, 2, 3, 4, 7], [2, 1, 4, 3, 0, 7], [((1,7),[some 0,some 7,none,some 1,some 3,some 4,some 5,some 6]),((2,7),[some 0,some 7,none,some 2,some 1,some 4,some 3,some 6]),((3,7),[some 0,some 7,none,some 3,some 1,some 4,some 5,some 6]),((4,7),[some 0,some 7,none,some 4,some 1,some 2,some 3,some 6])]⟩,
  ⟨{1,3,4,8,10,11,12,13,14,15}, 0, [1, 2, 3, 4, 7], [2, 1, 4, 3, 0, 7], [((1,7),[some 0,some 7,none,some 1,some 3,some 4,some 5,some 6]),((2,7),[some 0,some 7,none,some 2,some 1,some 4,some 5,some 6]),((3,7),[some 0,some 7,none,some 3,some 1,some 4,some 5,some 6]),((4,7),[some 0,some 7,none,some 4,some 3,some 2,some 1,some 6])]⟩,
  ⟨{1,3,5,6,7,8,9,10,12,15}, 1, [2, 3, 4, 5, 7], [3, 4, 5, 2, 1, 7], [((2,7),[some 0,some 1,some 7,none,some 2,some 3,some 5,some 6]),((3,7),[some 0,some 1,some 7,none,some 3,some 2,some 5,some 6]),((4,7),[some 0,some 1,some 7,none,some 4,some 3,some 5,some 6]),((5,7),[some 0,some 1,some 7,none,some 5,some 2,some 3,some 6])]⟩,
  ⟨{1,3,5,6,7,8,10,12,13,15}, 0, [1, 2, 3, 4, 7], [4, 3, 2, 1, 0, 7], [((1,7),[some 0,some 7,none,some 1,some 2,some 3,some 4,some 5,some 6]),((2,7),[some 0,some 7,none,some 2,some 3,some 4,some 5,some 6]),((3,7),[some 0,some 7,none,some 3,some 4,some 5,some 2,some 1,some 6]),((4,7),[some 0,some 7,none,some 4,some 3,some 2,some 1,some 6])]⟩,
  ⟨{1,3,5,6,8,9,10,12,13,15}, 0, [1, 2, 3, 4, 7], [2, 1, 4, 3, 0, 7], [((1,7),[some 0,some 7,none,some 1,some 2,some 3,some 4,some 5,some 6]),((2,7),[some 0,some 7,none,some 2,some 1,some 4,some 3,some 6]),((3,7),[some 0,some 7,none,some 3,some 2,some 1,some 4,some 5,some 6]),((4,7),[some 0,some 7,none,some 4,some 1,some 2,some 3,some 6])]⟩,
  ⟨{1,3,5,6,8,10,11,12,13,15}, 0, [1, 2, 3, 4, 7], [2, 1, 4, 3, 0, 7], [((1,7),[some 0,some 7,none,some 1,some 2,some 3,some 4,some 5,some 6]),((2,7),[some 0,some 7,none,some 2,some 1,some 4,some 3,some 6]),((3,7),[some 0,some 7,none,some 3,some 2,some 1,some 4,some 5,some 6]),((4,7),[some 0,some 7,none,some 4,some 1,some 2,some 3,some 6])]⟩,
  ⟨{1,3,5,6,8,10,12,13,14,15}, 0, [1, 2, 3, 4, 7], [2, 1, 4, 3, 0, 7], [((1,7),[some 0,some 7,none,some 1,some 2,some 3,some 4,some 5,some 6]),((2,7),[some 0,some 7,none,some 2,some 1,some 4,some 5,some 6]),((3,7),[some 0,some 7,none,some 3,some 2,some 1,some 4,some 5,some 6]),((4,7),[some 0,some 7,none,some 4,some 1,some 2,some 5,some 6])]⟩,
  ⟨{1,3,6,7,8,9,10,11,12,15}, 1, [2, 3, 4, 5, 7], [4, 5, 3, 2, 1, 7], [((2,7),[some 0,some 1,some 7,none,some 2,some 3,some 5,some 6]),((3,7),[some 0,some 1,some 7,none,some 3,some 4,some 5,some 6]),((4,7),[some 0,some 1,some 7,none,some 4,some 3,some 5,some 6]),((5,7),[some 0,some 1,some 7,none,some 5,some 4,some 3,some 6])]⟩,
  ⟨{1,3,6,7,8,9,10,12,13,15}, 1, [2, 3, 4, 5, 7], [3, 4, 5, 2, 1, 7], [((2,7),[some 0,some 1,some 7,none,some 2,some 3,some 4,some 5,some 6]),((3,7),[some 0,some 1,some 7,none,some 3,some 2,some 5,some 6]),((4,7),[some 0,some 1,some 7,none,some 4,some 3,some 2,some 5,some 6]),((5,7),[some 0,some 1,some 7,none,some 5,some 2,some 3,some 6])]⟩,
  ⟨{1,3,6,7,8,9,10,12,14,15}, 1, [2, 3, 4, 5, 7], [3, 4, 5, 2, 1, 7], [((2,7),[some 0,some 1,some 7,none,some 2,some 3,some 5,some 6]),((3,7),[some 0,some 1,some 7,none,some 3,some 2,some 5,some 6]),((4,7),[some 0,some 1,some 7,none,some 4,some 3,some 5,some 6]),((5,7),[some 0,some 3,some 2,some 1,some 7,none,some 5,some 6])]⟩,
  ⟨{1,3,6,7,8,10,11,12,13,15}, 1, [0, 2, 3, 5, 7], [5, 0, 3, 2, 1, 7], [((0,5),[some 0,none,some 5,some 4,some 3,some 2,some 1,some 6]),((0,7),[some 0,none,some 7,some 1,some 2,some 3,some 4,some 5,some 6]),((2,7),[some 0,some 1,some 7,none,some 2,some 3,some 4,some 5,some 6]),((3,7),[some 0,some 1,some 7,none,some 3,some 4,some 5,some 6]),((5,7),[some 0,some 1,some 7,none,some 5,some 4,some 3,some 6])]⟩,
  ⟨{1,3,6,7,8,10,12,13,14,15}, 0, [1, 2, 3, 4, 7], [4, 3, 2, 1, 0, 7], [((1,7),[some 0,some 7,none,some 1,some 2,some 3,some 4,some 5,some 6]),((2,7),[some 0,some 7,none,some 2,some 3,some 4,some 5,some 6]),((3,7),[some 0,some 7,none,some 3,some 4,some 5,some 2,some 1,some 6]),((4,7),[some 0,some 7,none,some 4,some 3,some 2,some 1,some 6])]⟩,
  ⟨{1,3,6,8,9,10,11,12,13,15}, 0, [1, 2, 3, 4, 7], [2, 1, 4, 3, 0, 7], [((1,7),[some 0,some 7,none,some 1,some 2,some 3,some 4,some 5,some 6]),((2,7),[some 0,some 7,none,some 2,some 1,some 4,some 3,some 6]),((3,7),[some 0,some 7,none,some 3,some 2,some 1,some 4,some 5,some 6]),((4,7),[some 0,some 7,none,some 4,some 1,some 2,some 3,some 6])]⟩,
  ⟨{1,3,6,8,9,10,12,13,14,15}, 0, [1, 2, 3, 4, 7], [2, 1, 4, 3, 0, 7], [((1,7),[some 0,some 7,none,some 1,some 2,some 3,some 4,some 5,some 6]),((2,7),[some 0,some 7,none,some 2,some 1,some 4,some 5,some 6]),((3,7),[some 0,some 7,none,some 3,some 2,some 1,some 4,some 5,some 6]),((4,7),[some 0,some 7,none,some 4,some 1,some 2,some 5,some 6])]⟩,
  ⟨{1,3,6,8,10,11,12,13,14,15}, 0, [1, 2, 3, 4, 7], [2, 1, 4, 3, 0, 7], [((1,7),[some 0,some 7,none,some 1,some 2,some 3,some 4,some 5,some 6]),((2,7),[some 0,some 7,none,some 2,some 1,some 4,some 5,some 6]),((3,7),[some 0,some 7,none,some 3,some 2,some 1,some 4,some 5,some 6]),((4,7),[some 0,some 7,none,some 4,some 3,some 2,some 1,some 6])]⟩,
  ⟨{2,3,4,6,7,8,9,12,14,15}, 0, [1, 2, 3, 4, 7], [3, 4, 2, 1, 0, 7], [((1,7),[some 0,some 7,none,some 1,some 2,some 3,some 5,some 6]),((2,7),[some 0,some 7,none,some 2,some 3,some 4,some 5,some 6]),((3,7),[some 0,some 7,none,some 3,some 2,some 4,some 5,some 6]),((4,7),[some 0,some 7,none,some 4,some 2,some 3,some 5,some 6])]⟩,
  ⟨{2,3,5,6,7,8,9,12,14,15}, 0, [1, 2, 3, 4, 7], [3, 4, 2, 1, 0, 7], [((1,7),[some 0,some 7,none,some 1,some 2,some 3,some 5,some 6]),((2,7),[some 0,some 7,none,some 2,some 3,some 4,some 5,some 6]),((3,7),[some 0,some 7,none,some 3,some 2,some 4,some 5,some 6]),((4,7),[some 0,some 7,none,some 4,some 2,some 3,some 5,some 6])]⟩,
  ⟨{2,3,6,7,8,9,10,12,14,15}, 2, [1, 3, 4, 6, 7], [1, 0, 6, 5, 4, 3, 2, 7], [((1,6),[some 0,some 5,some 4,some 3,some 2,some 1,none,some 6]),((1,7),[some 0,some 1,none,some 7,some 2,some 3,some 5,some 6]),((3,7),[some 0,some 1,some 2,some 7,none,some 3,some 5,some 6]),((4,7),[some 0,some 1,some 2,some 7,none,some 4,some 5,some 6]),((6,7),[some 0,some 5,some 4,some 3,some 2,some 7,none,some 6])]⟩,
  ⟨{2,3,6,7,8,9,11,12,14,15}, 0, [1, 2, 3, 4, 7], [3, 4, 2, 1, 0, 7], [((1,7),[some 0,some 7,none,some 1,some 2,some 3,some 5,some 6]),((2,7),[some 0,some 7,none,some 2,some 3,some 4,some 5,some 6]),((3,7),[some 0,some 7,none,some 3,some 2,some 4,some 5,some 6]),((4,7),[some 0,some 7,none,some 4,some 2,some 3,some 5,some 6])]⟩,
  ⟨{3,4,6,7,8,9,10,12,14,15}, 1, [2, 3, 4, 5, 7], [3, 4, 5, 2, 1, 7], [((2,7),[some 0,some 1,some 7,none,some 2,some 3,some 5,some 6]),((3,7),[some 0,some 1,some 7,none,some 3,some 2,some 5,some 6]),((4,7),[some 0,some 1,some 7,none,some 4,some 3,some 5,some 6]),((5,7),[some 0,some 3,some 2,some 1,some 7,none,some 5,some 6])]⟩,
  ⟨{3,4,7,8,9,10,11,12,14,15}, 1, [2, 3, 4, 5, 7], [4, 5, 3, 2, 1, 7], [((2,7),[some 0,some 1,some 7,none,some 2,some 3,some 5,some 6]),((3,7),[some 0,some 1,some 7,none,some 3,some 4,some 5,some 6]),((4,7),[some 0,some 1,some 7,none,some 4,some 3,some 5,some 6]),((5,7),[some 0,some 2,some 3,some 1,some 7,none,some 5,some 6])]⟩,
  ⟨{3,5,6,7,8,9,10,12,14,15}, 1, [2, 3, 4, 5, 7], [3, 4, 5, 2, 1, 7], [((2,7),[some 0,some 1,some 7,none,some 2,some 3,some 5,some 6]),((3,7),[some 0,some 1,some 7,none,some 3,some 2,some 5,some 6]),((4,7),[some 0,some 1,some 7,none,some 4,some 3,some 5,some 6]),((5,7),[some 0,some 3,some 2,some 1,some 7,none,some 5,some 6])]⟩,
  ⟨{3,6,7,8,9,10,11,12,14,15}, 1, [2, 3, 4, 5, 7], [4, 5, 3, 2, 1, 7], [((2,7),[some 0,some 1,some 7,none,some 2,some 3,some 5,some 6]),((3,7),[some 0,some 1,some 7,none,some 3,some 4,some 5,some 6]),((4,7),[some 0,some 1,some 7,none,some 4,some 3,some 5,some 6]),((5,7),[some 0,some 3,some 2,some 1,some 7,none,some 5,some 6])]⟩,
  ⟨{3,6,7,8,9,10,12,13,14,15}, 1, [2, 3, 4, 5, 7], [3, 4, 5, 2, 1, 7], [((2,7),[some 0,some 1,some 7,none,some 2,some 3,some 4,some 5,some 6]),((3,7),[some 0,some 1,some 7,none,some 3,some 2,some 5,some 6]),((4,7),[some 0,some 2,some 1,some 7,none,some 4,some 5,some 6]),((5,7),[some 0,some 3,some 2,some 1,some 7,none,some 5,some 6])]⟩,
  ⟨{1,2,3,4,5,7,8,9,10,11,12}, 1, [2, 3, 4, 5, 7], [4, 5, 3, 2, 1, 7], [((2,7),[some 0,some 1,some 7,none,some 2,some 3,some 4,some 6]),((3,7),[some 0,some 1,some 7,none,some 3,some 4,some 5,some 6]),((4,7),[some 0,some 1,some 7,none,some 4,some 3,some 5,some 6]),((5,7),[some 0,some 1,some 7,none,some 5,some 3,some 4,some 6])]⟩,
  ⟨{1,2,3,4,7,8,9,10,11,12,15}, 1, [2, 3, 4, 5, 7], [4, 5, 3, 2, 1, 7], [((2,7),[some 0,some 1,some 7,none,some 2,some 3,some 5,some 6]),((3,7),[some 0,some 1,some 7,none,some 3,some 4,some 5,some 6]),((4,7),[some 0,some 1,some 7,none,some 4,some 3,some 5,some 6]),((5,7),[some 0,some 1,some 7,none,some 5,some 4,some 3,some 6])]⟩,
  ⟨{1,3,4,5,6,7,8,9,10,12,15}, 1, [2, 3, 4, 5, 7], [3, 4, 5, 2, 1, 7], [((2,7),[some 0,some 1,some 7,none,some 2,some 3,some 5,some 6]),((3,7),[some 0,some 1,some 7,none,some 3,some 2,some 5,some 6]),((4,7),[some 0,some 1,some 7,none,some 4,some 3,some 5,some 6]),((5,7),[some 0,some 1,some 7,none,some 5,some 2,some 3,some 6])]⟩,
  ⟨{1,3,4,5,7,8,9,10,11,12,15}, 1, [2, 3, 4, 5, 7], [4, 5, 3, 2, 1, 7], [((2,7),[some 0,some 1,some 7,none,some 2,some 3,some 5,some 6]),((3,7),[some 0,some 1,some 7,none,some 3,some 4,some 5,some 6]),((4,7),[some 0,some 1,some 7,none,some 4,some 3,some 5,some 6]),((5,7),[some 0,some 1,some 7,none,some 5,some 4,some 3,some 6])]⟩,
  ⟨{1,3,4,5,7,8,10,11,12,13,15}, 1, [2, 3, 4, 5, 7], [5, 4, 3, 2, 1, 7], [((2,7),[some 0,some 1,some 7,none,some 2,some 3,some 4,some 5,some 6]),((3,7),[some 0,some 1,some 7,none,some 3,some 4,some 5,some 6]),((4,7),[some 0,some 3,some 1,some 7,none,some 4,some 5,some 6]),((5,7),[some 0,some 1,some 7,none,some 5,some 4,some 3,some 6])]⟩,
  ⟨{1,3,4,5,8,9,10,11,12,13,15}, 0, [1, 2, 3, 4, 7], [2, 1, 4, 3, 0, 7], [((1,7),[some 0,some 7,none,some 1,some 3,some 4,some 5,some 6]),((2,7),[some 0,some 7,none,some 2,some 1,some 4,some 3,some 6]),((3,7),[some 0,some 7,none,some 3,some 1,some 4,some 5,some 6]),((4,7),[some 0,some 7,none,some 4,some 1,some 2,some 3,some 6])]⟩,
  ⟨{1,3,4,6,7,8,9,10,11,12,15}, 1, [2, 3, 4, 5, 7], [4, 5, 3, 2, 1, 7], [((2,7),[some 0,some 1,some 7,none,some 2,some 3,some 5,some 6]),((3,7),[some 0,some 1,some 7,none,some 3,some 4,some 5,some 6]),((4,7),[some 0,some 1,some 7,none,some 4,some 3,some 5,some 6]),((5,7),[some 0,some 1,some 7,none,some 5,some 4,some 3,some 6])]⟩,
  ⟨{1,3,4,7,8,9,10,11,12,13,15}, 1, [2, 3, 4, 5, 7], [5, 4, 3, 2, 1, 7], [((2,7),[some 0,some 1,some 7,none,some 2,some 3,some 4,some 5,some 6]),((3,7),[some 0,some 1,some 7,none,some 3,some 4,some 5,some 6]),((4,7),[some 0,some 3,some 1,some 7,none,some 4,some 5,some 6]),((5,7),[some 0,some 1,some 7,none,some 5,some 4,some 3,some 6])]⟩,
  ⟨{1,3,4,7,8,9,10,11,12,14,15}, 1, [2, 3, 4, 5, 7], [4, 5, 3, 2, 1, 7], [((2,7),[some 0,some 1,some 7,none,some 2,some 3,some 5,some 6]),((3,7),[some 0,some 1,some 7,none,some 3,some 4,some 5,some 6]),((4,7),[some 0,some 1,some 7,none,some 4,some 3,some 5,some 6]),((5,7),[some 0,some 3,some 2,some 1,some 7,none,some 5,some 6])]⟩,
  ⟨{1,3,5,6,7,8,9,10,11,12,15}, 1, [2, 3, 4, 5, 7], [4, 5, 3, 2, 1, 7], [((2,7),[some 0,some 1,some 7,none,some 2,some 3,some 5,some 6]),((3,7),[some 0,some 1,some 7,none,some 3,some 4,some 5,some 6]),((4,7),[some 0,some 1,some 7,none,some 4,some 3,some 5,some 6]),((5,7),[some 0,some 1,some 7,none,some 5,some 4,some 3,some 6])]⟩,
  ⟨{3,4,5,7,8,9,10,11,12,14,15}, 1, [2, 3, 4, 5, 7], [4, 5, 3, 2, 1, 7], [((2,7),[some 0,some 1,some 7,none,some 2,some 3,some 5,some 6]),((3,7),[some 0,some 1,some 7,none,some 3,some 4,some 5,some 6]),((4,7),[some 0,some 1,some 7,none,some 4,some 3,some 5,some 6]),((5,7),[some 0,some 2,some 3,some 1,some 7,none,some 5,some 6])]⟩
]

def Listed (M : Finset (Fin 16)) : Prop := (leafPlans.any fun D=>decide (D.omitted=M))=true

instance (M : Finset (Fin 16)) : Decidable (Listed M) := by unfold Listed; infer_instance

theorem exclude {V : Type u} [Fintype V] {p δ : Nat} (G : SimpleGraph V)
    (minimum : ∀ x,δ≤degree G.Adj x) (margin : Fintype.card V+9≤4*δ)
    (stock : 45≤δ) (roof : p≤56) (P : Path G.Adj (p+1)) (Q : Path G.Adj 7)
    (apart : ∀ i j,P.vertex i≠Q.vertex j) (standard : ¬Extends P) (detour : ¬OutsideExtension P Q)
    (pattern : Listed (Odd36SixDetourMissing.missing G Q))
    (noRepeat : ∀ i j : Fin 7,i<j → j.val ≤ i.val+3 → ∀ z w : Exterior P Q apart,
      G.Adj (Q.vertex i) z.val.val → G.Adj (Q.vertex j) z.val.val →
      G.Adj (Q.vertex i) w.val.val → G.Adj (Q.vertex j) w.val.val → z=w) : False := by
  classical
  obtain ⟨D,listed,maskEq⟩ := List.any_eq_true.mp pattern
  have exactMask : D.omitted=Odd36SixDetourMissing.missing G Q := of_decide_eq_true maskEq
  have verified : (leafPlans.all fun D=>decide (Valid D))=true := by decide +kernel
  obtain ⟨rowsInj,inside,short,walk,pairs⟩ := of_decide_eq_true (List.all_eq_true.mp verified D listed)
  let Z := Exterior P Q apart
  obtain ⟨z,anchor⟩ := Odd32OrdinaryFarNeighbor.exists_exterior G minimum (by omega) (by omega) (by decide)
    P Q apart standard ⟨Q.vertex D.anchor,fun i=>apart i D.anchor⟩
  let label : Fin 8→V := Fin.append Q.vertex (fun _ : Fin 1=>z.val.val)
  have onCore (i : Fin 7) : label (Fin.castAdd 1 i)=Q.vertex i := by simp [label]
  have atLeaf (i : Fin 1) : label (Fin.natAdd 7 i)=z.val.val := by simp [label]
  have first : label 0=Q.vertex 0 := onCore 0
  have last : label 6=Q.vertex 6 := onCore 6
  have leaf : label 7=z.val.val := atLeaf 0
  have once : Function.Injective label := by
    intro i
    refine Fin.addCases (m:=7) (n:=1) ?_ ?_ i
    · intro a j
      refine Fin.addCases (m:=7) (n:=1) ?_ ?_ j
      · intro d eq
        rw [onCore,onCore] at eq
        exact congrArg (Fin.castAdd 1) (Q.injective eq)
      intro d eq
      rw [onCore,atLeaf] at eq
      exact (z.property a (Subtype.ext eq)).elim
    intro a j
    refine Fin.addCases (m:=7) (n:=1) ?_ ?_ j
    · intro d eq
      rw [atLeaf,onCore] at eq
      exact (z.property d (Subtype.ext eq.symm)).elim
    intro d _
    exact congrArg (Fin.natAdd 7) (Subsingleton.elim a d)
  have away (i : Fin (p+1)) (j : Fin 8) : P.vertex i≠label j := by
    refine Fin.addCases (m:=7) (n:=1) ?_ ?_ j
    · intro d
      rw [onCore]
      exact apart i d
    intro d
    rw [atLeaf]
    exact z.val.property i
  have restrictBase (i : Fin 8) (h : i.val<7) : label i=Q.vertex ⟨i.val,h⟩ := by
    have eq : Fin.castAdd 1 (⟨i.val,h⟩ : Fin 7)=i := Fin.ext rfl
    simpa only [eq] using onCore ⟨i.val,h⟩
  have knownSound (i j : Fin 8) (hit : known D i j) : G.Adj (label i) (label j) := by
    unfold known at hit
    split at hit
    · rename_i h
      rw [restrictBase i h.1,restrictBase j h.2]
      rw [exactMask] at hit
      exact graph_sound G Q _ _ hit
    rcases of_decide_eq_true hit with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · rw [onCore,leaf]
      exact anchor
    rw [onCore,leaf]
    exact anchor.symm
  let W := {w : Z // w≠z}
  let A (i : Fin 5) : Outside P := ⟨label (row D i),fun j=>away j _⟩
  let line (i : Fin 5) (w : W) := G.Adj (A i).val w.val.val.val
  have prevents (i j : Fin 5) (_order : i<j) (w : W)
      (route : Detour (q:=6) (some (0:Fin 8)) (some 6) (gain D (row D i) (row D j))
        (withContact D (row D i) (row D j)))
      (iw : line i w) (jw : line j w) : False := by
    let withExtra (a : Option (Fin 8)) : V := a.elim w.val.val.val label
    have avoids (a : Fin 8) : label a≠w.val.val.val := by
      refine Fin.addCases (m:=7) (n:=1) ?_ ?_ a
      · intro d
        rw [onCore]
        intro eq
        exact w.val.property d (Subtype.ext eq)
      intro d
      rw [atLeaf]
      intro eq
      exact w.property (Subtype.ext (Subtype.ext eq.symm))
    have named : Function.Injective withExtra := by
      intro a b eq
      cases a with
      | none =>
        cases b with
        | none => rfl
        | some b => exact (avoids b eq.symm).elim
      | some a =>
        cases b with
        | none => exact (avoids a eq).elim
        | some b => exact congrArg some (once eq)
    have safe (i : Fin (p+1)) (a : Option (Fin 8)) : P.vertex i≠withExtra a := by
      cases a with
      | none => exact w.val.val.property i
      | some a => exact away i a
    apply detour
    refine Odd35LocalRoute.extend G P Q withExtra named safe (some 0) (some 6) first last
      _ _ route ?_
    intro a b hit
    cases a <;> cases b
    · exact hit.elim
    · rcases hit with rfl|rfl
      · exact iw.symm
      exact jw.symm
    · rcases hit with rfl|rfl
      · exact iw
      exact jw
    exact knownSound _ _ hit
  have repeated (i j : Fin 5) (ij : i<j) (w t : W)
      (iw : line i w) (jw : line j w) (it : line i t) (jt : line j t) : w=t := by
    rcases pairs i j ij with ⟨coreJ,gap⟩|route
    · have sorted : (row D i).val<(row D j).val := rowsInj ij
      have coreI : (row D i).val<7 := by omega
      dsimp only [line] at iw jw it jt
      rw [show (A i).val=Q.vertex ⟨(row D i).val,coreI⟩ from restrictBase _ coreI] at iw it
      rw [show (A j).val=Q.vertex ⟨(row D j).val,coreJ⟩ from restrictBase _ coreJ] at jw jt
      exact Subtype.ext (noRepeat ⟨(row D i).val,coreI⟩ ⟨(row D j).val,coreJ⟩ sorted gap w.val t.val iw jw it jt)
    exact (prevents i j ij w route iw jw).elim
  have outer := Odd29SixFiveLineCharge9.score line repeated
  let n := D.carrier.length-1
  have size : D.carrier.length=n+1 := by
    obtain ⟨i,_⟩ := List.mem_iff_get.mp (inside 0)
    have := i.isLt
    dsimp [n]
    omega
  obtain ⟨T,tags⟩ := Odd35LocalRoute.carrier G label once 0 D.carrier (known D) walk knownSound n size
  have atCarrier (i : Fin 5) : ∃ j : Fin (n+1),T.vertex j=(A i).val := by
    obtain ⟨j,position⟩ := List.mem_iff_get.mp (inside i)
    let x : Fin (n+1) := ⟨j.val,by have := j.isLt;omega⟩
    refine ⟨x,?_⟩
    rw [tags]
    change label (atIndex 0 D.carrier j.val)=label (row D i)
    apply congrArg label
    simpa only [atIndex,getElem?_pos D.carrier j.val j.isLt,Option.getD_some,List.get_eq_getElem] using position
  choose embed positions using atCarrier
  have injective : Function.Injective embed := by
    intro i j eq
    exact rowsInj.injective (once ((positions i).symm.trans ((congrArg T.vertex eq).trans (positions j))))
  have disjoint (i : Fin (p+1)) (j : Fin (n+1)) : P.vertex i≠T.vertex j := by
    rw [tags]
    exact away i _
  have payP := Odd35LocalAccounting.pathBudget G P T disjoint standard embed injective
  simp only [positions] at payP
  have capQ (i : Fin 5) : contacts Q (A i).val≤7 :=
    (Fintype.card_le_of_injective Subtype.val Subtype.val_injective).trans_eq (Fintype.card_fin _)
  have payQ := Finset.sum_le_sum (s:=(Finset.univ : Finset (Fin 5))) (fun i _=>capQ i)
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,Nat.nsmul_eq_mul] at payQ
  let count (i : Fin 5) := Fintype.card {w : W // line i w}
  have capZ (i : Fin 5) : Fintype.card {w : Z // G.Adj (A i).val w.val.val}≤count i+1 := by
    let f (w : {w : Z // G.Adj (A i).val w.val.val}) : {w : W // line i w} ⊕ Unit :=
      if h : w.val=z then .inr () else .inl ⟨⟨w.val,h⟩,w.property⟩
    have inj : Function.Injective f := by
      intro a b eq
      by_cases ha : a.val=z <;> by_cases hb : b.val=z
      · exact Subtype.ext (ha.trans hb.symm)
      · simp [f,ha,hb] at eq
      · simp [f,ha,hb] at eq
      simp only [f,dite_eq_right ha,dite_eq_right hb,Sum.inl.injEq] at eq
      exact Subtype.ext (congrArg (fun w : {w : W // line i w}=>w.val.val) eq)
    simpa only [Fintype.card_sum,Fintype.card_unit] using Fintype.card_le_of_injective f inj
  have one (i : Fin 5) : δ≤contacts P (A i).val+contacts Q (A i).val+(count i+1) := by
    have pay := minimum (A i).val
    rw [ShortWindowDetours.two_path_degree_split G P Q apart (A i),
      exterior_rows G P Q apart (fun _=>A i) 0] at pay
    exact pay.trans (Nat.add_le_add_left (capZ i) _)
  have total := Finset.sum_le_sum (s:=(Finset.univ : Finset (Fin 5))) (fun i _=>one i)
  simp only [Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,
    Nat.nsmul_eq_mul] at total
  have order := split_order G P Q apart
  change Fintype.card V=p+8+Fintype.card Z at order
  have outerCap : Fintype.card W≤Fintype.card Z :=
    Fintype.card_le_of_injective Subtype.val Subtype.val_injective
  change (∑ i,count i)≤Fintype.card W+10 at outer
  omega

#print axioms exclude
end Erdos556External.Odd29SixRecruitLeaf9
