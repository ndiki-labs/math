module
import all C36PaidFiveLines
import all CroppedUnorderedGapBudget
import all Odd34FiveGraph
import all Even20FiveLineCharge6
import all C34OrdinaryFarNeighbor
import all Odd35LowData
import all Odd35LocalAccounting

namespace Erdos556External.C34FiveRecruitLeaf
open SimpleGraph Erdos556.OddWindows PathExtension TwoPathExtension Even47DetourIncidence
open PathDoubleSweep (contacts)
open ThreeSegmentFan (Exterior)
open Odd35LocalRoute
open Odd35LowData (sameEdge)
open scoped Classical BigOperators
set_option autoImplicit false
universe u

structure Plan where
  omitted : Finset (Fin 11)
  anchor : Fin 6
  rows : List (Fin 7)
  carrier : List (Fin 7)
  gains : List ((Fin 7×Fin 7)×List (Option (Fin 7)))

private def known (D : Plan) (i j : Fin 7) : Prop :=
  if h : i.val<6 ∧ j.val<6 then Odd34FiveGraph.graph D.omitted ⟨i.val,h.1⟩ ⟨j.val,h.2⟩
  else sameEdge i j (Fin.castAdd 1 D.anchor) 6=true

private instance (D : Plan) (i j : Fin 7) : Decidable (known D i j) := by
  unfold known
  split <;> infer_instance

private def withContact (D : Plan) (x y : Fin 7) : Option (Fin 7)→Option (Fin 7)→Prop
  | some a,some b => known D a b
  | none,some a | some a,none => a=x ∨ a=y
  | none,none => False

private instance (D : Plan) (x y : Fin 7) (i j : Option (Fin 7)) : Decidable (withContact D x y i j) := by
  cases i <;> cases j <;> unfold withContact <;> infer_instance

private def row (D : Plan) (i : Fin 5) : Fin 7 := D.rows[i.val]?.getD 0

private def gain (D : Plan) (i j : Fin 7) : List (Option (Fin 7)) :=
  ((D.gains.find? fun r=>sameEdge i j r.1.1 r.1.2).map Prod.snd).getD []

private def PairValid (D : Plan) (i j : Fin 5) : Prop :=
  ((row D j).val<6 ∧ (row D j).val≤(row D i).val+3) ∨
  Detour (q:=5) (some (0:Fin 7)) (some 5) (gain D (row D i) (row D j))
    (withContact D (row D i) (row D j))

private instance (D : Plan) (i j : Fin 5) : Decidable (PairValid D i j) := by
  unfold PairValid
  infer_instance

private def Valid (D : Plan) : Prop :=
  StrictMono (row D) ∧ (∀ i,row D i∈D.carrier) ∧ D.carrier.length≤7 ∧
    Chain 0 D.carrier (known D) ∧ ∀ i j,i<j → PairValid D i j

private instance (D : Plan) : Decidable (Valid D) := by unfold Valid StrictMono; infer_instance


set_option maxHeartbeats 0 in
def leafPlans : List Plan := [
  ⟨{1,2,3,5,7,10}, 0, [1, 2, 3, 4, 6], [2, 3, 4, 1, 0, 6], [((1,6),[some 0,some 6,none,some 1,some 2,some 4,some 5]),((2,6),[some 0,some 6,none,some 2,some 1,some 4,some 5]),((3,6),[some 0,some 6,none,some 3,some 2,some 4,some 5]),((4,6),[some 0,some 6,none,some 4,some 1,some 2,some 5])]⟩,
  ⟨{1,3,7,8,9,10}, 1, [2, 3, 4, 5, 6], [5, 4, 3, 2, 1, 6], [((2,6),[some 0,some 1,some 6,none,some 2,some 3,some 4,some 5]),((3,6),[some 0,some 1,some 6,none,some 3,some 4,some 5]),((4,6),[some 0,some 3,some 1,some 6,none,some 4,some 5]),((5,6),[some 0,some 3,some 2,some 1,some 6,none,some 5])]⟩,
  ⟨{1,2,3,4,5,6,7}, 0, [1, 2, 3, 4, 6], [3, 4, 2, 1, 0, 6], [((1,6),[some 0,some 6,none,some 1,some 2,some 3,some 5]),((2,6),[some 0,some 6,none,some 2,some 3,some 4,some 5]),((3,6),[some 0,some 6,none,some 3,some 2,some 4,some 5]),((4,6),[some 0,some 6,none,some 4,some 2,some 3,some 5])]⟩,
  ⟨{1,3,4,5,6,7,8}, 1, [2, 3, 4, 5, 6], [3, 4, 5, 2, 1, 6], [((2,6),[some 0,some 1,some 6,none,some 2,some 3,some 5]),((3,6),[some 0,some 1,some 6,none,some 3,some 2,some 5]),((4,6),[some 0,some 1,some 6,none,some 4,some 3,some 5]),((5,6),[some 0,some 3,some 2,some 1,some 6,none,some 5])]⟩,
  ⟨{1,3,4,6,7,8,9}, 1, [2, 3, 4, 5, 6], [4, 5, 3, 2, 1, 6], [((2,6),[some 0,some 1,some 6,none,some 2,some 3,some 5]),((3,6),[some 0,some 1,some 6,none,some 3,some 4,some 5]),((4,6),[some 0,some 1,some 6,none,some 4,some 3,some 5]),((5,6),[some 0,some 3,some 2,some 1,some 6,none,some 5])]⟩,
  ⟨{2,3,4,5,6,7,8}, 4, [0, 1, 2, 3, 6], [0, 1, 2, 3, 4, 6], [((0,6),[some 0,none,some 6,some 4,some 3,some 2,some 5]),((1,6),[some 0,some 1,none,some 6,some 4,some 3,some 5]),((2,6),[some 0,some 1,some 2,none,some 6,some 4,some 5]),((3,6),[some 0,some 2,some 3,none,some 6,some 4,some 5])]⟩,
  ⟨{2,3,4,5,6,7,9}, 0, [1, 2, 3, 4, 6], [3, 4, 2, 1, 0, 6], [((1,6),[some 0,some 6,none,some 1,some 2,some 3,some 5]),((2,6),[some 0,some 6,none,some 2,some 3,some 4,some 5]),((3,6),[some 0,some 6,none,some 3,some 2,some 4,some 5]),((4,6),[some 0,some 6,none,some 4,some 2,some 3,some 5])]⟩,
  ⟨{2,3,4,5,6,7,10}, 0, [1, 2, 3, 4, 6], [3, 4, 2, 1, 0, 6], [((1,6),[some 0,some 6,none,some 1,some 2,some 4,some 5]),((2,6),[some 0,some 6,none,some 2,some 3,some 4,some 5]),((3,6),[some 0,some 6,none,some 3,some 2,some 4,some 5]),((4,6),[some 0,some 6,none,some 4,some 3,some 2,some 5])]⟩,
  ⟨{2,3,4,6,7,8,9}, 1, [2, 3, 4, 5, 6], [4, 5, 3, 2, 1, 6], [((2,6),[some 0,some 1,some 6,none,some 2,some 3,some 5]),((3,6),[some 0,some 1,some 6,none,some 3,some 4,some 5]),((4,6),[some 0,some 1,some 6,none,some 4,some 3,some 5]),((5,6),[some 0,some 2,some 3,some 1,some 6,none,some 5])]⟩,
  ⟨{3,4,5,6,7,8,9}, 1, [2, 3, 4, 5, 6], [4, 5, 3, 2, 1, 6], [((2,6),[some 0,some 1,some 6,none,some 2,some 3,some 5]),((3,6),[some 0,some 1,some 6,none,some 3,some 4,some 5]),((4,6),[some 0,some 1,some 6,none,some 4,some 3,some 5]),((5,6),[some 0,some 3,some 2,some 1,some 6,none,some 5])]⟩,
  ⟨{3,4,5,6,7,8,10}, 1, [2, 3, 4, 5, 6], [3, 4, 5, 2, 1, 6], [((2,6),[some 0,some 1,some 6,none,some 2,some 3,some 4,some 5]),((3,6),[some 0,some 1,some 6,none,some 3,some 2,some 5]),((4,6),[some 0,some 2,some 1,some 6,none,some 4,some 5]),((5,6),[some 0,some 3,some 2,some 1,some 6,none,some 5])]⟩,
  ⟨{3,4,6,7,8,9,10}, 1, [2, 3, 4, 5, 6], [5, 4, 3, 2, 1, 6], [((2,6),[some 0,some 1,some 6,none,some 2,some 3,some 4,some 5]),((3,6),[some 0,some 1,some 6,none,some 3,some 4,some 5]),((4,6),[some 0,some 2,some 1,some 6,none,some 4,some 5]),((5,6),[some 0,some 2,some 3,some 1,some 6,none,some 5])]⟩,
  ⟨{2,3,5,6,7}, 0, [1, 2, 3, 4, 6], [3, 4, 2, 1, 0, 6], [((1,6),[some 0,some 6,none,some 1,some 2,some 3,some 5]),((2,6),[some 0,some 6,none,some 2,some 3,some 4,some 5]),((3,6),[some 0,some 6,none,some 3,some 2,some 4,some 5]),((4,6),[some 0,some 6,none,some 4,some 2,some 3,some 5])]⟩,
  ⟨{3,5,6,7,8}, 1, [2, 3, 4, 5, 6], [3, 4, 5, 2, 1, 6], [((2,6),[some 0,some 1,some 6,none,some 2,some 3,some 5]),((3,6),[some 0,some 1,some 6,none,some 3,some 2,some 5]),((4,6),[some 0,some 1,some 6,none,some 4,some 3,some 5]),((5,6),[some 0,some 3,some 2,some 1,some 6,none,some 5])]⟩,
  ⟨{3,6,7,8,9}, 1, [2, 3, 4, 5, 6], [4, 5, 3, 2, 1, 6], [((2,6),[some 0,some 1,some 6,none,some 2,some 3,some 5]),((3,6),[some 0,some 1,some 6,none,some 3,some 4,some 5]),((4,6),[some 0,some 1,some 6,none,some 4,some 3,some 5]),((5,6),[some 0,some 2,some 3,some 1,some 6,none,some 5])]⟩,
  ⟨{1,2,3,5,6,7}, 0, [1, 2, 3, 4, 6], [3, 4, 2, 1, 0, 6], [((1,6),[some 0,some 6,none,some 1,some 2,some 3,some 5]),((2,6),[some 0,some 6,none,some 2,some 3,some 4,some 5]),((3,6),[some 0,some 6,none,some 3,some 2,some 4,some 5]),((4,6),[some 0,some 6,none,some 4,some 2,some 3,some 5])]⟩,
  ⟨{1,3,5,6,7,8}, 1, [2, 3, 4, 5, 6], [3, 4, 5, 2, 1, 6], [((2,6),[some 0,some 1,some 6,none,some 2,some 3,some 5]),((3,6),[some 0,some 1,some 6,none,some 3,some 2,some 5]),((4,6),[some 0,some 1,some 6,none,some 4,some 3,some 5]),((5,6),[some 0,some 3,some 2,some 1,some 6,none,some 5])]⟩,
  ⟨{1,3,5,7,8,10}, 0, [1, 2, 3, 4, 6], [2, 1, 4, 3, 0, 6], [((1,6),[some 0,some 6,none,some 1,some 2,some 3,some 4,some 5]),((2,6),[some 0,some 6,none,some 2,some 1,some 4,some 5]),((3,6),[some 0,some 6,none,some 3,some 2,some 1,some 4,some 5]),((4,6),[some 0,some 6,none,some 4,some 1,some 2,some 5])]⟩,
  ⟨{1,3,6,7,8,9}, 1, [2, 3, 4, 5, 6], [4, 5, 3, 2, 1, 6], [((2,6),[some 0,some 1,some 6,none,some 2,some 3,some 5]),((3,6),[some 0,some 1,some 6,none,some 3,some 4,some 5]),((4,6),[some 0,some 1,some 6,none,some 4,some 3,some 5]),((5,6),[some 0,some 3,some 2,some 1,some 6,none,some 5])]⟩,
  ⟨{2,3,4,5,6,7}, 0, [1, 2, 3, 4, 6], [3, 4, 2, 1, 0, 6], [((1,6),[some 0,some 6,none,some 1,some 2,some 3,some 5]),((2,6),[some 0,some 6,none,some 2,some 3,some 4,some 5]),((3,6),[some 0,some 6,none,some 3,some 2,some 4,some 5]),((4,6),[some 0,some 6,none,some 4,some 2,some 3,some 5])]⟩,
  ⟨{2,3,5,6,7,8}, 4, [0, 1, 2, 3, 6], [0, 1, 2, 3, 4, 6], [((0,6),[some 0,none,some 6,some 4,some 3,some 2,some 5]),((1,6),[some 0,some 1,none,some 6,some 4,some 3,some 5]),((2,6),[some 0,some 1,some 2,none,some 6,some 4,some 5]),((3,6),[some 0,some 2,some 3,none,some 6,some 4,some 5])]⟩,
  ⟨{2,3,5,6,7,9}, 0, [1, 2, 3, 4, 6], [3, 4, 2, 1, 0, 6], [((1,6),[some 0,some 6,none,some 1,some 2,some 3,some 5]),((2,6),[some 0,some 6,none,some 2,some 3,some 4,some 5]),((3,6),[some 0,some 6,none,some 3,some 2,some 4,some 5]),((4,6),[some 0,some 6,none,some 4,some 2,some 3,some 5])]⟩,
  ⟨{2,3,5,6,7,10}, 0, [1, 2, 3, 4, 6], [3, 4, 2, 1, 0, 6], [((1,6),[some 0,some 6,none,some 1,some 2,some 4,some 5]),((2,6),[some 0,some 6,none,some 2,some 3,some 4,some 5]),((3,6),[some 0,some 6,none,some 3,some 2,some 4,some 5]),((4,6),[some 0,some 6,none,some 4,some 3,some 2,some 5])]⟩,
  ⟨{2,3,6,7,8,9}, 1, [2, 3, 4, 5, 6], [4, 5, 3, 2, 1, 6], [((2,6),[some 0,some 1,some 6,none,some 2,some 3,some 5]),((3,6),[some 0,some 1,some 6,none,some 3,some 4,some 5]),((4,6),[some 0,some 1,some 6,none,some 4,some 3,some 5]),((5,6),[some 0,some 2,some 3,some 1,some 6,none,some 5])]⟩,
  ⟨{3,4,5,6,7,8}, 1, [2, 3, 4, 5, 6], [3, 4, 5, 2, 1, 6], [((2,6),[some 0,some 1,some 6,none,some 2,some 3,some 5]),((3,6),[some 0,some 1,some 6,none,some 3,some 2,some 5]),((4,6),[some 0,some 1,some 6,none,some 4,some 3,some 5]),((5,6),[some 0,some 3,some 2,some 1,some 6,none,some 5])]⟩,
  ⟨{3,4,6,7,8,9}, 1, [2, 3, 4, 5, 6], [4, 5, 3, 2, 1, 6], [((2,6),[some 0,some 1,some 6,none,some 2,some 3,some 5]),((3,6),[some 0,some 1,some 6,none,some 3,some 4,some 5]),((4,6),[some 0,some 1,some 6,none,some 4,some 3,some 5]),((5,6),[some 0,some 2,some 3,some 1,some 6,none,some 5])]⟩,
  ⟨{3,5,6,7,8,9}, 1, [2, 3, 4, 5, 6], [4, 5, 3, 2, 1, 6], [((2,6),[some 0,some 1,some 6,none,some 2,some 3,some 5]),((3,6),[some 0,some 1,some 6,none,some 3,some 4,some 5]),((4,6),[some 0,some 1,some 6,none,some 4,some 3,some 5]),((5,6),[some 0,some 3,some 2,some 1,some 6,none,some 5])]⟩,
  ⟨{3,5,6,7,8,10}, 1, [2, 3, 4, 5, 6], [3, 4, 5, 2, 1, 6], [((2,6),[some 0,some 1,some 6,none,some 2,some 3,some 4,some 5]),((3,6),[some 0,some 1,some 6,none,some 3,some 2,some 5]),((4,6),[some 0,some 2,some 1,some 6,none,some 4,some 5]),((5,6),[some 0,some 3,some 2,some 1,some 6,none,some 5])]⟩,
  ⟨{3,6,7,8,9,10}, 1, [2, 3, 4, 5, 6], [5, 4, 3, 2, 1, 6], [((2,6),[some 0,some 1,some 6,none,some 2,some 3,some 4,some 5]),((3,6),[some 0,some 1,some 6,none,some 3,some 4,some 5]),((4,6),[some 0,some 2,some 1,some 6,none,some 4,some 5]),((5,6),[some 0,some 2,some 3,some 1,some 6,none,some 5])]⟩,
  ⟨{1,2,3,5,7,8,10}, 0, [1, 2, 3, 4, 6], [2, 3, 4, 1, 0, 6], [((1,6),[some 0,some 6,none,some 1,some 2,some 3,some 4,some 5]),((2,6),[some 0,some 6,none,some 2,some 1,some 4,some 5]),((3,6),[some 0,some 6,none,some 3,some 2,some 1,some 4,some 5]),((4,6),[some 0,some 6,none,some 4,some 1,some 2,some 5])]⟩,
  ⟨{1,3,4,5,7,8,10}, 0, [1, 2, 3, 4, 6], [2, 1, 4, 3, 0, 6], [((1,6),[some 0,some 6,none,some 1,some 2,some 3,some 4,some 5]),((2,6),[some 0,some 6,none,some 2,some 1,some 4,some 5]),((3,6),[some 0,some 6,none,some 3,some 2,some 1,some 4,some 5]),((4,6),[some 0,some 6,none,some 4,some 1,some 2,some 5])]⟩,
  ⟨{1,3,5,6,7,8,9}, 1, [2, 3, 4, 5, 6], [4, 5, 3, 2, 1, 6], [((2,6),[some 0,some 1,some 6,none,some 2,some 3,some 5]),((3,6),[some 0,some 1,some 6,none,some 3,some 4,some 5]),((4,6),[some 0,some 1,some 6,none,some 4,some 3,some 5]),((5,6),[some 0,some 3,some 2,some 1,some 6,none,some 5])]⟩,
  ⟨{1,3,5,6,7,8,10}, 1, [2, 3, 4, 5, 6], [3, 4, 5, 2, 1, 6], [((2,6),[some 0,some 1,some 6,none,some 2,some 3,some 4,some 5]),((3,6),[some 0,some 1,some 6,none,some 3,some 2,some 5]),((4,6),[some 0,some 1,some 6,none,some 4,some 3,some 2,some 5]),((5,6),[some 0,some 3,some 2,some 1,some 6,none,some 5])]⟩,
  ⟨{1,3,5,7,8,9,10}, 1, [2, 3, 4, 5, 6], [5, 4, 3, 2, 1, 6], [((2,6),[some 0,some 1,some 6,none,some 2,some 3,some 4,some 5]),((3,6),[some 0,some 1,some 6,none,some 3,some 4,some 5]),((4,6),[some 0,some 3,some 2,some 1,some 6,none,some 4,some 5]),((5,6),[some 0,some 3,some 2,some 1,some 6,none,some 5])]⟩,
  ⟨{2,3,5,6,7,8,10}, 4, [0, 1, 2, 3, 6], [0, 1, 2, 3, 4, 6], [((0,6),[some 0,none,some 6,some 4,some 3,some 2,some 5]),((1,6),[some 0,some 2,some 1,none,some 6,some 4,some 5]),((2,6),[some 0,some 1,some 2,none,some 6,some 4,some 5]),((3,6),[some 0,some 2,some 3,none,some 6,some 4,some 5])]⟩,
  ⟨{1,3,4,5,6,7,8,9}, 1, [2, 3, 4, 5, 6], [4, 5, 3, 2, 1, 6], [((2,6),[some 0,some 1,some 6,none,some 2,some 3,some 5]),((3,6),[some 0,some 1,some 6,none,some 3,some 4,some 5]),((4,6),[some 0,some 1,some 6,none,some 4,some 3,some 5]),((5,6),[some 0,some 3,some 2,some 1,some 6,none,some 5])]⟩,
  ⟨{1,3,4,5,6,7,8,10}, 1, [2, 3, 4, 5, 6], [3, 4, 5, 2, 1, 6], [((2,6),[some 0,some 1,some 6,none,some 2,some 3,some 4,some 5]),((3,6),[some 0,some 1,some 6,none,some 3,some 2,some 5]),((4,6),[some 0,some 1,some 6,none,some 4,some 3,some 2,some 5]),((5,6),[some 0,some 3,some 2,some 1,some 6,none,some 5])]⟩,
  ⟨{2,3,4,5,6,7,8,10}, 4, [0, 1, 2, 3, 6], [0, 1, 2, 3, 4, 6], [((0,6),[some 0,none,some 6,some 4,some 3,some 2,some 5]),((1,6),[some 0,some 2,some 1,none,some 6,some 4,some 5]),((2,6),[some 0,some 1,some 2,none,some 6,some 4,some 5]),((3,6),[some 0,some 2,some 3,none,some 6,some 4,some 5])]⟩
]

def Listed (M : Finset (Fin 11)) : Prop := (leafPlans.any fun D=>decide (D.omitted=M))=true

instance (M : Finset (Fin 11)) : Decidable (Listed M) := by unfold Listed; infer_instance

theorem exclude {V : Type u} [Fintype V] {p δ surplus : Nat} (G : SimpleGraph V)
    (minimum : ∀ x,δ≤degree G.Adj x) (margin : Fintype.card V+surplus≤4*δ) (six : 5≤surplus)
    (floor : 24≤δ) (stock : 30≤δ+surplus) (long : 14≤p) (roof : p≤31) (P : Path G.Adj (p+1)) (Q : Path G.Adj 6)
    (apart : ∀ i j,P.vertex i≠Q.vertex j) (standard : ¬Extends P) (detour : ¬OutsideExtension P Q)
    (pattern : Listed (Odd36FiveDetourMissing.missing G Q))
    (noRepeat : ∀ i j : Fin 6,i<j → j.val ≤ i.val+3 → ∀ z w : Exterior P Q apart,
      G.Adj (Q.vertex i) z.val.val → G.Adj (Q.vertex j) z.val.val →
      G.Adj (Q.vertex i) w.val.val → G.Adj (Q.vertex j) w.val.val → z=w) : False := by
  classical
  obtain ⟨D,listed,maskEq⟩ := List.any_eq_true.mp pattern
  have exactMask : D.omitted=Odd36FiveDetourMissing.missing G Q := of_decide_eq_true maskEq
  have verified : (leafPlans.all fun D=>decide (Valid D))=true := by decide +kernel
  obtain ⟨rowsInj,inside,short,walk,pairs⟩ := of_decide_eq_true (List.all_eq_true.mp verified D listed)
  let Z := Exterior P Q apart
  obtain ⟨z,anchor⟩ := C34OrdinaryFarNeighbor.exists_exterior G minimum (by omega) (by omega) (by decide)
    P Q apart standard ⟨Q.vertex D.anchor,fun i=>apart i D.anchor⟩
  let label : Fin 7→V := Fin.append Q.vertex (fun _ : Fin 1=>z.val.val)
  have onCore (i : Fin 6) : label (Fin.castAdd 1 i)=Q.vertex i := by simp [label]
  have atLeaf (i : Fin 1) : label (Fin.natAdd 6 i)=z.val.val := by simp [label]
  have first : label 0=Q.vertex 0 := onCore 0
  have last : label 5=Q.vertex 5 := onCore 5
  have leaf : label 6=z.val.val := atLeaf 0
  have once : Function.Injective label := by
    intro i
    refine Fin.addCases (m:=6) (n:=1) ?_ ?_ i
    · intro a j
      refine Fin.addCases (m:=6) (n:=1) ?_ ?_ j
      · intro d eq
        rw [onCore,onCore] at eq
        exact congrArg (Fin.castAdd 1) (Q.injective eq)
      intro d eq
      rw [onCore,atLeaf] at eq
      exact (z.property a (Subtype.ext eq)).elim
    intro a j
    refine Fin.addCases (m:=6) (n:=1) ?_ ?_ j
    · intro d eq
      rw [atLeaf,onCore] at eq
      exact (z.property d (Subtype.ext eq.symm)).elim
    intro d _
    exact congrArg (Fin.natAdd 6) (Subsingleton.elim a d)
  have away (i : Fin (p+1)) (j : Fin 7) : P.vertex i≠label j := by
    refine Fin.addCases (m:=6) (n:=1) ?_ ?_ j
    · intro d
      rw [onCore]
      exact apart i d
    intro d
    rw [atLeaf]
    exact z.val.property i
  have restrictBase (i : Fin 7) (h : i.val<6) : label i=Q.vertex ⟨i.val,h⟩ := by
    have eq : Fin.castAdd 1 (⟨i.val,h⟩ : Fin 6)=i := Fin.ext rfl
    simpa only [eq] using onCore ⟨i.val,h⟩
  have knownSound (i j : Fin 7) (hit : known D i j) : G.Adj (label i) (label j) := by
    unfold known at hit
    split at hit
    · rename_i h
      rw [restrictBase i h.1,restrictBase j h.2]
      rw [exactMask] at hit
      exact (Odd34FiveGraph.graph_agrees G Q _ _).mp hit
    rcases of_decide_eq_true hit with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · rw [onCore,leaf]
      exact anchor
    rw [onCore,leaf]
    exact anchor.symm
  let W := {w : Z // w≠z}
  let A (i : Fin 5) : Outside P := ⟨label (row D i),fun j=>away j _⟩
  let line (i : Fin 5) (w : W) := G.Adj (A i).val w.val.val.val
  have prevents (i j : Fin 5) (_order : i<j) (w : W)
      (route : Detour (q:=5) (some (0:Fin 7)) (some 5) (gain D (row D i) (row D j))
        (withContact D (row D i) (row D j)))
      (iw : line i w) (jw : line j w) : False := by
    let withExtra (a : Option (Fin 7)) : V := a.elim w.val.val.val label
    have avoids (a : Fin 7) : label a≠w.val.val.val := by
      refine Fin.addCases (m:=6) (n:=1) ?_ ?_ a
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
    have safe (i : Fin (p+1)) (a : Option (Fin 7)) : P.vertex i≠withExtra a := by
      cases a with
      | none => exact w.val.val.property i
      | some a => exact away i a
    apply detour
    refine Odd35LocalRoute.extend G P Q withExtra named safe (some 0) (some 5) first last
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
      have coreI : (row D i).val<6 := by omega
      dsimp only [line] at iw jw it jt
      rw [show (A i).val=Q.vertex ⟨(row D i).val,coreI⟩ from restrictBase _ coreI] at iw it
      rw [show (A j).val=Q.vertex ⟨(row D j).val,coreJ⟩ from restrictBase _ coreJ] at jw jt
      exact Subtype.ext (noRepeat ⟨(row D i).val,coreI⟩ ⟨(row D j).val,coreJ⟩ sorted gap w.val t.val iw jw it jt)
    exact (prevents i j ij w route iw jw).elim
  have lastList : leafPlans.all (fun D=>decide (row D 4=6))=true := by decide +kernel
  have last : row D 4=6 := of_decide_eq_true (List.all_eq_true.mp lastList D listed)
  have mustPay (i j : Fin 5) (ij : i<j) (w : W) (wi : line i w) (wj : line j w) : j.val<4 := by
    by_contra! greater
    have isLast : j=4 := Fin.ext (by have h:=j.isLt;omega)
    subst j
    rcases pairs i 4 ij with ⟨within,low⟩|route
    · rw [last] at within
      omega
    exact prevents i 4 ij w route wi wj
  have outer := C36PaidFiveLines.score line (fun _ j=>j.val<4) mustPay repeated
  have charged : Fintype.card {a : Fin 5×Fin 5 // a.1<a.2 ∧ a.2.val<4}=6 := by decide +kernel
  have overlapBound : Nat.card {a : Fin 5×Fin 5 // a.1<a.2 ∧ a.2.val<4}=6 := by
    simpa only [Fintype.card_eq_nat_card] using charged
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
  have payP := CroppedUnorderedGapBudget.selected_injective G P T disjoint standard embed injective
  simp only [positions] at payP
  have width : 5≤n+1 := by
    have bound := Fintype.card_le_of_injective embed injective
    simpa only [Fintype.card_fin] using bound
  have saving : 3≤(p+n+1)/6 := by omega
  let cap (i : Fin 5) : Nat :=
    if h : (row D i).val<6 then Odd34FiveGraph.modelDegree D.omitted ⟨(row D i).val,h⟩ else 3
  have exactCap : (leafPlans.all fun D => decide
      (D.carrier.length + ∑ i : Fin 5, (if h : (row D i).val<6 then
        Odd34FiveGraph.modelDegree D.omitted ⟨(row D i).val,h⟩ else 3) ≤ 29)) = true := by
    decide +kernel
  have insideCap : D.carrier.length+(∑ i : Fin 5,cap i)≤29 :=
    of_decide_eq_true (List.all_eq_true.mp exactCap D listed)
  have capQ (i : Fin 5) : contacts Q (A i).val≤cap i := by
    unfold cap
    change contacts Q (label (row D i))≤_
    split
    · rename_i inside
      rw [restrictBase _ inside,exactMask]
      exact le_of_eq (Odd34FiveGraph.degree_agrees G Q _).symm
    · rename_i outside
      have atLast : row D i=6 := Fin.ext (by have := (row D i).isLt;omega)
      rw [atLast,leaf]
      have sparse := BicycleLengthBound.contacts_sparse (GraphPathComponents.outsideGraph G P)
        (liftOutside P Q apart) (ShortWindowDetours.no_lifted_extension P Q apart detour) z.val z.property
      change 2*contacts Q z.val.val≤7 at sparse
      omega
  have payQ := Finset.sum_le_sum (s:=(Finset.univ : Finset (Fin 5))) (fun i _=>capQ i)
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
  change Fintype.card V=p+7+Fintype.card Z at order
  let inject : W ⊕ Unit → Z := Sum.elim Subtype.val (fun _=>z)
  have onceOutside : Function.Injective inject := by
    rintro (a|⟨⟩) (b|⟨⟩) equal
    · exact congrArg Sum.inl (Subtype.ext equal)
    · exact (a.property equal).elim
    · exact (b.property equal.symm).elim
    · rfl
  have outerCap : Fintype.card W+1≤Fintype.card Z := by
    simpa only [Fintype.card_sum,Fintype.card_unit] using Fintype.card_le_of_injective inject onceOutside
  have outerBound : (∑ i,count i)≤Fintype.card W+6 := by
    simpa only [count,Fintype.card_eq_nat_card,overlapBound] using outer
  omega

#print axioms exclude
end Erdos556External.C34FiveRecruitLeaf
