module
public meta import Lean.PrivateName
import all CroppedUnorderedGapBudget
import all Odd34FiveGraph
import all Even20FiveLineCharge6
import all C38OrdinaryFarNeighbor
import all Odd35LowData
import all Odd35LocalAccounting
import all Even20FiveDetourStock
import all Odd35StockSets
import all C38FiveLineCharge
import all Odd36FiveDetourRoutes
import all FourRowNoDoubleFan
import all Even20FiveRecruitTight
import all Odd36FiveDetourScore
import all Odd36FiveDetourDense
import all Odd39FiveDetour
import all Even20FiveFanCertificate
import all C38FanExecute
import all C38FanProofs
import all Even20FiveFanBorders
import all Odd34FanWitness
import all Erdos556External.Even47DetourIncidence
import all OddFourWindowCharges

/- C38FiveRecruitLeaf -/

namespace Erdos556External.C38FiveRecruitLeaf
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
    (minimum : ∀ x,δ≤degree G.Adj x) (margin : Fintype.card V+surplus≤4*δ) (six : 6≤surplus)
    (floor : 27≤δ) (stock : 39≤δ+surplus) (long : 14≤p) (roof : p≤35) (P : Path G.Adj (p+1)) (Q : Path G.Adj 6)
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
  obtain ⟨z,anchor⟩ := C38OrdinaryFarNeighbor.exists_exterior G minimum (by omega) (by omega) (by decide)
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
  have outer := Even20FiveLineCharge6.score line repeated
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
  have capQ (i : Fin 5) : contacts Q (A i).val≤5 := by
    have capCore (j : Fin 6) : contacts Q (label (Fin.castAdd 1 j))≤5 := by
      rw [onCore]
      exact contacts_at_vertex_bound (fun _ e=>G.irrefl e) Q j
    have capLeaf (j : Fin 1) : contacts Q (label (Fin.natAdd 6 j))≤5 := by
      rw [atLeaf]
      have sparse := BicycleLengthBound.contacts_sparse (GraphPathComponents.outsideGraph G P)
        (liftOutside P Q apart) (ShortWindowDetours.no_lifted_extension P Q apart detour) z.val z.property
      change 2*contacts Q z.val.val≤7 at sparse
      omega
    change contacts Q (label (row D i))≤5
    exact Fin.addCases (m:=6) (n:=1) (motive:=fun j=>contacts Q (label j)≤5) capCore capLeaf (row D i)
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
  change (∑ i,count i)≤Fintype.card W+10 at outer
  omega

#print axioms exclude
end Erdos556External.C38FiveRecruitLeaf

/- C38FiveDetourStock -/

namespace Erdos556External.C38FiveDetourStock
open SimpleGraph Erdos556.OddWindows PathExtension TwoPathExtension
open PathDoubleSweep (contacts)
open ThreeSegmentFan (Exterior)
open Odd36FiveDetourPlans
open Odd34FiveGraph (modelDegree total common)
open scoped BigOperators
set_option autoImplicit false
universe u

open Even20FiveDetourStock (Screen Allowed Tight Extra)

macro "c38FiveStockFact%" name:ident : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `Even20FiveDetourStock name.getId))

abbrev Leaves (M : Finset (Fin 11)) : Prop := C38FiveRecruitLeaf.Listed M ∨ Tight M ∨ Extra M

theorem impossible_or_leaf {V : Type u} [Fintype V] {p δ surplus : Nat} (G : SimpleGraph V)
    (minimum : ∀ x,δ≤degree G.Adj x) (margin : Fintype.card V+surplus≤4*δ) (six : 6≤surplus) (stock : 39≤δ+surplus) (long : 14≤p)
    (P : Path G.Adj (p+1)) (Q : Path G.Adj 6) (apart : ∀ i j,P.vertex i≠Q.vertex j)
    (standard : ¬Extends P) (detour : ¬OutsideExtension P Q)
    (small : (Odd36FiveDetourMissing.missing G Q).card≤8) (screen : Screen (Odd36FiveDetourMissing.missing G Q))
    (noRepeat : ∀ h : Fin 6,Allowed h → ∀ i j : Fin 6,i<j →
      h.val ≤ i.val → j.val≤h.val+3 → ∀ z w : Exterior P Q apart,
      G.Adj (Q.vertex i) z.val.val → G.Adj (Q.vertex j) z.val.val →
      G.Adj (Q.vertex i) w.val.val → G.Adj (Q.vertex j) w.val.val → z=w) : Leaves (Odd36FiveDetourMissing.missing G Q) := by
  classical
  have positive : 0∉Odd36FiveDetourMissing.missing G Q := fun h=>(Finset.mem_filter.mp h).2.1 rfl
  rcases (c38FiveStockFact% Erdos556External.Even20FiveDetourStock.choose) (Odd36FiveDetourMissing.missing G Q) positive small screen with ⟨D,valid,free⟩|parity
  · exfalso
    let row := (c38FiveStockFact% Erdos556External.Even20FiveDetourStock.StockPlan.row) D
    let plan := (c38FiveStockFact% Erdos556External.Even20FiveDetourStock.StockPlan.plan) D
    refine C38FiveLineCharge.impossible G minimum margin (q:=5) (by omega) long P Q apart standard
      row valid.1.injective ?_
    intro i j ordered z w zi zj wi wj
    have checked := valid.2 i j ordered
    change (match lookupRoute plan (row i) (row j) with
      | none => ∃ h : Fin 6,Allowed h ∧ h.val≤(row i).val ∧ (row j).val≤h.val+3
      | some route => OrderValid plan (row i) (row j) route) at checked
    cases rule : lookupRoute plan (row i) (row j) with
    | none =>
      rw [rule] at checked
      obtain ⟨h,allowed,first,last⟩ := checked
      exact noRepeat h allowed _ _ (valid.1 ordered) first last z w zi zj wi wj
    | some route =>
      rw [rule] at checked
      exact (detour (Odd36FiveDetourRoutes.insert G P Q apart plan free checked z zi zj)).elim

  exact parity

#print axioms impossible_or_leaf
end Erdos556External.C38FiveDetourStock

/- C38FiveDetourRecruit -/

namespace Erdos556External.C38FiveDetourRecruit

open SimpleGraph Erdos556.OddWindows PathExtension TwoPathExtension Even47DetourIncidence
open PathDoubleSweep (contacts)
open ThreeSegmentFan (Exterior)
open scoped Classical BigOperators
set_option autoImplicit false
universe u

macro "oldFive%" name:ident : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `Odd39FiveDetour name.getId))

macro "oldFiveIncidence%" name:ident : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `Erdos556External.TwoPathExtension name.getId))

macro "fanLedger%" name:ident : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `Erdos556External.TwoPathExtension name.getId))

set_option maxHeartbeats 0 in
theorem recruit {V : Type u} [Fintype V] {p δ surplus : Nat} (G : SimpleGraph V)
    (minimum : ∀ x,δ≤degree G.Adj x) (margin : Fintype.card V+surplus≤4*δ) (six : 6≤surplus) (long : 14≤p) (floor : 27≤δ) (stock : 39≤δ+surplus) (roof : p≤35)
    (P : Path G.Adj (p+1)) (Q : Path G.Adj (5+1)) (apart : ∀ i j,P.vertex i≠Q.vertex j)
    (standard : ¬Extends P) (detour : ¬OutsideExtension P Q) :
    ∃ h : Nat,∃ room : h+3≤5,Nonempty (FourRowNonconsecutive.Witnesses
      (fun (i : Fin 4) (z : Exterior P Q apart)=>G.Adj (firstRows (liftOutside P Q apart) h room i).val z.val.val) 2) := by
  classical
  let T := liftOutside P Q apart
  let Z := Exterior P Q apart
  let A (h : Nat) (room : h+3≤5) := firstRows T h room
  let row (h : Nat) (room : h+3≤5) (r : Fin 4) (z : Z) := G.Adj (A h room r).val z.val.val
  let count (h : Nat) (room : h+3≤5) (r : Fin 4) := Fintype.card {z // row h room r z}
  let score (h : Nat) (room : h+3≤5) := fourSum (count h room)
  let u (i : Fin 6) := contacts P (Q.vertex i)
  let v (i : Fin 6) := contacts Q (Q.vertex i)
  have room0 : 0+3≤5 := by decide
  have room2 : 2+3≤5 := by decide
  have disjoint (h : Nat) (room : h+3≤5) (i j : Fin 4)
      (step : i.val+1=j.val) (z : Z) : ¬(row h room i z ∧ row h room j z) :=
    consecutive_disjoint G P Q apart detour h room i j step z
  by_contra! noFan
  have leftScore : score 0 room0≤Fintype.card Z+2 :=
    FourRowNoDoubleFan.score_le G P Q apart detour 0 room0
      (fun many=>(noFan 0 room0).false (Classical.choice many))
  have split (h : Nat) (room : h+3≤5) :
      4*δ≤fourSum (fun i=>contacts P (A h room i).val)+
        fourSum (fun i=>contacts Q (A h room i).val)+score h room := by
    have total := four_split G minimum P Q apart (A h room)
    unfold fourSum at total ⊢
    dsimp only at total ⊢
    rw [exterior_rows G P Q apart (A h room) 0,exterior_rows G P Q apart (A h room) 1,
      exterior_rows G P Q apart (A h room) 2,exterior_rows G P Q apart (A h room) 3] at total
    exact total
  have l := split 0 room0
  have r := split 2 room2
  change 4*δ≤u 0+u 1+u 2+u 3+(v 0+v 1+v 2+v 3)+score 0 room0 at l
  change 4*δ≤u 2+u 3+u 4+u 5+(v 2+v 3+v 4+v 5)+score 2 room2 at r
  have lp : u 0+u 1+u 2+u 3≤p+1 := by
    let U := Q.window (D:=3) ⟨0,by decide⟩
    have paid := CroppedUnorderedGapBudget.selected_injective G (q:=3) P U
      (fun i j=>apart i ⟨0+j.val,by have h:=j.isLt;omega⟩) standard id (fun _ _ h=>h)
    have full : (Finset.univ : Finset (Fin 4))={0,1,2,3} := by decide
    rw [full] at paid
    simp [Finset.sum_insert,Nat.add_assoc] at paid
    simp only [←Nat.add_assoc] at paid
    change u 0+u 1+u 2+u 3+(p+4)/5≤p+4 at paid
    omega
  have vBound (i : Fin 6) : v i≤5 := contacts_at_vertex_bound (fun _ e=>G.irrefl e) Q i
  have e0 := vBound 0
  have e1 := vBound 1
  have e2 := vBound 2
  have e3 := vBound 3
  have e4 := vBound 4
  have e5 := vBound 5
  have order := split_order G P Q apart
  change Fintype.card V=p+5+2+Fintype.card Z at order
  have rightScore : score 2 room2≤Fintype.card Z+2 :=
    FourRowNoDoubleFan.score_le G P Q apart detour 2 room2
      (fun many=>(noFan 2 room2).false (Classical.choice many))
  have rp : u 2+u 3+u 4+u 5≤p+1 := by
    let U := Q.window (D:=3) ⟨2,by decide⟩
    have paid := CroppedUnorderedGapBudget.selected_injective G (q:=3) P U
      (fun i j=>apart i ⟨2+j.val,by have h:=j.isLt;omega⟩) standard id (fun _ _ h=>h)
    have full : (Finset.univ : Finset (Fin 4))={0,1,2,3} := by decide
    rw [full] at paid
    simp [Finset.sum_insert,Nat.add_assoc] at paid
    simp only [←Nat.add_assoc] at paid
    change u 2+u 3+u 4+u 5+(p+4)/5≤p+4 at paid
    omega
  have all := CroppedUnorderedGapBudget.selected_injective G P Q apart standard id (fun _ _ h=>h)
  change (∑ j : Fin 6,u j)+(p+6)/7≤p+6 at all
  have wholeSaving : 2≤(p+6)/7 := by omega
  have centers : u 2+u 3≤p-3 := by
    let U := Q.window (D:=1) ⟨2,by decide⟩
    have paid := CroppedUnorderedGapBudget.selected_injective G (q:=1) P U
      (fun i j=>apart i ⟨2+j.val,by have h:=j.isLt;omega⟩) standard id (fun _ _ h=>h)
    have full : (Finset.univ : Finset (Fin 2))={0,1} := by decide
    rw [full,Finset.sum_insert (by decide : (0 : Fin 2)∉({1} : Finset (Fin 2))),Finset.sum_singleton] at paid
    change u 2+u 3+(p+2)/3≤p+2 at paid
    omega
  rw [(oldFive% Erdos556External.Odd39FiveDetour.six_sum)] at all
  have repeatWindow (h : Nat) (room : h+3≤5)
      (none : ¬Nonempty (FourRowNonconsecutive.Witnesses (row h room) 2))
      (i j : Fin 4) (ij : i<j) (z w : Z)
      (iz : row h room i z) (jz : row h room j z)
      (iw : row h room i w) (jw : row h room j w) : z=w := by
    by_cases near : i.val+1=j.val
    · exact (disjoint h room i j near z ⟨iz,jz⟩).elim
    by_contra different
    let sample (x : Fin 2) := if x=0 then z else w
    have finite (x : Fin 2) : x=0 ∨ x=1 := by omega
    have once : Function.Injective sample := by
      intro x y eq
      rcases finite x with rfl|rfl <;> rcases finite y with rfl|rfl
      · rfl
      · exact (different (by simpa [sample] using eq)).elim
      · exact (different (by simpa [sample] using eq.symm)).elim
      rfl
    apply none
    refine ⟨⟨i,j,by omega,sample,once,?_,?_⟩⟩
    · intro x
      rcases finite x with rfl|rfl
      · exact iz
      exact iw
    intro x
    rcases finite x with rfl|rfl
    · exact jz
    exact jw
  have localized (h : Nat) (room : h+3≤5)
      (none : ¬Nonempty (FourRowNonconsecutive.Witnesses (row h room) 2))
      (i j : Fin 6) (sorted : i<j) (low : h ≤ i.val) (high : j.val≤h+3)
      (z w : Z) (iz : G.Adj (Q.vertex i) z.val.val) (jz : G.Adj (Q.vertex j) z.val.val)
      (iw : G.Adj (Q.vertex i) w.val.val) (jw : G.Adj (Q.vertex j) w.val.val) : z=w := by
    have orderIJ : i.val < j.val := sorted
    let a : Fin 4 := ⟨i.val-h,by omega⟩
    let b : Fin 4 := ⟨j.val-h,by omega⟩
    have ai : (⟨h+a.val,by have t:=a.isLt; omega⟩ : Fin 6)=i := Fin.ext (by dsimp [a];omega)
    have bj : (⟨h+b.val,by have t:=b.isLt; omega⟩ : Fin 6)=j := Fin.ext (by dsimp [b];omega)
    have first (x : Z) (e : G.Adj (Q.vertex i) x.val.val) : row h room a x := by
      change G.Adj (Q.vertex ⟨h+a.val,_⟩) x.val.val
      rwa [ai]
    have last (x : Z) (e : G.Adj (Q.vertex j) x.val.val) : row h room b x := by
      change G.Adj (Q.vertex ⟨h+b.val,_⟩) x.val.val
      rwa [bj]
    exact repeatWindow h room none a b (by change i.val-h < j.val-h; omega) z w
      (first z iz) (last z jz) (first w iw) (last w jw)
  have withCommon (common : ∃ z : Fin 6,
      G.Adj (Q.vertex 2) (Q.vertex z) ∧ G.Adj (Q.vertex 3) (Q.vertex z)) :
      23≤(∑ i : Fin 6,v i)+v 2+v 3 := by
    obtain ⟨z,first,last⟩ := common
    have sparse : 2*(u 2+u 3)<p+6 := by
      by_contra! enough
      exact standard (CommonNeighborExtension.extend_through_common
        (fun _ _ e=>e.symm) (fun _ e=>G.irrefl e) P (Q.vertex 2) (Q.vertex 3) (Q.vertex z)
        (fun e=>(by decide : (2:Fin 6)≠3) (Q.injective e))
        (fun i=>apart i 2) (fun i=>apart i 3) (fun i=>apart i z) first last.symm enough)
    rw [(oldFive% Erdos556External.Odd39FiveDetour.six_sum)]
    omega
  have pLeft := BicycleLengthBound.contacts_sparse G P standard (Q.vertex 2) (fun i=>apart i 2)
  have pRight := BicycleLengthBound.contacts_sparse G P standard (Q.vertex 3) (fun i=>apart i 3)
  change 2*u 2≤p+2 at pLeft
  change 2*u 3≤p+2 at pRight
  have weighted : 20≤(∑ i : Fin 6,v i)+v 2+v 3 := by
    rw [(oldFive% Erdos556External.Odd39FiveDetour.six_sum)]
    omega
  have withoutCommon (no : ¬∃ z : Fin 6,
      G.Adj (Q.vertex 2) (Q.vertex z) ∧ G.Adj (Q.vertex 3) (Q.vertex z)) : v 2+v 3≤6 := by
    by_contra! enough
    exact no ((oldFive% Erdos556External.Odd39FiveDetour.common_of_seven) G Q (by
      change 7≤v 2+v 3
      omega))
  have lower : 13≤∑ i : Fin 6,v i := by
    by_cases common : ∃ z : Fin 6,G.Adj (Q.vertex 2) (Q.vertex z) ∧ G.Adj (Q.vertex 3) (Q.vertex z)
    · have large := withCommon common
      omega
    have capped := withoutCommon common
    omega
  let M := Odd36FiveDetourMissing.missing G Q
  have capM := Odd36FiveDetourMissing.card_bound G Q
  change 2*M.card+(∑ i : Fin 6,v i)≤30 at capM
  have small : M.card≤8 := by omega
  have model (i : Fin 6) : Odd34FiveGraph.modelDegree M i=v i := Odd34FiveGraph.degree_agrees G Q i
  have modeled : Odd34FiveGraph.total M=∑ i : Fin 6,v i := Finset.sum_congr rfl (fun i _=>model i)
  have sameCommon : Odd34FiveGraph.common M ↔ ∃ z : Fin 6,
      G.Adj (Q.vertex 2) (Q.vertex z) ∧ G.Adj (Q.vertex 3) (Q.vertex z) := by
    unfold Odd34FiveGraph.common
    constructor <;> rintro ⟨z,x,y⟩
    · exact ⟨z,(Odd34FiveGraph.graph_agrees G Q 2 z).mp x,(Odd34FiveGraph.graph_agrees G Q 3 z).mp y⟩
    exact ⟨z,(Odd34FiveGraph.graph_agrees G Q 2 z).mpr x,(Odd34FiveGraph.graph_agrees G Q 3 z).mpr y⟩
  have room1 : 1+3≤5 := by decide
  have m := split 1 room1
  change 4*δ≤u 1+u 2+u 3+u 4+(v 1+v 2+v 3+v 4)+score 1 room1 at m
  have middleScore : score 1 room1≤Fintype.card Z+2 :=
    FourRowNoDoubleFan.score_le G P Q apart detour 1 room1
      (fun many=>(noFan 1 room1).false (Classical.choice many))
  have mp : u 1+u 2+u 3+u 4≤p+1 := by
    let U := Q.window (D:=3) ⟨1,by decide⟩
    have paid := CroppedUnorderedGapBudget.selected_injective G (q:=3) P U
      (fun i j=>apart i ⟨1+j.val,by have h:=j.isLt;omega⟩) standard id (fun _ _ h=>h)
    have full : (Finset.univ : Finset (Fin 4))={0,1,2,3} := by decide
    rw [full] at paid
    simp [Finset.sum_insert,Nat.add_assoc] at paid
    simp only [←Nat.add_assoc] at paid
    change u 1+u 2+u 3+u 4+(p+4)/5≤p+4 at paid
    omega
  have screened : Even20FiveDetourStock.Screen M := by
    unfold Even20FiveDetourStock.Screen
    simp only [model,modeled]
    exact ⟨by omega,by omega,by omega,weighted,
      fun near=>withCommon (sameCommon.mp near),
      fun far=>withoutCommon (fun yes=>far (sameCommon.mpr yes))⟩
  have noRepeat (h : Fin 6) (allowed : h.val≤2) (i j : Fin 6)
      (ordered : i<j) (low : h.val ≤ i.val) (high : j.val ≤ h.val+3)
      (z w : Z) (zi : G.Adj (Q.vertex i) z.val.val) (zj : G.Adj (Q.vertex j) z.val.val)
      (wi : G.Adj (Q.vertex i) w.val.val) (wj : G.Adj (Q.vertex j) w.val.val) : z=w := by
    have room : h.val+3≤5 := by omega
    exact localized h.val room (fun many=>(noFan h.val room).false (Classical.choice many))
      i j ordered low high z w zi zj wi wj
  have badLeaf := C38FiveDetourStock.impossible_or_leaf G minimum margin six stock long P Q apart standard detour
    small screened noRepeat
  have nearRepeat (i j : Fin 6) (ordered : i<j) (near : j.val ≤ i.val+3) (z w : Z)
      (zi : G.Adj (Q.vertex i) z.val.val) (zj : G.Adj (Q.vertex j) z.val.val)
      (wi : G.Adj (Q.vertex i) w.val.val) (wj : G.Adj (Q.vertex j) w.val.val) : z=w := by
    let h : Fin 6 := ⟨min i.val 2,by omega⟩
    have allowed : h.val≤2 := by change min i.val 2≤2; exact min_le_right ..
    have low : h.val ≤ i.val := by change min i.val 2 ≤ i.val; exact min_le_left ..
    have high : j.val ≤ h.val+3 := by change j.val ≤ min i.val 2+3; have t:=j.isLt; omega
    exact noRepeat h allowed i j ordered low high z w zi zj wi wj
  rcases badLeaf with leaf|tight|extra
  · exact C38FiveRecruitLeaf.exclude G minimum margin six floor stock long roof P Q apart standard detour leaf nearRepeat
  · exact Even20FiveRecruitTight.exclude G minimum (by omega) long P Q apart standard detour tight nearRepeat
  exact Even20FiveRecruitTight.exclude_extra G minimum (by omega) long P Q apart standard detour extra

#print axioms recruit
end Erdos556External.C38FiveDetourRecruit

/- C38FiveFan -/

namespace Erdos556External.C38FiveFan
open SimpleGraph Erdos556.OddWindows PathExtension TwoPathExtension
open PathDoubleSweep (contacts)
open ThreeSegmentFan (Exterior)
open Odd35LowPattern Odd34FanData Odd34FanPhysical
set_option autoImplicit false
universe u

def BorderExclusion : Prop :=
  ∀ {V : Type u} [Fintype V] {p δ surplus : Nat} (G : SimpleGraph V),
    (∀ x,δ≤degree G.Adj x) → Fintype.card V+surplus≤4*δ → 6≤surplus → 39≤δ+surplus → 14≤p →
    ∀ (P : Path G.Adj (p+1)) (Q : Path G.Adj 6) (apart : ∀ i j,P.vertex i≠Q.vertex j),
      ¬Extends P → ¬OutsideExtension P Q →
      ∀ (b c : Exterior P Q apart),b≠c →
        ∀ S : Shape 5,S.off=missing G Q S.h →
        (∀ a,back S.b S.i S.j a=true ↔ G.Adj (Q.vertex a) b.val.val) →
        (∀ a,back S.c S.i S.j a=true ↔ G.Adj (Q.vertex a) c.val.val) →
        Even20FiveFanCertificate.Border S → False

theorem border_exclusion : BorderExclusion := by
  intro V inst p δ surplus G minimum margin six stock long P Q apart standard detour b c different S off bLinks cLinks border
  obtain ⟨plan,checked⟩ : ∃ plan, Even20FanTree.check (Odd29FanData.Bounds.fromShape S) plan=true := by
    rcases border with rfl|rfl|rfl
    · exact ⟨Even20FiveFanBorders.plan0,Even20FiveFanBorders.checked0⟩
    · exact ⟨Even20FiveFanBorders.plan1,Even20FiveFanBorders.checked1⟩
    · exact ⟨Even20FiveFanBorders.plan2,Even20FiveFanBorders.checked2⟩
  exact C38FanTree.exclude G minimum margin six stock long (by decide) P Q apart standard detour
    b c different (Odd29FanData.Bounds.fromShape S) (known_real b c S off bLinks cLinks)
      (upper_real b c S off bLinks cLinks) plan checked

theorem exclude {V : Type u} [Fintype V] {p δ h surplus : Nat} (G : SimpleGraph V)
    (minimum : ∀ x,δ≤degree G.Adj x) (margin : Fintype.card V+surplus≤4*δ) (six : 6≤surplus) (stock : 39≤δ+surplus) (long : 14≤p)
    (P : Path G.Adj (p+1)) (Q : Path G.Adj (5+1)) (apart : ∀ i j,P.vertex i≠Q.vertex j)
    (standard : ¬Extends P) (detour : ¬OutsideExtension P Q) (room : h+3≤5)
    (b c : Exterior P Q apart) (different : b≠c) (i j : Core 5)
    (gap : h ≤ i.val ∧ i.val+1 < j.val ∧ j.val≤h+3)
    (bi : G.Adj (Q.vertex i) b.val.val) (bj : G.Adj (Q.vertex j) b.val.val)
    (ci : G.Adj (Q.vertex i) c.val.val) (cj : G.Adj (Q.vertex j) c.val.val)
    (bCap : contacts Q b.val.val≤3) (cCap : contacts Q c.val.val≤3)
    (heavy : 10<contacts Q b.val.val+contacts Q c.val.val+
      contacts Q (Q.vertex ⟨h+1,by omega⟩)+contacts Q (Q.vertex ⟨h+2,by omega⟩)) : False := by
  classical
  have ne : i≠j := fun eq=>by have near:=gap.2.1;rw [eq] at near;omega
  obtain ⟨a,canA,countA,linksA,_⟩ := Odd34FanWitness.weak G P Q apart detour b i j ne bi bj bCap
  obtain ⟨d,canD,countD,linksD,_⟩ := Odd34FanWitness.weak G P Q apart detour c i j ne ci cj cCap
  let M := missing G Q h
  have ceiling := coreBudget G Q h room
  change M.card+_+_≤2*5 at ceiling
  have admissible : ∀ e∈M,e∈available h := by
    intro e mem
    exact in_available h e ((Finset.mem_filter.mp mem).2.1)
  have few : M.card≤5 := by omega
  obtain ⟨pair,first,last⟩ := Odd35LowWitness.classify_ends room i j gap
  change (ends h pair).1=i at first
  change (ends h pair).2=j at last
  let S : Shape 5 := ⟨h,M,(ends h pair).1,(ends h pair).2,a,d⟩
  have guard : Even20FiveFanCertificate.localBound S := by
    change (h=0 ∨ h=1 ∨ h=2) ∧ 2*5+count a+count d > 10+M.card ∧
      noCollision (ends h pair).1 (ends h pair).2 a=true ∧
      noCollision (ends h pair).1 (ends h pair).2 d=true ∧ Even20FiveFanCertificate.oddGuard S
    rw [first,last]
    refine ⟨by omega,?_,canA,canD,?_⟩
    · omega
    trivial
  have result := Even20FiveFanCertificate.choose h M pair a d admissible few guard
  have bPhysical (k : Core 5) : back S.b S.i S.j k=true ↔ G.Adj (Q.vertex k) b.val.val := by
    change back a (ends h pair).1 (ends h pair).2 k=true ↔ _
    simpa only [first,last] using linksA k
  have cPhysical (k : Core 5) : back S.c S.i S.j k=true ↔ G.Adj (Q.vertex k) c.val.val := by
    change back d (ends h pair).1 (ends h pair).2 k=true ↔ _
    simpa only [first,last] using linksD k
  rcases result with route|⟨W,valid,tight⟩|border
  · exact C38FanExecute.exclude G minimum margin six stock long (by decide) P Q apart standard detour
      b c different S rfl bPhysical cPhysical (Or.inl route)
  · exact C38FanExecute.exclude G minimum margin six stock long (by decide) P Q apart standard detour
      b c different S rfl bPhysical cPhysical (Or.inr ⟨W,valid,fun four=>Or.inr (tight four)⟩)
  exact border_exclusion G minimum margin six stock long P Q apart standard detour b c different
    S rfl bPhysical cPhysical border

#print axioms exclude
end Erdos556External.C38FiveFan

/- C38FiveDetour -/

/-! Private Erdős #556 collaboration under Christian Hissibini.
The ordinary five-edge exterior detour at surplus six. -/
namespace Erdos556External.C38FiveDetour

open SimpleGraph Erdos556.OddWindows PathExtension TwoPathExtension Even47DetourIncidence
open PathDoubleSweep (contacts)
open ThreeSegmentFan (Exterior)
open scoped Classical BigOperators
set_option autoImplicit false
universe u

macro "c38FiveIncidence%" name:ident : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `Erdos556External.TwoPathExtension name.getId))

macro "c38FivePrior%" name:ident : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `Odd39FiveDetour name.getId))

theorem extend {V : Type u} [Fintype V] {p δ surplus : Nat} (G : SimpleGraph V)
    (minimum : ∀ x,δ≤degree G.Adj x) (margin : Fintype.card V+surplus≤4*δ) (six : 6≤surplus) (floor : 27≤δ) (stock : 39≤δ+surplus) (long : 14≤p) (roof : p≤35)
    (P : Path G.Adj (p+1)) (Q : Path G.Adj (5+1)) (apart : ∀ i j,P.vertex i≠Q.vertex j) :
    Extends P ∨ OutsideExtension P Q := by
  classical
  by_cases noStandard : ¬Extends P
  · right
    by_contra noDetour
    let q := 5
    let T := liftOutside P Q apart
    let Z := Exterior P Q apart
    have noLift := ShortWindowDetours.no_lifted_extension P Q apart noDetour
    have symmetric (x y : Outside P) : outsideEdge P x y → outsideEdge P y x := fun edge=>edge.symm
    have irreflexive (x : Outside P) : ¬outsideEdge P x x := fun edge=>G.irrefl edge
    obtain ⟨h,room,⟨fan⟩⟩ := C38FiveDetourRecruit.recruit G minimum margin six long floor stock roof P Q apart noStandard noDetour
    let A := firstRows T h room
    let b := fan.vertices 0
    let c := fan.vertices 1
    have distinct : b.val≠c.val := fun same=>(by decide : (0 : Fin 2)≠1)
      (fan.distinct (Subtype.ext same))
    have ordered : fan.first.val<fan.last.val := by have gap:=fan.gap;omega
    have bi : outsideEdge P b.val (A fan.first) := (fan.starts 0).symm
    have bj : outsideEdge P b.val (A fan.last) := (fan.ends 0).symm
    have ci : outsideEdge P c.val (A fan.first) := (fan.starts 1).symm
    have cj : outsideEdge P c.val (A fan.last) := (fan.ends 1).symm
    rcases carrier_or_extension symmetric T h room b.val c.val distinct b.property c.property
      fan.first fan.last ordered bi bj ci cj with ready | carrier
    · exact noLift ready
    obtain ⟨s,short,S,w,injective,physical⟩ := carrier
    let B := gapRows T h (by omega) b.val c.val
    have budgetB : fourSum (fun r=>contacts P (B r).val)≤p+2 := by
      have paid := CroppedUnorderedGapBudget.selected_injective G P (forgetOutside P S)
        (fun i j=>(S.vertex j).property i) noStandard w injective
      have same (a : Fin 4) : (forgetOutside P S).vertex (w a)=(B a).val :=
        congrArg Subtype.val (physical a)
      have full : (Finset.univ : Finset (Fin 4))={0,1,2,3} := by decide
      simp only [same] at paid
      rw [full] at paid
      simp [Finset.sum_insert,←Nat.add_assoc] at paid
      have saving : s-1≤(p+s+1)/5 := by omega
      change fourSum (fun r=>contacts P (B r).val)+(p+s+1)/5≤p+s+1 at paid
      omega
    have sparseB := BicycleLengthBound.contacts_sparse (GraphPathComponents.outsideGraph G P)
      T noLift b.val b.property
    have sparseC := BicycleLengthBound.contacts_sparse (GraphPathComponents.outsideGraph G P)
      T noLift c.val c.property
    change 2*contacts Q b.val.val≤q+2 at sparseB
    change 2*contacts Q c.val.val≤q+2 at sparseC
    let one : Fin (q+1) := ⟨h+1,by omega⟩
    let two : Fin (q+1) := ⟨h+2,by omega⟩
    have c1 := contacts_at_vertex_bound (fun _ edge=>G.irrefl edge) Q one
    have c2 := contacts_at_vertex_bound (fun _ edge=>G.irrefl edge) Q two
    have stronger : fourSum (fun r=>contacts Q (B r).val)≤10 := by
      change contacts Q b.val.val+contacts Q c.val.val+contacts Q (Q.vertex one)+
        contacts Q (Q.vertex two)≤10
      by_contra! excess
      let i : Fin 6 := ⟨h+fan.first.val,by have := fan.first.isLt;omega⟩
      let j : Fin 6 := ⟨h+fan.last.val,by have := fan.last.isLt;omega⟩
      have gap := fan.gap
      have firstRange := fan.first.isLt
      have lastRange := fan.last.isLt
      have pair : h ≤ i.val ∧ i.val+1 < j.val ∧ j.val≤h+3 := by
        dsimp [i,j]
        omega
      exact C38FiveFan.exclude G minimum margin six stock long P Q apart noStandard noDetour room b c
        (fun eq=>distinct (congrArg Subtype.val eq)) i j pair
        (fan.starts 0) (fan.ends 0) (fan.starts 1) (fan.ends 1) (by omega) (by omega) excess
    have order := split_order G P Q apart
    let rowB (r : Fin 4) (z : Z) := G.Adj (B r).val z.val.val
    have lastCount := four_split G minimum P Q apart B
    have finalSurplus : Fintype.card Z<
        Fintype.card {z // rowB 0 z}+Fintype.card {z // rowB 1 z}+
        Fintype.card {z // rowB 2 z}+Fintype.card {z // rowB 3 z} := by
      unfold fourSum at lastCount
      dsimp only at lastCount
      rw [exterior_rows G P Q apart B 0,exterior_rows G P Q apart B 1,
        exterior_rows G P Q apart B 2,exterior_rows G P Q apart B 3] at lastCount
      change _≤_+_+(Fintype.card {z // rowB 0 z}+Fintype.card {z // rowB 1 z}+
        Fintype.card {z // rowB 2 z}+Fintype.card {z // rowB 3 z}) at lastCount
      change Fintype.card V=p+q+2+Fintype.card Z at order
      unfold fourSum at budgetB stronger
      dsimp only at budgetB stronger
      dsimp only [q] at order
      omega
    obtain ⟨a,d,separate,z,first,last⟩ := one_common_neighbour rowB finalSurplus
    exact noLift (close_fans symmetric irreflexive T h room b.val c.val distinct b.property c.property
      fan.first fan.last ordered bi bj ci cj a d separate z.val z.property first last)
  · exact Or.inl (Classical.byContradiction noStandard)


#print axioms extend
end Erdos556External.C38FiveDetour
