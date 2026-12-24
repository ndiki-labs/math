module
import all Odd35StockSets
import all Odd29SixFiveLineCharge9
import all Odd36SixDetourRoutes
import all Odd36SixDetourMissing
import all Odd29SixRecruitLeaf9

namespace Erdos556External.C36SixStockSmall
open SimpleGraph Erdos556.OddWindows PathExtension TwoPathExtension
open PathDoubleSweep (contacts)
open ThreeSegmentFan (Exterior)
open Odd36SixDetourPlans
open scoped BigOperators
set_option autoImplicit false
universe u

structure StockPlan where
  lines : List (Fin 7)
  need : List (Fin 16)
  routes : List ((Fin 7 × Fin 7) × List (Option (Fin 7)))

def StockPlan.row (D : StockPlan) {k : Nat} (i : Fin k) : Fin 7 :=
  D.lines[i.val]?.getD 0

def StockPlan.plan (D : StockPlan) : Plan := ⟨fun _=>0,fun _=>0,0,0,D.need,D.routes⟩

def Allowed (h : Fin 7) : Prop := h.val≤3

instance (h : Fin 7) : Decidable (Allowed h) := by unfold Allowed; infer_instance

private def AtWindow (D : StockPlan) {k : Nat} (i j : Fin k) : Prop :=
  ∃ h : Fin 7,Allowed h ∧ h.val≤(D.row i).val ∧ (D.row j).val≤h.val+3

private instance (D : StockPlan) {k : Nat} (i j : Fin k) : Decidable (AtWindow D i j) := by
  unfold AtWindow
  infer_instance

def PairValid (D : StockPlan) {k : Nat} (i j : Fin k) : Prop :=
  match lookupRoute D.plan (D.row i) (D.row j) with
  | none => AtWindow D i j
  | some order => OrderValid D.plan (D.row i) (D.row j) order

private instance (D : StockPlan) {k : Nat} (i j : Fin k) : Decidable (PairValid D i j) := by
  unfold PairValid
  split <;> infer_instance

def Valid (k : Nat) (D : StockPlan) : Prop :=
  StrictMono (@StockPlan.row D k) ∧ ∀ i j : Fin k,i<j → PairValid D i j

instance (k : Nat) (D : StockPlan) : Decidable (Valid k D) := by
  unfold Valid StrictMono
  infer_instance

private def five : List StockPlan := [
  ⟨[0, 1, 2, 3, 4], [8], [((0,4), [some 0, none, some 4, some 3, some 2, some 1, some 5, some 6])]⟩,
  ⟨[1, 2, 3, 4, 5], [12], [((1,5), [some 0, some 1, none, some 5, some 4, some 3, some 2, some 6])]⟩,
  ⟨[1, 2, 3, 4, 5], [3], [((1,5), [some 0, some 4, some 3, some 2, some 1, none, some 5, some 6])]⟩,
  ⟨[0, 1, 2, 3, 4], [7, 13], [((0,4), [some 0, none, some 4, some 1, some 2, some 3, some 5, some 6])]⟩,
  ⟨[0, 1, 2, 3, 4], [6, 11], [((0,4), [some 0, none, some 4, some 3, some 1, some 2, some 5, some 6])]⟩,
  ⟨[1, 2, 3, 4, 5], [10, 14], [((1,5), [some 0, some 1, none, some 5, some 4, some 2, some 3, some 6])]⟩,
  ⟨[1, 2, 3, 4, 5], [2, 15], [((1,5), [some 0, some 3, some 2, some 1, none, some 5, some 4, some 6])]⟩,
  ⟨[1, 2, 3, 4, 5], [1, 9], [((1,5), [some 0, some 2, some 3, some 4, some 5, none, some 1, some 6])]⟩,
  ⟨[2, 3, 4, 5, 6], [4, 6], [((2,6), [some 0, some 5, some 4, some 3, some 1, some 2, none, some 6])]⟩,
  ⟨[0, 1, 2, 3, 4], [9, 13], [((0,4), [some 0, none, some 4, some 5, some 3, some 2, some 1, some 6])]⟩,
  ⟨[1, 2, 3, 4, 5], [1, 14], [((1,5), [some 0, some 2, some 1, none, some 5, some 4, some 3, some 6])]⟩,
  ⟨[1, 2, 3, 4, 5], [2, 10], [((1,5), [some 0, some 3, some 4, some 2, some 1, none, some 5, some 6])]⟩,
  ⟨[1, 2, 3, 4, 5], [11, 15], [((1,5), [some 0, some 1, none, some 5, some 2, some 3, some 4, some 6])]⟩,
  ⟨[1, 2, 3, 4, 5], [1, 7], [((1,5), [some 0, some 2, some 3, some 4, some 1, none, some 5, some 6])]⟩,
  ⟨[1, 2, 3, 4, 5], [4, 15], [((1,5), [some 0, some 5, none, some 1, some 2, some 3, some 4, some 6])]⟩,
  ⟨[0, 1, 2, 3, 4], [6, 10, 13], [((0,4), [some 0, none, some 4, some 2, some 1, some 3, some 5, some 6])]⟩,
  ⟨[1, 2, 3, 4, 5], [1, 13, 15], [((1,5), [some 0, some 2, some 1, none, some 5, some 3, some 4, some 6])]⟩,
  ⟨[1, 2, 3, 4, 5], [1, 6, 15], [((1,5), [some 0, some 2, some 3, some 1, none, some 5, some 4, some 6])]⟩
]

set_option maxHeartbeats 0 in
private def six : List (Finset (Fin 16) × StockPlan) := [
  ( {}, ⟨[0, 1, 2, 3, 4, 5], [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15], [((0,4), [some 0, none, some 4, some 1, some 2, some 3, some 5, some 6]), ((0,5), [some 0, none, some 5, some 1, some 2, some 3, some 4, some 6]), ((1,5), [some 0, some 1, none, some 5, some 2, some 3, some 4, some 6])]⟩),
  ( {1}, ⟨[0, 1, 2, 3, 4, 5], [2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15], [((0,4), [some 0, none, some 4, some 1, some 2, some 3, some 5, some 6]), ((0,5), [some 0, none, some 5, some 1, some 2, some 3, some 4, some 6]), ((1,5), [some 0, some 1, none, some 5, some 2, some 3, some 4, some 6])]⟩),
  ( {2}, ⟨[0, 1, 2, 3, 4, 5], [1, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15], [((0,4), [some 0, none, some 4, some 1, some 2, some 3, some 5, some 6]), ((0,5), [some 0, none, some 5, some 1, some 2, some 3, some 4, some 6]), ((1,5), [some 0, some 1, none, some 5, some 2, some 3, some 4, some 6])]⟩),
  ( {3}, ⟨[0, 1, 2, 3, 4, 5], [1, 2, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15], [((0,4), [some 0, none, some 4, some 1, some 2, some 3, some 5, some 6]), ((0,5), [some 0, none, some 5, some 1, some 2, some 3, some 4, some 6]), ((1,5), [some 0, some 1, none, some 5, some 2, some 3, some 4, some 6])]⟩),
  ( {4}, ⟨[0, 1, 2, 3, 4, 5], [1, 2, 3, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15], [((0,4), [some 0, none, some 4, some 1, some 2, some 3, some 5, some 6]), ((0,5), [some 0, none, some 5, some 1, some 2, some 3, some 4, some 6]), ((1,5), [some 0, some 1, none, some 5, some 2, some 3, some 4, some 6])]⟩),
  ( {5}, ⟨[0, 1, 2, 3, 4, 5], [1, 2, 3, 4, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15], [((0,4), [some 0, none, some 4, some 1, some 2, some 3, some 5, some 6]), ((0,5), [some 0, none, some 5, some 1, some 2, some 3, some 4, some 6]), ((1,5), [some 0, some 1, none, some 5, some 2, some 3, some 4, some 6])]⟩),
  ( {4, 5}, ⟨[0, 1, 2, 3, 4, 5], [1, 2, 3, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15], [((0,4), [some 0, none, some 4, some 1, some 2, some 3, some 5, some 6]), ((0,5), [some 0, none, some 5, some 1, some 2, some 3, some 4, some 6]), ((1,5), [some 0, some 1, none, some 5, some 2, some 3, some 4, some 6])]⟩),
  ( {6}, ⟨[0, 1, 2, 3, 4, 5], [1, 2, 3, 4, 5, 7, 8, 9, 10, 11, 12, 13, 14, 15], [((0,4), [some 0, none, some 4, some 1, some 2, some 3, some 5, some 6]), ((0,5), [some 0, none, some 5, some 1, some 2, some 3, some 4, some 6]), ((1,5), [some 0, some 1, none, some 5, some 2, some 3, some 4, some 6])]⟩),
  ( {7}, ⟨[0, 1, 2, 3, 4, 5], [1, 2, 3, 4, 5, 6, 8, 9, 10, 11, 12, 13, 14, 15], [((0,4), [some 0, none, some 4, some 2, some 1, some 3, some 5, some 6]), ((0,5), [some 0, none, some 5, some 1, some 2, some 3, some 4, some 6]), ((1,5), [some 0, some 1, none, some 5, some 2, some 3, some 4, some 6])]⟩),
  ( {8}, ⟨[0, 1, 2, 3, 4, 5], [1, 2, 3, 4, 5, 6, 7, 9, 10, 11, 12, 13, 14, 15], [((0,4), [some 0, none, some 4, some 1, some 2, some 3, some 5, some 6]), ((0,5), [some 0, none, some 5, some 2, some 1, some 3, some 4, some 6]), ((1,5), [some 0, some 1, none, some 5, some 2, some 3, some 4, some 6])]⟩),
  ( {5, 8}, ⟨[0, 1, 2, 3, 4, 5], [1, 2, 3, 4, 6, 7, 9, 10, 11, 12, 13, 14, 15], [((0,4), [some 0, none, some 4, some 1, some 2, some 3, some 5, some 6]), ((0,5), [some 0, none, some 5, some 2, some 1, some 3, some 4, some 6]), ((1,5), [some 0, some 1, none, some 5, some 2, some 3, some 4, some 6])]⟩),
  ( {9}, ⟨[0, 1, 2, 3, 4, 5], [1, 2, 3, 4, 5, 6, 7, 8, 10, 11, 12, 13, 14, 15], [((0,4), [some 0, none, some 4, some 1, some 2, some 3, some 5, some 6]), ((0,5), [some 0, none, some 5, some 1, some 2, some 3, some 4, some 6]), ((1,5), [some 0, some 1, none, some 5, some 2, some 3, some 4, some 6])]⟩),
  ( {4, 9}, ⟨[0, 1, 2, 3, 4, 5], [1, 2, 3, 5, 6, 7, 8, 10, 11, 12, 13, 14, 15], [((0,4), [some 0, none, some 4, some 1, some 2, some 3, some 5, some 6]), ((0,5), [some 0, none, some 5, some 1, some 2, some 3, some 4, some 6]), ((1,5), [some 0, some 1, none, some 5, some 2, some 3, some 4, some 6])]⟩),
  ( {5, 9}, ⟨[0, 1, 2, 3, 4, 5], [1, 2, 3, 4, 6, 7, 8, 10, 11, 12, 13, 14, 15], [((0,4), [some 0, none, some 4, some 1, some 2, some 3, some 5, some 6]), ((0,5), [some 0, none, some 5, some 1, some 2, some 3, some 4, some 6]), ((1,5), [some 0, some 1, none, some 5, some 2, some 3, some 4, some 6])]⟩),
  ( {10}, ⟨[0, 1, 2, 3, 4, 5], [1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 12, 13, 14, 15], [((0,4), [some 0, none, some 4, some 1, some 2, some 3, some 5, some 6]), ((0,5), [some 0, none, some 5, some 1, some 2, some 3, some 4, some 6]), ((1,5), [some 0, some 1, none, some 5, some 2, some 3, some 4, some 6])]⟩),
  ( {11}, ⟨[0, 1, 2, 3, 4, 5], [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 13, 14, 15], [((0,4), [some 0, none, some 4, some 1, some 2, some 3, some 5, some 6]), ((0,5), [some 0, none, some 5, some 1, some 2, some 3, some 4, some 6]), ((1,5), [some 0, some 1, none, some 5, some 3, some 2, some 4, some 6])]⟩),
  ( {12}, ⟨[0, 1, 2, 3, 4, 5], [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 14, 15], [((0,4), [some 0, none, some 4, some 1, some 2, some 3, some 5, some 6]), ((0,5), [some 0, none, some 5, some 1, some 2, some 3, some 4, some 6]), ((1,5), [some 0, some 1, none, some 5, some 2, some 3, some 4, some 6])]⟩),
  ( {4, 12}, ⟨[0, 1, 2, 3, 4, 5], [1, 2, 3, 5, 6, 7, 8, 9, 10, 11, 13, 14, 15], [((0,4), [some 0, none, some 4, some 1, some 2, some 3, some 5, some 6]), ((0,5), [some 0, none, some 5, some 1, some 2, some 3, some 4, some 6]), ((1,5), [some 0, some 1, none, some 5, some 2, some 3, some 4, some 6])]⟩),
  ( {13}, ⟨[0, 1, 2, 3, 4, 5], [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 14, 15], [((0,4), [some 0, none, some 4, some 1, some 3, some 2, some 5, some 6]), ((0,5), [some 0, none, some 5, some 1, some 2, some 3, some 4, some 6]), ((1,5), [some 0, some 1, none, some 5, some 2, some 3, some 4, some 6])]⟩),
  ( {14}, ⟨[0, 1, 2, 3, 4, 5], [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 15], [((0,4), [some 0, none, some 4, some 1, some 2, some 3, some 5, some 6]), ((0,5), [some 0, none, some 5, some 1, some 2, some 3, some 4, some 6]), ((1,5), [some 0, some 1, none, some 5, some 2, some 3, some 4, some 6])]⟩),
  ( {4, 14}, ⟨[0, 1, 2, 3, 4, 5], [1, 2, 3, 5, 6, 7, 8, 9, 10, 11, 12, 13, 15], [((0,4), [some 0, none, some 4, some 1, some 2, some 3, some 5, some 6]), ((0,5), [some 0, none, some 5, some 1, some 2, some 3, some 4, some 6]), ((1,5), [some 0, some 1, none, some 5, some 2, some 3, some 4, some 6])]⟩),
  ( {15}, ⟨[0, 1, 2, 3, 4, 5], [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14], [((0,4), [some 0, none, some 4, some 1, some 2, some 3, some 5, some 6]), ((0,5), [some 0, none, some 5, some 1, some 2, some 4, some 3, some 6]), ((1,5), [some 0, some 1, none, some 5, some 2, some 4, some 3, some 6])]⟩),
  ( {4, 15}, ⟨[0, 1, 2, 3, 4, 5], [1, 2, 3, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14], [((0,4), [some 0, none, some 4, some 1, some 2, some 3, some 5, some 6]), ((0,5), [some 0, none, some 5, some 1, some 2, some 4, some 3, some 6]), ((1,5), [some 0, some 1, none, some 5, some 2, some 4, some 3, some 6])]⟩),
]

def Free (M : Finset (Fin 16)) (D : StockPlan) : Prop := ∀ e∈D.need,e∉M

instance (M : Finset (Fin 16)) (D : StockPlan) : Decidable (Free M D) := by
  unfold Free
  infer_instance

def DegreeSaved (M : Finset (Fin 16)) (D : StockPlan) : Prop :=
  3≤∑ i : Fin 5,holes M (D.row i)

instance (M : Finset (Fin 16)) (D : StockPlan) : Decidable (DegreeSaved M D) := by
  unfold DegreeSaved
  infer_instance

private def found (M : Finset (Fin 16)) : Prop :=
  (∃ D∈five,Free M D ∧ DegreeSaved M D) ∨ (∃ R∈six,R.1=M)

private instance (M : Finset (Fin 16)) : Decidable (found M) := by
  unfold found
  infer_instance

private def edgeList : List (Fin 16) := [1,2,3,4,5,6,7,8,9,10,11,12,13,14,15]

private theorem edgeMem (e : Fin 16) (positive : e≠0) : e∈edgeList := by
  have check : ∀ e : Fin 16,e≠0 → e∈edgeList := by decide +kernel
  exact check e positive

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem checked (n : Nat) (small : n≤3) :
    (Odd35StockSets.enumerate n edgeList).all (fun subset=>decide (found subset.toFinset))=true := by
  have options : n=0 ∨ n=1 ∨ n=2 ∨ n=3 := by omega
  rcases options with rfl|rfl|rfl|rfl <;> decide +kernel

set_option maxHeartbeats 0 in
theorem choose (M : Finset (Fin 16)) (positive : 0∉M) (small : M.card≤3) :
    (∃ D : StockPlan,Valid 5 D ∧ Free M D ∧ DegreeSaved M D) ∨
    (∃ D : StockPlan,Valid 6 D ∧ Free M D) := by
  obtain ⟨row,listed,eq⟩ := Odd35StockSets.covers M.card edgeList M rfl
    (fun e member=>edgeMem e (fun h=>positive (h ▸ member)))
  have existsPlan := of_decide_eq_true (List.all_eq_true.mp (checked _ small) row listed)
  rw [eq] at existsPlan
  rcases existsPlan with ⟨D,listed,free,payment⟩|⟨R,listed,matching⟩
  · have audited : (five.all fun D=>decide (Valid 5 D))=true := by decide +kernel
    exact .inl ⟨D,of_decide_eq_true (List.all_eq_true.mp audited D listed),free,payment⟩
  have audited : (six.all fun R=>decide (Valid 6 R.2 ∧ Free R.1 R.2))=true := by decide +kernel
  obtain ⟨valid,free⟩ := of_decide_eq_true (List.all_eq_true.mp audited R listed)
  exact .inr ⟨R.2,valid,matching ▸ free⟩

#print axioms choose
end Erdos556External.C36SixStockSmall
