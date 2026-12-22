module
import all Odd36SixDetourMissing
import all Even21StrongFiveLineCharge
import all CroppedUnorderedGapBudget
import all Odd29SixRecruitLeaf9
import all Odd27Strong13OrdinaryFarNeighbor
import all Odd35LowData
import all Odd35LocalAccounting

namespace Erdos556External.Odd27Strong13SixLeafData
open SimpleGraph Erdos556.OddWindows PathExtension TwoPathExtension Even47DetourIncidence
open PathDoubleSweep (contacts)
open ThreeSegmentFan (Exterior)
open Odd35LocalRoute
open Odd35LowData (sameEdge)
open scoped Classical BigOperators
set_option autoImplicit false
universe u

open Odd29SixRecruitLeaf9 (Plan Listed leafPlans)

def graph (M : Finset (Fin 16)) (i j : Fin 7) : Prop :=
  i.val+1=j.val ∨ j.val+1=i.val ∨
    (i≠j ∧ ∃ e : Fin 16,e∉M ∧ Odd39TripleFanOrders.edge e=s(i,j))

private instance (M : Finset (Fin 16)) (i j : Fin 7) : Decidable (graph M i j) := by
  unfold graph
  infer_instance

theorem graph_sound {V : Type u} (G : SimpleGraph V) (Q : Path G.Adj 7)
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

def known (D : Plan) (i j : Fin 8) : Prop :=
  if h : i.val<7 ∧ j.val<7 then graph D.omitted ⟨i.val,h.1⟩ ⟨j.val,h.2⟩
  else sameEdge i j (Fin.castAdd 1 D.anchor) 7=true

private instance (D : Plan) (i j : Fin 8) : Decidable (known D i j) := by
  unfold known
  split <;> infer_instance

def withContact (D : Plan) (x y : Fin 8) : Option (Fin 8)→Option (Fin 8)→Prop
  | some a,some b => known D a b
  | none,some a | some a,none => a=x ∨ a=y
  | none,none => False

private instance (D : Plan) (x y : Fin 8) (i j : Option (Fin 8)) : Decidable (withContact D x y i j) := by
  cases i <;> cases j <;> unfold withContact <;> infer_instance

def row (D : Plan) (i : Fin 5) : Fin 8 := D.rows[i.val]?.getD 0

def gain (D : Plan) (i j : Fin 8) : List (Option (Fin 8)) :=
  ((D.gains.find? fun r=>sameEdge i j r.1.1 r.1.2).map Prod.snd).getD []

def PairValid (D : Plan) (i j : Fin 5) : Prop :=
  ((row D j).val<7 ∧ (row D j).val≤(row D i).val+3) ∨
  Detour (q:=6) (some (0:Fin 8)) (some 6) (gain D (row D i) (row D j))
    (withContact D (row D i) (row D j))

private instance (D : Plan) (i j : Fin 5) : Decidable (PairValid D i j) := by
  unfold PairValid
  infer_instance

def Valid (D : Plan) : Prop :=
  StrictMono (row D) ∧ (∀ i,row D i∈D.carrier) ∧ D.carrier.length≤8 ∧
    Chain 0 D.carrier (known D) ∧ ∀ i j,i<j → PairValid D i j

private instance (D : Plan) : Decidable (Valid D) := by unfold Valid StrictMono; infer_instance



def check (offset : Nat) : Bool := ((leafPlans.drop offset).take 3).all (fun D=>decide (Valid D))

end Erdos556External.Odd27Strong13SixLeafData
