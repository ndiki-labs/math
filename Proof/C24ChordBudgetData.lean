module
import all C28LongChordRoute

namespace Erdos556External.C24ChordBudgetData
open scoped BigOperators
set_option autoImplicit false
set_option maxRecDepth 32768
set_option maxHeartbeats 0

abbrev Chords (q : Nat) := List (Fin (q+1) × Fin (q+1))
abbrev Routes (q : Nat) := Array (List ((Fin q × Fin q) × Nat))

private def index {q : Nat} (chords : Chords q) (i j : Fin (q+1)) : Option Nat :=
  (chords.zipIdx.find? (fun edge => (edge.1.1=i ∧ edge.1.2=j) ∨ (edge.1.1=j ∧ edge.1.2=i))).map Prod.snd

def known {q : Nat} (chords : Chords q) (mask : Nat) (i j : Fin (q+1)) : Bool :=
  decide (i.val+1=j.val ∨ j.val+1=i.val) || ((index chords i j).map (mask.testBit)).getD false

def possible {q : Nat} (chords : Chords q) (mask : Nat) (i j : Fin (q+1)) : Bool :=
  decide (i≠j) && ((index chords i j).map (mask.testBit)).getD true

def route {q : Nat} (rules : Routes q) (mask : Nat) (i j : Fin q) : Option Nat :=
  (((rules[mask]?).getD []).find? (fun rule => rule.1=(i,j))).map Prod.snd

def Charge {q : Nat} (chords : Chords q) (rules : Routes q) (mask bound : Nat) : Prop :=
  (∑ i : Fin q, Fintype.card {j : Fin (q+1) // possible chords mask i.castSucc j=true}) +
    Fintype.card {ij : Fin q × Fin q // ij.1.val + 1 < ij.2.val ∧ (route rules mask ij.1 ij.2).isNone}≤bound

instance {q : Nat} (chords : Chords q) (rules : Routes q) (mask bound : Nat) :
    Decidable (Charge chords rules mask bound) := by unfold Charge; infer_instance

def Valid {q : Nat} (chords : Chords q) (rules : Routes q) (mask : Nat) (i j : Fin q) : Prop :=
  match route rules mask i j with
  | none => True
  | some bits => C28LongChordRoute.Valid 1 bits (known chords mask)
      (fun (_ : Fin 1) => (i.castSucc,j.castSucc))

instance {q : Nat} (chords : Chords q) (rules : Routes q) (mask : Nat) (i j : Fin q) :
    Decidable (Valid chords rules mask i j) := by
  unfold Valid
  split <;> infer_instance

end Erdos556External.C24ChordBudgetData
