module
import all C13Order47FiveFifteenLight
import all C13Order47FiveFifteenAnchors

namespace Erdos556External.C13Order47FiveFifteenNumbers
open C13Order45MarkedSlotFee (count)
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 0

def shape (c : Nat) : Nat × Nat := (c/8,15-c%8)
def fee (c : Nat) : Nat := if C13Order47FiveFifteenAnchors.tight c then 16 else 22
def chordCap (c : Nat) : Nat := min 9 (C13Order45MaxChord.candidates 7 15 c).length
def base (b : Option (Nat × Nat)) : Nat := 4+min 4 (count 7 15 0 b)
def reached (b : Option (Nat × Nat)) : Nat := min (base b) (4+count 7 15 5 b)

def PaidBy (g a b : Nat) : Prop :=
  (g≤47 ∧ a≤8 ∧ b≤6) ∨ (g≤50 ∧ a≤8 ∧ b≤4) ∨
    (g≤53 ∧ a≤7 ∧ b≤4) ∨ (g≤56 ∧ a≤6 ∧ b≤4)

instance (g a b : Nat) : Decidable (PaidBy g a b) := by unfold PaidBy;infer_instance

def exteriorCap (m h u : Nat) : Nat :=
  let l := 26-m
  let r := l-u
  let z := 26-u
  let em := min (3*m) (min (SimpleGraph.turanNumber m 5)
    (2*(m-h)+h*(m-h)+h*(h-1)/2))
  let el := min (C13SmallCliqueExteriorCaps.cap l) (min (SimpleGraph.turanNumber l 5)
    (u/2+u*r+SimpleGraph.turanNumber r 5))
  let cut := min (m*l) (max 69 (66+l))
  let whole := min 169 (min (max 167 (171-m)) (C13SmallCliqueExteriorCaps.cap z+z+u/2))
  min whole (em+cut+el)

def score (g a b m h u : Nat) : Nat :=
  g+exteriorCap m h u+a*(m-h)+b*h+5*(26-m)+u

def Row (m h u : Nat) : Prop :=
  score 47 8 6 m h u<389 ∧ score 50 8 4 m h u<389 ∧
    score 53 7 4 m h u<389 ∧ score 56 6 4 m h u<389

instance (m h u : Nat) : Decidable (Row m h u) := by
  unfold Row
  infer_instance


end Erdos556External.C13Order47FiveFifteenNumbers
