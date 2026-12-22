module
import all C13Order47FourElevenDense
import all C13Order47ElevenAnchorDebits
import all C13Order47ElevenChordDebits
import all C13Order45TuranReturn

/-! Evaluate the finite profiles used by the graph proof of the eleven-edge case. -/
namespace Erdos556External.C13Order47FourElevenProfiles

open C13Order45MarkedSlotFee (count)
open C13Order46FourElevenAnchors (shape)
set_option autoImplicit false
set_option maxRecDepth 32768
set_option maxHeartbeats 0

def chordFee (c : Nat) : Nat :=
  if C13Order47ElevenChordDebits.relevant c then C13Order47ElevenChordDebits.cap c
  else min (C13SmallCliqueTightChords.cap 1 0)
    (C13Order45MaxChord.candidates 8 11 c).length

def endFee (q : Nat) (b : Option (Nat × Nat)) : Nat :=
  min 5 (3+count 8 11 q b)

def query (i : Fin 4) : Nat := if i=3 then 3 else 2
def core (i : Fin 4) : Nat := [48,44,35,41].getD i.val 0
def endCap (i : Fin 4) : Nat := [3,4,5,3].getD i.val 0

def anchorCap (c : Nat) : Nat :=
  if C13Order47ElevenAnchorDebits.tight c then 12 else C13Order46FourElevenAnchors.cap c

theorem profiles : ∀ c : Fin 64, C13Order45MaxChord.skip c.val≤6 →
    ∃ i : Fin 4,17+chordFee c.val+anchorCap c.val≤core i ∧
      endFee (query i) (shape c.val)≤endCap i := by
  decide +kernel

def cap (m : Nat) : Nat :=
  if 27≤m then C13Order47FourElevenDense.threshold m-1 else C13SmallCliqueExteriorCaps.cap m

def insideHigh (h z : Nat) : Nat :=
  min (cap h) (min (3*(h-z)/2) (SimpleGraph.turanNumber (h-z) 4))

def exteriorBound (q m u h z : Nat) : Nat :=
  let l := 31-m
  let r := l-h
  let y := 31-h
  let eH := insideHigh h z
  let eR := min (cap r) (SimpleGraph.turanNumber r 4)
  let left := min (cap m) (min (7*m/2-4) (min (SimpleGraph.turanNumber m 4)
    ((q-1)*(m-u)/2+(if q=2 then u else u*(m-u))+(RamseyC9.edgePairs u).length)))
  let right := min (cap l) (min (SimpleGraph.turanNumber l 4)
    (eH+eR+min (h+2*r) (h*r)))
  let uniform := max 84 (81+l)
  let cut := min (m*l) (min uniform (if q=2 then max 1 u*l else uniform))
  min 226 (min (cap (31-z)+y) (min (cap y+eH+h+2*y) (left+right+cut)))

def score (i : Fin 4) (m u h z : Nat) : Nat :=
  core i+exteriorBound (query i) m u h z+5*(m-u)+endCap i*u+3*(31-m-h)+4*h+2*z

theorem checkedRow (m : Fin 32) (i : Fin 4) :
    ∀ (u : Fin (m.val+1)) (h : Fin (32-m.val)) (z : Fin (h.val+1)),
    u.val≠1 → score i m.val u.val h.val z.val<389 := by
  fin_cases m <;> fin_cases i <;>
    simp only [score,query,core,endCap,exteriorBound,insideHigh,SimpleGraph.turanNumber_eq] <;> decide +kernel

#print axioms profiles
#print axioms checkedRow
end Erdos556External.C13Order47FourElevenProfiles
