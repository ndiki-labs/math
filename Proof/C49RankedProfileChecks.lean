module
import all C49RankedProfileData
import all C49RankedBridgeNumbers

namespace Erdos556External.C49RankedProfileChecks

open C49RankedProfileData
set_option autoImplicit false

def width (s t : Nat) : Nat := (s+t)/2+1-(degree s+1)

def plainRow (s t : Nat) : Bool :=
  (List.range (width s t)).all fun j =>
    let a := degree s+1+j
    decide (ceiling a + ceiling (s+t-a)≤ceiling s)

def row (s t : Nat) : Bool :=
  (List.range (width s t)).all fun j =>
    let a := degree s+1+j
    C49RankedBridgeNumbers.reflects ceiling s (degree s) t a (s+t-a)

def verified (s : Nat) : Bool :=
  plainRow s (plainThrough s) &&
    (List.range (links s - (plainThrough s+1))).all fun i => row s (plainThrough s+1+i)

end Erdos556External.C49RankedProfileChecks
