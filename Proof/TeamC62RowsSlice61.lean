module
import all TeamC62Tables

namespace Erdos556External.TeamC62Data

open TeamC62Rows TeamC62Tables
open Even47Numerics (order pairs)
set_option autoImplicit false
set_option maxRecDepth 32768
set_option maxHeartbeats 0

def finalDegree (s : Nat) : Nat := if s=245 then 67 else degrees s
def finalLinks (s : Nat) : Nat := if s=245 then 22 else links s
def finalWitness (s p : Nat) : Nat × Nat :=
  ((detours s)[p-Erdos556External.EvenAdaptiveDetourNumbers.pathStart s (finalDegree s)]?).getD (0,0)
def finalThreshold (s p : Nat) : Nat := (finalWitness s p).1
def finalWidth (s p : Nat) : Nat := (finalWitness s p).2

theorem row_244 : row 31 values degrees links thresholds widths evidence 244=true := by decide +kernel
theorem row_245 : row 31 values finalDegree finalLinks finalThreshold finalWidth evidence 245=true := by decide +kernel

end Erdos556External.TeamC62Data
