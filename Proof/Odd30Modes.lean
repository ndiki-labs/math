module
import all Odd30CycleOracle
import all Odd30OrdinaryLongNumbers
import all Odd30TriangleAdvance

namespace Erdos556External.Odd30Modes
open Odd30LateRows
set_option autoImplicit false
set_option maxRecDepth 8192

def ordinary (s : Nat) : Odd30OrdinaryLongNumbers.Mode :=
  if thinBand s then .narrow21
  else if narrowBand s then .low22
  else if peakBand s then
    if s+18≤4*Odd30Ramp.minimumDegree 30 s then .strong23 else .plain23
  else if paidBand s then .paid25
  else if s+14≤4*Odd30Ramp.minimumDegree 30 s then .wide14 else .wide13

def triangle (s : Nat) : Odd30TriangleAdvance.Mode :=
  match ordinary s with
  | .narrow21 => .narrow21
  | .low22 => .low22
  | .strong23 => .strong23
  | .plain23 => .plain23
  | .paid25 => .paid25
  | .wide14 => .wide14
  | .wide13 => .wide13

def extra : Odd30TriangleAdvance.Mode → Nat
  | .wide13 => 1
  | _ => 0

def Budget (s : Nat) : Prop :=
  let d := Odd30Ramp.minimumDegree 30 s
  let m := ordinary s
  let t := triangle s
  Odd30OrdinaryLongNumbers.stock m≤d ∧
  s+Odd30OrdinaryLongNumbers.margin m≤4*d ∧
  Odd30OrdinaryLongNumbers.links m=links s ∧
  Odd30TriangleAdvance.stock t≤d-2 ∧
  s+Odd30TriangleAdvance.margin t+5≤4*d+extra t ∧
  Odd30TriangleAdvance.routes t+5=links s ∧
  (extra t=1 → 48≤d) ∧
  37≤d ∧ 21≤links s ∧ s+13≤4*d

instance (s : Nat) : Decidable (Budget s) := by
  unfold Budget
  infer_instance

theorem checked (s : Fin 242) (lo : 121≤s.val) : Budget s.val := by
  have full : ∀ j : Fin 242,121≤j.val → Budget j.val := by decide +kernel
  exact full s lo

#print axioms checked
end Erdos556External.Odd30Modes
