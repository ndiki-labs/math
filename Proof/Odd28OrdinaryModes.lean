module
import all Odd28OrdinaryLong
import all Odd28LateRows

namespace Erdos556External.Odd28OrdinaryModes
open SimpleGraph Erdos556.OddWindows PathExtension TwoPathExtension Odd28OrdinaryLongNumbers
set_option autoImplicit false
set_option maxRecDepth 32768
set_option maxHeartbeats 3000000

def mode (s : Nat) : Mode :=
  let d := Odd28Ramp.minimumDegree 28 s
  match Odd28LateRows.links s with
  | 21 => if s+47≤4*d then .narrow41 else if s+32≤4*d then .narrow44 else .narrow45
  | 22 => .low22
  | 23 => .paid23
  | 25 => .paid25
  | _ => if s+11≤4*d then .wide11 else .wide10

private def Row (s : Nat) : Prop :=
  let d := Odd28Ramp.minimumDegree 28 s
  let m := mode s
  stock m≤d ∧ s+margin m≤4*d ∧ links m=Odd28LateRows.links s

private instance (s : Nat) : Decidable (Row s) := by unfold Row;infer_instance

theorem valid (s : Fin 226) (lower : 113≤s.val) : Row s.val := by
  have all : ∀ j : Fin 226,113≤j.val → Row j.val := by decide +kernel
  exact all s lower

theorem long (close : Odd28OrdinaryLong.Closer) {V : Type} [Fintype V]
    (G : SimpleGraph V) (s : Fin 226) (order : Fintype.card V+1=s.val) (lower : 113≤s.val)
    (minimum : ∀ v,Odd28Ramp.minimumDegree 28 s.val-1≤degree G.Adj v)
    (connected : ∀ D : Set V,D.ncard<Odd28LateRows.links s.val-1 → (G.induce Dᶜ).Connected)
    {p : Nat} (P : Path G.Adj (p+1)) (short : 17≤p) (roof : p≤54) : Extends P := by
  let m := mode s.val
  have certified := valid s lower
  change stock m≤Odd28Ramp.minimumDegree 28 s.val ∧
    s.val+margin m≤4*Odd28Ramp.minimumDegree 28 s.val ∧ links m=Odd28LateRows.links s.val at certified
  obtain ⟨high,enough,wide⟩ := certified
  have degreeFloor : 36≤stock m := by cases m <;> decide
  have marginFloor : 10≤margin m := by cases m <;> decide
  exact Odd28OrdinaryLong.extend G m P close (by omega) (by omega) (by omega) minimum
    (fun D small=>connected D (by omega)) short roof

#print axioms valid
#print axioms long
end Erdos556External.Odd28OrdinaryModes
