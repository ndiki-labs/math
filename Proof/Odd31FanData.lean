module
import all Odd34FanData

namespace Erdos556External.Odd31FanData
open Odd35LowPattern Odd35LocalRoute Odd34FanData
set_option autoImplicit false

def Numerical {q : Nat} (S : Shape q) (W : Cover q) : Prop :=
  (W.rows.length=5 ∧ W.carrier.length≤9) ∨
  (W.rows.length=4 ∧ W.carrier.length+W.capQ S+W.capExt S 0+W.capExt S 1≤q+13)

instance {q : Nat} (S : Shape q) (W : Cover q) : Decidable (Numerical S W) := by
  unfold Numerical
  infer_instance

def Valid {q : Nat} (S : Shape q) (P : Cover q) : Prop :=
  P.rows.Nodup ∧
  (P.rows.all (fun i=>P.carrier.contains i)=true) ∧
  Chain 0 P.carrier (fun a b=>known S a b=true) ∧
  (P.rows.all (fun i=>P.rows.all (fun j=>decide (i≠j →
    Detour (q:=q) (some (0:Label q)) (some (Fin.ofNat _ q)) (P.openAt i j) (addPair S i j))))=true) ∧
  ((P.absent.all fun record=>decide
      (Detour (q:=q) 0 (Fin.ofNat _ q) record.2
        (fun a b=>known S a b=true ∨ sameEdge a b record.1.1 record.1.2=true)))=true) ∧
  Numerical S P

instance {q : Nat} (S : Shape q) (P : Cover q) : Decidable (Valid S P) := by
  unfold Valid
  infer_instance

end Erdos556External.Odd31FanData
