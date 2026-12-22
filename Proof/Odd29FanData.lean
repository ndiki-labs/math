module
import all Odd34FanData

namespace Erdos556External.Odd29FanData
open Odd35LowPattern Odd35LocalRoute Odd34FanData
open scoped BigOperators
set_option autoImplicit false

structure Bounds (q : Nat) where
  known : Label q → Label q → Bool
  upper : Label q → Label q → Bool

def Bounds.fromShape {q : Nat} (S : Shape q) : Bounds q := ⟨Odd34FanData.known S,Odd34FanData.upper S⟩

def Bounds.test {q : Nat} (S : Bounds q) (e : Label q × Label q) (present : Bool) : Bounds q :=
  ⟨fun i j=>S.known i j || (present && sameEdge i j e.1 e.2),
    fun i j=>S.upper i j && (present || !sameEdge i j e.1 e.2)⟩

def certBounds {q : Nat} (S : Bounds q) (order : List (Label q)) : Prop :=
  Detour (q:=q) 0 (Fin.ofNat _ q) order (fun a b=>S.known a b=true)

def addPair {q : Nat} (S : Bounds q) (x y : Label q) : Option (Label q)→Option (Label q)→Prop
  | some a,some b => S.known a b=true
  | none,some b | some b,none => b=x ∨ b=y
  | none,none => False

instance {q : Nat} (S : Bounds q) (x y : Label q) (a b : Option (Label q)) :
    Decidable (addPair S x y a b) := by cases a <;> cases b <;> unfold addPair <;> infer_instance

def countAt {q : Nat} (S : Bounds q) (P : Cover q) (i j : Label q) : Bool :=
  S.upper i j && !(P.absent.any (fun r=>sameEdge i j r.1.1 r.1.2))

def capQ {q : Nat} (S : Bounds q) (P : Cover q) : Nat :=
  ∑ i : Fin P.rows.length,Fintype.card {j : Core q // countAt S P (P.atRow i) (Fin.castAdd 2 j)=true}

def capExt {q : Nat} (S : Bounds q) (P : Cover q) (k : Fin 2) : Nat :=
  Fintype.card {i : Fin P.rows.length // countAt S P (P.atRow i) (extTag q k)=true}

def Numerical {q : Nat} (S : Bounds q) (W : Cover q) : Prop :=
  (W.rows.length=5 ∧ W.carrier.length≤9) ∨
  (W.rows.length=4 ∧ W.carrier.length+capQ S W+capExt S W 0+capExt S W 1≤q+12)

instance {q : Nat} (S : Bounds q) (W : Cover q) : Decidable (Numerical S W) := by
  unfold Numerical
  infer_instance

def Valid {q : Nat} (S : Bounds q) (P : Cover q) : Prop :=
  P.rows.Nodup ∧
  (P.rows.all (fun i=>P.carrier.contains i)=true) ∧
  Chain 0 P.carrier (fun a b=>S.known a b=true) ∧
  (P.rows.all (fun i=>P.rows.all (fun j=>decide (i≠j →
    Detour (q:=q) (some (0:Label q)) (some (Fin.ofNat _ q)) (P.openAt i j) (addPair S i j))))=true) ∧
  ((P.absent.all fun record=>decide
      (Detour (q:=q) 0 (Fin.ofNat _ q) record.2
        (fun a b=>S.known a b=true ∨ sameEdge a b record.1.1 record.1.2=true)))=true) ∧
  Numerical S P

instance {q : Nat} (S : Bounds q) (P : Cover q) : Decidable (Valid S P) := by
  unfold Valid
  infer_instance

end Erdos556External.Odd29FanData
