module
import all Odd35LowPattern

namespace Erdos556External.Odd35LowData
open Odd35LowPattern Odd35LocalRoute
open scoped BigOperators
set_option autoImplicit false

structure Shape (q : Nat) where
  h : Nat
  off : Finset (Edge q)
  i : Core q
  j : Core q
  b : Option (Core q)
  c : Option (Core q)
deriving DecidableEq

def ends {q : Nat} (h : Nat) (mode : Fin 3) : Core q×Core q :=
  if mode=0 then (Fin.ofNat _ h,Fin.ofNat _ (h+2))
  else if mode=1 then (Fin.ofNat _ h,Fin.ofNat _ (h+3))
  else (Fin.ofNat _ (h+1),Fin.ofNat _ (h+3))

def back {q : Nat} (a : Option (Core q)) (i j k : Core q) : Bool :=
  decide (k=i ∨ k=j ∨ a=some k)

def noCollision {q : Nat} (i j : Core q) (a : Option (Core q)) : Bool :=
  match a with
  | none => true
  | some k => decide (k≠i ∧ k.val+1≠i.val ∧ i.val+1≠k.val ∧
      k≠j ∧ k.val+1≠j.val ∧ j.val+1≠k.val)

def count {q : Nat} (a : Option (Core q)) : Nat := if a.isSome then 3 else 2

def normalized {q : Nat} (i j : Core q) : Edge q := if i<j then (i,j) else (j,i)

def coreOf {q : Nat} (i : Label q) : Option (Core q) :=
  if core : i.val<q+1 then some ⟨i.val,core⟩ else none

def extTag (q : Nat) (i : Fin 2) : Label q := Fin.natAdd (q+1) i

def known {q : Nat} (S : Shape q) (i j : Label q) : Bool :=
  match coreOf i,coreOf j with
  | some a,some b =>
    decide (a.val+1=b.val ∨ b.val+1=a.val) ||
      (relevant S.h (normalized a b) && decide (normalized a b∉S.off))
  | some a,none => if j=extTag q 0 then back S.b S.i S.j a else back S.c S.i S.j a
  | none,some b => if i=extTag q 0 then back S.b S.i S.j b else back S.c S.i S.j b
  | none,none => false

def upper {q : Nat} (S : Shape q) (i j : Label q) : Bool :=
  match coreOf i,coreOf j with
  | some a,some b => decide (a≠b ∧ normalized a b∉S.off)
  | some a,none => if j=extTag q 0 then back S.b S.i S.j a else back S.c S.i S.j a
  | none,some b => if i=extTag q 0 then back S.b S.i S.j b else back S.c S.i S.j b
  | none,none => decide (i≠j)

def cert {q : Nat} (S : Shape q) (order : List (Label q)) : Prop :=
  Detour (q:=q) 0 (Fin.ofNat _ q) order (fun a b=>known S a b=true)

instance {q : Nat} (S : Shape q) (order : List (Label q)) : Decidable (cert S order) := by
  unfold cert
  infer_instance

def sameEdge {q : Nat} (a b x y : Label q) : Bool :=
  decide ((a=x ∧ b=y) ∨ (a=y ∧ b=x))

def addPair {q : Nat} (S : Shape q) (x y : Label q) : Option (Label q)→Option (Label q)→Prop
  | some a,some b => known S a b=true
  | none,some b | some b,none => b=x ∨ b=y
  | none,none => False

instance {q : Nat} (S : Shape q) (x y : Label q) (a b : Option (Label q)) :
    Decidable (addPair S x y a b) := by
  cases a <;> cases b <;> unfold addPair <;> infer_instance

structure Cover (q : Nat) where
  rows : List (Label q)
  carrier : List (Label q)
  opened : List ((Label q × Label q) × List (Option (Label q)))
  absent : List ((Label q × Label q) × List (Label q))
deriving DecidableEq

def Cover.openAt {q : Nat} (P : Cover q) (i j : Label q) : List (Option (Label q)) :=
  ((P.opened.find? fun r=>sameEdge i j r.1.1 r.1.2).map Prod.snd).getD []

def Cover.countAt {q : Nat} (S : Shape q) (P : Cover q) (i j : Label q) : Bool :=
  upper S i j && !(P.absent.any (fun r=>sameEdge i j r.1.1 r.1.2))

def Cover.atRow {q : Nat} (P : Cover q) (i : Fin P.rows.length) : Label q :=
  P.rows.get i

def Cover.capQ {q : Nat} (S : Shape q) (P : Cover q) : Nat :=
  ∑ i : Fin P.rows.length,Fintype.card {j : Core q // P.countAt S (P.atRow i) (Fin.castAdd 2 j)=true}

def Cover.capExt {q : Nat} (S : Shape q) (P : Cover q) (k : Fin 2) : Nat :=
  Fintype.card {i : Fin P.rows.length // P.countAt S (P.atRow i) (extTag q k)=true}

def Cover.numerical {q : Nat} (S : Shape q) (P : Cover q) : Prop :=
  (P.rows.length=5 ∧ P.carrier.length≤9) ∨
  (P.rows.length=4 ∧ P.carrier.length+P.capQ S+P.capExt S 0+P.capExt S 1<q+17)

instance {q : Nat} (S : Shape q) (P : Cover q) : Decidable (P.numerical S) := by
  unfold Cover.numerical
  infer_instance

def Cover.valid {q : Nat} (S : Shape q) (P : Cover q) : Prop :=
  P.rows.Nodup ∧
  (P.rows.all (fun i=>P.carrier.contains i)=true) ∧
  Chain 0 P.carrier (fun a b=>known S a b=true) ∧
  (P.rows.all (fun i=>P.rows.all (fun j=>decide (i≠j →
    Detour (q:=q) (some (0:Label q)) (some (Fin.ofNat _ q)) (P.openAt i j) (addPair S i j))))=true) ∧
  ((P.absent.all fun record=>decide
      (Detour (q:=q) 0 (Fin.ofNat _ q) record.2
        (fun a b=>known S a b=true ∨ sameEdge a b record.1.1 record.1.2=true)))=true) ∧
  P.numerical S

instance {q : Nat} (S : Shape q) (P : Cover q) : Decidable (P.valid S) := by
  unfold Cover.valid
  infer_instance

end Erdos556External.Odd35LowData
