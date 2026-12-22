module
import all C32WeakDetourData

namespace Erdos556External.C18WeakDetourData
open Odd35LocalRoute Odd35LowData
open C32WeakDetourData (Core Label Plan headLabel tailLabel eligible ValidProfile)
open scoped BigOperators
set_option autoImplicit false

structure State (q : Nat) where
  first : Finset (Core q)
  second : Finset (Core q)
  anchor : Option (Core q)
  star : Option (Core q × Core q)
  yes : List (Label q × Label q)
  no : List (Label q × Label q)

def cross {q : Nat} (S : State q) (a : Core q) (b : Fin 3) : Bool :=
  if b=0 then decide (a∈S.first)
  else if b=1 then decide (a∈S.second)
  else decide (some a=S.anchor)

def ray {q : Nat} (S : State q) (a b : Core q) : Bool :=
  match S.star with
  | some (x,d) => decide (a=x ∧ b≠x ∧ b≠d)
  | none => false

def lower {q : Nat} (S : State q) (i j : Label q) : Bool :=
  Fin.addCases
    (fun a => Fin.addCases (fun b=>decide (a.val+1=b.val ∨ b.val+1=a.val ∨ ray S a b=true ∨ ray S b a=true)) (cross S a) j)
    (fun b => Fin.addCases (fun a=>cross S a b) (fun _=>false) j) i

def upper {q : Nat} (S : State q) (i j : Label q) : Bool :=
  Fin.addCases
    (fun a => Fin.addCases (fun b=>decide (a≠b)) (fun b=>decide (b=2) || cross S a b) j)
    (fun b => Fin.addCases (fun a=>decide (b=2) || cross S a b) (fun a=>decide (a≠b)) j) i

def known {q : Nat} (S : State q) (i j : Label q) : Bool :=
  lower S i j || S.yes.any (fun e => sameEdge i j e.1 e.2)

def possible {q : Nat} (S : State q) (i j : Label q) : Bool :=
  upper S i j && !(S.no.any (fun e => sameEdge i j e.1 e.2))

def Direct {q : Nat} (S : State q) (r : List (Label q)) : Prop :=
  Detour (q:=q) (headLabel q) (tailLabel q) r (fun i j=>known S i j=true)

instance {q : Nat} (S : State q) (r : List (Label q)) : Decidable (Direct S r) := by
  unfold Direct
  infer_instance

def gain {q : Nat} (S : State q) (x y : Label q) : Option (Label q)→Option (Label q)→Prop
  | some i,some j => known S i j=true
  | some i,none | none,some i => i=x ∨ i=y
  | none,none => False

instance {q : Nat} (S : State q) (x y : Label q) (a b : Option (Label q)) :
    Decidable (gain S x y a b) := by
  cases a <;> cases b <;> unfold gain <;> infer_instance

def counted {q : Nat} (S : State q) (W : Plan q) (i j : Label q) : Bool :=
  possible S i j && !(W.exclusions.any fun s=>sameEdge i j s.1.1 s.1.2)

def coreCharge {q : Nat} (S : State q) (W : Plan q) : Nat :=
  ∑ i : Fin (W.carried.length+W.detached.length),
    Fintype.card {j : Core q // counted S W (W.row i) (Fin.castAdd 3 j)=true}

def tagCharge {q : Nat} (S : State q) (W : Plan q) (j : Fin 3) : Nat :=
  Fintype.card {i : Fin (W.carried.length+W.detached.length) //
    counted S W (W.row i) (Fin.natAdd (q+1) j)=true}

def charge (k : Nat) : Nat :=
  if k=5 then 17 else if k=6 then 31 else if k=7 then 43 else 0

theorem charge_le (k : Nat) {δ surplus : Nat} (stock : 12≤δ) (credit : 17≤δ+surplus)
    (heavy : 31≤2*δ+surplus) : charge k≤(k-4)*δ+surplus := by
  unfold charge
  split_ifs with five six seven
  · subst k
    omega
  · subst k
    omega
  · subst k
    omega
  omega

def rangeGuard {q : Nat} (p weight : Nat) (W : Plan q) : Prop :=
  W.carrier.length+W.detached.length*((p+2)/2)+weight <
    charge (W.carried.length+W.detached.length)+q+2+3+
      (p+W.carrier.length)/(W.carried.length+1)

def Verified {q : Nat} (S : State q) (W : Plan q) : Prop :=
  4≤W.carried.length ∧ 4≤W.carried.length+W.detached.length ∧
  W.carried.length+W.detached.length≤7 ∧
  Function.Injective W.row ∧
  Chain (headLabel q) W.carrier (fun i j=>known S i j=true) ∧
  (∀ i : Fin W.carried.length, W.carrier.contains (W.on i)=true) ∧
  (∀ i j, i≠j → Detour (q:=q) (some (headLabel q)) (some (tailLabel q))
    (W.openAt (W.row i) (W.row j)) (gain S (W.row i) (W.row j))) ∧
  (W.exclusions.all fun a=>decide (Detour (q:=q) (headLabel q) (tailLabel q) a.2
    (fun i j=>known S i j=true ∨ sameEdge i j a.1.1 a.1.2=true)))=true ∧
  let weight := coreCharge S W+(∑ j : Fin 3,tagCharge S W j)
  ∀ p : Fin 16, 12≤p.val → rangeGuard p.val weight W

instance {q : Nat} (S : State q) (W : Plan q) : Decidable (Verified S W) := by
  unfold Verified rangeGuard Function.Injective
  infer_instance

def PaidOrDirect {q : Nat} (S : State q) : Prop :=
  (∃ route,Direct S route) ∨ ∃ W,Verified S W

inductive Payment (q : Nat)
  | direct (route : List (Label q))
  | pay (plan : Plan q)

def Payment.Checks {q : Nat} (S : State q) : Payment q → Prop
  | .direct r => Direct S r
  | .pay w => Verified S w

instance {q : Nat} (S : State q) (step : Payment q) : Decidable (step.Checks S) := by
  cases step <;> unfold Payment.Checks <;> infer_instance

theorem Payment.sound {q : Nat} {S : State q} {step : Payment q} (ok : step.Checks S) : PaidOrDirect S := by
  cases step with
  | direct route => exact Or.inl ⟨route,ok⟩
  | pay plan => exact Or.inr ⟨plan,ok⟩


inductive Tree (q : Nat)
  | leaf (step : Payment q)
  | fork (a b : Label q) (positive negative : Tree q)

def Tree.test {q : Nat} (S : State q) : Tree q → Bool
  | .leaf step => decide (step.Checks S)
  | .fork a b l r => l.test {S with yes := (a,b)::S.yes} &&
      r.test {S with no := (a,b)::S.no}

def tagEdge (q : Nat) (i j : Fin 3) : Label q × Label q :=
  (Fin.natAdd (q+1) i, Fin.natAdd (q+1) j)


def firstTag {q : Nat} (B C : Finset (Core q)) : State q :=
  ⟨B,C,none,none,[tagEdge q 0 2],[]⟩

def arc {q : Nat} (i j : Core q) : Label q × Label q := (Fin.castAdd 3 i, Fin.castAdd 3 j)

structure Hard (q : Nat) where
  a : Core q
  d : Core q
  first : Finset (Core q)
  last : Finset (Core q)
  start : Tree q
  reach : Core q → Tree q
  finish : Core q → Core q → Tree q

def Hard.checks {q : Nat} (B C : Finset (Core q)) (h : Hard q) : Prop :=
  B.card≤2 ∧ h.a∉B ∧ h.a∉C ∧ h.d∉B ∧ h.d∉C ∧
  3≤h.first.card ∧ h.a∉h.first ∧ 3≤h.last.card ∧ h.d∉h.last ∧
  h.start.test ⟨B,C,some h.a,none,[],[]⟩=true ∧
  ∀ x : Core q, x∈h.first →
    (if x=h.d then (h.reach x).test ⟨B,C,none,none,[arc h.a x,tagEdge q 0 2],[]⟩=true
     else (h.reach x).test ⟨B,C,some h.d,none,[arc h.a x],[]⟩=true ∧
       ∀ y : Core q,y∈h.last → (h.finish x y).test
         ⟨B,C,none,none,[arc h.a x,arc h.d y,tagEdge q 0 2],[]⟩=true)

instance {q : Nat} (B C : Finset (Core q)) (h : Hard q) : Decidable (h.checks B C) := by
  unfold Hard.checks
  infer_instance

inductive Entry (q : Nat)
  | free (t : Tree q)
  | basic (t : Tree q) (r : Tree q)
  | hard (h : Hard q)

def Checks {q : Nat} (B C : Finset (Core q)) : Option (Entry q) → Prop
  | none => False
  | some (.free t) => t.test ⟨B,C,none,none,[],[]⟩=true
  | some (.basic t r) => B.card≤3 ∧ (B.card≤2 ∨ r.test ⟨B,C,none,none,[tagEdge q 0 1],[]⟩=true) ∧
      t.test (firstTag B C)=true
  | some (.hard h) => h.checks B C

instance {q : Nat} (B C : Finset (Core q)) (e : Option (Entry q)) : Decidable (Checks B C e) := by
  cases e with
  | none => exact instDecidableFalse
  | some x => cases x <;> unfold Checks <;> infer_instance

def Certificate {q : Nat} (B C : Finset (Core q)) : Prop := ∃ e, Checks B C (some e)
theorem certificate {q : Nat} {B C : Finset (Core q)} {entry : Option (Entry q)}
    (h : Checks B C entry) : Certificate B C := by
  cases entry with
  | none => exact h.elim
  | some e => exact ⟨e,h⟩

end Erdos556External.C18WeakDetourData
