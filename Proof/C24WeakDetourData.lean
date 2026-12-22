module
import all C32WeakDetourData

namespace Erdos556External.C24WeakDetourData
open Odd35LocalRoute Odd35LowData
open C32WeakDetourData (Core Label Plan headLabel tailLabel eligible ValidProfile)
open scoped BigOperators
set_option autoImplicit false

structure State (q : Nat) where
  first : Finset (Core q)
  second : Finset (Core q)
  anchor : Option (Core q)
  star : Option (Core q)

def cross {q : Nat} (S : State q) (a : Core q) (b : Fin 3) : Bool :=
  if b=0 then decide (a∈S.first)
  else if b=1 then decide (a∈S.second)
  else decide (some a=S.anchor)

def known {q : Nat} (S : State q) (i j : Label q) : Bool :=
  Fin.addCases
    (fun a => Fin.addCases (fun b=>decide (a.val+1=b.val ∨ b.val+1=a.val ∨
      (a≠b ∧ (some a=S.star ∨ some b=S.star)))) (cross S a) j)
    (fun b => Fin.addCases (fun a=>cross S a b) (fun _=>false) j) i

def possible {q : Nat} (S : State q) (i j : Label q) : Bool :=
  Fin.addCases
    (fun a => Fin.addCases (fun b=>decide (a≠b)) (fun b=>decide (b=2) || cross S a b) j)
    (fun b => Fin.addCases (fun a=>decide (b=2) || cross S a b) (fun a=>decide (a≠b)) j) i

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
  if k=5 then 21 else if k=6 then 38 else if k=7 then 55 else 0

theorem charge_le (k : Nat) {δ surplus : Nat} (stock : 17≤δ) (credit : 21≤δ+surplus)
    (heavy : 38≤2*δ+surplus) : charge k≤(k-4)*δ+surplus := by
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
  ∀ p : Fin 22, 16≤p.val → rangeGuard p.val weight W

instance {q : Nat} (S : State q) (W : Plan q) : Decidable (Verified S W) := by
  unfold Verified rangeGuard Function.Injective
  infer_instance

def PaidOrDirect {q : Nat} (S : State q) : Prop :=
  (∃ route,Direct S route) ∨ ∃ W,Verified S W

def CanTry {q : Nat} (B C : Finset (Core q)) (a : Core q) (star : Option (Core q)) : Prop :=
  a∉B ∧ a∉C ∧ PaidOrDirect ⟨B,C,some a,star⟩

def Certificate {q : Nat} (B C : Finset (Core q)) : Prop :=
  (∃ route,Direct ⟨B,C,none,none⟩ route) ∨
  ∃ a : Core q,CanTry B C a none ∧
    (q≤5 ∨ (∃ route,Direct ⟨B,C,none,some a⟩ route) ∨
      ∃ b : Core q,CanTry B C b (some a) ∧
        (∃ route,Direct ⟨B,C,none,some b⟩ route))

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

structure Attempt (q : Nat) where
  anchor : Core q
  payment : Payment q

def Attempt.Checks {q : Nat} (step : Attempt q) (B C : Finset (Core q)) (star : Option (Core q)) : Prop :=
  step.anchor∉B ∧ step.anchor∉C ∧ step.payment.Checks ⟨B,C,some step.anchor,star⟩

instance {q : Nat} (step : Attempt q) (B C : Finset (Core q)) (star : Option (Core q)) :
    Decidable (step.Checks B C star) := by unfold Attempt.Checks;infer_instance

theorem Attempt.sound {q : Nat} {step : Attempt q} {B C : Finset (Core q)} {star : Option (Core q)}
    (ok : step.Checks B C star) : CanTry B C step.anchor star :=
  ⟨ok.1,ok.2.1,Payment.sound ok.2.2⟩

inductive Entry (q : Nat)
  | direct (route : List (Label q))
  | small (first : Attempt q)
  | withStar (first : Attempt q) (route : List (Label q))
  | twoAttempts (first second : Attempt q) (route : List (Label q))

def Checks {q : Nat} (B C : Finset (Core q)) : Option (Entry q) → Prop
  | none => False
  | some (.direct r) => Direct ⟨B,C,none,none⟩ r
  | some (.small a) => a.Checks B C none ∧ q≤5
  | some (.withStar a r) => a.Checks B C none ∧ Direct ⟨B,C,none,some a.anchor⟩ r
  | some (.twoAttempts a b r) => a.Checks B C none ∧ b.Checks B C (some a.anchor) ∧
      Direct ⟨B,C,none,some b.anchor⟩ r

instance {q : Nat} (B C : Finset (Core q)) (e : Option (Entry q)) : Decidable (Checks B C e) := by
  cases e with
  | none => exact instDecidableFalse
  | some x => cases x <;> unfold Checks <;> infer_instance

theorem certificate {q : Nat} {B C : Finset (Core q)} {entry : Option (Entry q)}
    (h : Checks B C entry) : Certificate B C := by
  cases entry with
  | none => exact h.elim
  | some entry =>
    cases entry with
    | direct route => exact Or.inl ⟨route,h⟩
    | small a => exact Or.inr ⟨a.anchor,Attempt.sound h.1,Or.inl h.2⟩
    | withStar a route => exact Or.inr ⟨a.anchor,Attempt.sound h.1,Or.inr (Or.inl ⟨route,h.2⟩)⟩
    | twoAttempts a b route =>
      exact Or.inr ⟨a.anchor,Attempt.sound h.1,Or.inr (Or.inr ⟨b.anchor,Attempt.sound h.2.1,route,h.2.2⟩)⟩

end Erdos556External.C24WeakDetourData
