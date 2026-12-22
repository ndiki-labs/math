module
import all Odd35LocalRoute
import all Odd35LowData
import all Odd35StockSets

namespace Erdos556External.C32WeakDetourData
open Odd35LocalRoute Odd35LowData
open scoped BigOperators
set_option autoImplicit false

abbrev Core (q : Nat) := Fin (q+1)
abbrev Label (q : Nat) := Fin ((q+1)+3)

structure State (q : Nat) where
  first : Finset (Core q)
  second : Finset (Core q)
  anchor : Core q

def cross {q : Nat} (S : State q) (a : Core q) (b : Fin 3) : Bool :=
  if b=0 then decide (a∈S.first)
  else if b=1 then decide (a∈S.second)
  else decide (a=S.anchor)

def known {q : Nat} (S : State q) (i j : Label q) : Bool :=
  Fin.addCases
    (fun a => Fin.addCases (fun b=>decide (a.val+1=b.val ∨ b.val+1=a.val)) (cross S a) j)
    (fun b => Fin.addCases (fun a=>cross S a b) (fun _=>false) j) i

def possible {q : Nat} (S : State q) (i j : Label q) : Bool :=
  Fin.addCases
    (fun a => Fin.addCases (fun b=>decide (a≠b)) (fun b=>decide (b=2) || cross S a b) j)
    (fun b => Fin.addCases (fun a=>decide (b=2) || cross S a b) (fun a=>decide (a≠b)) j) i

def headLabel (q : Nat) : Label q := Fin.castAdd 3 (0 : Core q)
def tailLabel (q : Nat) : Label q := Fin.castAdd 3 (Fin.last q)

def Direct {q : Nat} (S : State q) (r : List (Label q)) : Prop :=
  Detour (q:=q) (headLabel q) (tailLabel q) r (fun i j=>known S i j=true)

instance {q : Nat} (S : State q) (r : List (Label q)) : Decidable (Direct S r) := by
  unfold Direct
  infer_instance

structure Plan (q : Nat) where
  carried : List (Label q)
  detached : List (Label q)
  carrier : List (Label q)
  openings : List ((Label q×Label q)×List (Option (Label q)))
  exclusions : List ((Label q×Label q)×List (Label q))

def Plan.on {q : Nat} (W : Plan q) (i : Fin W.carried.length) : Label q :=
  atIndex (headLabel q) W.carried i.val

def Plan.off {q : Nat} (W : Plan q) (i : Fin W.detached.length) : Label q :=
  atIndex (headLabel q) W.detached i.val

def Plan.row {q : Nat} (W : Plan q) (i : Fin (W.carried.length+W.detached.length)) : Label q :=
  Fin.addCases W.on W.off i

def Plan.openAt {q : Nat} (W : Plan q) (i j : Label q) : List (Option (Label q)) :=
  (W.openings.find? (fun r=>sameEdge i j r.1.1 r.1.2)).elim [] Prod.snd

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

def rangeGuard {q : Nat} (p weight : Nat) (W : Plan q) : Prop :=
  W.carrier.length+W.detached.length*((p+2)/2)+weight <
    (W.carried.length+W.detached.length-4)*25+1+q+2+3+
      (p+W.carrier.length)/(W.carried.length+1)

instance {q : Nat} (p weight : Nat) (W : Plan q) : Decidable (rangeGuard p weight W) := by
  unfold rangeGuard
  infer_instance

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
  ∀ p : Fin 30, 16≤p.val → rangeGuard p.val weight W

instance {q : Nat} (S : State q) (W : Plan q) : Decidable (Verified S W) := by
  unfold Verified Function.Injective
  infer_instance

def eligible {q : Nat} (B C : Finset (Core q)) : Prop :=
  2≤((B∩C).filter fun i=>i.val<q).card

instance {q : Nat} (B C : Finset (Core q)) : Decidable (eligible B C) := by
  unfold eligible
  infer_instance

def ValidProfile {q : Nat} (B : Finset (Core q)) : Prop :=
  2≤B.card ∧ 2*B.card≤q+2 ∧ ∀ i∈B,∀ j∈B,i.val+1≠j.val

instance {q : Nat} (B : Finset (Core q)) : Decidable (ValidProfile B) := by
  unfold ValidProfile
  infer_instance

def Certificate {q : Nat} (B C : Finset (Core q)) : Prop :=
  ∃ a : Core q, a∉B ∧ a∉C ∧
    ((∃ route,Direct ⟨B,C,a⟩ route) ∨ (∃ W,Verified ⟨B,C,a⟩ W))

inductive Step (q : Nat)
  | direct (anchor : Core q) (route : List (Label q))
  | pay (anchor : Core q) (plan : Plan q)

def Accepts {q : Nat} (B C : Finset (Core q)) : Option (Step q)→Prop
  | none => False
  | some (.direct a r) => a∉B ∧ a∉C ∧ Direct ⟨B,C,a⟩ r
  | some (.pay a w) => a∉B ∧ a∉C ∧ Verified ⟨B,C,a⟩ w

instance {q : Nat} (B C : Finset (Core q)) (s : Option (Step q)) : Decidable (Accepts B C s) := by
  cases s with
  | none => exact instDecidableFalse
  | some s => cases s <;> unfold Accepts <;> infer_instance

theorem accepts_certificate {q : Nat} (B C : Finset (Core q)) (s : Option (Step q))
    (h : Accepts B C s) : Certificate B C := by
  cases s with
  | none => exact h.elim
  | some s => cases s with
    | direct a r => exact ⟨a,h.1,h.2.1,.inl ⟨r,h.2.2⟩⟩
    | pay a w => exact ⟨a,h.1,h.2.1,.inr ⟨w,h.2.2⟩⟩

end Erdos556External.C32WeakDetourData
