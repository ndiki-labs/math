module
import all TeamC28OldCut
import all TeamC28LocalPaid
import all TeamC28SplicedPaid
import all C28ZeroCutLift

namespace Erdos556External.TeamC28CutCheck

open RamseyC9 Even47Numerics
set_option autoImplicit false

def Local (f : Nat → Nat) (s d t a b h : Nat) : Prop :=
  f b+pairs a-pairs t-(h+1)≤f s ∧ C46ClosureNumbers.Numeric 28 (a-t) (28-(a-t)) t d h

def Spliced (f : Nat → Nat) (s d t a b r k h : Nat) : Prop :=
  f b+pairs a-pairs t-(h+1)≤f s ∧
  pairs a+f (b-t)+(t-r)*(b-t)+C32SpliceFans.allowance k r (b-t)≤f s ∧
  TeamC28SplicedPaid.Numeric (a-t) r k t d h

def Zero (f : Nat → Nat) (s d t a b : Nat) : Prop :=
  22≤d ∧ a-t=12 ∧ t=16 ∧ 16≤b-t ∧ b-t<96 ∧ f b+pairs a-pairs t-1≤f s

inductive SideCertificate where
  | local (budget : Nat)
  | spliced (retained inserts budget : Nat)
  | zero

def Valid (f : Nat → Nat) (s d t a b : Nat) : SideCertificate → Prop
  | .local h => Local f s d t a b h
  | .spliced r k h => Spliced f s d t a b r k h
  | .zero => Zero f s d t a b

instance (f : Nat → Nat) (s d t a b : Nat) (c : SideCertificate) : Decidable (Valid f s d t a b c) := by
  cases c <;> unfold Valid Local Spliced Zero <;> infer_instance

def Side (f : Nat → Nat) (s d t a b : Nat) : Prop :=
  ∃ c, Valid f s d t a b c

def Paid (f : Nat → Nat) (s d t a b : Nat) : Prop :=
  TeamC28OldCut.Paid f s d t a b ∨ Side f s d t a b ∨ Side f s d t b a

theorem Paid.swap {f : Nat → Nat} {s d t a b : Nat} :
    Paid f s d t a b → Paid f s d t b a := by
  rintro (old|left|right)
  · exact Or.inl old.swap
  · exact Or.inr (Or.inr left)
  exact Or.inr (Or.inl right)

inductive Certificate where
  | historical (reverse : Bool) (budget : Nat)
  | extra (reverse : Bool) (side : SideCertificate)

def reflects (f : Nat → Nat) (s d t a b : Nat) : Option Certificate → Bool
  | none => TeamC28OldCut.reflects f s d t a b none
  | some (.historical reverse h) =>
    TeamC28OldCut.reflects f s d t a b (some ⟨reverse,false,h⟩) ||
    TeamC28OldCut.reflects f s d t a b (some ⟨reverse,true,h⟩)
  | some (.extra reverse c) =>
    if reverse then decide (Valid f s d t b a c) else decide (Valid f s d t a b c)

theorem reflected {f : Nat → Nat} {s d t a b : Nat} {c : Option Certificate}
    (ok : reflects f s d t a b c=true) : Paid f s d t a b := by
  rcases c with _|cert
  · exact Or.inl (TeamC28OldCut.sound (extra := none) ok)
  cases cert with
  | historical reverse h =>
    rcases Bool.or_eq_true_iff.mp ok with simple|ranked
    · exact Or.inl (TeamC28OldCut.sound (extra := some ⟨reverse,false,h⟩) simple)
    exact Or.inl (TeamC28OldCut.sound (extra := some ⟨reverse,true,h⟩) ranked)
  | extra reverse cert =>
    cases reverse
    · exact Or.inr (Or.inl ⟨cert,of_decide_eq_true ok⟩)
    exact Or.inr (Or.inr ⟨cert,of_decide_eq_true ok⟩)

#print axioms reflected
end Erdos556External.TeamC28CutCheck
