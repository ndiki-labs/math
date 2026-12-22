module
import all C45AdaptiveCut
import all C45FarCutCells
import all C45NearCutCells
import all C51HamiltonPaidDispatch

namespace Erdos556External.C45BridgeNumbers
open Even47Numerics
set_option autoImplicit false

inductive Witness (a t b d h : Nat) : Prop where
  | adaptive (lower k : Nat) : C45AdaptiveCut.Ready a t b d h lower k → Witness a t b d h
  | far (lower : Nat) : C45FarCut.Ready a t b d h lower → Witness a t b d h
  | near (j c : Nat) : C45NearCut.Ready a t b d h j c → Witness a t b d h

def leftCheck (a δ h : Nat) : Bool :=
  (List.range (a/2+1-δ)).all fun i => decide (2*h<(a-1-(δ+i))*(δ+i))

private theorem left_sound {a δ h : Nat} (ok : leftCheck a δ h=true) :
    ∀ z,δ≤z → 2*z≤a → 2*h<(a-1-z)*z := by
  intro z lo hi
  have entry := List.all_eq_true.mp ok (z-δ) (List.mem_range.mpr (by omega))
  rw [show δ+(z-δ)=z by omega] at entry
  exact of_decide_eq_true entry

def adaptiveCheck (a t b d h lower k : Nat) : Bool :=
  decide (4<t ∧ 3≤a ∧ b<6*(d-t) ∧ 2≤d-t ∧
    (lower=1 ∨ (lower=2 ∧ h+2≤a ∧ k=6)) ∧ 4≤k ∧ b<k*((d-t)+1) ∧
    a+C45AdaptiveCut.reach k≤42 ∧ 42-a-lower+2≤t) &&
  leftCheck a (d-t) h &&
  (List.range (42-a-lower)).all fun j => decide (2*(h/(t-2-(42-a-lower)+j+1))+j<a-1)

private theorem adaptive_sound {a t b d h lower k : Nat}
    (ok : adaptiveCheck a t b d h lower k=true) : Witness a t b d h := by
  obtain ⟨firstParts,ranks⟩ := Bool.and_eq_true_iff.mp ok
  obtain ⟨numbers,left⟩ := Bool.and_eq_true_iff.mp firstParts
  obtain ⟨few,asize,bsize,degree,mode,more,short,roomA,roomT⟩ :
      4<t ∧ 3≤a ∧ b<6*(d-t) ∧ 2≤d-t ∧ (lower=1 ∨ (lower=2 ∧ h+2≤a ∧ k=6)) ∧ 4≤k ∧
        b<k*((d-t)+1) ∧ a+C45AdaptiveCut.reach k≤42 ∧ 42-a-lower+2≤t := of_decide_eq_true numbers
  refine .adaptive lower k ⟨few,asize,bsize,degree,mode,more,short,roomA,roomT,left_sound left,?_⟩
  intro i hi
  exact of_decide_eq_true (List.all_eq_true.mp ranks i (List.mem_range.mpr hi))

private def exceptional (a t b d h : Nat) : Prop :=
  (a=26 ∧ t=18 ∧ b=69 ∧ d=32 ∧ h=33) ∨
  (a=26 ∧ t=19 ∧ b=68 ∧ d=32 ∧ h=59) ∨
  (a=27 ∧ t=19 ∧ b=67 ∧ d=32 ∧ h=61) ∨
  (a=27 ∧ t=18 ∧ b=69 ∧ d=32 ∧ h=46) ∨
  (a=27 ∧ t=19 ∧ b=68 ∧ d=32 ∧ h=73) ∨
  (a=28 ∧ t=19 ∧ b=67 ∧ d=32 ∧ h=76) ∨
  (a=33 ∧ t=17 ∧ b=42 ∧ d=30 ∧ h=127) ∨
  (a=32 ∧ t=18 ∧ b=68 ∧ d=33 ∧ h=110)

private instance (a t b d h : Nat) : Decidable (exceptional a t b d h) := by
  unfold exceptional
  infer_instance

private theorem exceptional_sound {a t b d h : Nat} (selected : exceptional a t b d h) :
    Witness a t b d h := by
  rcases selected with ⟨rfl,rfl,rfl,rfl,rfl⟩ |
    ⟨rfl,rfl,rfl,rfl,rfl⟩ |
    ⟨rfl,rfl,rfl,rfl,rfl⟩ |
    ⟨rfl,rfl,rfl,rfl,rfl⟩ |
    ⟨rfl,rfl,rfl,rfl,rfl⟩ |
    ⟨rfl,rfl,rfl,rfl,rfl⟩ |
    ⟨rfl,rfl,rfl,rfl,rfl⟩ |
    ⟨rfl,rfl,rfl,rfl,rfl⟩
  · exact .far 2 C45FarCutCells.order113_1
  · exact .far 3 C45FarCutCells.order113_2
  · exact .far 2 C45FarCutCells.order113_3
  · exact .far 2 C45FarCutCells.order114_4
  · exact .far 3 C45FarCutCells.order114_5
  · exact .far 2 C45FarCutCells.order114_6
  · exact .near 123 3 C45NearCutCells.order92_1
  exact .near 110 0 C45NearCutCells.order118_2

def check (a t b d h : Nat) : Bool :=
  adaptiveCheck a t b d h 1 6 || adaptiveCheck a t b d h 2 6 ||
  adaptiveCheck a t b d h 1 5 || adaptiveCheck a t b d h 1 4 || decide (exceptional a t b d h)

private theorem check_sound {a t b d h : Nat} (ok : check a t b d h=true) : Witness a t b d h := by
  unfold check at ok
  rcases Bool.or_eq_true_iff.mp ok with regular | special
  · rcases Bool.or_eq_true_iff.mp regular with regular | fourth
    · rcases Bool.or_eq_true_iff.mp regular with regular | third
      · rcases Bool.or_eq_true_iff.mp regular with first | second
        · exact adaptive_sound first
        exact adaptive_sound second
      exact adaptive_sound third
    exact adaptive_sound fourth
  exact exceptional_sound (of_decide_eq_true special)

def Side (f : Nat → Nat) (s d t a b : Nat) : Prop :=
  ∃ h, f b+pairs a-pairs t-(h+1)≤f s ∧ Witness (a-t) t (b-t) d h

def Paid (f : Nat → Nat) (s d t a b : Nat) : Prop :=
  C51HamiltonPaidDispatch.Paid 45 f s d t a b ∨ Side f s d t a b ∨ Side f s d t b a

def sideCheck (f : Nat → Nat) (s d t a b : Nat) : Bool :=
  let h := f b+pairs a-pairs t-(f s+1)
  decide (f b+pairs a-pairs t-(h+1)≤f s) && check (a-t) t (b-t) d h

def reflects (f : Nat → Nat) (s d t a b : Nat) : Bool :=
  C51HamiltonPaidDispatch.reflects 45 f s d t a b || (sideCheck f s d t a b || sideCheck f s d t b a)

private theorem side_sound {f : Nat → Nat} {s d t a b : Nat}
    (ok : sideCheck f s d t a b=true) : Side f s d t a b := by
  obtain ⟨cost,choice⟩ := Bool.and_eq_true_iff.mp ok
  exact ⟨_,of_decide_eq_true cost,check_sound choice⟩

theorem sound {f : Nat → Nat} {s d t a b : Nat}
    (ok : reflects f s d t a b=true) : Paid f s d t a b := by
  rcases Bool.or_eq_true_iff.mp ok with standard | bridge
  · exact Or.inl (C51HamiltonPaidDispatch.sound standard)
  rcases Bool.or_eq_true_iff.mp bridge with left | right
  · exact Or.inr (Or.inl (side_sound left))
  exact Or.inr (Or.inr (side_sound right))

#print axioms sound
end Erdos556External.C45BridgeNumbers
