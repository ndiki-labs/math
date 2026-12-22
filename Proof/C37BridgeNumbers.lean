module
import all C37AdaptiveCut
import all C37FarCutCells
import all C37NearCutCells
import all C37PackedCells
import all C51HamiltonPaidDispatch
import all C37LocalPaid
import all C37CrossingPaid

namespace Erdos556External.C37BridgeNumbers
open Even47Numerics
set_option autoImplicit false

inductive Witness (a t b d h : Nat) : Prop where
  | adaptive (lower k : Nat) : C37AdaptiveCut.Ready a t b d h lower k → Witness a t b d h
  | far (lower k : Nat) : C37FarCut.Ready a t b d h lower k → Witness a t b d h
  | near (j c contacts : Nat) : C37NearCut.Ready a t b d h j c contacts → Witness a t b d h
  | pack (tracks : Nat) : C37PackedPaid.Ready a t b d h tracks → Witness a t b d h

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
    a+C37AdaptiveCut.reach k≤34 ∧ 34-a-lower+2≤t) &&
  leftCheck a (d-t) h &&
  (List.range (34-a-lower)).all fun j => decide (2*(h/(t-2-(34-a-lower)+j+1))+j<a-1)

private theorem adaptive_sound {a t b d h lower k : Nat}
    (ok : adaptiveCheck a t b d h lower k=true) : Witness a t b d h := by
  obtain ⟨firstParts,ranks⟩ := Bool.and_eq_true_iff.mp ok
  obtain ⟨numbers,left⟩ := Bool.and_eq_true_iff.mp firstParts
  obtain ⟨few,asize,bsize,degree,mode,more,short,roomA,roomT⟩ :
      4<t ∧ 3≤a ∧ b<6*(d-t) ∧ 2≤d-t ∧ (lower=1 ∨ (lower=2 ∧ h+2≤a ∧ k=6)) ∧ 4≤k ∧
        b<k*((d-t)+1) ∧ a+C37AdaptiveCut.reach k≤34 ∧ 34-a-lower+2≤t := of_decide_eq_true numbers
  refine .adaptive lower k ⟨few,asize,bsize,degree,mode,more,short,roomA,roomT,left_sound left,?_⟩
  intro i hi
  exact of_decide_eq_true (List.all_eq_true.mp ranks i (List.mem_range.mpr hi))

private def exceptional (a t b d h : Nat) : Prop :=
  (a,t,b,d,h) ∈ [(23,16,35,27,56),
    (17,17,54,27,14),
    (18,17,54,27,22),
    (19,17,53,27,22),
    (19,17,54,27,31),
    (20,17,53,27,32),
    (20,16,55,27,21),
    (20,17,54,27,41),
    (21,17,53,27,43),
    (21,16,55,28,30),
    (21,17,54,28,51),
    (27,13,35,28,68),
    (26,15,35,28,81),
    (24,17,37,26,65),
    (24,17,51,28,66),
    (25,17,50,28,75),
    (24,17,52,28,72),
    (24,16,55,28,63),
    (25,16,55,28,76),
    (25,17,55,29,74),
    (24,18,62,29,69),
    (18,19,67,29,6),
    (22,19,63,29,60),
    (17,20,67,29,12),
    (18,20,66,29,24),
    (17,20,71,30,0),
    (18,20,70,30,11),
    (18,20,71,30,8),
    (17,21,71,30,15),
    (18,21,70,30,26),
    (23,20,69,31,66),
    (23,20,70,31,62),
    (17,21,75,31,3),
    (18,21,74,31,14),
    (18,21,78,32,1),
    (17,22,79,32,5),
    (18,22,78,32,16),
    (18,22,82,33,0),
    (17,23,83,33,4),
    (18,23,82,33,15),
    (17,24,87,34,3),
    (18,24,86,34,14),
    (15,17,54,26,0),
    (16,17,54,26,7),
    (16,20,68,29,2),
    (16,21,72,30,5)]

private instance (a t b d h : Nat) : Decidable (exceptional a t b d h) := by
  unfold exceptional
  infer_instance

private theorem exceptional_sound {a t b d h : Nat} (selected : exceptional a t b d h) :
    Witness a t b d h := by
  simp only [exceptional,List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at selected
  rcases selected with ⟨rfl,rfl,rfl,rfl,rfl⟩ |
    ⟨rfl,rfl,rfl,rfl,rfl⟩ |
    ⟨rfl,rfl,rfl,rfl,rfl⟩ |
    ⟨rfl,rfl,rfl,rfl,rfl⟩ |
    ⟨rfl,rfl,rfl,rfl,rfl⟩ |
    ⟨rfl,rfl,rfl,rfl,rfl⟩ |
    ⟨rfl,rfl,rfl,rfl,rfl⟩ |
    ⟨rfl,rfl,rfl,rfl,rfl⟩ |
    ⟨rfl,rfl,rfl,rfl,rfl⟩ |
    ⟨rfl,rfl,rfl,rfl,rfl⟩ |
    ⟨rfl,rfl,rfl,rfl,rfl⟩ |
    ⟨rfl,rfl,rfl,rfl,rfl⟩ |
    ⟨rfl,rfl,rfl,rfl,rfl⟩ |
    ⟨rfl,rfl,rfl,rfl,rfl⟩ |
    ⟨rfl,rfl,rfl,rfl,rfl⟩ |
    ⟨rfl,rfl,rfl,rfl,rfl⟩ |
    ⟨rfl,rfl,rfl,rfl,rfl⟩ |
    ⟨rfl,rfl,rfl,rfl,rfl⟩ |
    ⟨rfl,rfl,rfl,rfl,rfl⟩ |
    ⟨rfl,rfl,rfl,rfl,rfl⟩ |
    ⟨rfl,rfl,rfl,rfl,rfl⟩ |
    ⟨rfl,rfl,rfl,rfl,rfl⟩ |
    ⟨rfl,rfl,rfl,rfl,rfl⟩ |
    ⟨rfl,rfl,rfl,rfl,rfl⟩ |
    ⟨rfl,rfl,rfl,rfl,rfl⟩ |
    ⟨rfl,rfl,rfl,rfl,rfl⟩ |
    ⟨rfl,rfl,rfl,rfl,rfl⟩ |
    ⟨rfl,rfl,rfl,rfl,rfl⟩ |
    ⟨rfl,rfl,rfl,rfl,rfl⟩ |
    ⟨rfl,rfl,rfl,rfl,rfl⟩ |
    ⟨rfl,rfl,rfl,rfl,rfl⟩ |
    ⟨rfl,rfl,rfl,rfl,rfl⟩ |
    ⟨rfl,rfl,rfl,rfl,rfl⟩ |
    ⟨rfl,rfl,rfl,rfl,rfl⟩ |
    ⟨rfl,rfl,rfl,rfl,rfl⟩ |
    ⟨rfl,rfl,rfl,rfl,rfl⟩ |
    ⟨rfl,rfl,rfl,rfl,rfl⟩ |
    ⟨rfl,rfl,rfl,rfl,rfl⟩ |
    ⟨rfl,rfl,rfl,rfl,rfl⟩ |
    ⟨rfl,rfl,rfl,rfl,rfl⟩ |
    ⟨rfl,rfl,rfl,rfl,rfl⟩ |
    ⟨rfl,rfl,rfl,rfl,rfl⟩ |
    ⟨rfl,rfl,rfl,rfl,rfl⟩ |
    ⟨rfl,rfl,rfl,rfl,rfl⟩ |
    ⟨rfl,rfl,rfl,rfl,rfl⟩ |
    ⟨rfl,rfl,rfl,rfl,rfl⟩
  · exact .far 2 5 C37FarCutCells.order74_1
  · exact .far 3 5 C37FarCutCells.order88_2
  · exact .far 3 5 C37FarCutCells.order89_3
  · exact .far 2 5 C37FarCutCells.order89_4
  · exact .far 3 5 C37FarCutCells.order90_5
  · exact .far 2 5 C37FarCutCells.order90_6
  · exact .far 2 5 C37FarCutCells.order91_7
  · exact .far 3 5 C37FarCutCells.order91_8
  · exact .far 2 5 C37FarCutCells.order91_9
  · exact .far 2 5 C37FarCutCells.order92_10
  · exact .far 3 5 C37FarCutCells.order92_11
  · exact .near 68 0 6 C37NearCutCells.order75_1
  · exact .near 77 3 6 C37NearCutCells.order76_2
  · exact .near 62 2 6 C37NearCutCells.order78_3
  · exact .near 65 0 6 C37NearCutCells.order92_4
  · exact .near 71 3 6 C37NearCutCells.order92_5
  · exact .near 65 6 6 C37NearCutCells.order93_6
  · exact .near 63 0 6 C37NearCutCells.order95_7
  · exact .near 71 4 6 C37NearCutCells.order96_8
  · exact .near 71 2 6 C37NearCutCells.order97_9
  · exact .near 65 3 6 C37NearCutCells.order104_10
  · exact .near 6 0 7 C37NearCutCells.order104_11
  · exact .near 54 5 6 C37NearCutCells.order104_12
  · exact .near 12 0 7 C37NearCutCells.order104_13
  · exact .near 24 0 7 C37NearCutCells.order104_14
  · exact .near 0 0 7 C37NearCutCells.order108_15
  · exact .near 11 0 7 C37NearCutCells.order108_16
  · exact .near 8 0 7 C37NearCutCells.order109_17
  · exact .near 15 0 8 C37NearCutCells.order109_18
  · exact .near 26 0 8 C37NearCutCells.order109_19
  · exact .near 60 5 6 C37NearCutCells.order112_20
  · exact .near 60 1 6 C37NearCutCells.order113_21
  · exact .near 3 0 7 C37NearCutCells.order113_22
  · exact .near 14 0 7 C37NearCutCells.order113_23
  · exact .near 1 0 7 C37NearCutCells.order117_24
  · exact .near 5 0 8 C37NearCutCells.order118_25
  · exact .near 16 0 8 C37NearCutCells.order118_26
  · exact .near 0 0 7 C37NearCutCells.order122_27
  · exact .near 4 0 8 C37NearCutCells.order123_28
  · exact .near 15 0 8 C37NearCutCells.order123_29
  · exact .near 3 0 8 C37NearCutCells.order128_30
  · exact .near 14 0 8 C37NearCutCells.order128_31
  · exact .pack 5 C37PackedCells.order86_1
  · exact .pack 4 C37PackedCells.order87_2
  · exact .pack 5 C37PackedCells.order104_3
  exact .pack 5 C37PackedCells.order109_4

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

def Local (a t d h : Nat) : Prop := C46ClosureNumbers.Numeric 37 (a-t) (37-(a-t)) t d h

def Crossing (f : Nat → Nat) (s d t a b h : Nat) : Prop :=
  C37CrossingPaid.Crossing (a-t) (36-(a-t)) t d h ∧
    pairs a+f (b-t)+(b-t)*(t-(36-(a-t))+1)≤f s

instance (a t d h : Nat) : Decidable (Local a t d h) := by
  unfold Local
  infer_instance

instance (f : Nat → Nat) (s d t a b h : Nat) : Decidable (Crossing f s d t a b h) := by
  unfold Crossing
  infer_instance

def Side (f : Nat → Nat) (s d t a b : Nat) : Prop :=
  ∃ h, f b+pairs a-pairs t-(h+1)≤f s ∧
    (Witness (a-t) t (b-t) d h ∨ Local a t d h ∨ Crossing f s d t a b h)

def Paid (f : Nat → Nat) (s d t a b : Nat) : Prop :=
  C51HamiltonPaidDispatch.Paid 37 f s d t a b ∨ Side f s d t a b ∨ Side f s d t b a

def sideCheck (f : Nat → Nat) (s d t a b : Nat) : Bool :=
  let h := f b+pairs a-pairs t-(f s+1)
  decide (f b+pairs a-pairs t-(h+1)≤f s) &&
    (check (a-t) t (b-t) d h || (decide (Local a t d h) || decide (Crossing f s d t a b h)))

def reflects (f : Nat → Nat) (s d t a b : Nat) : Bool :=
  C51HamiltonPaidDispatch.reflects 37 f s d t a b || (sideCheck f s d t a b || sideCheck f s d t b a)

private theorem side_sound {f : Nat → Nat} {s d t a b : Nat}
    (ok : sideCheck f s d t a b=true) : Side f s d t a b := by
  obtain ⟨cost,choice⟩ := Bool.and_eq_true_iff.mp ok
  refine ⟨_,of_decide_eq_true cost,?_⟩
  rcases Bool.or_eq_true_iff.mp choice with route | shore
  · exact Or.inl (check_sound route)
  rcases Bool.or_eq_true_iff.mp shore with localCheck | crossing
  · exact Or.inr (Or.inl (of_decide_eq_true localCheck))
  exact Or.inr (Or.inr (of_decide_eq_true crossing))

theorem sound {f : Nat → Nat} {s d t a b : Nat}
    (ok : reflects f s d t a b=true) : Paid f s d t a b := by
  rcases Bool.or_eq_true_iff.mp ok with standard | bridge
  · exact Or.inl (C51HamiltonPaidDispatch.sound standard)
  rcases Bool.or_eq_true_iff.mp bridge with left | right
  · exact Or.inr (Or.inl (side_sound left))
  exact Or.inr (Or.inr (side_sound right))

#print axioms sound
end Erdos556External.C37BridgeNumbers
