module
import all C39AdaptiveCut
import all C39FarCutCells
import all C39NearCutCells
import all C39PackedCells
import all C51HamiltonPaidDispatch
import all C39LocalPaid
import all C39CrossingPaid

namespace Erdos556External.C39BridgeNumbers
open Even47Numerics
set_option autoImplicit false

inductive Witness (a t b d h : Nat) : Prop where
  | adaptive (lower k : Nat) : C39AdaptiveCut.Ready a t b d h lower k → Witness a t b d h
  | far (lower k : Nat) : C39FarCut.Ready a t b d h lower k → Witness a t b d h
  | near (j c contacts : Nat) : C39NearCut.Ready a t b d h j c contacts → Witness a t b d h
  | pack (tracks : Nat) : C39PackedPaid.Ready a t b d h tracks → Witness a t b d h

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
    a+C39AdaptiveCut.reach k≤36 ∧ 36-a-lower+2≤t) &&
  leftCheck a (d-t) h &&
  (List.range (36-a-lower)).all fun j => decide (2*(h/(t-2-(36-a-lower)+j+1))+j<a-1)

private theorem adaptive_sound {a t b d h lower k : Nat}
    (ok : adaptiveCheck a t b d h lower k=true) : Witness a t b d h := by
  obtain ⟨firstParts,ranks⟩ := Bool.and_eq_true_iff.mp ok
  obtain ⟨numbers,left⟩ := Bool.and_eq_true_iff.mp firstParts
  obtain ⟨few,asize,bsize,degree,mode,more,short,roomA,roomT⟩ :
      4<t ∧ 3≤a ∧ b<6*(d-t) ∧ 2≤d-t ∧ (lower=1 ∨ (lower=2 ∧ h+2≤a ∧ k=6)) ∧ 4≤k ∧
        b<k*((d-t)+1) ∧ a+C39AdaptiveCut.reach k≤36 ∧ 36-a-lower+2≤t := of_decide_eq_true numbers
  refine .adaptive lower k ⟨few,asize,bsize,degree,mode,more,short,roomA,roomT,left_sound left,?_⟩
  intro i hi
  exact of_decide_eq_true (List.all_eq_true.mp ranks i (List.mem_range.mpr hi))

private def exceptional (a t b d h : Nat) : Prop :=
  (a,t,b,d,h) ∈ [(25,16,37,28,60),
    (24,17,37,28,60),
    (18,17,57,28,2),
    (19,17,57,28,10),
    (19,16,59,28,1),
    (20,17,57,28,19),
    (21,17,56,28,20),
    (20,17,58,28,29),
    (21,17,57,28,29),
    (21,17,58,28,39),
    (22,17,57,28,40),
    (22,16,59,29,27),
    (22,17,58,29,49),
    (23,17,57,29,51),
    (23,16,59,29,37),
    (23,17,58,29,60),
    (24,17,57,29,63),
    (24,16,59,29,48),
    (25,16,59,29,60),
    (29,13,37,29,73),
    (27,16,37,29,87),
    (26,17,38,27,78),
    (26,17,40,26,65),
    (26,17,55,29,75),
    (26,17,56,29,82),
    (27,17,55,29,90),
    (26,16,58,29,64),
    (26,16,59,29,73),
    (27,16,58,29,78),
    (27,16,59,29,87),
    (27,17,59,30,86),
    (19,19,70,30,2),
    (23,19,66,30,58),
    (19,20,69,30,21),
    (25,19,68,31,73),
    (19,20,73,31,7),
    (23,20,69,31,63),
    (19,20,74,31,4),
    (19,21,73,31,23),
    (25,20,71,32,79),
    (25,20,72,32,75),
    (19,21,77,32,9),
    (19,21,78,32,6),
    (19,22,77,32,25),
    (19,22,81,33,10),
    (19,23,85,34,9),
    (17,17,58,28,5),
    (18,17,58,28,12),
    (19,17,58,28,20),
    (18,20,70,30,9),
    (17,21,75,31,0),
    (18,21,74,31,11),
    (17,22,79,32,2),
    (18,22,78,32,13)]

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
    ⟨rfl,rfl,rfl,rfl,rfl⟩ |
    ⟨rfl,rfl,rfl,rfl,rfl⟩ |
    ⟨rfl,rfl,rfl,rfl,rfl⟩ |
    ⟨rfl,rfl,rfl,rfl,rfl⟩ |
    ⟨rfl,rfl,rfl,rfl,rfl⟩ |
    ⟨rfl,rfl,rfl,rfl,rfl⟩ |
    ⟨rfl,rfl,rfl,rfl,rfl⟩ |
    ⟨rfl,rfl,rfl,rfl,rfl⟩ |
    ⟨rfl,rfl,rfl,rfl,rfl⟩
  · exact .far 2 5 C39FarCutCells.order78_1
  · exact .far 2 5 C39FarCutCells.order78_2
  · exact .far 3 5 C39FarCutCells.order92_3
  · exact .far 3 5 C39FarCutCells.order93_4
  · exact .far 3 5 C39FarCutCells.order94_5
  · exact .far 2 5 C39FarCutCells.order94_6
  · exact .far 2 5 C39FarCutCells.order94_7
  · exact .far 3 5 C39FarCutCells.order95_8
  · exact .far 2 5 C39FarCutCells.order95_9
  · exact .far 3 5 C39FarCutCells.order96_10
  · exact .far 2 5 C39FarCutCells.order96_11
  · exact .far 2 5 C39FarCutCells.order97_12
  · exact .far 3 5 C39FarCutCells.order97_13
  · exact .far 2 5 C39FarCutCells.order97_14
  · exact .far 2 5 C39FarCutCells.order98_15
  · exact .far 3 5 C39FarCutCells.order98_16
  · exact .far 2 5 C39FarCutCells.order98_17
  · exact .far 2 5 C39FarCutCells.order99_18
  · exact .far 2 5 C39FarCutCells.order100_19
  · exact .near 73 0 6 C39NearCutCells.order79_1
  · exact .near 84 2 6 C39NearCutCells.order80_2
  · exact .near 74 3 6 C39NearCutCells.order81_3
  · exact .near 65 0 6 C39NearCutCells.order83_4
  · exact .near 75 0 6 C39NearCutCells.order98_5
  · exact .near 77 4 6 C39NearCutCells.order99_6
  · exact .near 83 6 6 C39NearCutCells.order99_7
  · exact .near 64 0 6 C39NearCutCells.order100_8
  · exact .near 73 0 6 C39NearCutCells.order101_9
  · exact .near 78 0 6 C39NearCutCells.order101_10
  · exact .near 84 2 6 C39NearCutCells.order102_11
  · exact .near 84 1 6 C39NearCutCells.order103_12
  · exact .near 2 0 6 C39NearCutCells.order108_13
  · exact .near 58 0 6 C39NearCutCells.order108_14
  · exact .near 21 0 7 C39NearCutCells.order108_15
  · exact .near 71 1 6 C39NearCutCells.order112_16
  · exact .near 7 0 7 C39NearCutCells.order112_17
  · exact .near 60 2 6 C39NearCutCells.order112_18
  · exact .near 4 0 7 C39NearCutCells.order113_19
  · exact .near 23 0 7 C39NearCutCells.order113_20
  · exact .near 71 7 6 C39NearCutCells.order116_21
  · exact .near 71 3 6 C39NearCutCells.order117_22
  · exact .near 9 0 7 C39NearCutCells.order117_23
  · exact .near 6 0 7 C39NearCutCells.order118_24
  · exact .near 25 0 8 C39NearCutCells.order118_25
  · exact .near 10 0 7 C39NearCutCells.order122_26
  · exact .near 9 0 8 C39NearCutCells.order127_27
  · exact .pack 4 C39PackedCells.order92_1
  · exact .pack 4 C39PackedCells.order93_2
  · exact .pack 4 C39PackedCells.order94_3
  · exact .pack 5 C39PackedCells.order108_4
  · exact .pack 5 C39PackedCells.order113_5
  · exact .pack 5 C39PackedCells.order113_6
  · exact .pack 5 C39PackedCells.order118_7
  exact .pack 5 C39PackedCells.order118_8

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

def Local (a t d h : Nat) : Prop := C46ClosureNumbers.Numeric 39 (a-t) (39-(a-t)) t d h

def Crossing (f : Nat → Nat) (s d t a b h : Nat) : Prop :=
  C39CrossingPaid.Crossing (a-t) (38-(a-t)) t d h ∧
    pairs a+f (b-t)+(b-t)*(t-(38-(a-t))+1)≤f s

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
  C51HamiltonPaidDispatch.Paid 39 f s d t a b ∨ Side f s d t a b ∨ Side f s d t b a

def sideCheck (f : Nat → Nat) (s d t a b : Nat) : Bool :=
  let h := f b+pairs a-pairs t-(f s+1)
  decide (f b+pairs a-pairs t-(h+1)≤f s) &&
    (check (a-t) t (b-t) d h || (decide (Local a t d h) || decide (Crossing f s d t a b h)))

def reflects (f : Nat → Nat) (s d t a b : Nat) : Bool :=
  C51HamiltonPaidDispatch.reflects 39 f s d t a b || (sideCheck f s d t a b || sideCheck f s d t b a)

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
end Erdos556External.C39BridgeNumbers
