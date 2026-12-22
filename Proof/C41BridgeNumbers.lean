module
import all C41AdaptiveCut
import all C41FarCutCells
import all C41NearCutCells
import all C41PackedCells
import all C51HamiltonPaidDispatch
import all C41LocalPaid
import all C41CrossingPaid

namespace Erdos556External.C41BridgeNumbers
open Even47Numerics
set_option autoImplicit false

inductive Witness (a t b d h : Nat) : Prop where
  | adaptive (lower k : Nat) : C41AdaptiveCut.Ready a t b d h lower k → Witness a t b d h
  | far (lower k : Nat) : C41FarCut.Ready a t b d h lower k → Witness a t b d h
  | near (j c contacts : Nat) : C41NearCut.Ready a t b d h j c contacts → Witness a t b d h
  | pack (tracks : Nat) : C41PackedPaid.Ready a t b d h tracks → Witness a t b d h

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
    a+C41AdaptiveCut.reach k≤38 ∧ 38-a-lower+2≤t) &&
  leftCheck a (d-t) h &&
  (List.range (38-a-lower)).all fun j => decide (2*(h/(t-2-(38-a-lower)+j+1))+j<a-1)

private theorem adaptive_sound {a t b d h lower k : Nat}
    (ok : adaptiveCheck a t b d h lower k=true) : Witness a t b d h := by
  obtain ⟨firstParts,ranks⟩ := Bool.and_eq_true_iff.mp ok
  obtain ⟨numbers,left⟩ := Bool.and_eq_true_iff.mp firstParts
  obtain ⟨few,asize,bsize,degree,mode,more,short,roomA,roomT⟩ :
      4<t ∧ 3≤a ∧ b<6*(d-t) ∧ 2≤d-t ∧ (lower=1 ∨ (lower=2 ∧ h+2≤a ∧ k=6)) ∧ 4≤k ∧
        b<k*((d-t)+1) ∧ a+C41AdaptiveCut.reach k≤38 ∧ 38-a-lower+2≤t := of_decide_eq_true numbers
  refine .adaptive lower k ⟨few,asize,bsize,degree,mode,more,short,roomA,roomT,left_sound left,?_⟩
  intro i hi
  exact of_decide_eq_true (List.all_eq_true.mp ranks i (List.mem_range.mpr hi))

private def exceptional (a t b d h : Nat) : Prop :=
  (a,t,b,d,h) ∈ [(20,17,62,29,8),
    (21,17,62,29,17),
    (22,17,62,29,27),
    (23,17,61,29,27),
    (23,18,60,29,50),
    (24,18,59,29,53),
    (23,17,62,30,37),
    (24,17,61,30,38),
    (24,16,63,30,24),
    (24,17,62,30,48),
    (25,17,61,30,50),
    (25,17,62,30,60),
    (26,17,62,30,73),
    (19,19,69,30,1),
    (20,19,68,30,13),
    (21,19,67,30,26),
    (22,19,66,30,40),
    (28,17,39,30,92),
    (28,18,55,29,85),
    (28,17,60,30,83),
    (28,17,61,30,92),
    (29,17,60,30,99),
    (28,16,63,30,74),
    (27,18,62,30,86),
    (28,18,65,31,98),
    (28,18,66,31,97),
    (21,19,72,31,8),
    (25,19,68,31,68),
    (20,20,72,31,16),
    (21,20,71,31,29),
    (22,20,70,31,43),
    (28,18,67,31,93),
    (21,19,73,31,5),
    (25,19,69,31,64),
    (26,19,68,31,82),
    (20,20,73,31,13),
    (22,20,71,31,40),
    (24,20,69,31,71),
    (27,19,70,32,86),
    (20,20,76,32,2),
    (24,20,72,32,59),
    (25,20,71,32,76),
    (25,20,72,32,72),
    (20,21,76,32,19),
    (20,21,77,32,16),
    (20,22,76,32,36),
    (27,20,74,33,90),
    (20,21,80,33,4),
    (25,21,75,33,79),
    (27,20,75,33,85),
    (20,21,81,33,1),
    (25,21,76,33,75),
    (20,22,80,33,21),
    (26,21,78,34,78),
    (20,22,84,34,5),
    (20,22,85,34,1),
    (20,23,84,34,21),
    (20,23,88,35,5),
    (20,24,92,36,3),
    (19,17,62,29,0),
    (22,18,61,29,49),
    (19,20,73,31,4),
    (19,20,74,31,1),
    (18,21,74,31,8),
    (19,21,73,31,20),
    (20,21,72,31,33),
    (19,21,77,32,7),
    (19,21,78,32,4),
    (17,22,79,32,0),
    (18,22,78,32,11),
    (19,22,77,32,23),
    (19,22,81,33,9),
    (19,23,85,34,9)]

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
  · exact .far 3 5 C41FarCutCells.order99_1
  · exact .far 3 5 C41FarCutCells.order100_2
  · exact .far 3 5 C41FarCutCells.order101_3
  · exact .far 2 5 C41FarCutCells.order101_4
  · exact .far 3 6 C41FarCutCells.order101_5
  · exact .far 2 5 C41FarCutCells.order101_6
  · exact .far 3 5 C41FarCutCells.order102_7
  · exact .far 2 5 C41FarCutCells.order102_8
  · exact .far 2 5 C41FarCutCells.order103_9
  · exact .far 3 5 C41FarCutCells.order103_10
  · exact .far 2 5 C41FarCutCells.order103_11
  · exact .far 3 5 C41FarCutCells.order104_12
  · exact .far 2 5 C41FarCutCells.order105_13
  · exact .far 2 6 C41FarCutCells.order107_14
  · exact .far 2 6 C41FarCutCells.order107_15
  · exact .far 2 6 C41FarCutCells.order107_16
  · exact .far 2 6 C41FarCutCells.order107_17
  · exact .near 90 1 6 C41NearCutCells.order84_1
  · exact .near 85 0 6 C41NearCutCells.order101_2
  · exact .near 83 0 6 C41NearCutCells.order105_3
  · exact .near 90 1 6 C41NearCutCells.order106_4
  · exact .near 97 1 6 C41NearCutCells.order106_5
  · exact .near 74 0 6 C41NearCutCells.order107_6
  · exact .near 83 2 6 C41NearCutCells.order107_7
  · exact .near 90 7 6 C41NearCutCells.order111_8
  · exact .near 90 6 6 C41NearCutCells.order112_9
  · exact .near 8 0 6 C41NearCutCells.order112_10
  · exact .near 68 0 6 C41NearCutCells.order112_11
  · exact .near 16 0 7 C41NearCutCells.order112_12
  · exact .near 29 0 6 C41NearCutCells.order112_13
  · exact .near 43 0 6 C41NearCutCells.order112_14
  · exact .near 90 2 6 C41NearCutCells.order113_15
  · exact .near 5 0 6 C41NearCutCells.order113_16
  · exact .near 64 0 6 C41NearCutCells.order113_17
  · exact .near 77 4 6 C41NearCutCells.order113_18
  · exact .near 13 0 7 C41NearCutCells.order113_19
  · exact .near 40 0 6 C41NearCutCells.order113_20
  · exact .near 65 5 6 C41NearCutCells.order113_21
  · exact .near 84 1 6 C41NearCutCells.order116_22
  · exact .near 2 0 6 C41NearCutCells.order116_23
  · exact .near 59 0 6 C41NearCutCells.order116_24
  · exact .near 71 4 6 C41NearCutCells.order116_25
  · exact .near 71 0 6 C41NearCutCells.order117_26
  · exact .near 19 0 7 C41NearCutCells.order117_27
  · exact .near 16 0 7 C41NearCutCells.order118_28
  · exact .near 36 0 7 C41NearCutCells.order118_29
  · exact .near 84 5 6 C41NearCutCells.order121_30
  · exact .near 4 0 7 C41NearCutCells.order121_31
  · exact .near 71 7 6 C41NearCutCells.order121_32
  · exact .near 84 0 6 C41NearCutCells.order122_33
  · exact .near 1 0 7 C41NearCutCells.order122_34
  · exact .near 71 3 6 C41NearCutCells.order122_35
  · exact .near 21 0 7 C41NearCutCells.order122_36
  · exact .near 77 0 6 C41NearCutCells.order125_37
  · exact .near 5 0 7 C41NearCutCells.order126_38
  · exact .near 1 0 7 C41NearCutCells.order127_39
  · exact .near 21 0 8 C41NearCutCells.order127_40
  · exact .near 5 0 7 C41NearCutCells.order131_41
  · exact .near 3 0 8 C41NearCutCells.order136_42
  · exact .pack 4 C41PackedCells.order98_1
  · exact .pack 5 C41PackedCells.order101_2
  · exact .pack 5 C41PackedCells.order112_3
  · exact .pack 5 C41PackedCells.order113_4
  · exact .pack 4 C41PackedCells.order113_5
  · exact .pack 5 C41PackedCells.order113_6
  · exact .pack 5 C41PackedCells.order113_7
  · exact .pack 5 C41PackedCells.order117_8
  · exact .pack 5 C41PackedCells.order118_9
  · exact .pack 5 C41PackedCells.order118_10
  · exact .pack 5 C41PackedCells.order118_11
  · exact .pack 5 C41PackedCells.order118_12
  · exact .pack 5 C41PackedCells.order122_13
  exact .pack 6 C41PackedCells.order127_14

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

def Local (a t d h : Nat) : Prop := C46ClosureNumbers.Numeric 41 (a-t) (41-(a-t)) t d h

def Crossing (f : Nat → Nat) (s d t a b h : Nat) : Prop :=
  C41CrossingPaid.Crossing (a-t) (40-(a-t)) t d h ∧
    pairs a+f (b-t)+(b-t)*(t-(40-(a-t))+1)≤f s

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
  C51HamiltonPaidDispatch.Paid 41 f s d t a b ∨ Side f s d t a b ∨ Side f s d t b a

def sideCheck (f : Nat → Nat) (s d t a b : Nat) : Bool :=
  let h := f b+pairs a-pairs t-(f s+1)
  decide (f b+pairs a-pairs t-(h+1)≤f s) &&
    (check (a-t) t (b-t) d h || (decide (Local a t d h) || decide (Crossing f s d t a b h)))

def reflects (f : Nat → Nat) (s d t a b : Nat) : Bool :=
  C51HamiltonPaidDispatch.reflects 41 f s d t a b || (sideCheck f s d t a b || sideCheck f s d t b a)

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
end Erdos556External.C41BridgeNumbers
