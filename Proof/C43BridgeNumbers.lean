module
import all C43AdaptiveCut
import all C43FarCutCells
import all C43NearCutCells
import all C51HamiltonPaidDispatch
import all C43LocalPaid
import all C43CrossingPaid

namespace Erdos556External.C43BridgeNumbers
open Even47Numerics
set_option autoImplicit false

inductive Witness (a t b d h : Nat) : Prop where
  | adaptive (lower k : Nat) : C43AdaptiveCut.Ready a t b d h lower k → Witness a t b d h
  | far (lower k : Nat) : C43FarCut.Ready a t b d h lower k → Witness a t b d h
  | near (j c contacts : Nat) : C43NearCut.Ready a t b d h j c contacts → Witness a t b d h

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
    a+C43AdaptiveCut.reach k≤40 ∧ 40-a-lower+2≤t) &&
  leftCheck a (d-t) h &&
  (List.range (40-a-lower)).all fun j => decide (2*(h/(t-2-(40-a-lower)+j+1))+j<a-1)

private theorem adaptive_sound {a t b d h lower k : Nat}
    (ok : adaptiveCheck a t b d h lower k=true) : Witness a t b d h := by
  obtain ⟨firstParts,ranks⟩ := Bool.and_eq_true_iff.mp ok
  obtain ⟨numbers,left⟩ := Bool.and_eq_true_iff.mp firstParts
  obtain ⟨few,asize,bsize,degree,mode,more,short,roomA,roomT⟩ :
      4<t ∧ 3≤a ∧ b<6*(d-t) ∧ 2≤d-t ∧ (lower=1 ∨ (lower=2 ∧ h+2≤a ∧ k=6)) ∧ 4≤k ∧
        b<k*((d-t)+1) ∧ a+C43AdaptiveCut.reach k≤40 ∧ 40-a-lower+2≤t := of_decide_eq_true numbers
  refine .adaptive lower k ⟨few,asize,bsize,degree,mode,more,short,roomA,roomT,left_sound left,?_⟩
  intro i hi
  exact of_decide_eq_true (List.all_eq_true.mp ranks i (List.mem_range.mpr hi))

private def exceptional (a t b d h : Nat) : Prop :=
  (a,t,b,d,h) ∈ [(21,18,65,30,8),
    (25,17,66,31,25),
    (26,18,65,31,63),
    (27,18,64,31,66),
    (27,18,65,31,77),
    (23,19,69,31,27),
    (31,17,41,29,111),
    (30,18,62,31,95),
    (30,18,63,31,104),
    (27,19,65,31,75),
    (30,17,66,32,93),
    (28,19,68,32,95),
    (30,18,68,32,99),
    (27,19,70,32,74),
    (28,19,69,32,92),
    (21,20,75,32,8),
    (22,20,74,32,21),
    (29,19,71,33,99),
    (22,20,78,33,5),
    (27,20,73,33,85),
    (22,20,79,33,1),
    (27,20,74,33,81),
    (21,21,79,33,9),
    (23,21,77,33,38),
    (24,21,76,33,54),
    (25,21,75,33,71),
    (29,20,75,34,105),
    (29,20,76,34,100),
    (27,21,77,34,88),
    (21,22,83,34,11),
    (27,22,81,35,89)]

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
    ⟨rfl,rfl,rfl,rfl,rfl⟩
  · exact .far 3 6 C43FarCutCells.order104_1
  · exact .far 2 5 C43FarCutCells.order108_2
  · exact .far 2 5 C43FarCutCells.order109_3
  · exact .far 2 5 C43FarCutCells.order109_4
  · exact .far 2 5 C43FarCutCells.order110_5
  · exact .far 2 6 C43FarCutCells.order111_6
  · exact .near 107 3 6 C43NearCutCells.order89_1
  · exact .near 95 0 6 C43NearCutCells.order110_2
  · exact .near 103 0 6 C43NearCutCells.order111_3
  · exact .near 75 0 6 C43NearCutCells.order111_4
  · exact .near 93 0 6 C43NearCutCells.order113_5
  · exact .near 90 4 6 C43NearCutCells.order115_6
  · exact .near 99 0 6 C43NearCutCells.order116_7
  · exact .near 74 0 6 C43NearCutCells.order116_8
  · exact .near 90 1 6 C43NearCutCells.order116_9
  · exact .near 8 0 6 C43NearCutCells.order116_10
  · exact .near 21 0 6 C43NearCutCells.order116_11
  · exact .near 97 1 6 C43NearCutCells.order119_12
  · exact .near 5 0 6 C43NearCutCells.order120_13
  · exact .near 84 0 6 C43NearCutCells.order120_14
  · exact .near 1 0 6 C43NearCutCells.order121_15
  · exact .near 81 0 6 C43NearCutCells.order121_16
  · exact .near 9 0 7 C43NearCutCells.order121_17
  · exact .near 38 0 6 C43NearCutCells.order121_18
  · exact .near 54 0 6 C43NearCutCells.order121_19
  · exact .near 71 0 6 C43NearCutCells.order121_20
  · exact .near 97 7 6 C43NearCutCells.order124_21
  · exact .near 97 2 6 C43NearCutCells.order125_22
  · exact .near 84 3 6 C43NearCutCells.order125_23
  · exact .near 11 0 7 C43NearCutCells.order126_24
  exact .near 84 4 6 C43NearCutCells.order130_25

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

def Local (a t d h : Nat) : Prop := C46ClosureNumbers.Numeric 43 (a-t) (43-(a-t)) t d h

def Crossing (f : Nat → Nat) (s d t a b h : Nat) : Prop :=
  C43CrossingPaid.Crossing (a-t) (42-(a-t)) t d h ∧
    pairs a+f (b-t)+(b-t)*(t-(42-(a-t))+1)≤f s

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
  C51HamiltonPaidDispatch.Paid 43 f s d t a b ∨ Side f s d t a b ∨ Side f s d t b a

def sideCheck (f : Nat → Nat) (s d t a b : Nat) : Bool :=
  let h := f b+pairs a-pairs t-(f s+1)
  decide (f b+pairs a-pairs t-(h+1)≤f s) &&
    (check (a-t) t (b-t) d h || (decide (Local a t d h) || decide (Crossing f s d t a b h)))

def reflects (f : Nat → Nat) (s d t a b : Nat) : Bool :=
  C51HamiltonPaidDispatch.reflects 43 f s d t a b || (sideCheck f s d t a b || sideCheck f s d t b a)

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
end Erdos556External.C43BridgeNumbers
