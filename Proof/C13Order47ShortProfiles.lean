module
import all C13Order47ShortBudget

/-! Christian Hissibini, private. The two remaining order-47 short
returns of width 29 share a single checked profile calculation. -/
namespace Erdos556External.C13Order47ShortProfiles

open C13SmallCliqueMarkedBlocks (clique threshold)
open C13Order45MarkedSlotFee (count)
open C13Order47ShortBudget (score edgeCap)
set_option autoImplicit false
set_option maxRecDepth 32768
set_option maxHeartbeats 0

def tag (s : Fin 2) : Fin 3 := if s=0 then 2 else 1
def len (s : Fin 2) : Nat := if s=0 then 12 else 13
def q (s : Fin 2) : Nat := if s=0 then 6 else 3
def maxCore (s : Fin 2) : Nat := if s=0 then 44 else 46
def address (s : Fin 2) (c : Nat) : Nat × Nat := (c/8,len s-c%8)
def anchors (s : Fin 2) (C : Option (Nat × Nat)) : Nat :=
  C13ShortReturnAnchorBudget.charge (clique (tag s)) (threshold (tag s)) (len s) C
def chords (s : Fin 2) (c : Nat) : Nat :=
  min (C13SmallCliqueTightChords.cap (tag s) ⟨len s-11,(by decide : ∀ s : Fin 2,len s-11<12) s⟩)
    (C13Order45MaxChord.candidates (threshold (tag s)) (len s) c).length
def core (s : Fin 2) (i j : Nat) : Nat :=
  (RamseyC9.edgePairs (clique (tag s))).length+len s+i+j
def base (s : Fin 2) (C : Option (Nat × Nat)) : Nat :=
  min 6 (clique (tag s)-1+min 4 (count (threshold (tag s)) (len s) 0 C))
def reached (s : Fin 2) (C : Option (Nat × Nat)) : Nat :=
  min (base s C) (clique (tag s)-1+count (threshold (tag s)) (len s) (q s) C)

def entries (s : Fin 2) : List (Nat × Nat × Nat) :=
  if s=0 then [(44,6,4)] else [(44,6,3),(46,4,3),(39,6,6),(41,6,5)]

def Fits (s : Fin 2) (core base reached : Nat) : Prop :=
  ∃ R∈entries s,core≤R.1 ∧ base≤R.2.1 ∧ reached≤R.2.2

instance (s : Fin 2) (p a b : Nat) : Decidable (Fits s p a b) := by
  unfold Fits
  infer_instance

theorem straight (s : Fin 2) : Fits s (core s 0 (anchors s none)) (base s none) (reached s none) := by
  fin_cases s <;> decide +kernel

theorem withChord (s : Fin 2) (c : Fin 64)
    (room : C13Order45MaxChord.skip c.val≤threshold (tag s)-2) :
    Fits s (core s (chords s c.val) (anchors s (some (address s c.val))))
      (base s (some (address s c.val))) (reached s (some (address s c.val))) := by
  revert room
  fin_cases s <;> fin_cases c <;> decide +kernel

theorem fee_le (s : Fin 2) {p a b : Nat} (h : Fits s p a b) : p≤maxCore s := by
  obtain ⟨R,inList,paid,_,_⟩ := h
  have bound : ∀ s : Fin 2,∀ R∈entries s,R.1≤maxCore s := by decide +kernel
  exact paid.trans (bound s R inList)

private def row (s : Fin 2) (m : Nat) : Bool :=
  (List.range (m+1)).all (fun h => if h=1 then true else
    (List.range (30-m)).all fun u =>
      (entries s).all fun R => decide (score (tag s) 29 (q s) 197 0 5 R.1 R.2.1 R.2.2 m h u<389))

private theorem verified (s : Fin 2) (m : Fin 30) : row s m.val=true := by
  fin_cases s <;> fin_cases m <;>
    simp only [row,score,edgeCap,SimpleGraph.turanNumber_eq] <;> decide +kernel

theorem strict (s : Fin 2) {p a b : Nat} (fits : Fits s p a b)
    (m h u : Nat) (mFit : m≤29) (hFit : h≤m) (uFit : u≤29-m)
    (ne : h≠1) : score (tag s) 29 (q s) 197 0 5 p a b m h u<389 := by
  obtain ⟨R,inList,cp,ba,rb⟩ := fits
  have byM : row s m=true := verified s ⟨m,by omega⟩
  have byH := List.all_eq_true.mp byM h (List.mem_range.mpr (by omega : h<m+1))
  rw [ite_eq_right ne] at byH
  have byU := List.all_eq_true.mp byH u (List.mem_range.mpr (by omega : u<30-m))
  have check := of_decide_eq_true (List.all_eq_true.mp byU R inList)
  have left := Nat.mul_le_mul_right (m-h) ba
  have right := Nat.mul_le_mul_right h rb
  simp only [score] at check ⊢
  omega

#print axioms withChord
#print axioms strict
end Erdos556External.C13Order47ShortProfiles
