module
import all C13Order47ShortWholeBudget

/-! Christian Hissibini, private. Check the two maximal tariffs of
a twelve-edge return to a four-clique at order 47. -/
namespace Erdos556External.C13Order47FourTwelveProfiles

open C13Order45MarkedSlotFee (count)
open C13Order47ShortWholeBudget (score edgeCap)
set_option autoImplicit false
set_option maxRecDepth 32768
set_option maxHeartbeats 0

def address (c : Nat) : Nat × Nat := (c/8,12-c%8)
def anchors (C : Option (Nat × Nat)) : Nat := C13ShortReturnAnchorBudget.charge 4 8 12 C
def chords (c : Nat) : Nat := min 11 (C13Order45MaxChord.candidates 8 12 c).length
def base (C : Option (Nat × Nat)) : Nat := min 5 (3+min 4 (count 8 12 0 C))
def reached (C : Option (Nat × Nat)) : Nat := min (base C) (3+count 8 12 3 C)

def Fits (p a b : Nat) : Prop :=
  (p≤46 ∧ a≤5 ∧ b≤3) ∨ (p≤39 ∧ a≤5 ∧ b≤5)

instance (p a b : Nat) : Decidable (Fits p a b) := by
  unfold Fits
  infer_instance

theorem straight : Fits (18+anchors none) (base none) (reached none) := by decide +kernel

theorem withChord (c : Fin 64) (room : C13Order45MaxChord.skip c.val≤6) :
    Fits (18+chords c.val+anchors (some (address c.val)))
      (base (some (address c.val))) (reached (some (address c.val))) := by
  revert room
  fin_cases c <;> decide +kernel

theorem fee_le {p a b : Nat} (fits : Fits p a b) : p≤46 := by
  unfold Fits at fits
  omega

private def row (m : Nat) : Bool :=
  (List.range (m+1)).all (fun h => if h=1 then true else
    (List.range (31-m)).all fun u => decide
      (score 1 30 3 211 4 5 46 5 3 m h u<389 ∧ score 1 30 3 211 4 5 39 5 5 m h u<389))

private theorem verified (m : Fin 31) : row m.val=true := by
  fin_cases m <;> simp only [row,score,edgeCap,SimpleGraph.turanNumber_eq] <;> decide +kernel

theorem strict {p a b : Nat} (fits : Fits p a b)
    (m h u : Nat) (mFit : m≤30) (hFit : h≤m) (uFit : u≤30-m)
    (ne : h≠1) : score 1 30 3 211 4 5 p a b m h u<389 := by
  have byM : row m=true := verified ⟨m,by omega⟩
  have byH := List.all_eq_true.mp byM h (List.mem_range.mpr (by omega : h<m+1))
  rw [ite_eq_right ne] at byH
  have byU := List.all_eq_true.mp byH u (List.mem_range.mpr (by omega : u<31-m))
  have check := of_decide_eq_true byU
  have mono {p' a' b' : Nat} (pp : p≤p') (aa : a≤a') (bb : b≤b') :
      score 1 30 3 211 4 5 p a b m h u≤score 1 30 3 211 4 5 p' a' b' m h u := by
    have left := Nat.mul_le_mul_right (m-h) aa
    have right := Nat.mul_le_mul_right h bb
    simp only [score]
    omega
  rcases fits with ⟨pp,aa,bb⟩|⟨pp,aa,bb⟩
  · exact (mono pp aa bb).trans_lt check.1
  exact (mono pp aa bb).trans_lt check.2

#print axioms withChord
#print axioms strict
end Erdos556External.C13Order47FourTwelveProfiles
