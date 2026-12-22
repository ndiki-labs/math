module
import all C13ShortReturnAnchorBudget
import all C13Order45TuranReturn

/-! Christian Hissibini, private. Verify the marked-return budgets
at exterior order 28 with a four-clique and an ear of length fourteen. -/
namespace Erdos556External.C13Order47FourFourteenProfiles

open C13Order45MarkedSlotFee (count)
set_option autoImplicit false
set_option maxRecDepth 32768
set_option maxHeartbeats 0

def address (c : Nat) : Nat × Nat := (c/8,14-c%8)
def anchors (C : Option (Nat × Nat)) : Nat := C13ShortReturnAnchorBudget.charge 4 8 14 C
def chords (c : Nat) : Nat := min 11 (C13Order45MaxChord.candidates 8 14 c).length
def base (C : Option (Nat × Nat)) : Nat := 3+min 4 (count 8 14 0 C)
def reached (C : Option (Nat × Nat)) : Nat := min (base C) (3+count 8 14 6 C)

def Fits (g a b : Nat) : Prop := (g≤37 ∧ a≤7 ∧ b≤5) ∨ (g≤46 ∧ a≤7 ∧ b≤3)
instance (g a b : Nat) : Decidable (Fits g a b) := by unfold Fits;infer_instance

theorem straight : Fits (20+anchors none) (base none) (reached none) := by decide +kernel

theorem withChord (c : Fin 64) (room : C13Order45MaxChord.skip c.val≤6) :
    Fits (20+chords c.val+anchors (some (address c.val)))
      (base (some (address c.val))) (reached (some (address c.val))) := by
  revert room
  fin_cases c <;> decide +kernel

theorem fee_le {g a b : Nat} (fits : Fits g a b) : g≤46 := by
  unfold Fits at fits
  omega

def edgeCap (m h v : Nat) : Nat :=
  let l := 28-m
  let z := 28-v
  let em := min (7*m/2) (min (SimpleGraph.turanNumber m 4)
    (5*(m-h)/2+h*(m-h)+h*(h-1)/2))
  let cut := min (m*l) (max 75 (72+l))
  let whole := C13SmallCliqueExteriorCaps.cap z+3*v/2+v+2*z
  min (min 183 whole) (em+SimpleGraph.turanNumber l 4+cut)

def score (g a b m h v : Nat) : Nat :=
  g+edgeCap m h v+min (a*(m-h)+b*h+5*(28-m)) (6*m+4*(28-m)+v)

private def row (m : Nat) : Bool :=
  (List.range (m+1)).all fun h => if h=1 then true else
    (List.range 29).all fun v => decide (score 37 7 5 m h v<389 ∧ score 46 7 3 m h v<389)

private theorem checked (m : Fin 29) : row m.val=true := by
  fin_cases m <;> simp only [row,score,edgeCap,SimpleGraph.turanNumber_eq] <;> decide +kernel

theorem strict {g a b : Nat} (fits : Fits g a b) (m h v : Nat)
    (mFit : m≤28) (hFit : h≤m) (vFit : v≤28) (ne : h≠1) : score g a b m h v<389 := by
  have byM : row m=true := checked ⟨m,by omega⟩
  have byH := List.all_eq_true.mp byM h (List.mem_range.mpr (by omega : h<m+1))
  rw [ite_eq_right ne] at byH
  have keys := of_decide_eq_true (List.all_eq_true.mp byH v (List.mem_range.mpr (by omega : v<29)))
  have mono {g' a' b' : Nat} (gg : g≤g') (aa : a≤a') (bb : b≤b') :
      score g a b m h v≤score g' a' b' m h v := by
    have left := Nat.mul_le_mul_right (m-h) aa
    have right := Nat.mul_le_mul_right h bb
    have sum := Nat.add_le_add_right (Nat.add_le_add left right) (5*(28-m))
    have bound := min_le_min sum (le_refl (6*m+4*(28-m)+v))
    simp only [score]
    omega
  rcases fits with ⟨gg,aa,bb⟩|⟨gg,aa,bb⟩
  · exact (mono gg aa bb).trans_lt keys.1
  exact (mono gg aa bb).trans_lt keys.2

#print axioms withChord
#print axioms strict
end Erdos556External.C13Order47FourFourteenProfiles
