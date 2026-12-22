module
import all C13ShortReturnAnchorBudget
import all C13Order45TuranReturn

/-! Christian Hissibini, private. Verify the marked-return budgets
at exterior order 27 with a four-clique and an ear of length fifteen. -/
namespace Erdos556External.C13Order47FourFifteenProfiles

open C13Order45MarkedSlotFee (count)
set_option autoImplicit false
set_option maxRecDepth 32768
set_option maxHeartbeats 0

def address (c : Nat) : Nat × Nat := (c/8,15-c%8)
def anchors (C : Option (Nat × Nat)) : Nat := C13ShortReturnAnchorBudget.charge 4 8 15 C
def chords (c : Nat) : Nat := min 10 (C13Order45MaxChord.candidates 8 15 c).length
def base (C : Option (Nat × Nat)) : Nat := 3+min 4 (count 8 15 0 C)
def reached (C : Option (Nat × Nat)) : Nat := min (base C) (3+count 8 15 4 C)

def Fits (g a b : Nat) : Prop := (g≤38 ∧ a≤7 ∧ b≤7) ∨ (g≤40 ∧ a≤7 ∧ b≤6) ∨
  (g≤43 ∧ a≤7 ∧ b≤5) ∨ (g≤47 ∧ a≤7 ∧ b≤3)

instance (g a b : Nat) : Decidable (Fits g a b) := by unfold Fits;infer_instance

theorem straight : Fits (21+anchors none) (base none) (reached none) := by decide +kernel

theorem withChord (c : Fin 64) (room : C13Order45MaxChord.skip c.val≤6) :
    Fits (21+chords c.val+anchors (some (address c.val)))
      (base (some (address c.val))) (reached (some (address c.val))) := by
  revert room
  fin_cases c <;> decide +kernel

theorem fee_le {g a b : Nat} (fits : Fits g a b) : g≤47 := by
  unfold Fits at fits
  omega

def edgeCap (m h : Nat) : Nat :=
  let l := 27-m
  let em := min (7*m/2) (min (SimpleGraph.turanNumber m 4)
    (3*(m-h)/2+h*(m-h)+h*(h-1)/2))
  let cut := min (m*l) (max 72 (69+l))
  let paidCut := if h=0 then min cut (m+2*l) else cut
  min 170 (em+SimpleGraph.turanNumber l 4+paidCut)

def score (g a b m h : Nat) : Nat := g+edgeCap m h+a*(m-h)+b*h+6*(27-m)

private theorem checked : ∀ (m h : Fin 28), h.val≤m.val→h.val≠1→
    score 38 7 7 m.val h.val<389 ∧ score 40 7 6 m.val h.val<389 ∧
    score 43 7 5 m.val h.val<389 ∧ score 47 7 3 m.val h.val<389 := by
  simp only [score,edgeCap,SimpleGraph.turanNumber_eq]
  decide +kernel

theorem strict {g a b : Nat} (fits : Fits g a b) (m h : Nat)
    (mFit : m≤27) (hFit : h≤m) (ne : h≠1) : score g a b m h<389 := by
  have keys := checked ⟨m,by omega⟩ ⟨h,by omega⟩ hFit ne
  have mono {g' a' b' : Nat} (gg : g≤g') (aa : a≤a') (bb : b≤b') :
      score g a b m h≤score g' a' b' m h := by
    have left := Nat.mul_le_mul_right (m-h) aa
    have right := Nat.mul_le_mul_right h bb
    simp only [score]
    omega
  rcases fits with ⟨gg,aa,bb⟩|⟨gg,aa,bb⟩|⟨gg,aa,bb⟩|⟨gg,aa,bb⟩
  · exact (mono gg aa bb).trans_lt keys.1
  · exact (mono gg aa bb).trans_lt keys.2.1
  · exact (mono gg aa bb).trans_lt keys.2.2.1
  exact (mono gg aa bb).trans_lt keys.2.2.2

#print axioms withChord
#print axioms strict
end Erdos556External.C13Order47FourFifteenProfiles
