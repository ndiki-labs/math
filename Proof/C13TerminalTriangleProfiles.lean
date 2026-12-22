module
import all C13Order47TriangleFifteenProfiles

/-! Christian Hissibini, private. Couple the two marked-return
budgets on the twenty-eight exterior vertices at orders 48 and 49. -/
namespace Erdos556External.C13TerminalTriangleProfiles

open C13Order45MarkedSlotFee (count)
set_option autoImplicit false
set_option maxRecDepth 32768
set_option maxHeartbeats 0

def len (mode : Fin 2) : Nat := 16+mode.val
def floor (mode : Fin 2) : Nat := 391+mode.val
def ceiling (mode : Fin 2) : Nat := 48+2*mode.val
def index (mode : Fin 2) : Fin 12 := ⟨5+mode.val,by omega⟩

def address (mode : Fin 2) (c : Nat) : Nat × Nat := (c/8,len mode-c%8)
def anchors (mode : Fin 2) (C : Option (Nat × Nat)) : Nat := C13ShortReturnAnchorBudget.charge 3 9 (len mode) C
def chords (mode : Fin 2) (c : Nat) : Nat :=
  min (C13SmallCliqueTightChords.cap 0 (index mode)) (C13Order45MaxChord.candidates 9 (len mode) c).length
def base (mode : Fin 2) (C : Option (Nat × Nat)) : Nat := 2+min 4 (count 9 (len mode) 0 C)
def reached (mode : Fin 2) (q : Nat) (C : Option (Nat × Nat)) : Nat :=
  min (base mode C) (2+count 9 (len mode) q C)

private abbrev Tariff := Nat × Nat × Nat × Nat
private def budgets (mode : Fin 2) : List Tariff :=
  [(37+2*mode.val,6,6,6),(39+2*mode.val,6,6,5),(42+2*mode.val,6,6,4),
    (44+2*mode.val,6,4,2),(48+2*mode.val,6,2,2)]

def Fits (mode : Fin 2) (g a b c : Nat) : Prop :=
  ∃ R∈budgets mode,g≤R.1 ∧ a≤R.2.1 ∧ b≤R.2.2.1 ∧ c≤R.2.2.2

instance (mode : Fin 2) (g a b c : Nat) : Decidable (Fits mode g a b c) := by
  unfold Fits
  infer_instance

theorem straight (mode : Fin 2) : Fits mode (3+len mode+anchors mode none)
    (base mode none) (reached mode 4 none) (reached mode 5 none) := by
  fin_cases mode <;> decide +kernel

theorem withChord (mode : Fin 2) (c : Fin 64) (room : C13Order45MaxChord.skip c.val≤7) :
    Fits mode (3+len mode+chords mode c.val+anchors mode (some (address mode c.val)))
      (base mode (some (address mode c.val)))
      (reached mode 4 (some (address mode c.val))) (reached mode 5 (some (address mode c.val))) := by
  revert room
  fin_cases mode <;> fin_cases c <;> decide +kernel

theorem fee_le {mode : Fin 2} {g a b c : Nat} (fits : Fits mode g a b c) : g≤ceiling mode := by
  obtain ⟨R,here,fee,_,_,_⟩ := fits
  exact fee.trans ((by decide : ∀ mode : Fin 2,∀ R∈budgets mode,R.1≤ceiling mode) mode R here)

open C13Order47TriangleFifteenProfiles (mark edgeCap score)

private def row (mode : Fin 2) (m : Nat) : Bool :=
  (List.range (m+1)).all fun h => if h=1 then true else
    (List.range (m+1)).all fun j => if j=1 then true else
      (List.range (29-m)).all fun u =>
        (budgets mode).all fun R => decide (score R.1 R.2.1 R.2.2.1 R.2.2.2 m h j u<floor mode)

private theorem verified (mode : Fin 2) (m : Fin 29) : row mode m.val=true := by
  fin_cases mode <;> fin_cases m <;> simp only [row,score,edgeCap,mark,SimpleGraph.turanNumber_eq] <;> decide +kernel

theorem strict {mode : Fin 2} {g a b c : Nat} (fits : Fits mode g a b c) (m h j u : Nat) (mFit : m≤28)
    (hFit : h≤m) (jFit : j≤m) (uFit : u≤28-m) (hNe : h≠1) (jNe : j≠1) :
    score g a b c m h j u<floor mode := by
  obtain ⟨R,here,gg,aa,bb,cc⟩ := fits
  have byM : row mode m=true := verified mode ⟨m,by omega⟩
  have byH := List.all_eq_true.mp byM h (List.mem_range.mpr (by omega : h<m+1))
  rw [ite_eq_right hNe] at byH
  have byJ := List.all_eq_true.mp byH j (List.mem_range.mpr (by omega : j<m+1))
  rw [ite_eq_right jNe] at byJ
  have byU := List.all_eq_true.mp byJ u (List.mem_range.mpr (by omega : u<29-m))
  have root : score R.1 R.2.1 R.2.2.1 R.2.2.2 m h j u<floor mode :=
    of_decide_eq_true (List.all_eq_true.mp byU R here)
  have left := Nat.add_le_add (Nat.mul_le_mul_right (m-h) aa) (Nat.mul_le_mul_right h bb)
  have right := Nat.add_le_add (Nat.mul_le_mul_right (m-j) aa) (Nat.mul_le_mul_right j cc)
  have both := min_le_min left right
  simp only [score] at root ⊢
  omega

#print axioms withChord
#print axioms strict
end Erdos556External.C13TerminalTriangleProfiles
