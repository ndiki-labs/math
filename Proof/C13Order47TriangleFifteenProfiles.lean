module
import all C13ShortReturnAnchorBudget
import all C13Order45TuranReturn

/-! Christian Hissibini, private. Couple the two marked-return
budgets on the same twenty-eight exterior vertices. -/
namespace Erdos556External.C13Order47TriangleFifteenProfiles

open C13Order45MarkedSlotFee (count)
set_option autoImplicit false
set_option maxRecDepth 32768
set_option maxHeartbeats 0

def address (c : Nat) : Nat × Nat := (c/8,15-c%8)
def anchors (C : Option (Nat × Nat)) : Nat := C13ShortReturnAnchorBudget.charge 3 9 15 C
def chords (c : Nat) : Nat := min 14 (C13Order45MaxChord.candidates 9 15 c).length
def base (C : Option (Nat × Nat)) : Nat := 2+min 4 (count 9 15 0 C)
def reached (q : Nat) (C : Option (Nat × Nat)) : Nat := min (base C) (2+count 9 15 q C)

private abbrev Tariff := Nat × Nat × Nat × Nat
private def budgets : List Tariff :=
  [(36,6,6,6),(37,6,6,5),(49,3,2,2),(40,6,6,4),(42,6,4,2),(48,6,2,2)]

def Fits (g a b c : Nat) : Prop :=
  ∃ R∈budgets,g≤R.1 ∧ a≤R.2.1 ∧ b≤R.2.2.1 ∧ c≤R.2.2.2

instance (g a b c : Nat) : Decidable (Fits g a b c) := by unfold Fits;infer_instance

theorem straight : Fits (18+anchors none) (base none) (reached 4 none) (reached 5 none) := by
  decide +kernel

theorem withChord (c : Fin 64) (room : C13Order45MaxChord.skip c.val≤7) :
    Fits (18+chords c.val+anchors (some (address c.val))) (base (some (address c.val)))
      (reached 4 (some (address c.val))) (reached 5 (some (address c.val))) := by
  revert room
  fin_cases c <;> decide +kernel

theorem fee_le {g a b c : Nat} (fits : Fits g a b c) : g≤49 := by
  obtain ⟨R,here,fee,_,_,_⟩ := fits
  exact fee.trans ((by decide : ∀ R∈budgets,R.1≤49) R here)

def mark (q m h : Nat) : Nat := (q-1)*(m-h)/2+h*(m-h)+h*(h-1)/2

def edgeCap (m h j u : Nat) : Nat :=
  let l := 28-m
  let r := l-u
  let z := 28-u
  let em := min (4*m) (min (SimpleGraph.turanNumber m 3) (min (mark 4 m h) (mark 5 m j)))
  let el := min (C13SmallCliqueExteriorCaps.cap l) (min (SimpleGraph.turanNumber l 3)
    (3*u/2+u*r+SimpleGraph.turanNumber r 3))
  let cut := min (m*l) (max 96 (92+l))
  let paidCut := if h=0 then min cut (m+2*l) else cut
  let whole := C13SmallCliqueExteriorCaps.cap z+3*u/2+u+2*z
  min (min 183 whole) (em+el+paidCut)

def score (g a b c m h j u : Nat) : Nat :=
  g+edgeCap m h j u+min (a*(m-h)+b*h) (a*(m-j)+c*j)+5*(28-m)+u

private def row (m : Nat) : Bool :=
  (List.range (m+1)).all fun h => if h=1 then true else
    (List.range (m+1)).all fun j => if j=1 then true else
      (List.range (29-m)).all fun u =>
        budgets.all fun R => decide (score R.1 R.2.1 R.2.2.1 R.2.2.2 m h j u<389)

private theorem verified (m : Fin 29) : row m.val=true := by
  fin_cases m <;> simp only [row,score,edgeCap,mark,SimpleGraph.turanNumber_eq] <;> decide +kernel

theorem strict {g a b c : Nat} (fits : Fits g a b c) (m h j u : Nat) (mFit : m≤28)
    (hFit : h≤m) (jFit : j≤m) (uFit : u≤28-m) (hNe : h≠1) (jNe : j≠1) :
    score g a b c m h j u<389 := by
  obtain ⟨R,here,gg,aa,bb,cc⟩ := fits
  have byM : row m=true := verified ⟨m,by omega⟩
  have byH := List.all_eq_true.mp byM h (List.mem_range.mpr (by omega : h<m+1))
  rw [ite_eq_right hNe] at byH
  have byJ := List.all_eq_true.mp byH j (List.mem_range.mpr (by omega : j<m+1))
  rw [ite_eq_right jNe] at byJ
  have byU := List.all_eq_true.mp byJ u (List.mem_range.mpr (by omega : u<29-m))
  have root : score R.1 R.2.1 R.2.2.1 R.2.2.2 m h j u<389 :=
    of_decide_eq_true (List.all_eq_true.mp byU R here)
  have left := Nat.add_le_add (Nat.mul_le_mul_right (m-h) aa) (Nat.mul_le_mul_right h bb)
  have right := Nat.add_le_add (Nat.mul_le_mul_right (m-j) aa) (Nat.mul_le_mul_right j cc)
  have both := min_le_min left right
  simp only [score] at root ⊢
  omega

#print axioms withChord
#print axioms strict
end Erdos556External.C13Order47TriangleFifteenProfiles
