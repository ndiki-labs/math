module
import all Erdos556External.Even47DetourMargins
import all Erdos556External.FiniteBooleanRows

/-! Christian Hissibini, private. The detour check is monotone in
the cycle half-length once the two path lengths are fixed. Checking
the smallest applicable half-length covers the whole finite band. -/
namespace Erdos556External.Even47DetourCertificate

open Even47DetourMargins
set_option autoImplicit false
set_option maxRecDepth 8192

private def criticalIndex (p : Nat) : Nat := max 47 ((p+4)/2)

private def criticalRow (i : Nat) : Bool :=
  let p := 48+i
  (List.range (upper p-8)).all fun j=>row (criticalIndex p) p (7+j)

private theorem sufficient_mono {small large p q a : Nat} (ordered : small≤large)
    (present : sufficient small p q a=true) : sufficient large p q a=true := by
  unfold sufficient at present ⊢
  obtain ⟨one,two⟩ := of_decide_eq_true present
  have step := Nat.mul_le_mul_left (a-4) ordered
  exact decide_eq_true ⟨one,by omega⟩

private theorem row_mono {small large p q : Nat} (ordered : small≤large)
    (present : row small p q=true) : row large p q=true := by
  unfold row at present ⊢
  rcases Bool.or_eq_true_iff.mp present with four | later
  · exact Bool.or_eq_true_iff.mpr (Or.inl (sufficient_mono ordered four))
  rcases Bool.or_eq_true_iff.mp later with five | six
  · exact Bool.or_eq_true_iff.mpr (Or.inr (Bool.or_eq_true_iff.mpr (Or.inl (sufficient_mono ordered five))))
  exact Bool.or_eq_true_iff.mpr (Or.inr (Bool.or_eq_true_iff.mpr (Or.inr (sufficient_mono ordered six))))

private theorem block_0 : FiniteBooleanRows.slice 180 12 criticalRow 0=true := by decide +kernel
private theorem block_1 : FiniteBooleanRows.slice 180 12 criticalRow 1=true := by decide +kernel
private theorem block_2 : FiniteBooleanRows.slice 180 12 criticalRow 2=true := by decide +kernel
private theorem block_3 : FiniteBooleanRows.slice 180 12 criticalRow 3=true := by decide +kernel
private theorem block_4 : FiniteBooleanRows.slice 180 12 criticalRow 4=true := by decide +kernel
private theorem block_5 : FiniteBooleanRows.slice 180 12 criticalRow 5=true := by decide +kernel
private theorem block_6 : FiniteBooleanRows.slice 180 12 criticalRow 6=true := by decide +kernel
private theorem block_7 : FiniteBooleanRows.slice 180 12 criticalRow 7=true := by decide +kernel
private theorem block_8 : FiniteBooleanRows.slice 180 12 criticalRow 8=true := by decide +kernel
private theorem block_9 : FiniteBooleanRows.slice 180 12 criticalRow 9=true := by decide +kernel
private theorem block_10 : FiniteBooleanRows.slice 180 12 criticalRow 10=true := by decide +kernel
private theorem block_11 : FiniteBooleanRows.slice 180 12 criticalRow 11=true := by decide +kernel
private theorem block_12 : FiniteBooleanRows.slice 180 12 criticalRow 12=true := by decide +kernel
private theorem block_13 : FiniteBooleanRows.slice 180 12 criticalRow 13=true := by decide +kernel
private theorem block_14 : FiniteBooleanRows.slice 180 12 criticalRow 14=true := by decide +kernel

theorem all_checked {k : Nat} (lower : 47≤k) (ceiling : k≤115) : verify k=true := by
  have covered : (List.range 180).all criticalRow=true := by
    apply FiniteBooleanRows.of_slices (width := 12) (by decide)
    intro i within
    change i<15 at within
    have bucket : i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 ∨ i=5 ∨ i=6 ∨ i=7 ∨ i=8 ∨ i=9 ∨
        i=10 ∨ i=11 ∨ i=12 ∨ i=13 ∨ i=14 := by omega
    rcases bucket with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
        rfl | rfl | rfl | rfl | rfl
    · exact block_0
    · exact block_1
    · exact block_2
    · exact block_3
    · exact block_4
    · exact block_5
    · exact block_6
    · exact block_7
    · exact block_8
    · exact block_9
    · exact block_10
    · exact block_11
    · exact block_12
    · exact block_13
    · exact block_14
  apply List.all_eq_true.mpr
  intro i within
  have allowed : i<2*k-2-48 := List.mem_range.mp within
  have checked := List.all_eq_true.mp covered i (List.mem_range.mpr (by omega : i<180))
  have rule : criticalIndex (48+i)≤k := by unfold criticalIndex;omega
  apply List.all_eq_true.mpr
  intro j existsJ
  unfold criticalRow at checked
  exact row_mono rule (List.all_eq_true.mp checked j existsJ)

#print axioms all_checked

end Erdos556External.Even47DetourCertificate
