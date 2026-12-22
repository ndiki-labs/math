module
public meta import Lean.PrivateName
import all Erdos556External.Even47DetourCertificate

/-! Christian Hissibini, private candidate. Below the original band,
only the first 42 standard-path rows can occur. Use the same reflection
and the existing monotonicity proof at their smallest valid indices. -/
namespace Erdos556External.Even41DetourCertificate

open Even47DetourMargins
set_option autoImplicit false
set_option maxRecDepth 8192

macro "detourMonotone%" : term => pure (Lean.mkIdent (Lean.mkPrivateNameCore
  `Erdos556External.Even47DetourCertificate `Erdos556External.Even47DetourCertificate.row_mono))

private def criticalIndex (p : Nat) : Nat := max 41 ((p+4)/2)

private def criticalRow (i : Nat) : Bool :=
  let p := 48+i
  (List.range (upper p-8)).all fun j => row (criticalIndex p) p (7+j)

private theorem block_0 : FiniteBooleanRows.slice 42 14 criticalRow 0=true := by decide +kernel
private theorem block_1 : FiniteBooleanRows.slice 42 14 criticalRow 1=true := by decide +kernel
private theorem block_2 : FiniteBooleanRows.slice 42 14 criticalRow 2=true := by decide +kernel

theorem all_checked {k : Nat} (lower : 41≤k) (ceiling : k≤46) : verify k=true := by
  have covered : (List.range 42).all criticalRow=true := by
    apply FiniteBooleanRows.of_slices (width := 14) (by decide)
    intro i within
    change i<3 at within
    have bucket : i=0 ∨ i=1 ∨ i=2 := by omega
    rcases bucket with rfl | rfl | rfl
    · exact block_0
    · exact block_1
    · exact block_2
  apply List.all_eq_true.mpr
  intro i within
  have limit : i<2*k-2-48 := List.mem_range.mp within
  have checked := List.all_eq_true.mp covered i (List.mem_range.mpr (by omega : i<42))
  have rule : criticalIndex (48+i)≤k := by unfold criticalIndex; omega
  apply List.all_eq_true.mpr
  intro j within
  unfold criticalRow at checked
  exact detourMonotone% rule (List.all_eq_true.mp checked j within)

#print axioms all_checked

end Erdos556External.Even41DetourCertificate
