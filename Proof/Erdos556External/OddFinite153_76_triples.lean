module
public meta import Lean.PrivateName
import all Erdos556External.Odd153RampHeadTriple
import all Erdos556External.FiniteBooleanRows

/-! Christian Hissibini, private. Reflected arithmetic used by the
actual C153 colouring theorem. -/
namespace Erdos556External.OddFinite153_76_triples

open FiniteBooleanRows 
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 0

macro "surfaceRow%" ident:ident : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `Erdos556External.Odd153RampHeadTriple ident.getId))

private def row (i : Nat) : Bool :=
  (surfaceRow% Erdos556External.Odd153RampHeadTriple.row) 76 (305+i/31) (i%31)

private theorem slice_0 : slice 93 8 row 0=true := by decide +kernel
private theorem slice_1 : slice 93 8 row 1=true := by decide +kernel
private theorem slice_2 : slice 93 8 row 2=true := by decide +kernel
private theorem slice_3 : slice 93 8 row 3=true := by decide +kernel
private theorem slice_4 : slice 93 8 row 4=true := by decide +kernel
private theorem slice_5 : slice 93 8 row 5=true := by decide +kernel
private theorem slice_6 : slice 93 8 row 6=true := by decide +kernel
private theorem slice_7 : slice 93 8 row 7=true := by decide +kernel
private theorem slice_8 : slice 93 8 row 8=true := by decide +kernel
private theorem slice_9 : slice 93 8 row 9=true := by decide +kernel
private theorem slice_10 : slice 93 8 row 10=true := by decide +kernel
private theorem slice_11 : slice 93 8 row 11=true := by decide +kernel

private theorem all_rows : (List.range 93).all row=true := by
  apply of_slices (width:=8) (by decide)
  intro i bound
  change i<12 at bound
  have cases : i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 ∨ i=5 ∨ i=6 ∨ i=7 ∨ i=8 ∨ i=9 ∨ i=10 ∨ i=11 := by omega
  rcases cases with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact slice_0
  · exact slice_1
  · exact slice_2
  · exact slice_3
  · exact slice_4
  · exact slice_5
  · exact slice_6
  · exact slice_7
  · exact slice_8
  · exact slice_9
  · exact slice_10
  · exact slice_11

theorem triples_76 : Odd153RampHeadTriple.verify 76=true := by
  apply List.all_eq_true.mpr
  intro i hi
  apply List.all_eq_true.mpr
  intro t ht
  have first := List.mem_range.mp hi
  have second := List.mem_range.mp ht
  have check := List.all_eq_true.mp all_rows (31*i+t) (List.mem_range.mpr (by omega))
  unfold row at check
  rw [show (31*i+t)/31=i by omega,show (31*i+t)%31=t by omega] at check
  exact check

#print axioms triples_76
end Erdos556External.OddFinite153_76_triples
