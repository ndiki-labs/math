module
public meta import Lean.PrivateName
import all Erdos556External.Odd153RampLateAdvance
import all Erdos556External.FiniteBooleanRows

/-! Christian Hissibini, private. Reflected arithmetic used by the
actual C153 colouring theorem. -/
namespace Erdos556External.OddFinite153_76_detours

open FiniteBooleanRows 
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 0

macro "lateCell%" ident:ident : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `Erdos556External.Odd153RampLateAdvance ident.getId))

private def row3 (i : Nat) : Bool :=
  (List.range (OddRamp83ExteriorRoutes.width (17+i) 3-8)).all
    fun j=>(lateCell% Erdos556External.Odd153RampLateAdvance.detourOK) 76 3 (17+i) (7+j)

private theorem slice3_0 : slice 134 16 row3 0=true := by decide +kernel
private theorem slice3_1 : slice 134 16 row3 1=true := by decide +kernel
private theorem slice3_2 : slice 134 16 row3 2=true := by decide +kernel
private theorem slice3_3 : slice 134 16 row3 3=true := by decide +kernel
private theorem slice3_4 : slice 134 16 row3 4=true := by decide +kernel
private theorem slice3_5 : slice 134 16 row3 5=true := by decide +kernel
private theorem slice3_6 : slice 134 16 row3 6=true := by decide +kernel
private theorem slice3_7 : slice 134 16 row3 7=true := by decide +kernel
private theorem slice3_8 : slice 134 16 row3 8=true := by decide +kernel

private theorem all_rows3 : (List.range 134).all row3=true := by
  apply of_slices (width:=16) (by decide)
  intro i bound
  change i<9 at bound
  have cases : i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 ∨ i=5 ∨ i=6 ∨ i=7 ∨ i=8 := by omega
  rcases cases with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact slice3_0
  · exact slice3_1
  · exact slice3_2
  · exact slice3_3
  · exact slice3_4
  · exact slice3_5
  · exact slice3_6
  · exact slice3_7
  · exact slice3_8

private def row4 (i : Nat) : Bool :=
  (List.range (OddRamp83ExteriorRoutes.width (17+i) 4-8)).all
    fun j=>(lateCell% Erdos556External.Odd153RampLateAdvance.detourOK) 76 4 (17+i) (7+j)

private theorem slice4_0 : slice 134 16 row4 0=true := by decide +kernel
private theorem slice4_1 : slice 134 16 row4 1=true := by decide +kernel
private theorem slice4_2 : slice 134 16 row4 2=true := by decide +kernel
private theorem slice4_3 : slice 134 16 row4 3=true := by decide +kernel
private theorem slice4_4 : slice 134 16 row4 4=true := by decide +kernel
private theorem slice4_5 : slice 134 16 row4 5=true := by decide +kernel
private theorem slice4_6 : slice 134 16 row4 6=true := by decide +kernel
private theorem slice4_7 : slice 134 16 row4 7=true := by decide +kernel
private theorem slice4_8 : slice 134 16 row4 8=true := by decide +kernel

private theorem all_rows4 : (List.range 134).all row4=true := by
  apply of_slices (width:=16) (by decide)
  intro i bound
  change i<9 at bound
  have cases : i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 ∨ i=5 ∨ i=6 ∨ i=7 ∨ i=8 := by omega
  rcases cases with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact slice4_0
  · exact slice4_1
  · exact slice4_2
  · exact slice4_3
  · exact slice4_4
  · exact slice4_5
  · exact slice4_6
  · exact slice4_7
  · exact slice4_8

theorem detours_76 : Odd153RampLateAdvance.verify 76 3=true ∧
    Odd153RampLateAdvance.verify 76 4=true :=
  ⟨all_rows3,all_rows4⟩

#print axioms detours_76
end Erdos556External.OddFinite153_76_detours
