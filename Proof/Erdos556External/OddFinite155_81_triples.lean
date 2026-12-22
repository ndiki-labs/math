module
public meta import Lean.PrivateName
import all Erdos556External.OddRamp76HeadTriple
import all Erdos556External.FiniteBooleanRows

/-! Christian Hissibini, private. Check each disjoint segment of the
actual head-cut certificate, then reassemble its original Lean type. -/
namespace Erdos556External.OddFinite155_81_triples

open FiniteBooleanRows
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 0

macro "headRow%" theName:ident : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `Erdos556External.OddRamp76HeadTriple theName.getId))

private def flat (i : Nat) : Bool :=
  (headRow% Erdos556External.OddRamp76HeadTriple.row) 81 (4*81+1+i/31) (i%31)

private theorem block_0 : slice 248 8 flat 0=true := by decide +kernel
private theorem block_1 : slice 248 8 flat 1=true := by decide +kernel
private theorem block_2 : slice 248 8 flat 2=true := by decide +kernel
private theorem block_3 : slice 248 8 flat 3=true := by decide +kernel
private theorem block_4 : slice 248 8 flat 4=true := by decide +kernel
private theorem block_5 : slice 248 8 flat 5=true := by decide +kernel
private theorem block_6 : slice 248 8 flat 6=true := by decide +kernel
private theorem block_7 : slice 248 8 flat 7=true := by decide +kernel
private theorem block_8 : slice 248 8 flat 8=true := by decide +kernel
private theorem block_9 : slice 248 8 flat 9=true := by decide +kernel
private theorem block_10 : slice 248 8 flat 10=true := by decide +kernel
private theorem block_11 : slice 248 8 flat 11=true := by decide +kernel
private theorem block_12 : slice 248 8 flat 12=true := by decide +kernel
private theorem block_13 : slice 248 8 flat 13=true := by decide +kernel
private theorem block_14 : slice 248 8 flat 14=true := by decide +kernel
private theorem block_15 : slice 248 8 flat 15=true := by decide +kernel
private theorem block_16 : slice 248 8 flat 16=true := by decide +kernel
private theorem block_17 : slice 248 8 flat 17=true := by decide +kernel
private theorem block_18 : slice 248 8 flat 18=true := by decide +kernel
private theorem block_19 : slice 248 8 flat 19=true := by decide +kernel
private theorem block_20 : slice 248 8 flat 20=true := by decide +kernel
private theorem block_21 : slice 248 8 flat 21=true := by decide +kernel
private theorem block_22 : slice 248 8 flat 22=true := by decide +kernel
private theorem block_23 : slice 248 8 flat 23=true := by decide +kernel
private theorem block_24 : slice 248 8 flat 24=true := by decide +kernel
private theorem block_25 : slice 248 8 flat 25=true := by decide +kernel
private theorem block_26 : slice 248 8 flat 26=true := by decide +kernel
private theorem block_27 : slice 248 8 flat 27=true := by decide +kernel
private theorem block_28 : slice 248 8 flat 28=true := by decide +kernel
private theorem block_29 : slice 248 8 flat 29=true := by decide +kernel
private theorem block_30 : slice 248 8 flat 30=true := by decide +kernel

private theorem covered : (List.range 248).all flat=true := by
  apply of_slices (width:=8) (by decide)
  intro i bound
  change i<31 at bound
  have cases : i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 ∨ i=5 ∨ i=6 ∨ i=7 ∨ i=8 ∨ i=9 ∨ i=10 ∨ i=11 ∨ i=12 ∨ i=13 ∨ i=14 ∨ i=15 ∨ i=16 ∨ i=17 ∨ i=18 ∨ i=19 ∨ i=20 ∨ i=21 ∨ i=22 ∨ i=23 ∨ i=24 ∨ i=25 ∨ i=26 ∨ i=27 ∨ i=28 ∨ i=29 ∨ i=30 := by omega
  rcases cases with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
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
  · exact block_15
  · exact block_16
  · exact block_17
  · exact block_18
  · exact block_19
  · exact block_20
  · exact block_21
  · exact block_22
  · exact block_23
  · exact block_24
  · exact block_25
  · exact block_26
  · exact block_27
  · exact block_28
  · exact block_29
  · exact block_30

theorem triples_81 : OddRamp76HeadTriple.verify 81=true := by
  apply List.all_eq_true.mpr
  intro i hi
  apply List.all_eq_true.mpr
  intro t ht
  have iFit := List.mem_range.mp hi
  have tFit := List.mem_range.mp ht
  have cell := List.all_eq_true.mp covered (31*i+t) (List.mem_range.mpr (by omega))
  unfold flat at cell
  rw [show (31*i+t)/31=i by omega,show (31*i+t)%31=t by omega] at cell
  exact cell

#print axioms triples_81
end Erdos556External.OddFinite155_81_triples
