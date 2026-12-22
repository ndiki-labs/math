module
public meta import Lean.PrivateName
import all Odd70HeadTriple
import all Odd70HeadTwoNumbers
import all Erdos556External.FiniteBooleanRows

/-! Christian Hissibini, private. Exact head separator certificates. -/
namespace Erdos556External.Odd70Cert70Head

open FiniteBooleanRows
set_option maxRecDepth 32768
set_option maxHeartbeats 0

macro "tripleRowFact%" name:ident : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `Odd70HeadTriple name.getId))

private def tripleRow (i : Nat) : Bool :=
  (tripleRowFact% Erdos556External.Odd70HeadTriple.row) 70 (281+i/31) (i%31)

private theorem certifiedTriples : (List.range 496).all (tripleRow)=true := by
  apply of_slices (width:=16) (by decide)
  intro j hj
  change j<31 at hj
  have cases : j=0 ∨ j=1 ∨ j=2 ∨ j=3 ∨ j=4 ∨ j=5 ∨ j=6 ∨ j=7 ∨ j=8 ∨ j=9 ∨ j=10 ∨ j=11 ∨ j=12 ∨ j=13 ∨ j=14 ∨ j=15 ∨ j=16 ∨ j=17 ∨ j=18 ∨ j=19 ∨ j=20 ∨ j=21 ∨ j=22 ∨ j=23 ∨ j=24 ∨ j=25 ∨ j=26 ∨ j=27 ∨ j=28 ∨ j=29 ∨ j=30 := by omega
  rcases cases with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide +kernel

theorem triples : Odd70HeadTriple.verify 70=true := by
  apply List.all_eq_true.mpr
  intro i hi
  apply List.all_eq_true.mpr
  intro t ht
  have first := List.mem_range.mp hi
  have second := List.mem_range.mp ht
  change i<16 at first
  have check := List.all_eq_true.mp certifiedTriples (31*i+t) (List.mem_range.mpr (by omega))
  unfold tripleRow at check
  rw [show (31*i+t)/31=i by omega,show (31*i+t)%31=t by omega] at check
  exact check

#print axioms triples
end Erdos556External.Odd70Cert70Head
