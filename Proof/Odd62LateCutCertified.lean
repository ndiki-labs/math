module
import all Odd62LateCutCheck

/-! Finite kernel check and actual departure for every late order. -/
namespace Erdos556External.Odd62LateCutCertified

open Erdos556 RamseyC9 Odd62LateCuts Odd62Ramp
open FiniteBooleanRows
set_option autoImplicit false
set_option maxRecDepth 32768
set_option maxHeartbeats 4000000

theorem verify62 : Odd62LateCutCheck.verify 62=true := by
  apply of_slices (width:=8) (by decide)
  intro j hj
  change j<30 at hj
  have cases : j=0 ∨ j=1 ∨ j=2 ∨ j=3 ∨ j=4 ∨ j=5 ∨ j=6 ∨ j=7 ∨ j=8 ∨ j=9 ∨ j=10 ∨ j=11 ∨ j=12 ∨ j=13 ∨ j=14 ∨ j=15 ∨ j=16 ∨ j=17 ∨ j=18 ∨ j=19 ∨ j=20 ∨ j=21 ∨ j=22 ∨ j=23 ∨ j=24 ∨ j=25 ∨ j=26 ∨ j=27 ∨ j=28 ∨ j=29 := by omega
  rcases cases with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide +kernel

theorem verify63 : Odd62LateCutCheck.verify 63=true := by
  apply of_slices (width:=8) (by decide)
  intro j hj
  change j<31 at hj
  have cases : j=0 ∨ j=1 ∨ j=2 ∨ j=3 ∨ j=4 ∨ j=5 ∨ j=6 ∨ j=7 ∨ j=8 ∨ j=9 ∨ j=10 ∨ j=11 ∨ j=12 ∨ j=13 ∨ j=14 ∨ j=15 ∨ j=16 ∨ j=17 ∨ j=18 ∨ j=19 ∨ j=20 ∨ j=21 ∨ j=22 ∨ j=23 ∨ j=24 ∨ j=25 ∨ j=26 ∨ j=27 ∨ j=28 ∨ j=29 ∨ j=30 := by omega
  rcases cases with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide +kernel

theorem covers {m : Nat} (lo : 62≤m) (hi : m≤63) : CutCertificate m := by
  have cases : m=62 ∨ m=63 := by omega
  rcases cases with rfl|rfl
  · exact Odd62LateCutCheck.checked lo hi verify62
  · exact Odd62LateCutCheck.checked lo hi verify63

theorem from_late_core {m : Nat} (lo : 62≤m) (hi : m≤63)
    (colour : Erdos556.EdgeColouring (8*m+1)) (sym : ∀ x y,colour x y=colour y x)
    (c : Fin 3) (absence : ¬MonochromaticCycle (2*m+1) colour)
    (K : Core m (colourGraph colour sym c)) (late : 265≤K.vertices.length) :
    Odd62ActualLayerStop.InitialData (m:=m) colour c :=
  from_cut_certificate lo hi colour sym c absence K late (covers lo hi)

#print axioms verify62
#print axioms verify63
#print axioms covers
#print axioms from_late_core
end Erdos556External.Odd62LateCutCertified
