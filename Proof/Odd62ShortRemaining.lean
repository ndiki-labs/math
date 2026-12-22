module
import all Odd62LateCutCertified

/-! The exact C125/C127 Ramsey arguments now have only finitely many
short departure orders to supply. The formalized late graph proof
already supplies the same contract at all orders starting at 265. -/
namespace Erdos556External.Odd62ShortRemaining

open Erdos556 RamseyC9 Odd62Ramp Odd62TwoCuts
set_option autoImplicit false

def FirstBipartite (m : Nat) : Prop :=
  ∀ (colour : Erdos556.EdgeColouring (8*m+1)) (sym : ∀ x y,colour x y=colour y x)
    (c : Fin 3), ¬MonochromaticCycle (2*m+1) colour →
    ∀ K : Core m (colourGraph colour sym c), K.vertices.length=4*m+1 →
    ∃ part : {v : Fin (8*m+1) // v∈K.vertices} → Bool,
      ∀ x y : {v : Fin (8*m+1) // v∈K.vertices},
        colour x.val y.val=c → x≠y → part x≠part y

def Intermediate (m : Nat) : Prop :=
  ∀ (colour : Erdos556.EdgeColouring (8*m+1)) (sym : ∀ x y,colour x y=colour y x)
    (c : Fin 3), ¬MonochromaticCycle (2*m+1) colour →
    ∀ K : Core m (colourGraph colour sym c),4*m+2≤K.vertices.length →
      K.vertices.length<265 → Odd62ActualLayerStop.InitialData (m:=m) colour c

theorem departure {m : Nat} (lo : 62≤m) (hi : m≤63)
    (first : FirstBipartite m) (middle : Intermediate m) : Departure m := by
  apply from_cases lo hi first
  intro colour sym c absent K lower
  by_cases late : 265≤K.vertices.length
  · exact Odd62LateCutCertified.from_late_core lo hi colour sym c absent K late
  exact middle colour sym c absent K lower (Nat.lt_of_not_ge late)

theorem ramsey125 (first : FirstBipartite 62) (middle : Intermediate 62) :
    RamseyProperty 125 497 :=
  ramsey125_from_departure (departure (by decide) (by decide) first middle)

theorem ramsey127 (first : FirstBipartite 63) (middle : Intermediate 63) :
    RamseyProperty 127 505 :=
  ramsey127_from_departure (departure (by decide) (by decide) first middle)

#print axioms ramsey125
#print axioms ramsey127
end Erdos556External.Odd62ShortRemaining
