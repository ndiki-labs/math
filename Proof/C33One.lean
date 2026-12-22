module
import all OddExactCeiling
import all OddExactStop
import all C33Recruit
namespace Erdos556External.C33One
open Erdos556 RamseyC9 OddFixedActualLayerStop188
set_option autoImplicit false
set_option maxHeartbeats 3000000

theorem solve
    (departure : ∀ (colour : Erdos556.EdgeColouring 129) (sym : ∀ x y,colour x y=colour y x)
      (c : Fin 3), ¬MonochromaticCycle 33 colour →
      2752≤(colourGraph colour sym c).edgeCount → Odd62ActualLayerStop.InitialData (m:=16) colour c) :
    RamseyProperty 33 129 := by
  intro colour sym
  by_contra free
  obtain ⟨c,dense⟩ := DominantColourDensity.recruit_dominant_colour 16 colour sym
  have high : 2752≤(colourGraph colour sym c).edgeCount := by
    simpa only [pow_two,Nat.mul_assoc] using dense
  have initial := departure colour sym c free high
  obtain ⟨S,clean⟩ := OddExactStop.from_initial C33Recruit.shortSchedule (by decide) (by decide)
    colour sym c free ((by decide : 2693≤2752).trans high) initial
  have low : (colourGraph colour sym c).edgeCount≤2751 :=
    OddExactCeiling.lower_ceiling (m:=16) rfl sym free S clean
  omega

#print axioms solve
end Erdos556External.C33One
