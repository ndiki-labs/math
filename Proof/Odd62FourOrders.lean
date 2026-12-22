module
import all Odd62PostHeadCertificate
import all Odd62ShortRemaining

/-! At either target the only outstanding departure inputs now concern
the first order and the four high-surplus orders immediately after it. -/
namespace Erdos556External.Odd62FourOrders

open Erdos556 RamseyC9 Odd62Ramp
open Odd62ShortRemaining (FirstBipartite Intermediate)
set_option autoImplicit false

def HighSurplusDeparture (m : Nat) : Prop :=
  ∀ (colour : Erdos556.EdgeColouring (8*m+1)) (sym : ∀ x y,colour x y=colour y x)
    (c : Fin 3), ¬MonochromaticCycle (2*m+1) colour →
    ∀ K : Core m (colourGraph colour sym c),4*m+2≤K.vertices.length →
      K.vertices.length≤4*m+5 → Odd62ActualLayerStop.InitialData (m:=m) colour c

def HighSurplusConnectivity (m : Nat) : Prop :=
  ∀ (colour : Erdos556.EdgeColouring (8*m+1)) (sym : ∀ x y,colour x y=colour y x)
    (c : Fin 3), ¬MonochromaticCycle (2*m+1) colour →
    ∀ K : Core m (colourGraph colour sym c),4*m+2≤K.vertices.length →
      K.vertices.length≤4*m+5 →
      ∀ D : Set {v : Fin (8*m+1) // v∈K.vertices},D.ncard<30 →
        (((InitialCoreConnectivity.actualGraph (colourGraph colour sym c)).induce
          {v | v∈K.vertices}).induce Dᶜ).Connected

theorem high_of_connected {m : Nat} (lo : 62≤m) (hi : m≤63)
    (head : HighSurplusConnectivity m) : HighSurplusDeparture m := by
  intro colour sym c absent K lower upper
  exact Odd62PostHeadConnected.from_connected_core lo hi colour sym c absent K lower
    (head colour sym c absent K lower upper)

theorem intermediate {m : Nat} (lo : 62≤m) (hi : m≤63)
    (head : HighSurplusDeparture m) : Intermediate m := by
  intro colour sym c absence K lower top
  by_cases early : K.vertices.length≤4*m+5
  · exact head colour sym c absence K lower early
  exact Odd62PostHeadCuts.from_cut_certificate lo hi colour sym c absence K (by omega) top
    (Odd62PostHeadCertificate.covers lo hi)

theorem ramsey125 (first : FirstBipartite 62) (head : HighSurplusDeparture 62) :
    RamseyProperty 125 497 :=
  Odd62ShortRemaining.ramsey125 first (intermediate (by decide) (by decide) head)

theorem ramsey127 (first : FirstBipartite 63) (head : HighSurplusDeparture 63) :
    RamseyProperty 127 505 :=
  Odd62ShortRemaining.ramsey127 first (intermediate (by decide) (by decide) head)

theorem ramsey125_from_connectivity (first : FirstBipartite 62)
    (head : HighSurplusConnectivity 62) : RamseyProperty 125 497 :=
  ramsey125 first (high_of_connected (by decide) (by decide) head)

theorem ramsey127_from_connectivity (first : FirstBipartite 63)
    (head : HighSurplusConnectivity 63) : RamseyProperty 127 505 :=
  ramsey127 first (high_of_connected (by decide) (by decide) head)

#print axioms ramsey125
#print axioms ramsey127
#print axioms ramsey125_from_connectivity
#print axioms ramsey127_from_connectivity
end Erdos556External.Odd62FourOrders
