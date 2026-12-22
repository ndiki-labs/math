module
import all Odd60FirstDeparture
import all Odd60PostHeadConnected
import all Odd60TwoCuts

/-! Reduce C121 and C123 to connectivity at the higher orders and,
for C121, the orders with the reduced degree surplus. -/
namespace Erdos556External.Odd60ConditionalRamsey

open Erdos556 RamseyC9
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 1000000

private def StrongDegree (m s : Nat) : Prop :=
  m+10≤Odd60RaisedRamp.minimumDegree m s ∧
    s+32≤4*Odd60RaisedRamp.minimumDegree m s

private instance (m s : Nat) : Decidable (StrongDegree m s) := by
  unfold StrongDegree
  infer_instance

private theorem degrees60 : ∀ s : Fin 482, 241≤s.val → ¬Odd60Ramp.seven 60 s.val →
    StrongDegree 60 s.val := by decide +kernel

private theorem degrees61 : ∀ s : Fin 490, 245≤s.val → ¬Odd60Ramp.seven 61 s.val →
    StrongDegree 61 s.val := by decide +kernel

private theorem ordinary_degree {m s : Nat} (lo : 60≤m) (hi : m≤61)
    (later : 4*m+1≤s) (upper : s≤8*m+1) (ordinary : ¬Odd60Ramp.seven m s) :
    StrongDegree m s := by
  rcases (show m=60 ∨ m=61 by omega) with rfl|rfl
  · exact degrees60 ⟨s,by omega⟩ later ordinary
  exact degrees61 ⟨s,by omega⟩ later ordinary

/-- Connectivity of the higher-order cores with the standard surplus. -/
def Connectivity (m : Nat) : Prop :=
  ∀ (colour : Erdos556.EdgeColouring (8*m+1)) (sym : ∀ x y,colour x y=colour y x)
    (c : Fin 3), ¬MonochromaticCycle (2*m+1) colour →
    ∀ (K : Odd60RaisedRamp.Core m (colourGraph colour sym c)),
      4*m+1≤K.vertices.length → ¬Odd60Ramp.seven m K.vertices.length →
      ∀ D : Set {v : Fin (8*m+1) // v∈K.vertices}, D.ncard<30 →
        (((InitialCoreConnectivity.actualGraph (colourGraph colour sym c)).induce
          {v | v∈K.vertices}).induce Dᶜ).Connected

/-- Clean departures at the reduced-surplus orders, which only occur for m=60. -/
def ReducedDeparture (m : Nat) : Prop :=
  ∀ (colour : Erdos556.EdgeColouring (8*m+1)) (sym : ∀ x y,colour x y=colour y x)
    (c : Fin 3), ¬MonochromaticCycle (2*m+1) colour →
    ∀ (K : Odd60RaisedRamp.Core m (colourGraph colour sym c)),
      4*m+1≤K.vertices.length → Odd60Ramp.seven m K.vertices.length →
      Odd62ActualLayerStop.InitialData (m:=m) colour c

theorem from_cases {m : Nat} (lo : 60≤m) (hi : m≤61)
    (connected : Connectivity m) (reduced : ReducedDeparture m) :
    Odd60TwoCuts.Departure m := by
  intro colour sym c absence dense
  obtain ⟨K⟩ := Odd60RaisedRamp.recruit lo colour sym c absence
    ((Odd60RaisedRamp.terminal_common lo hi).trans_le dense)
  by_cases first : K.vertices.length=4*m
  · have enough := K.above
    rw [first,Odd60RaisedRamp.first] at enough
    exact Odd60FirstDeparture.from_first_order lo hi colour sym c absence K.vertices K.distinct
      first (by omega)
  have lower := K.lower
  have later : 4*m+1≤K.vertices.length := by omega
  by_cases reducedOrder : Odd60Ramp.seven m K.vertices.length
  · exact reduced colour sym c absence K later reducedOrder
  obtain ⟨stock,margin⟩ := ordinary_degree lo hi later K.upper reducedOrder
  exact Odd60PostHeadConnected.from_connected_core lo hi colour sym c absence K later stock margin
    (connected colour sym c absence K later reducedOrder)

theorem ramsey121 (connected : Connectivity 60) (reduced : ReducedDeparture 60) :
    RamseyProperty 121 481 :=
  Odd60TwoCuts.ramsey121_from_departure (from_cases (by decide) (by decide) connected reduced)

theorem ramsey123 (connected : Connectivity 61) : RamseyProperty 123 489 := by
  apply Odd60TwoCuts.ramsey123_from_departure (from_cases (by decide) (by decide) connected ?_)
  intro colour sym c absence K later reduced
  exact ((by decide : 61≠60) reduced.1).elim

#print axioms ramsey121
#print axioms ramsey123
end Erdos556External.Odd60ConditionalRamsey
