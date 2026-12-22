module
import all OddFlexibleFirstDeparture
import all Odd38LateDepartureMixed
import all Odd38LayerProfiles
import all Odd38HeadClosure
import all Odd38LateConnectivity
import all Odd39FiveDetour
import all Odd39SixDetour
import all Erdos556.RamseyBridge

namespace Erdos556External.TeamC77

open Erdos556 RamseyC9
set_option autoImplicit false
set_option maxRecDepth 32768

private theorem shortDetours : Odd39CloseDetour16.ShortDetours := by
  intro V _ δ p q G minimum density long modes P Q apart
  rcases modes with rfl|rfl
  · exact Odd39FiveDetour.extend G minimum density long P Q apart
  exact Odd39SixDetour.extend G minimum density long P Q apart

theorem departure : OddFlexibleTwoCuts.Departure 38 := by
  intro colour sym c absence dense
  obtain ⟨K⟩ := Odd38Ramp.recruit (by decide : 38≤38) colour sym c absence
    (Odd38Ramp.terminal.trans_le dense)
  by_cases first : K.vertices.length=152
  · have enough := K.above
    rw [show K.vertices.length=4*38 from first,Odd38Ramp.first] at enough
    exact OddFlexibleFirstDeparture.from_first_order (by decide : 37≤38) (by decide : 38≤61)
      colour sym c absence K.vertices K.distinct first (by omega)
  have low := K.lower
  have top := K.upper
  have later : 153≤K.vertices.length := by omega
  let paid := Odd38LateRows.paidBand K.vertices.length
  have both := Odd38Numbers.stock ⟨K.vertices.length,by omega⟩ later
  change (if paid then 55 else 47)≤Odd38Ramp.minimumDegree 38 K.vertices.length ∧
    K.vertices.length+(if paid then 23 else 19)≤4*Odd38Ramp.minimumDegree 38 K.vertices.length at both
  apply Odd38LateDepartureMixed.from_family paid shortDetours (by decide : 38≤38) (by decide : 38≤38)
    colour sym c absence K.vertices K.distinct later both.1 both.2 (K.minimum later)
  intro D few
  change D.ncard<Odd38LateRows.links K.vertices.length at few
  by_cases head : K.vertices.length≤158
  · have outside : ¬(199≤K.vertices.length ∧ K.vertices.length≤204) := by omega
    have wide : Odd38LateRows.links K.vertices.length=26 := by
      simp [Odd38LateRows.links,Odd38LateRows.paidBand,outside]
    rw [wide] at few
    exact Odd38HeadClosure.connected (by decide : 38≤38) (by decide : 38≤38)
      colour sym c absence K later head D few
  exact Odd38LateConnectivity.connected_core (by decide : 38≤38) (by decide : 38≤38)
    colour sym c absence K (by omega) D few

theorem ramsey : RamseyProperty 77 305 :=
  Odd38LayerProfiles.ramsey77_from_departure departure

theorem annexA : AnnexA 77 305 :=
  (annexA_iff_ramseyProperty (by decide)).mpr ramsey

theorem least_order : ∃ r, IsCycleRamseyNumber 77 r ∧ r≤305 :=
  leastCycleRamseyOrder ramsey

#check @ramsey
#check @annexA
#check @least_order
#print axioms ramsey
#print axioms annexA
#print axioms least_order
end Erdos556External.TeamC77
