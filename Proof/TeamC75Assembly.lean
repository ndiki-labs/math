module
import all OddFlexibleFirstDeparture
import all Odd37LateDepartureMixed
import all Odd75TwoCuts
import all Odd37HeadClosure
import all Odd37LateConnectivity
import all Odd37FiveDetour
import all Erdos556.RamseyBridge

namespace Erdos556External.TeamC75Assembly

open Erdos556 RamseyC9 Erdos556.OddWindows PathExtension TwoPathExtension Even47Bicycle
set_option autoImplicit false
set_option maxRecDepth 32768

def SixDetour : Prop :=
  ∀ {V : Type} [Fintype V] {δ p : Nat} (G : SimpleGraph V),
    (∀ v,δ≤TwoPathExtension.degree G.Adj v) → Fintype.card V+15≤4*δ → 11≤δ → 12≤p →
    ∀ (P : Erdos556.OddWindows.Path G.Adj (p+1)) (Q : Erdos556.OddWindows.Path G.Adj 7),
    (∀ a b,P.vertex a≠Q.vertex b) →
    Extends P ∨ OutsideExtension P Q

private theorem shortDetours (six : SixDetour) : Odd37CloseDetour15.ShortDetours := by
  intro V _ δ p q G minimum density stock long modes P Q apart
  rcases modes with rfl|rfl
  · exact Odd37FiveDetour.extend G minimum density long P Q apart
  exact six G minimum density stock long P Q apart

theorem departure (six : SixDetour) : Odd75TwoCuts.Departure := by
  intro colour sym c absence dense
  obtain ⟨K⟩ := Odd37Ramp.recruit (by decide : 37≤37) colour sym c absence
    (Odd37Ramp.terminal.trans_le dense)
  by_cases first : K.vertices.length=148
  · have enough := K.above
    rw [show K.vertices.length=4*37 from first,Odd37Ramp.first] at enough
    exact OddFlexibleFirstDeparture.from_first_order (by decide : 37≤37) (by decide : 37≤61)
      colour sym c absence K.vertices K.distinct first (by omega)
  have low := K.lower
  have top := K.upper
  have later : 149≤K.vertices.length := by omega
  let paid := Odd37LateRows.paidBand K.vertices.length
  have both := Odd37Numbers.stock ⟨K.vertices.length,by omega⟩ later
  change (if paid then 54 else 46)≤Odd37Ramp.minimumDegree 37 K.vertices.length ∧
    K.vertices.length+(if paid then 23 else 18)≤4*Odd37Ramp.minimumDegree 37 K.vertices.length at both
  apply Odd37LateDepartureMixed.from_family paid (shortDetours six) (by decide : 37≤37) (by decide : 37≤37)
    colour sym c absence K.vertices K.distinct later both.1 both.2 (K.minimum later)
  intro D few
  change D.ncard<Odd37LateRows.links K.vertices.length at few
  by_cases head : K.vertices.length≤154
  · have outside : ¬(193≤K.vertices.length ∧ K.vertices.length≤198) := by omega
    have wide : Odd37LateRows.links K.vertices.length=26 := by
      simp [Odd37LateRows.links,Odd37LateRows.paidBand,outside]
    rw [wide] at few
    exact Odd37HeadClosure.connected (by decide : 37≤37) (by decide : 37≤37)
      colour sym c absence K later head D few
  exact Odd37LateConnectivity.connected_core (by decide : 37≤37) (by decide : 37≤37)
    colour sym c absence K (by omega) D few

theorem ramsey (six : SixDetour) : RamseyProperty 75 297 :=
  Odd75TwoCuts.ramsey (departure six)

#check @ramsey
#print axioms ramsey
end Erdos556External.TeamC75Assembly
