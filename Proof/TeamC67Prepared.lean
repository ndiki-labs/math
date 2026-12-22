module
import all TeamC67Assembly
import all Odd33AdvanceBundle
import all Odd33LateDepartureMixed
import all Odd33FourDetour
import all Odd33FiveDetour

namespace Erdos556External.TeamC67Prepared
open SimpleGraph Erdos556 Erdos556.OddWindows PathExtension TwoPathExtension
open Odd33CycleMixed
set_option autoImplicit false

private theorem late (steps : Advances) : TeamC67Assembly.LateDeparture := by
  intro colour sym c absence vertices distinct later δ stock margin minimum connected
  by_cases peak : Odd33LateRows.peakBand vertices.length
  · have order : 171≤vertices.length := (of_decide_eq_true peak).1
    refine Odd33LateDepartureMixed.from_family (m:=33) .peak steps (by decide) (by decide)
      colour sym c absence vertices distinct later order ?_ ?_ minimum ?_
    · simpa only [Odd33CycleMixed.stockFloor,Odd33CycleMixed.margin,ite_eq_left peak] using stock
    · simpa only [Odd33CycleMixed.stockFloor,Odd33CycleMixed.margin,ite_eq_left peak] using margin
    intro D few
    exact connected D (by simpa only [Odd33CycleMixed.links,Odd33LateRows.links,ite_eq_left peak] using few)
  by_cases paid : Odd33LateRows.paidBand vertices.length
  · have ranges : (168≤vertices.length ∧ vertices.length≤170) ∨
        (175≤vertices.length ∧ vertices.length≤182) := of_decide_eq_true paid
    have order : 168≤vertices.length := by rcases ranges with r|r <;> omega
    refine Odd33LateDepartureMixed.from_family (m:=33) .paid steps (by decide) (by decide)
      colour sym c absence vertices distinct later order ?_ ?_ minimum ?_
    · simpa only [Odd33CycleMixed.stockFloor,Odd33CycleMixed.margin,ite_eq_right peak,ite_eq_left paid] using stock
    · simpa only [Odd33CycleMixed.stockFloor,Odd33CycleMixed.margin,ite_eq_right peak,ite_eq_left paid] using margin
    intro D few
    exact connected D (by simpa only [Odd33CycleMixed.links,Odd33LateRows.links,ite_eq_right peak,ite_eq_left paid] using few)
  refine Odd33LateDepartureMixed.from_family (m:=33) .wide steps (by decide) (by decide)
    colour sym c absence vertices distinct later later ?_ ?_ minimum ?_
  · simpa only [Odd33CycleMixed.stockFloor,Odd33CycleMixed.margin,ite_eq_right peak,ite_eq_right paid] using stock
  · simpa only [Odd33CycleMixed.stockFloor,Odd33CycleMixed.margin,ite_eq_right peak,ite_eq_right paid] using margin
  intro D few
  exact connected D (by simpa only [Odd33CycleMixed.links,Odd33LateRows.links,ite_eq_right peak,ite_eq_right paid] using few)

def Six : Prop :=
  ∀ {V : Type} [Fintype V] {p δ : Nat} (G : SimpleGraph V),
    (∀ x,δ≤degree G.Adj x) → Fintype.card V+11≤4*δ → 41≤δ → 10≤p → p≤64 →
    ∀ (P : Path G.Adj (p+1)) (Q : Path G.Adj 7),
      (∀ a b,P.vertex a≠Q.vertex b) → Extends P ∨ OutsideExtension P Q

private theorem short (six : Six) : Odd33CloseDetour11.ShortDetours := by
  intro V _ δ p q G minimum margin stock start last cases P Q apart
  rcases cases with rfl|rfl|rfl
  · exact Odd33FourDetour.extend G minimum margin stock start last P Q apart
  · exact Odd33FiveDetour.extend G minimum margin stock start last P Q apart
  exact six G minimum margin stock start last P Q apart

theorem ramsey (six : Six) (nine : Odd33AdvanceBundle.Nine) : RamseyProperty 67 265 :=
  TeamC67Assembly.ramsey (late (Odd33AdvanceBundle.build (short six) nine))

#print axioms ramsey
end Erdos556External.TeamC67Prepared
