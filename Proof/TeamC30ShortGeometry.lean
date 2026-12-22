module
import all TeamC30CloseDetour
import all C32ThreeDetour
import all C30FourDetour

namespace Erdos556External.TeamC30ShortGeometry
open SimpleGraph Erdos556.OddWindows PathExtension TwoPathExtension
set_option autoImplicit false

def RemainingDetours : Prop :=
  ∀ {V : Type} [Fintype V] {p r δ surplus : Nat} (G : SimpleGraph V),
    (∀ v,δ≤degree G.Adj v) → Fintype.card V+surplus≤4*δ →
    21≤δ → 1≤surplus → 26≤δ+surplus → 49≤2*δ+surplus →
    16≤p → p≤27 → 5≤r → r≤6 →
    ∀ (P : Path G.Adj (p+1)) (R : Path G.Adj (r+1)), (∀ a b,P.vertex a≠R.vertex b) →
      Extends P ∨ OutsideExtension P R

theorem shorten : TeamC30CloseDetour.Shortener := by
  intro V _ s d links p q G minimum size row network plan pLong roof qLong
    P Q apart i j gap near enter leave absent tooLong
  have density := row.density
  have stock := row.degree
  obtain ⟨r,lower,length,R,start,finish,fresh⟩ :=
    C32ShortenEight.shorten_eight G minimum (by omega) (by omega) pLong (by omega) P Q qLong apart absent
  exact ⟨r,lower,by omega,R,start,finish,fresh⟩

theorem short (geometric : RemainingDetours) : TeamC30CloseDetour.ShortDetours := by
  intro V _ s d links p r G minimum order row network plan pLong roof rLow rHigh P R apart i j gap budget enter exit
  let m := 4*d-s-3
  have density := row.density
  have degree := row.degree
  have stock : 21≤d-1 := by omega
  have floor : 1≤m := by dsimp [m];omega
  have credit : 26≤(d-1)+m := row.stock
  have payment : 19≤(links-1)+m := row.payment
  have qSixCredit : 49≤2*(d-1)+m := by
    by_cases regular : 23≤d-1
    · omega
    have dense : s+20≤4*d := by
      by_contra! small
      exact regular (row.thin small)
    dsimp [m]
    omega
  letI : Nonempty V := ⟨P.vertex 0⟩
  have positive : 0<Fintype.card V := Fintype.card_pos
  have margin : Fintype.card V+m≤4*(d-1) := by dsimp [m];omega
  have narrow (weak : m≤2) : j.val≤ i.val+8 := by
    have bound : 4*d≤s+5 := by dsimp [m] at weak;omega
    have tight := plan.tight bound
    omega
  by_cases first : r=3
  · subst r
    exact C32ThreeDetour.extend G minimum margin floor credit payment pLong (by omega) network P R apart i j gap narrow enter exit
  by_cases second : r=4
  · subst r
    exact C30FourDetour.extend G minimum margin floor stock credit pLong roof P R apart
  exact geometric G minimum margin stock floor credit qSixCredit pLong roof (by omega) rHigh P R apart

#print axioms shorten
#print axioms short
end Erdos556External.TeamC30ShortGeometry
