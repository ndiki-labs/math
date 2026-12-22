module
import all TeamC32CloseDetour
import all C32ThreeDetour
import all C32FourDetour
import all C32FiveDetour
import all C32SixDetour

namespace Erdos556External.TeamC32ShortGeometry
open SimpleGraph Erdos556.OddWindows PathExtension TwoPathExtension
set_option autoImplicit false

theorem short : TeamC32CloseDetour.ShortDetours := by
  intro V _ s d links p r G minimum order row network plan pLong roof rLow rHigh P R apart i j gap budget enter exit
  let m := 4*d-s-3
  have density := row.density
  have degree := row.degree
  have stock : 22≤d-1 := by omega
  have floor : 1≤m := by dsimp [m];omega
  have credit : 26≤(d-1)+m := row.stock
  have payment : 19≤(links-1)+m := row.payment
  letI : Nonempty V := ⟨P.vertex 0⟩
  have positive : 0<Fintype.card V := Fintype.card_pos
  have margin : Fintype.card V+m≤4*(d-1) := by dsimp [m];omega
  have room : 25≤d-1 ∨ 10≤m := by
    by_cases enough : 25≤d-1
    · exact .inl enough
    have wide : s+20≤4*d := by
      by_contra! tooSmall
      exact enough (row.thin tooSmall)
    exact .inr (by dsimp [m];omega)
  have narrow (weak : m≤2) : j.val ≤ i.val + 8 := by
    have bound : 4*d≤s+5 := by dsimp [m] at weak;omega
    have tight := plan.tight bound
    omega
  have cases : r=3 ∨ r=4 ∨ r=5 ∨ r=6 := by omega
  rcases cases with rfl|rfl|rfl|rfl
  · exact C32ThreeDetour.extend G minimum margin floor credit payment pLong roof network P R apart i j gap narrow enter exit
  · exact C32FourDetour.extend G minimum margin floor stock credit pLong roof P R apart
  · exact C32FiveDetour.extend G minimum margin floor stock credit room pLong roof P R apart
  exact C32SixDetour.extend G minimum margin floor stock credit room pLong roof P R apart

#print axioms short
end Erdos556External.TeamC32ShortGeometry
