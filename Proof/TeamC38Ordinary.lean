module
public meta import Lean.PrivateName
import all TeamC38Bicycle
import all C38CloseDetour
import all C38ThreeDetour
import all C38FiveProof
import all C38SixProof
import all Even22OrdinaryShort

namespace Erdos556External.TeamC38Ordinary
open SimpleGraph Erdos556.OddWindows PathExtension TwoPathExtension
set_option autoImplicit false

macro "c38OrdinaryHistorical%" name:ident : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `Even22OrdinaryShort name.getId))

def Four : Prop :=
  ∀ {V : Type} [Fintype V] {p δ surplus : Nat} (G : SimpleGraph V),
    (∀ x,δ≤degree G.Adj x) → Fintype.card V+surplus≤4*δ →
    6≤surplus → 39≤δ+surplus → 27≤δ → 14≤p → p≤35 →
    ∀ (P : Path G.Adj (p+1)) (Q : Path G.Adj 5),
      (∀ i j,P.vertex i≠Q.vertex j) → Extends P ∨ OutsideExtension P Q

theorem close (four : Four) : TeamC38Bicycle.Closer := by
  intro V _ s d links p q span G minimum floor size margin stock connected linkBudget pLong roof qLong
    P Q apart longer i j gap near enter leave
  by_cases rich : s+17≤4*d
  · exact Odd36CloseDetour14.close_detour G
      (c38OrdinaryHistorical% Erdos556External.Even22OrdinaryShort.short14) minimum (by omega)
      (by omega) (by omega) qLong P Q apart longer i j gap near enter leave
  let δ := d-1
  let surplus := 4*δ-Fintype.card V
  have dense : Fintype.card V+surplus≤4*δ := by dsimp [surplus,δ];omega
  have six : 6≤surplus := by dsimp [surplus,δ];omega
  have degreeFloor : 27≤δ := by unfold C38CyclicOrderNumbers.Stock at stock;dsimp [δ];omega
  have credit : 39≤δ+surplus := by unfold C38CyclicOrderNumbers.Stock at stock;dsimp [δ,surplus];omega
  have border : surplus=6 → 36≤δ := by unfold C38CyclicOrderNumbers.Stock at stock;dsimp [δ,surplus];omega
  have payment : 30≤links-1+surplus := by dsimp [δ,surplus];omega
  apply C38CloseDetour.close_detour G minimum margin degreeFloor (by omega) roof qLong P Q apart
    _ longer i j gap near enter leave
  intro r low high R fresh
  rcases (show r=3 ∨ r=4 ∨ r=5 ∨ r=6 by omega) with rfl|rfl|rfl|rfl
  · exact C38ThreeDetour.extend G minimum dense six degreeFloor credit border payment pLong roof connected P R fresh
  · exact four G minimum dense six credit degreeFloor pLong roof P R fresh
  · exact C38FiveDetour.extend G minimum dense six degreeFloor credit pLong roof P R fresh
  exact C38SixDetour.extend G minimum dense six degreeFloor credit pLong roof P R fresh

#print axioms close
end Erdos556External.TeamC38Ordinary
