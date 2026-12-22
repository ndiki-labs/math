module
public meta import Lean.PrivateName
import all TeamC40Bicycle
import all Even20CloseDetour6
import all Even20ThreeDetour6
import all Even20FourDetour6
import all Even21StrongFiveDetour
import all Even21CloseDetour7
import all Even21ThreeDetour7
import all Even21FourDetour7
import all Even21FiveDetour7
import all Even21SixDetour7
import all Even21StrongThreeDetour
import all Even21StrongFourDetour
import all Even21StrongSixDetour
import all Even22OrdinaryShort
import all Even20ShortConnectivity

namespace Erdos556External.TeamC40Ordinary

open SimpleGraph Erdos556.OddWindows PathExtension TwoPathExtension
set_option autoImplicit false

macro "c40Historic%" name:ident : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `Even22OrdinaryShort name.getId))

def Detour (q : Nat) : Prop :=
  ∀ {V : Type} [Fintype V] {p δ : Nat} (G : SimpleGraph V),
    (∀ v,δ≤degree G.Adj v) → Fintype.card V+6≤4*δ → 36≤δ → 14≤p → p≤37 →
    ∀ (P : Path G.Adj (p+1)) (Q : Path G.Adj (q+1)),(∀ i j,P.vertex i≠Q.vertex j) →
    Extends P ∨ OutsideExtension P Q

theorem short : TeamC40Bicycle.Short := by
  intro V _ δ p links margin G minimum floor marginFloor dense payment connected P lo hi
  exact Even20ShortConnectivity.extend G minimum floor marginFloor dense payment connected P lo (by omega)

theorem close (five : Detour 5) (six : Detour 6) : TeamC40Bicycle.Closer := by
  intro V _ s d links p q span G minimum floor size margin stock connected weakLinks pLong roof qLong
    P Q apart longer i j gap near enter leave
  by_cases rich : s+17≤4*d
  · exact Odd36CloseDetour14.close_detour G
      (c40Historic% Erdos556External.Even22OrdinaryShort.short14) minimum (by omega)
      (by omega) (by omega) qLong P Q apart longer i j gap near enter leave
  by_cases medium : s+13≤4*d ∧ 36≤d
  · exact Even22CloseDetour10.close_detour G
      (c40Historic% Erdos556External.Even22OrdinaryShort.short10) minimum (by omega)
      (by omega) (by omega) (by omega) qLong P Q apart longer i j gap near enter leave
  by_cases strong : s+14≤4*d ∧ 33≤d
  · have dense : Fintype.card V+11≤4*(d-1) := by omega
    have ample : 32≤d-1 := by omega
    apply Even20CloseDetour6.close_detour G minimum margin ample (by omega) roof qLong P Q apart
      _ longer i j gap near enter leave
    intro r low high R fresh
    rcases (show r=3 ∨ r=4 ∨ r=5 ∨ r=6 by omega) with rfl|rfl|rfl|rfl
    · exact Even21StrongThreeDetour.extend G minimum dense ample pLong (by omega) P R fresh
    · exact Even21StrongFourDetour.extend G minimum dense ample pLong (by omega) P R fresh
    · exact Even21StrongFiveDetour.extend G minimum dense ample pLong (by omega) P R fresh
    exact Even21StrongSixDetour.extend G minimum dense ample pLong (by omega) P R fresh
  have ample : 36≤d-1 := by
    unfold C40CyclicOrderNumbers.Stock at stock
    omega
  have width : 26≤links := weakLinks (by omega)
  by_cases retained : Fintype.card V+7≤4*(d-1)
  · apply Even21CloseDetour7.close_detour G minimum retained (by omega) (by omega) (by omega) qLong P Q apart
      _ longer i j gap near enter leave
    intro r low high R fresh
    rcases (show r=3 ∨ r=4 ∨ r=5 ∨ r=6 by omega) with rfl|rfl|rfl|rfl
    · exact Even21ThreeDetour7.extend G minimum retained ample pLong (by omega)
        (fun D small=>connected D (by omega)) P R fresh
    · exact Even21FourDetour7.extend G minimum retained ample pLong (by omega) P R fresh
    · exact Even21FiveDetour7.extend G minimum retained ample pLong (by omega) P R fresh
    exact Even21SixDetour7.extend G minimum retained ample pLong (by omega) P R fresh
  apply Even20CloseDetour6.close_detour G minimum margin (by omega) (by omega) roof qLong P Q apart
    _ longer i j gap near enter leave
  intro r low high R fresh
  rcases (show r=3 ∨ r=4 ∨ r=5 ∨ r=6 by omega) with rfl|rfl|rfl|rfl
  · exact Even20ThreeDetour6.extend G minimum margin ample pLong roof
      (fun D small=>connected D (by omega)) P R fresh
  · exact Even20FourDetour6.extend G minimum margin ample pLong roof P R fresh
  · exact five G minimum margin ample pLong roof P R fresh
  exact six G minimum margin ample pLong roof P R fresh

#print axioms short
#print axioms close
end Erdos556External.TeamC40Ordinary
