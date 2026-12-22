module
public meta import Lean.PrivateName
import all TeamC42Bicycle
import all Even21CloseDetour7
import all Even21ThreeDetour7
import all Even21FourDetour7
import all Even21FiveDetour7
import all Even21SixDetour7
import all Even21StrongThreeDetour
import all Even21StrongFourDetour
import all Even21StrongSixDetour
import all Even22OrdinaryShort
import all Even21ShortConnectivity

namespace Erdos556External.TeamC42Ordinary

open SimpleGraph Erdos556.OddWindows PathExtension TwoPathExtension
set_option autoImplicit false

macro "c42Historic%" name:ident : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `Even22OrdinaryShort name.getId))

def StrongFive : Prop :=
  ∀ {V : Type} [Fintype V] {p δ : Nat} (G : SimpleGraph V),
    (∀ v,δ≤degree G.Adj v) → Fintype.card V+11≤4*δ → 32≤δ → 14≤p → p≤39 →
    ∀ (P : Path G.Adj (p+1)) (Q : Path G.Adj 6),(∀ i j,P.vertex i≠Q.vertex j) →
    Extends P ∨ OutsideExtension P Q

theorem short : TeamC42Bicycle.Short := by
  intro V _ δ p links margin G minimum floor marginFloor dense payment connected P lo hi
  exact Even21ShortConnectivity.extend G minimum floor marginFloor dense payment connected P lo (by omega)

theorem close (strongFive : StrongFive) : TeamC42Bicycle.Closer := by
  intro V _ s d links p q span G minimum floor size margin stock connected weakLinks pLong roof qLong
    P Q apart longer i j gap near enter leave
  by_cases rich : s+17≤4*d
  · exact Even22OrdinaryShort.ordinaryClose G minimum floor (by omega)
      (Or.inl (by omega)) (by omega) (by omega) qLong P Q apart longer i j gap near enter leave
  by_cases medium : s+13≤4*d ∧ 36≤d
  · exact Even22CloseDetour10.close_detour G
      (c42Historic% Erdos556External.Even22OrdinaryShort.short10) minimum (by omega)
      (by omega) (by omega) (by omega) qLong P Q apart longer i j gap near enter leave
  by_cases strong : s+14≤4*d ∧ 33≤d
  · have dense : Fintype.card V+11≤4*(d-1) := by omega
    have ample : 32≤d-1 := by omega
    apply Even21CloseDetour7.close_detour G minimum margin ample (by omega) roof qLong P Q apart
      _ longer i j gap near enter leave
    intro r low high R fresh
    rcases (show r=3 ∨ r=4 ∨ r=5 ∨ r=6 by omega) with rfl|rfl|rfl|rfl
    · exact Even21StrongThreeDetour.extend G minimum dense ample pLong roof P R fresh
    · exact Even21StrongFourDetour.extend G minimum dense ample pLong roof P R fresh
    · exact strongFive G minimum dense ample pLong roof P R fresh
    exact Even21StrongSixDetour.extend G minimum dense ample pLong roof P R fresh
  have ample : 36≤d-1 := by
    unfold C42CyclicOrderNumbers.Stock at stock
    omega
  have width : 26≤links := weakLinks (by omega)
  apply Even21CloseDetour7.close_detour G minimum margin (by omega) (by omega) roof qLong P Q apart
    _ longer i j gap near enter leave
  intro r low high R fresh
  rcases (show r=3 ∨ r=4 ∨ r=5 ∨ r=6 by omega) with rfl|rfl|rfl|rfl
  · exact Even21ThreeDetour7.extend G minimum margin ample pLong roof
      (fun D small=>connected D (by omega)) P R fresh
  · exact Even21FourDetour7.extend G minimum margin ample pLong roof P R fresh
  · exact Even21FiveDetour7.extend G minimum margin ample pLong roof P R fresh
  exact Even21SixDetour7.extend G minimum margin ample pLong roof P R fresh

#print axioms short
#print axioms close
end Erdos556External.TeamC42Ordinary
