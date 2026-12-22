module
public meta import Lean.PrivateName
import all C47OrdinaryPathBook
import all Odd23CycleMixed
import all TeamC30Departure
import all Odd23CloseDetour6
import all Odd36CloseDetour14
import all Even22OrdinaryShort

namespace Erdos556External.C47OrdinaryAdvance
open SimpleGraph Erdos556.OddWindows PathExtension TwoPathExtension
set_option autoImplicit false

macro "c47OrdinaryShort%" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `Even22OrdinaryShort
    `Erdos556External.Even22OrdinaryShort.short14))

def ShortDetours : Prop :=
  ∀ {V : Type} [Fintype V] {p r : Nat} (G : SimpleGraph V) (s : Fin 186),
    93≤s.val → Fintype.card V+1=s.val →
    (∀ v,Odd23Ramp.minimumDegree 23 s.val-1≤degree G.Adj v) →
    (∀ D : Set V,D.ncard<Odd23LateRows.links s.val-1 → (G.induce Dᶜ).Connected) →
    4*Odd23Ramp.minimumDegree 23 s.val<s.val+17 →
    16≤p → p≤44 → 3≤r → r≤6 →
    ∀ (P : Path G.Adj (p+1)) (Q : Path G.Adj (r+1)),(∀ a b,P.vertex a≠Q.vertex b) →
      Extends P ∨ OutsideExtension P Q

theorem ordinary (short : ShortDetours) : Odd23CycleMixed.Ordinary := by
  intro V _ G s order later minimum network p P long roof
  classical
  let d := Odd23Ramp.minimumDegree 23 s.val
  have degree := (Odd23DegreeBook.stock s later).1
  have density := (Odd23DegreeBook.stock s later).2
  change 31≤d at degree
  change s.val+9≤4*d at density
  obtain ⟨plan⟩ := C47OrdinaryPathNumbers.ready s later p long roof
  by_contra absent
  rcases TeamC30Departure.route_or_small_components G P plan (by omega) minimum absent network with
    ⟨i,j,gap,near,q,qLong,Q,fresh,enter,leave⟩ | small
  · have longer (r : Nat) (lo : 7≤r) (hi : r+2≤plan.width) (R : Path G.Adj (r+1))
        (apart : ∀ a b,P.vertex a≠R.vertex b) : Extends P ∨ OutsideExtension P R :=
      TeamC32LongDetours.extend G minimum (by omega) P R apart lo (plan.detours r lo hi)
    apply absent
    by_cases rich : s.val+17≤4*d
    · exact Odd36CloseDetour14.close_detour G c47OrdinaryShort% minimum
        (by omega) (by omega) (by omega) qLong P Q fresh longer i j gap near enter leave
    have narrow : 4*Odd23Ramp.minimumDegree 23 s.val<s.val+17 := by omega
    apply Odd23CloseDetour6.close_detour G minimum (by omega) (by omega)
      (by omega) (by omega) qLong P Q fresh _ longer i j gap near enter leave
    intro r low high R apart
    exact short G s later order minimum network narrow long roof low high P R apart
  have ambient : 92≤Fintype.card V := by omega
  rcases BicycleLengthBound.path_length_cases (δ:=d-1) G minimum P absent small with spanning | sparse <;> omega

#print axioms ordinary
end Erdos556External.C47OrdinaryAdvance
