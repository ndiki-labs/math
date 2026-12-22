module
import all C47OrdinaryAdvance
import all Odd23ExpandedThreeDetour
import all Odd24Strong11ThreeDetour
import all C47FourDetour
import all C47WeakDetour
import all C47Q5CertificatesChoose
import all C47Q6CertificatesChoose

namespace Erdos556External.C47OrdinaryShortDetours
open SimpleGraph Erdos556.OddWindows PathExtension TwoPathExtension
set_option autoImplicit false

private def Budget (s : Nat) : Prop :=
  let d := Odd23Ramp.minimumDegree 23 s
  let m := 4*d-s-3
  let links := Odd23LateRows.links s-1
  s+17≤4*d ∨
    (6≤m ∧ 30≤d-1 ∧ 42≤d-1+m ∧ 72≤2*(d-1)+m ∧
      (m<10 ∨ d-1<31 → 30≤links+m) ∧ (d-1<37 → 9≤m) ∧ (m=6 → 36≤d-1))

private instance (s : Nat) : Decidable (Budget s) := by
  unfold Budget
  infer_instance

private theorem budget (s : Fin 186) (later : 93≤s.val) : Budget s.val := by
  have rows : ∀ j : Fin 186,93≤j.val → Budget j.val := by decide +kernel
  exact rows s later

theorem short : C47OrdinaryAdvance.ShortDetours := by
  intro V _ p r G s later order minimum network narrow long roof low high P Q apart
  let d := Odd23Ramp.minimumDegree 23 s.val
  let k := Odd23LateRows.links s.val
  let m := 4*d-s.val-3
  have entry := budget s later
  change s.val+17≤4*d ∨
    (6≤m ∧ 30≤d-1 ∧ 42≤d-1+m ∧ 72≤2*(d-1)+m ∧
      (m<10 ∨ d-1<31 → 30≤k-1+m) ∧ (d-1<37 → 9≤m) ∧ (m=6 → 36≤d-1)) at entry
  obtain ⟨floor,stock,credit,heavy,payment,medium,border⟩ := entry.resolve_left (by omega)
  have margin : Fintype.card V+m≤4*(d-1) := by dsimp [m];omega
  have cases : r=3 ∨ r=4 ∨ r=5 ∨ r=6 := by omega
  rcases cases with rfl|rfl|rfl|rfl
  · by_cases strong : 10≤m ∧ 31≤d-1
    · exact Odd24Strong11ThreeDetour.extend G minimum (by omega) strong.2 (by omega) (by omega) P Q apart
    have fee : 30≤k-1+m := payment (by omega)
    exact Odd23ExpandedThreeDetour.extend G minimum margin floor stock medium
      (by omega) border fee (by omega) roof network P Q apart
  · exact C47FourDetour.extend G minimum margin (by omega) stock credit long roof P Q apart
  · exact C47WeakDetour.extend G (by decide) (by decide) C47Q5Certificates.choose
      minimum margin stock credit heavy long roof P Q apart
  exact C47WeakDetour.extend G (by decide) (by decide) C47Q6Certificates.choose
    minimum margin stock credit heavy long roof P Q apart

#print axioms short
end Erdos556External.C47OrdinaryShortDetours
