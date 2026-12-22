module
import all C43OrdinaryAdvance
import all C45ThreeDetour
import all C43FourDetour
import all C43WeakDetour
import all C43Q5CertificatesChoose
import all C43Q6CertificatesChoose

namespace Erdos556External.C43OrdinaryShortDetours
open SimpleGraph Erdos556.OddWindows PathExtension TwoPathExtension
set_option autoImplicit false

private def Budget (s : Nat) : Prop :=
  let d := Odd21Ramp.minimumDegree 21 s
  let m := 4*d-s-3
  let links := Odd21LateRows.links s-1
  s+17≤4*d ∨
    (5≤m ∧ 28≤d-1 ∧ 40≤d-1+m ∧ 69≤2*(d-1)+m ∧ 19≤links+m)

private instance (s : Nat) : Decidable (Budget s) := by
  unfold Budget
  infer_instance

private theorem budget (s : Fin 170) (later : 85≤s.val) : Budget s.val := by
  have rows : ∀ j : Fin 170,85≤j.val → Budget j.val := by decide +kernel
  exact rows s later

theorem short : C43OrdinaryAdvance.ShortDetours := by
  intro V _ p r G s later order minimum network narrow long roof low high P Q apart
  let d := Odd21Ramp.minimumDegree 21 s.val
  let k := Odd21LateRows.links s.val
  let m := 4*d-s.val-3
  have entry := budget s later
  change s.val+17≤4*d ∨
    (5≤m ∧ 28≤d-1 ∧ 40≤d-1+m ∧ 69≤2*(d-1)+m ∧ 19≤k-1+m) at entry
  obtain ⟨floor,stock,credit,heavy,payment⟩ := entry.resolve_left (by omega)
  have margin : Fintype.card V+m≤4*(d-1) := by dsimp [m];omega
  have cases : r=3 ∨ r=4 ∨ r=5 ∨ r=6 := by omega
  rcases cases with rfl|rfl|rfl|rfl
  · exact C45ThreeDetour.extend G minimum margin floor (by omega) payment long (by omega) network P Q apart
  · exact C43FourDetour.extend G minimum margin (by omega) stock credit long (by omega) P Q apart
  · exact C43WeakDetour.extend G (by decide) (by decide) C43Q5Certificates.choose
      minimum margin stock credit heavy long (by omega) P Q apart
  exact C43WeakDetour.extend G (by decide) (by decide) C43Q6Certificates.choose
    minimum margin stock credit heavy long (by omega) P Q apart

#print axioms short
end Erdos556External.C43OrdinaryShortDetours
