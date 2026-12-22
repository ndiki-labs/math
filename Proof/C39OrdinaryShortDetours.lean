module
import all C39OrdinaryAdvance
import all C45ThreeDetour
import all C39FourDetour
import all C39WeakDetour
import all C39Q5CertificatesChoose
import all C39Q6CertificatesChoose

namespace Erdos556External.C39OrdinaryShortDetours
open SimpleGraph Erdos556.OddWindows PathExtension TwoPathExtension
set_option autoImplicit false

private def Budget (s : Nat) : Prop :=
  let d := Odd19Ramp.minimumDegree 19 s
  let m := 4*d-s-3
  let links := Odd19LateRows.links s-1
  s+17≤4*d ∨
    (5≤m ∧ 27≤d-1 ∧ 38≤d-1+m ∧ 67≤2*(d-1)+m ∧ 19≤links+m)

private instance (s : Nat) : Decidable (Budget s) := by
  unfold Budget
  infer_instance

private theorem budget (s : Fin 154) (later : 77≤s.val) : Budget s.val := by
  have rows : ∀ j : Fin 154,77≤j.val → Budget j.val := by decide +kernel
  exact rows s later

theorem short : C39OrdinaryAdvance.ShortDetours := by
  intro V _ p r G s later order minimum network narrow long roof low high P Q apart
  let d := Odd19Ramp.minimumDegree 19 s.val
  let k := Odd19LateRows.links s.val
  let m := 4*d-s.val-3
  have entry := budget s later
  change s.val+17≤4*d ∨
    (5≤m ∧ 27≤d-1 ∧ 38≤d-1+m ∧ 67≤2*(d-1)+m ∧ 19≤k-1+m) at entry
  obtain ⟨floor,stock,credit,heavy,payment⟩ := entry.resolve_left (by omega)
  have margin : Fintype.card V+m≤4*(d-1) := by dsimp [m];omega
  have cases : r=3 ∨ r=4 ∨ r=5 ∨ r=6 := by omega
  rcases cases with rfl|rfl|rfl|rfl
  · exact C45ThreeDetour.extend G minimum margin floor (by omega) payment long (by omega) network P Q apart
  · exact C39FourDetour.extend G minimum margin (by omega) stock credit long (by omega) P Q apart
  · exact C39WeakDetour.extend G (by decide) (by decide) C39Q5Certificates.choose
      minimum margin stock credit heavy long (by omega) P Q apart
  exact C39WeakDetour.extend G (by decide) (by decide) C39Q6Certificates.choose
    minimum margin stock credit heavy long (by omega) P Q apart

#print axioms short
end Erdos556External.C39OrdinaryShortDetours
