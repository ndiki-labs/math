module
import all C30WeakDetour
import all C30Q5CertificatesChoose
import all C30Q6CertificatesChoose
import all TeamC30ShortGeometry

namespace Erdos556External.TeamC30RemainingDetours
set_option autoImplicit false

theorem geometric : TeamC30ShortGeometry.RemainingDetours := by
  intro V _ p r δ surplus G minimum margin stock floor credit heavy long roof rangeLo rangeHi P R apart
  have cases : r=5 ∨ r=6 := by omega
  rcases cases with rfl|rfl
  · exact C30WeakDetour.extend G (by decide) (by decide) C30Q5Certificates.choose
      minimum margin stock credit heavy long roof P R apart
  exact C30WeakDetour.extend G (by decide) (by decide) C30Q6Certificates.choose
      minimum margin stock credit heavy long roof P R apart

#print axioms geometric
end Erdos556External.TeamC30RemainingDetours
