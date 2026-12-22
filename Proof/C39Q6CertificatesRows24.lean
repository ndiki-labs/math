module
public meta import Lean.PrivateName
import all C39WeakDetourData
import all C32Q6CertificatesRows24

namespace Erdos556External.C39Q6Certificates
open C32WeakDetourData
open C32Q6Certificates (profile)
set_option autoImplicit false
set_option maxRecDepth 32768
set_option maxHeartbeats 0

macro "rowC396At24%" : term => pure (Lean.mkIdent (Lean.mkPrivateNameCore
  `C32Q6CertificatesRows24 `Erdos556External.C32Q6Certificates.row24))

macro "checkC396At24%" : term => pure (Lean.mkIdent (Lean.mkPrivateNameCore
  `C32Q6CertificatesRows24 `Erdos556External.C32Q6Certificates.check24))

private theorem guard24 : ∀ j : Fin 26, eligible (profile 24) (profile j) →
    C39WeakDetourData.Checks (profile 24) (profile j) (rowC396At24% j) := by decide +kernel

theorem choose24 (j : Fin 26) (h : eligible (profile 24) (profile j)) :
    C39WeakDetourData.Certificate (profile 24) (profile j) :=
  C39WeakDetourData.certificate _ _ _ (checkC396At24% j h) (guard24 j h)

macro "rowC396At25%" : term => pure (Lean.mkIdent (Lean.mkPrivateNameCore
  `C32Q6CertificatesRows24 `Erdos556External.C32Q6Certificates.row25))

macro "checkC396At25%" : term => pure (Lean.mkIdent (Lean.mkPrivateNameCore
  `C32Q6CertificatesRows24 `Erdos556External.C32Q6Certificates.check25))

private theorem guard25 : ∀ j : Fin 26, eligible (profile 25) (profile j) →
    C39WeakDetourData.Checks (profile 25) (profile j) (rowC396At25% j) := by decide +kernel

theorem choose25 (j : Fin 26) (h : eligible (profile 25) (profile j)) :
    C39WeakDetourData.Certificate (profile 25) (profile j) :=
  C39WeakDetourData.certificate _ _ _ (checkC396At25% j h) (guard25 j h)

end Erdos556External.C39Q6Certificates
