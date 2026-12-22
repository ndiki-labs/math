module
public meta import Lean.PrivateName
import all C37WeakDetourData
import all C32Q6CertificatesRows16

namespace Erdos556External.C37Q6Certificates
open C32WeakDetourData
open C32Q6Certificates (profile)
set_option autoImplicit false
set_option maxRecDepth 32768
set_option maxHeartbeats 0

macro "rowC376At16%" : term => pure (Lean.mkIdent (Lean.mkPrivateNameCore
  `C32Q6CertificatesRows16 `Erdos556External.C32Q6Certificates.row16))

macro "checkC376At16%" : term => pure (Lean.mkIdent (Lean.mkPrivateNameCore
  `C32Q6CertificatesRows16 `Erdos556External.C32Q6Certificates.check16))

private theorem guard16 : ∀ j : Fin 26, eligible (profile 16) (profile j) →
    C37WeakDetourData.Checks (profile 16) (profile j) (rowC376At16% j) := by decide +kernel

theorem choose16 (j : Fin 26) (h : eligible (profile 16) (profile j)) :
    C37WeakDetourData.Certificate (profile 16) (profile j) :=
  C37WeakDetourData.certificate _ _ _ (checkC376At16% j h) (guard16 j h)

macro "rowC376At17%" : term => pure (Lean.mkIdent (Lean.mkPrivateNameCore
  `C32Q6CertificatesRows16 `Erdos556External.C32Q6Certificates.row17))

macro "checkC376At17%" : term => pure (Lean.mkIdent (Lean.mkPrivateNameCore
  `C32Q6CertificatesRows16 `Erdos556External.C32Q6Certificates.check17))

private theorem guard17 : ∀ j : Fin 26, eligible (profile 17) (profile j) →
    C37WeakDetourData.Checks (profile 17) (profile j) (rowC376At17% j) := by decide +kernel

theorem choose17 (j : Fin 26) (h : eligible (profile 17) (profile j)) :
    C37WeakDetourData.Certificate (profile 17) (profile j) :=
  C37WeakDetourData.certificate _ _ _ (checkC376At17% j h) (guard17 j h)

macro "rowC376At18%" : term => pure (Lean.mkIdent (Lean.mkPrivateNameCore
  `C32Q6CertificatesRows16 `Erdos556External.C32Q6Certificates.row18))

macro "checkC376At18%" : term => pure (Lean.mkIdent (Lean.mkPrivateNameCore
  `C32Q6CertificatesRows16 `Erdos556External.C32Q6Certificates.check18))

private theorem guard18 : ∀ j : Fin 26, eligible (profile 18) (profile j) →
    C37WeakDetourData.Checks (profile 18) (profile j) (rowC376At18% j) := by decide +kernel

theorem choose18 (j : Fin 26) (h : eligible (profile 18) (profile j)) :
    C37WeakDetourData.Certificate (profile 18) (profile j) :=
  C37WeakDetourData.certificate _ _ _ (checkC376At18% j h) (guard18 j h)

macro "rowC376At19%" : term => pure (Lean.mkIdent (Lean.mkPrivateNameCore
  `C32Q6CertificatesRows16 `Erdos556External.C32Q6Certificates.row19))

macro "checkC376At19%" : term => pure (Lean.mkIdent (Lean.mkPrivateNameCore
  `C32Q6CertificatesRows16 `Erdos556External.C32Q6Certificates.check19))

private theorem guard19 : ∀ j : Fin 26, eligible (profile 19) (profile j) →
    C37WeakDetourData.Checks (profile 19) (profile j) (rowC376At19% j) := by decide +kernel

theorem choose19 (j : Fin 26) (h : eligible (profile 19) (profile j)) :
    C37WeakDetourData.Certificate (profile 19) (profile j) :=
  C37WeakDetourData.certificate _ _ _ (checkC376At19% j h) (guard19 j h)

end Erdos556External.C37Q6Certificates
