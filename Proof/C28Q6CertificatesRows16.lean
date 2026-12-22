module
public meta import Lean.PrivateName
import all C28WeakDetourData
import all C32Q6CertificatesRows16

namespace Erdos556External.C28Q6Certificates
open C32WeakDetourData
open C32Q6Certificates (profile)
set_option autoImplicit false
set_option maxRecDepth 32768
set_option maxHeartbeats 0

macro "rowC286At16%" : term => pure (Lean.mkIdent (Lean.mkPrivateNameCore
  `C32Q6CertificatesRows16 `Erdos556External.C32Q6Certificates.row16))

macro "checkC286At16%" : term => pure (Lean.mkIdent (Lean.mkPrivateNameCore
  `C32Q6CertificatesRows16 `Erdos556External.C32Q6Certificates.check16))

private theorem guard16 : ∀ j : Fin 26, eligible (profile 16) (profile j) →
    C28WeakDetourData.Checks (profile 16) (profile j) (rowC286At16% j) := by decide +kernel

theorem choose16 (j : Fin 26) (h : eligible (profile 16) (profile j)) :
    C28WeakDetourData.Certificate (profile 16) (profile j) :=
  C28WeakDetourData.certificate _ _ _ (checkC286At16% j h) (guard16 j h)

macro "rowC286At17%" : term => pure (Lean.mkIdent (Lean.mkPrivateNameCore
  `C32Q6CertificatesRows16 `Erdos556External.C32Q6Certificates.row17))

macro "checkC286At17%" : term => pure (Lean.mkIdent (Lean.mkPrivateNameCore
  `C32Q6CertificatesRows16 `Erdos556External.C32Q6Certificates.check17))

private theorem guard17 : ∀ j : Fin 26, eligible (profile 17) (profile j) →
    C28WeakDetourData.Checks (profile 17) (profile j) (rowC286At17% j) := by decide +kernel

theorem choose17 (j : Fin 26) (h : eligible (profile 17) (profile j)) :
    C28WeakDetourData.Certificate (profile 17) (profile j) :=
  C28WeakDetourData.certificate _ _ _ (checkC286At17% j h) (guard17 j h)

macro "rowC286At18%" : term => pure (Lean.mkIdent (Lean.mkPrivateNameCore
  `C32Q6CertificatesRows16 `Erdos556External.C32Q6Certificates.row18))

macro "checkC286At18%" : term => pure (Lean.mkIdent (Lean.mkPrivateNameCore
  `C32Q6CertificatesRows16 `Erdos556External.C32Q6Certificates.check18))

private theorem guard18 : ∀ j : Fin 26, eligible (profile 18) (profile j) →
    C28WeakDetourData.Checks (profile 18) (profile j) (rowC286At18% j) := by decide +kernel

theorem choose18 (j : Fin 26) (h : eligible (profile 18) (profile j)) :
    C28WeakDetourData.Certificate (profile 18) (profile j) :=
  C28WeakDetourData.certificate _ _ _ (checkC286At18% j h) (guard18 j h)

macro "rowC286At19%" : term => pure (Lean.mkIdent (Lean.mkPrivateNameCore
  `C32Q6CertificatesRows16 `Erdos556External.C32Q6Certificates.row19))

macro "checkC286At19%" : term => pure (Lean.mkIdent (Lean.mkPrivateNameCore
  `C32Q6CertificatesRows16 `Erdos556External.C32Q6Certificates.check19))

private theorem guard19 : ∀ j : Fin 26, eligible (profile 19) (profile j) →
    C28WeakDetourData.Checks (profile 19) (profile j) (rowC286At19% j) := by decide +kernel

theorem choose19 (j : Fin 26) (h : eligible (profile 19) (profile j)) :
    C28WeakDetourData.Certificate (profile 19) (profile j) :=
  C28WeakDetourData.certificate _ _ _ (checkC286At19% j h) (guard19 j h)

end Erdos556External.C28Q6Certificates
