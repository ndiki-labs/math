module
public meta import Lean.PrivateName
import all C43WeakDetourData
import all C32Q6CertificatesRows8

namespace Erdos556External.C43Q6Certificates
open C32WeakDetourData
open C32Q6Certificates (profile)
set_option autoImplicit false
set_option maxRecDepth 32768
set_option maxHeartbeats 0

macro "rowC306At8%" : term => pure (Lean.mkIdent (Lean.mkPrivateNameCore
  `C32Q6CertificatesRows8 `Erdos556External.C32Q6Certificates.row8))

macro "checkC306At8%" : term => pure (Lean.mkIdent (Lean.mkPrivateNameCore
  `C32Q6CertificatesRows8 `Erdos556External.C32Q6Certificates.check8))

private theorem guard8 : ∀ j : Fin 26, eligible (profile 8) (profile j) →
    C43WeakDetourData.Checks (profile 8) (profile j) (rowC306At8% j) := by decide +kernel

theorem choose8 (j : Fin 26) (h : eligible (profile 8) (profile j)) :
    C43WeakDetourData.Certificate (profile 8) (profile j) :=
  C43WeakDetourData.certificate _ _ _ (checkC306At8% j h) (guard8 j h)

macro "rowC306At9%" : term => pure (Lean.mkIdent (Lean.mkPrivateNameCore
  `C32Q6CertificatesRows8 `Erdos556External.C32Q6Certificates.row9))

macro "checkC306At9%" : term => pure (Lean.mkIdent (Lean.mkPrivateNameCore
  `C32Q6CertificatesRows8 `Erdos556External.C32Q6Certificates.check9))

private theorem guard9 : ∀ j : Fin 26, eligible (profile 9) (profile j) →
    C43WeakDetourData.Checks (profile 9) (profile j) (rowC306At9% j) := by decide +kernel

theorem choose9 (j : Fin 26) (h : eligible (profile 9) (profile j)) :
    C43WeakDetourData.Certificate (profile 9) (profile j) :=
  C43WeakDetourData.certificate _ _ _ (checkC306At9% j h) (guard9 j h)

macro "rowC306At10%" : term => pure (Lean.mkIdent (Lean.mkPrivateNameCore
  `C32Q6CertificatesRows8 `Erdos556External.C32Q6Certificates.row10))

macro "checkC306At10%" : term => pure (Lean.mkIdent (Lean.mkPrivateNameCore
  `C32Q6CertificatesRows8 `Erdos556External.C32Q6Certificates.check10))

private theorem guard10 : ∀ j : Fin 26, eligible (profile 10) (profile j) →
    C43WeakDetourData.Checks (profile 10) (profile j) (rowC306At10% j) := by decide +kernel

theorem choose10 (j : Fin 26) (h : eligible (profile 10) (profile j)) :
    C43WeakDetourData.Certificate (profile 10) (profile j) :=
  C43WeakDetourData.certificate _ _ _ (checkC306At10% j h) (guard10 j h)

macro "rowC306At11%" : term => pure (Lean.mkIdent (Lean.mkPrivateNameCore
  `C32Q6CertificatesRows8 `Erdos556External.C32Q6Certificates.row11))

macro "checkC306At11%" : term => pure (Lean.mkIdent (Lean.mkPrivateNameCore
  `C32Q6CertificatesRows8 `Erdos556External.C32Q6Certificates.check11))

private theorem guard11 : ∀ j : Fin 26, eligible (profile 11) (profile j) →
    C43WeakDetourData.Checks (profile 11) (profile j) (rowC306At11% j) := by decide +kernel

theorem choose11 (j : Fin 26) (h : eligible (profile 11) (profile j)) :
    C43WeakDetourData.Certificate (profile 11) (profile j) :=
  C43WeakDetourData.certificate _ _ _ (checkC306At11% j h) (guard11 j h)

end Erdos556External.C43Q6Certificates
