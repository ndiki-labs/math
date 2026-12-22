module
public meta import Lean.PrivateName
import all C30WeakDetourData
import all C32Q5CertificatesRows8

namespace Erdos556External.C30Q5Certificates
open C32WeakDetourData
open C32Q5Certificates (profile)
set_option autoImplicit false
set_option maxRecDepth 32768
set_option maxHeartbeats 0

macro "rowC305At8%" : term => pure (Lean.mkIdent (Lean.mkPrivateNameCore
  `C32Q5CertificatesRows8 `Erdos556External.C32Q5Certificates.row8))

macro "checkC305At8%" : term => pure (Lean.mkIdent (Lean.mkPrivateNameCore
  `C32Q5CertificatesRows8 `Erdos556External.C32Q5Certificates.check8))

private theorem guard8 : ∀ j : Fin 14, eligible (profile 8) (profile j) →
    C30WeakDetourData.Checks (profile 8) (profile j) (rowC305At8% j) := by decide +kernel

theorem choose8 (j : Fin 14) (h : eligible (profile 8) (profile j)) :
    C30WeakDetourData.Certificate (profile 8) (profile j) :=
  C30WeakDetourData.certificate _ _ _ (checkC305At8% j h) (guard8 j h)

macro "rowC305At9%" : term => pure (Lean.mkIdent (Lean.mkPrivateNameCore
  `C32Q5CertificatesRows8 `Erdos556External.C32Q5Certificates.row9))

macro "checkC305At9%" : term => pure (Lean.mkIdent (Lean.mkPrivateNameCore
  `C32Q5CertificatesRows8 `Erdos556External.C32Q5Certificates.check9))

private theorem guard9 : ∀ j : Fin 14, eligible (profile 9) (profile j) →
    C30WeakDetourData.Checks (profile 9) (profile j) (rowC305At9% j) := by decide +kernel

theorem choose9 (j : Fin 14) (h : eligible (profile 9) (profile j)) :
    C30WeakDetourData.Certificate (profile 9) (profile j) :=
  C30WeakDetourData.certificate _ _ _ (checkC305At9% j h) (guard9 j h)

macro "rowC305At10%" : term => pure (Lean.mkIdent (Lean.mkPrivateNameCore
  `C32Q5CertificatesRows8 `Erdos556External.C32Q5Certificates.row10))

macro "checkC305At10%" : term => pure (Lean.mkIdent (Lean.mkPrivateNameCore
  `C32Q5CertificatesRows8 `Erdos556External.C32Q5Certificates.check10))

private theorem guard10 : ∀ j : Fin 14, eligible (profile 10) (profile j) →
    C30WeakDetourData.Checks (profile 10) (profile j) (rowC305At10% j) := by decide +kernel

theorem choose10 (j : Fin 14) (h : eligible (profile 10) (profile j)) :
    C30WeakDetourData.Certificate (profile 10) (profile j) :=
  C30WeakDetourData.certificate _ _ _ (checkC305At10% j h) (guard10 j h)

macro "rowC305At11%" : term => pure (Lean.mkIdent (Lean.mkPrivateNameCore
  `C32Q5CertificatesRows8 `Erdos556External.C32Q5Certificates.row11))

macro "checkC305At11%" : term => pure (Lean.mkIdent (Lean.mkPrivateNameCore
  `C32Q5CertificatesRows8 `Erdos556External.C32Q5Certificates.check11))

private theorem guard11 : ∀ j : Fin 14, eligible (profile 11) (profile j) →
    C30WeakDetourData.Checks (profile 11) (profile j) (rowC305At11% j) := by decide +kernel

theorem choose11 (j : Fin 14) (h : eligible (profile 11) (profile j)) :
    C30WeakDetourData.Certificate (profile 11) (profile j) :=
  C30WeakDetourData.certificate _ _ _ (checkC305At11% j h) (guard11 j h)

end Erdos556External.C30Q5Certificates
