module
public meta import Lean.PrivateName
import all C39WeakDetourData
import all C32Q5CertificatesRows8

namespace Erdos556External.C39Q5Certificates
open C32WeakDetourData
open C32Q5Certificates (profile)
set_option autoImplicit false
set_option maxRecDepth 32768
set_option maxHeartbeats 0

macro "rowC395At8%" : term => pure (Lean.mkIdent (Lean.mkPrivateNameCore
  `C32Q5CertificatesRows8 `Erdos556External.C32Q5Certificates.row8))

macro "checkC395At8%" : term => pure (Lean.mkIdent (Lean.mkPrivateNameCore
  `C32Q5CertificatesRows8 `Erdos556External.C32Q5Certificates.check8))

private theorem guard8 : ∀ j : Fin 14, eligible (profile 8) (profile j) →
    C39WeakDetourData.Checks (profile 8) (profile j) (rowC395At8% j) := by decide +kernel

theorem choose8 (j : Fin 14) (h : eligible (profile 8) (profile j)) :
    C39WeakDetourData.Certificate (profile 8) (profile j) :=
  C39WeakDetourData.certificate _ _ _ (checkC395At8% j h) (guard8 j h)

macro "rowC395At9%" : term => pure (Lean.mkIdent (Lean.mkPrivateNameCore
  `C32Q5CertificatesRows8 `Erdos556External.C32Q5Certificates.row9))

macro "checkC395At9%" : term => pure (Lean.mkIdent (Lean.mkPrivateNameCore
  `C32Q5CertificatesRows8 `Erdos556External.C32Q5Certificates.check9))

private theorem guard9 : ∀ j : Fin 14, eligible (profile 9) (profile j) →
    C39WeakDetourData.Checks (profile 9) (profile j) (rowC395At9% j) := by decide +kernel

theorem choose9 (j : Fin 14) (h : eligible (profile 9) (profile j)) :
    C39WeakDetourData.Certificate (profile 9) (profile j) :=
  C39WeakDetourData.certificate _ _ _ (checkC395At9% j h) (guard9 j h)

macro "rowC395At10%" : term => pure (Lean.mkIdent (Lean.mkPrivateNameCore
  `C32Q5CertificatesRows8 `Erdos556External.C32Q5Certificates.row10))

macro "checkC395At10%" : term => pure (Lean.mkIdent (Lean.mkPrivateNameCore
  `C32Q5CertificatesRows8 `Erdos556External.C32Q5Certificates.check10))

private theorem guard10 : ∀ j : Fin 14, eligible (profile 10) (profile j) →
    C39WeakDetourData.Checks (profile 10) (profile j) (rowC395At10% j) := by decide +kernel

theorem choose10 (j : Fin 14) (h : eligible (profile 10) (profile j)) :
    C39WeakDetourData.Certificate (profile 10) (profile j) :=
  C39WeakDetourData.certificate _ _ _ (checkC395At10% j h) (guard10 j h)

macro "rowC395At11%" : term => pure (Lean.mkIdent (Lean.mkPrivateNameCore
  `C32Q5CertificatesRows8 `Erdos556External.C32Q5Certificates.row11))

macro "checkC395At11%" : term => pure (Lean.mkIdent (Lean.mkPrivateNameCore
  `C32Q5CertificatesRows8 `Erdos556External.C32Q5Certificates.check11))

private theorem guard11 : ∀ j : Fin 14, eligible (profile 11) (profile j) →
    C39WeakDetourData.Checks (profile 11) (profile j) (rowC395At11% j) := by decide +kernel

theorem choose11 (j : Fin 14) (h : eligible (profile 11) (profile j)) :
    C39WeakDetourData.Certificate (profile 11) (profile j) :=
  C39WeakDetourData.certificate _ _ _ (checkC395At11% j h) (guard11 j h)

end Erdos556External.C39Q5Certificates
