module
public meta import Lean.PrivateName
import all C39WeakDetourData
import all C32Q5CertificatesRows4

namespace Erdos556External.C39Q5Certificates
open C32WeakDetourData
open C32Q5Certificates (profile)
set_option autoImplicit false
set_option maxRecDepth 32768
set_option maxHeartbeats 0

macro "rowC395At4%" : term => pure (Lean.mkIdent (Lean.mkPrivateNameCore
  `C32Q5CertificatesRows4 `Erdos556External.C32Q5Certificates.row4))

macro "checkC395At4%" : term => pure (Lean.mkIdent (Lean.mkPrivateNameCore
  `C32Q5CertificatesRows4 `Erdos556External.C32Q5Certificates.check4))

private theorem guard4 : ∀ j : Fin 14, eligible (profile 4) (profile j) →
    C39WeakDetourData.Checks (profile 4) (profile j) (rowC395At4% j) := by decide +kernel

theorem choose4 (j : Fin 14) (h : eligible (profile 4) (profile j)) :
    C39WeakDetourData.Certificate (profile 4) (profile j) :=
  C39WeakDetourData.certificate _ _ _ (checkC395At4% j h) (guard4 j h)

macro "rowC395At5%" : term => pure (Lean.mkIdent (Lean.mkPrivateNameCore
  `C32Q5CertificatesRows4 `Erdos556External.C32Q5Certificates.row5))

macro "checkC395At5%" : term => pure (Lean.mkIdent (Lean.mkPrivateNameCore
  `C32Q5CertificatesRows4 `Erdos556External.C32Q5Certificates.check5))

private theorem guard5 : ∀ j : Fin 14, eligible (profile 5) (profile j) →
    C39WeakDetourData.Checks (profile 5) (profile j) (rowC395At5% j) := by decide +kernel

theorem choose5 (j : Fin 14) (h : eligible (profile 5) (profile j)) :
    C39WeakDetourData.Certificate (profile 5) (profile j) :=
  C39WeakDetourData.certificate _ _ _ (checkC395At5% j h) (guard5 j h)

macro "rowC395At6%" : term => pure (Lean.mkIdent (Lean.mkPrivateNameCore
  `C32Q5CertificatesRows4 `Erdos556External.C32Q5Certificates.row6))

macro "checkC395At6%" : term => pure (Lean.mkIdent (Lean.mkPrivateNameCore
  `C32Q5CertificatesRows4 `Erdos556External.C32Q5Certificates.check6))

private theorem guard6 : ∀ j : Fin 14, eligible (profile 6) (profile j) →
    C39WeakDetourData.Checks (profile 6) (profile j) (rowC395At6% j) := by decide +kernel

theorem choose6 (j : Fin 14) (h : eligible (profile 6) (profile j)) :
    C39WeakDetourData.Certificate (profile 6) (profile j) :=
  C39WeakDetourData.certificate _ _ _ (checkC395At6% j h) (guard6 j h)

macro "rowC395At7%" : term => pure (Lean.mkIdent (Lean.mkPrivateNameCore
  `C32Q5CertificatesRows4 `Erdos556External.C32Q5Certificates.row7))

macro "checkC395At7%" : term => pure (Lean.mkIdent (Lean.mkPrivateNameCore
  `C32Q5CertificatesRows4 `Erdos556External.C32Q5Certificates.check7))

private theorem guard7 : ∀ j : Fin 14, eligible (profile 7) (profile j) →
    C39WeakDetourData.Checks (profile 7) (profile j) (rowC395At7% j) := by decide +kernel

theorem choose7 (j : Fin 14) (h : eligible (profile 7) (profile j)) :
    C39WeakDetourData.Certificate (profile 7) (profile j) :=
  C39WeakDetourData.certificate _ _ _ (checkC395At7% j h) (guard7 j h)

end Erdos556External.C39Q5Certificates
