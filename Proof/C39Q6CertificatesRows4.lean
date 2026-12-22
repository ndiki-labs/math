module
public meta import Lean.PrivateName
import all C39WeakDetourData
import all C32Q6CertificatesRows4

namespace Erdos556External.C39Q6Certificates
open C32WeakDetourData
open C32Q6Certificates (profile)
set_option autoImplicit false
set_option maxRecDepth 32768
set_option maxHeartbeats 0

macro "rowC396At4%" : term => pure (Lean.mkIdent (Lean.mkPrivateNameCore
  `C32Q6CertificatesRows4 `Erdos556External.C32Q6Certificates.row4))

macro "checkC396At4%" : term => pure (Lean.mkIdent (Lean.mkPrivateNameCore
  `C32Q6CertificatesRows4 `Erdos556External.C32Q6Certificates.check4))

private theorem guard4 : ∀ j : Fin 26, eligible (profile 4) (profile j) →
    C39WeakDetourData.Checks (profile 4) (profile j) (rowC396At4% j) := by decide +kernel

theorem choose4 (j : Fin 26) (h : eligible (profile 4) (profile j)) :
    C39WeakDetourData.Certificate (profile 4) (profile j) :=
  C39WeakDetourData.certificate _ _ _ (checkC396At4% j h) (guard4 j h)

macro "rowC396At5%" : term => pure (Lean.mkIdent (Lean.mkPrivateNameCore
  `C32Q6CertificatesRows4 `Erdos556External.C32Q6Certificates.row5))

macro "checkC396At5%" : term => pure (Lean.mkIdent (Lean.mkPrivateNameCore
  `C32Q6CertificatesRows4 `Erdos556External.C32Q6Certificates.check5))

private theorem guard5 : ∀ j : Fin 26, eligible (profile 5) (profile j) →
    C39WeakDetourData.Checks (profile 5) (profile j) (rowC396At5% j) := by decide +kernel

theorem choose5 (j : Fin 26) (h : eligible (profile 5) (profile j)) :
    C39WeakDetourData.Certificate (profile 5) (profile j) :=
  C39WeakDetourData.certificate _ _ _ (checkC396At5% j h) (guard5 j h)

macro "rowC396At6%" : term => pure (Lean.mkIdent (Lean.mkPrivateNameCore
  `C32Q6CertificatesRows4 `Erdos556External.C32Q6Certificates.row6))

macro "checkC396At6%" : term => pure (Lean.mkIdent (Lean.mkPrivateNameCore
  `C32Q6CertificatesRows4 `Erdos556External.C32Q6Certificates.check6))

private theorem guard6 : ∀ j : Fin 26, eligible (profile 6) (profile j) →
    C39WeakDetourData.Checks (profile 6) (profile j) (rowC396At6% j) := by decide +kernel

theorem choose6 (j : Fin 26) (h : eligible (profile 6) (profile j)) :
    C39WeakDetourData.Certificate (profile 6) (profile j) :=
  C39WeakDetourData.certificate _ _ _ (checkC396At6% j h) (guard6 j h)

macro "rowC396At7%" : term => pure (Lean.mkIdent (Lean.mkPrivateNameCore
  `C32Q6CertificatesRows4 `Erdos556External.C32Q6Certificates.row7))

macro "checkC396At7%" : term => pure (Lean.mkIdent (Lean.mkPrivateNameCore
  `C32Q6CertificatesRows4 `Erdos556External.C32Q6Certificates.check7))

private theorem guard7 : ∀ j : Fin 26, eligible (profile 7) (profile j) →
    C39WeakDetourData.Checks (profile 7) (profile j) (rowC396At7% j) := by decide +kernel

theorem choose7 (j : Fin 26) (h : eligible (profile 7) (profile j)) :
    C39WeakDetourData.Certificate (profile 7) (profile j) :=
  C39WeakDetourData.certificate _ _ _ (checkC396At7% j h) (guard7 j h)

end Erdos556External.C39Q6Certificates
