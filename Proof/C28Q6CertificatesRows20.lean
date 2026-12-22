module
public meta import Lean.PrivateName
import all C28WeakDetourData
import all C32Q6CertificatesRows20

namespace Erdos556External.C28Q6Certificates
open C32WeakDetourData
open C32Q6Certificates (profile)
set_option autoImplicit false
set_option maxRecDepth 32768
set_option maxHeartbeats 0

macro "rowC286At20%" : term => pure (Lean.mkIdent (Lean.mkPrivateNameCore
  `C32Q6CertificatesRows20 `Erdos556External.C32Q6Certificates.row20))

macro "checkC286At20%" : term => pure (Lean.mkIdent (Lean.mkPrivateNameCore
  `C32Q6CertificatesRows20 `Erdos556External.C32Q6Certificates.check20))

private theorem guard20 : ∀ j : Fin 26, eligible (profile 20) (profile j) →
    C28WeakDetourData.Checks (profile 20) (profile j) (rowC286At20% j) := by decide +kernel

theorem choose20 (j : Fin 26) (h : eligible (profile 20) (profile j)) :
    C28WeakDetourData.Certificate (profile 20) (profile j) :=
  C28WeakDetourData.certificate _ _ _ (checkC286At20% j h) (guard20 j h)

macro "rowC286At21%" : term => pure (Lean.mkIdent (Lean.mkPrivateNameCore
  `C32Q6CertificatesRows20 `Erdos556External.C32Q6Certificates.row21))

macro "checkC286At21%" : term => pure (Lean.mkIdent (Lean.mkPrivateNameCore
  `C32Q6CertificatesRows20 `Erdos556External.C32Q6Certificates.check21))

private theorem guard21 : ∀ j : Fin 26, eligible (profile 21) (profile j) →
    C28WeakDetourData.Checks (profile 21) (profile j) (rowC286At21% j) := by decide +kernel

theorem choose21 (j : Fin 26) (h : eligible (profile 21) (profile j)) :
    C28WeakDetourData.Certificate (profile 21) (profile j) :=
  C28WeakDetourData.certificate _ _ _ (checkC286At21% j h) (guard21 j h)

macro "rowC286At22%" : term => pure (Lean.mkIdent (Lean.mkPrivateNameCore
  `C32Q6CertificatesRows20 `Erdos556External.C32Q6Certificates.row22))

macro "checkC286At22%" : term => pure (Lean.mkIdent (Lean.mkPrivateNameCore
  `C32Q6CertificatesRows20 `Erdos556External.C32Q6Certificates.check22))

private theorem guard22 : ∀ j : Fin 26, eligible (profile 22) (profile j) →
    C28WeakDetourData.Checks (profile 22) (profile j) (rowC286At22% j) := by decide +kernel

theorem choose22 (j : Fin 26) (h : eligible (profile 22) (profile j)) :
    C28WeakDetourData.Certificate (profile 22) (profile j) :=
  C28WeakDetourData.certificate _ _ _ (checkC286At22% j h) (guard22 j h)

macro "rowC286At23%" : term => pure (Lean.mkIdent (Lean.mkPrivateNameCore
  `C32Q6CertificatesRows20 `Erdos556External.C32Q6Certificates.row23))

macro "checkC286At23%" : term => pure (Lean.mkIdent (Lean.mkPrivateNameCore
  `C32Q6CertificatesRows20 `Erdos556External.C32Q6Certificates.check23))

private theorem guard23 : ∀ j : Fin 26, eligible (profile 23) (profile j) →
    C28WeakDetourData.Checks (profile 23) (profile j) (rowC286At23% j) := by decide +kernel

theorem choose23 (j : Fin 26) (h : eligible (profile 23) (profile j)) :
    C28WeakDetourData.Certificate (profile 23) (profile j) :=
  C28WeakDetourData.certificate _ _ _ (checkC286At23% j h) (guard23 j h)

end Erdos556External.C28Q6Certificates
