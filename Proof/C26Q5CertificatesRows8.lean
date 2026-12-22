module
public meta import Lean.PrivateName
import all C26WeakDetourData
import all C32Q5CertificatesRows8

namespace Erdos556External.C26Q5Certificates
open C32WeakDetourData
open C32Q5Certificates (profile)
set_option autoImplicit false
set_option maxRecDepth 32768
set_option maxHeartbeats 0

macro "rowC285At8%" : term => pure (Lean.mkIdent (Lean.mkPrivateNameCore
  `C32Q5CertificatesRows8 `Erdos556External.C32Q5Certificates.row8))

macro "checkC285At8%" : term => pure (Lean.mkIdent (Lean.mkPrivateNameCore
  `C32Q5CertificatesRows8 `Erdos556External.C32Q5Certificates.check8))

private theorem guard8 : ∀ j : Fin 14, eligible (profile 8) (profile j) →
    C26WeakDetourData.Checks (profile 8) (profile j) (rowC285At8% j) := by decide +kernel

theorem choose8 (j : Fin 14) (h : eligible (profile 8) (profile j)) :
    C26WeakDetourData.Certificate (profile 8) (profile j) :=
  C26WeakDetourData.certificate _ _ _ (checkC285At8% j h) (guard8 j h)

macro "rowC285At9%" : term => pure (Lean.mkIdent (Lean.mkPrivateNameCore
  `C32Q5CertificatesRows8 `Erdos556External.C32Q5Certificates.row9))

macro "checkC285At9%" : term => pure (Lean.mkIdent (Lean.mkPrivateNameCore
  `C32Q5CertificatesRows8 `Erdos556External.C32Q5Certificates.check9))

private theorem guard9 : ∀ j : Fin 14, eligible (profile 9) (profile j) →
    C26WeakDetourData.Checks (profile 9) (profile j) (rowC285At9% j) := by decide +kernel

theorem choose9 (j : Fin 14) (h : eligible (profile 9) (profile j)) :
    C26WeakDetourData.Certificate (profile 9) (profile j) :=
  C26WeakDetourData.certificate _ _ _ (checkC285At9% j h) (guard9 j h)

macro "rowC285At10%" : term => pure (Lean.mkIdent (Lean.mkPrivateNameCore
  `C32Q5CertificatesRows8 `Erdos556External.C32Q5Certificates.row10))

-- Only the tied cell uses a different five-row witness.
private def row10Revision (j : Fin 14) : Option (Step 5) :=
  if j.val = 10 then
    some (.pay 1 ⟨[0, 4, 6, 7],[8],[4, 5, 6, 0, 7],[((0,4),[some 0,none,some 4,some 3,some 2,some 6,some 5]),((0,6),[some 0,none,some 6,some 2,some 3,some 4,some 5]),((0,7),[some 0,none,some 7,some 2,some 3,some 4,some 5]),((0,8),[some 0,none,some 8,some 1,some 2,some 3,some 4,some 5]),((4,6),[some 0,some 1,some 2,some 3,some 4,none,some 6,some 5]),((4,7),[some 0,some 1,some 2,some 3,some 4,none,some 7,some 5]),((4,8),[some 0,some 6,some 2,some 1,some 8,none,some 4,some 5]),((6,7),[some 0,some 1,some 2,some 6,none,some 7,some 5]),((6,8),[some 0,some 1,some 8,none,some 6,some 2,some 7,some 5]),((7,8),[some 0,some 1,some 8,none,some 7,some 2,some 6,some 5])],[((1,4),[0, 1, 4, 3, 2, 6, 5]),((2,8),[0, 1, 8, 2, 3, 4, 5]),((3,8),[0, 1, 8, 3, 2, 6, 5]),((4,8),[0, 1, 8, 4, 3, 2, 6, 5]),((6,8),[0, 1, 8, 6, 2, 3, 4, 5]),((7,8),[0, 1, 8, 7, 2, 3, 4, 5]),((6,7),[0, 6, 7, 2, 3, 4, 5]),((0,8),[0, 8, 1, 2, 3, 4, 5])]⟩)
  else rowC285At10% j

private theorem guard10 : ∀ j : Fin 14, eligible (profile 10) (profile j) →
    Accepts (profile 10) (profile j) (row10Revision j) ∧
      C26WeakDetourData.Checks (profile 10) (profile j) (row10Revision j) := by decide +kernel

theorem choose10 (j : Fin 14) (h : eligible (profile 10) (profile j)) :
    C26WeakDetourData.Certificate (profile 10) (profile j) :=
  C26WeakDetourData.certificate _ _ _ (guard10 j h).1 (guard10 j h).2

#print axioms choose10

macro "rowC285At11%" : term => pure (Lean.mkIdent (Lean.mkPrivateNameCore
  `C32Q5CertificatesRows8 `Erdos556External.C32Q5Certificates.row11))

macro "checkC285At11%" : term => pure (Lean.mkIdent (Lean.mkPrivateNameCore
  `C32Q5CertificatesRows8 `Erdos556External.C32Q5Certificates.check11))

private theorem guard11 : ∀ j : Fin 14, eligible (profile 11) (profile j) →
    C26WeakDetourData.Checks (profile 11) (profile j) (rowC285At11% j) := by decide +kernel

theorem choose11 (j : Fin 14) (h : eligible (profile 11) (profile j)) :
    C26WeakDetourData.Certificate (profile 11) (profile j) :=
  C26WeakDetourData.certificate _ _ _ (checkC285At11% j h) (guard11 j h)

end Erdos556External.C26Q5Certificates
