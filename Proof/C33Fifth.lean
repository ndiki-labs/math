module
public meta import Lean.PrivateName
import all C33Weak
import all C32Q5CertificatesRows0
import all C32Q5CertificatesRows12
import all C32Q5CertificatesRows4
import all C32Q5CertificatesRows8

-- C33Q5CertificatesRows0
section
namespace Erdos556External.C33Q5Certificates
open C32WeakDetourData
open C32Q5Certificates (profile)
set_option autoImplicit false
set_option maxRecDepth 32768
set_option maxHeartbeats 0

macro "rowC335At0%" : term => pure (Lean.mkIdent (Lean.mkPrivateNameCore
  `C32Q5CertificatesRows0 `Erdos556External.C32Q5Certificates.row0))

macro "checkC335At0%" : term => pure (Lean.mkIdent (Lean.mkPrivateNameCore
  `C32Q5CertificatesRows0 `Erdos556External.C32Q5Certificates.check0))

private theorem guard0 : ∀ j : Fin 14, eligible (profile 0) (profile j) →
    C33WeakDetourData.Checks (profile 0) (profile j) (rowC335At0% j) := by decide +kernel

theorem choose0 (j : Fin 14) (h : eligible (profile 0) (profile j)) :
    C33WeakDetourData.Certificate (profile 0) (profile j) :=
  C33WeakDetourData.certificate _ _ _ (checkC335At0% j h) (guard0 j h)

macro "rowC335At1%" : term => pure (Lean.mkIdent (Lean.mkPrivateNameCore
  `C32Q5CertificatesRows0 `Erdos556External.C32Q5Certificates.row1))

macro "checkC335At1%" : term => pure (Lean.mkIdent (Lean.mkPrivateNameCore
  `C32Q5CertificatesRows0 `Erdos556External.C32Q5Certificates.check1))

private theorem guard1 : ∀ j : Fin 14, eligible (profile 1) (profile j) →
    C33WeakDetourData.Checks (profile 1) (profile j) (rowC335At1% j) := by decide +kernel

theorem choose1 (j : Fin 14) (h : eligible (profile 1) (profile j)) :
    C33WeakDetourData.Certificate (profile 1) (profile j) :=
  C33WeakDetourData.certificate _ _ _ (checkC335At1% j h) (guard1 j h)

macro "rowC335At2%" : term => pure (Lean.mkIdent (Lean.mkPrivateNameCore
  `C32Q5CertificatesRows0 `Erdos556External.C32Q5Certificates.row2))

macro "checkC335At2%" : term => pure (Lean.mkIdent (Lean.mkPrivateNameCore
  `C32Q5CertificatesRows0 `Erdos556External.C32Q5Certificates.check2))

private theorem guard2 : ∀ j : Fin 14, eligible (profile 2) (profile j) →
    C33WeakDetourData.Checks (profile 2) (profile j) (rowC335At2% j) := by decide +kernel

theorem choose2 (j : Fin 14) (h : eligible (profile 2) (profile j)) :
    C33WeakDetourData.Certificate (profile 2) (profile j) :=
  C33WeakDetourData.certificate _ _ _ (checkC335At2% j h) (guard2 j h)

macro "rowC335At3%" : term => pure (Lean.mkIdent (Lean.mkPrivateNameCore
  `C32Q5CertificatesRows0 `Erdos556External.C32Q5Certificates.row3))

macro "checkC335At3%" : term => pure (Lean.mkIdent (Lean.mkPrivateNameCore
  `C32Q5CertificatesRows0 `Erdos556External.C32Q5Certificates.check3))

private theorem guard3 : ∀ j : Fin 14, eligible (profile 3) (profile j) →
    C33WeakDetourData.Checks (profile 3) (profile j) (rowC335At3% j) := by decide +kernel

theorem choose3 (j : Fin 14) (h : eligible (profile 3) (profile j)) :
    C33WeakDetourData.Certificate (profile 3) (profile j) :=
  C33WeakDetourData.certificate _ _ _ (checkC335At3% j h) (guard3 j h)

end Erdos556External.C33Q5Certificates
end

-- C33Q5CertificatesRows12
section
namespace Erdos556External.C33Q5Certificates
open C32WeakDetourData
open C32Q5Certificates (profile)
set_option autoImplicit false
set_option maxRecDepth 32768
set_option maxHeartbeats 0

macro "rowC335At12%" : term => pure (Lean.mkIdent (Lean.mkPrivateNameCore
  `C32Q5CertificatesRows12 `Erdos556External.C32Q5Certificates.row12))

macro "checkC335At12%" : term => pure (Lean.mkIdent (Lean.mkPrivateNameCore
  `C32Q5CertificatesRows12 `Erdos556External.C32Q5Certificates.check12))

private theorem guard12 : ∀ j : Fin 14, eligible (profile 12) (profile j) →
    C33WeakDetourData.Checks (profile 12) (profile j) (rowC335At12% j) := by decide +kernel

theorem choose12 (j : Fin 14) (h : eligible (profile 12) (profile j)) :
    C33WeakDetourData.Certificate (profile 12) (profile j) :=
  C33WeakDetourData.certificate _ _ _ (checkC335At12% j h) (guard12 j h)

macro "rowC335At13%" : term => pure (Lean.mkIdent (Lean.mkPrivateNameCore
  `C32Q5CertificatesRows12 `Erdos556External.C32Q5Certificates.row13))

macro "checkC335At13%" : term => pure (Lean.mkIdent (Lean.mkPrivateNameCore
  `C32Q5CertificatesRows12 `Erdos556External.C32Q5Certificates.check13))

private theorem guard13 : ∀ j : Fin 14, eligible (profile 13) (profile j) →
    C33WeakDetourData.Checks (profile 13) (profile j) (rowC335At13% j) := by decide +kernel

theorem choose13 (j : Fin 14) (h : eligible (profile 13) (profile j)) :
    C33WeakDetourData.Certificate (profile 13) (profile j) :=
  C33WeakDetourData.certificate _ _ _ (checkC335At13% j h) (guard13 j h)

end Erdos556External.C33Q5Certificates
end

-- C33Q5CertificatesRows4
section
namespace Erdos556External.C33Q5Certificates
open C32WeakDetourData
open C32Q5Certificates (profile)
set_option autoImplicit false
set_option maxRecDepth 32768
set_option maxHeartbeats 0

macro "rowC335At4%" : term => pure (Lean.mkIdent (Lean.mkPrivateNameCore
  `C32Q5CertificatesRows4 `Erdos556External.C32Q5Certificates.row4))

macro "checkC335At4%" : term => pure (Lean.mkIdent (Lean.mkPrivateNameCore
  `C32Q5CertificatesRows4 `Erdos556External.C32Q5Certificates.check4))

private theorem guard4 : ∀ j : Fin 14, eligible (profile 4) (profile j) →
    C33WeakDetourData.Checks (profile 4) (profile j) (rowC335At4% j) := by decide +kernel

theorem choose4 (j : Fin 14) (h : eligible (profile 4) (profile j)) :
    C33WeakDetourData.Certificate (profile 4) (profile j) :=
  C33WeakDetourData.certificate _ _ _ (checkC335At4% j h) (guard4 j h)

macro "rowC335At5%" : term => pure (Lean.mkIdent (Lean.mkPrivateNameCore
  `C32Q5CertificatesRows4 `Erdos556External.C32Q5Certificates.row5))

macro "checkC335At5%" : term => pure (Lean.mkIdent (Lean.mkPrivateNameCore
  `C32Q5CertificatesRows4 `Erdos556External.C32Q5Certificates.check5))

private theorem guard5 : ∀ j : Fin 14, eligible (profile 5) (profile j) →
    C33WeakDetourData.Checks (profile 5) (profile j) (rowC335At5% j) := by decide +kernel

theorem choose5 (j : Fin 14) (h : eligible (profile 5) (profile j)) :
    C33WeakDetourData.Certificate (profile 5) (profile j) :=
  C33WeakDetourData.certificate _ _ _ (checkC335At5% j h) (guard5 j h)

macro "rowC335At6%" : term => pure (Lean.mkIdent (Lean.mkPrivateNameCore
  `C32Q5CertificatesRows4 `Erdos556External.C32Q5Certificates.row6))

macro "checkC335At6%" : term => pure (Lean.mkIdent (Lean.mkPrivateNameCore
  `C32Q5CertificatesRows4 `Erdos556External.C32Q5Certificates.check6))

private theorem guard6 : ∀ j : Fin 14, eligible (profile 6) (profile j) →
    C33WeakDetourData.Checks (profile 6) (profile j) (rowC335At6% j) := by decide +kernel

theorem choose6 (j : Fin 14) (h : eligible (profile 6) (profile j)) :
    C33WeakDetourData.Certificate (profile 6) (profile j) :=
  C33WeakDetourData.certificate _ _ _ (checkC335At6% j h) (guard6 j h)

macro "rowC335At7%" : term => pure (Lean.mkIdent (Lean.mkPrivateNameCore
  `C32Q5CertificatesRows4 `Erdos556External.C32Q5Certificates.row7))

macro "checkC335At7%" : term => pure (Lean.mkIdent (Lean.mkPrivateNameCore
  `C32Q5CertificatesRows4 `Erdos556External.C32Q5Certificates.check7))

private theorem guard7 : ∀ j : Fin 14, eligible (profile 7) (profile j) →
    C33WeakDetourData.Checks (profile 7) (profile j) (rowC335At7% j) := by decide +kernel

theorem choose7 (j : Fin 14) (h : eligible (profile 7) (profile j)) :
    C33WeakDetourData.Certificate (profile 7) (profile j) :=
  C33WeakDetourData.certificate _ _ _ (checkC335At7% j h) (guard7 j h)

end Erdos556External.C33Q5Certificates
end

-- C33Q5CertificatesRows8
section
namespace Erdos556External.C33Q5Certificates
open C32WeakDetourData
open C32Q5Certificates (profile)
set_option autoImplicit false
set_option maxRecDepth 32768
set_option maxHeartbeats 0

macro "rowC335At8%" : term => pure (Lean.mkIdent (Lean.mkPrivateNameCore
  `C32Q5CertificatesRows8 `Erdos556External.C32Q5Certificates.row8))

macro "checkC335At8%" : term => pure (Lean.mkIdent (Lean.mkPrivateNameCore
  `C32Q5CertificatesRows8 `Erdos556External.C32Q5Certificates.check8))

private theorem guard8 : ∀ j : Fin 14, eligible (profile 8) (profile j) →
    C33WeakDetourData.Checks (profile 8) (profile j) (rowC335At8% j) := by decide +kernel

theorem choose8 (j : Fin 14) (h : eligible (profile 8) (profile j)) :
    C33WeakDetourData.Certificate (profile 8) (profile j) :=
  C33WeakDetourData.certificate _ _ _ (checkC335At8% j h) (guard8 j h)

macro "rowC335At9%" : term => pure (Lean.mkIdent (Lean.mkPrivateNameCore
  `C32Q5CertificatesRows8 `Erdos556External.C32Q5Certificates.row9))

macro "checkC335At9%" : term => pure (Lean.mkIdent (Lean.mkPrivateNameCore
  `C32Q5CertificatesRows8 `Erdos556External.C32Q5Certificates.check9))

private theorem guard9 : ∀ j : Fin 14, eligible (profile 9) (profile j) →
    C33WeakDetourData.Checks (profile 9) (profile j) (rowC335At9% j) := by decide +kernel

theorem choose9 (j : Fin 14) (h : eligible (profile 9) (profile j)) :
    C33WeakDetourData.Certificate (profile 9) (profile j) :=
  C33WeakDetourData.certificate _ _ _ (checkC335At9% j h) (guard9 j h)

macro "rowC335At10%" : term => pure (Lean.mkIdent (Lean.mkPrivateNameCore
  `C32Q5CertificatesRows8 `Erdos556External.C32Q5Certificates.row10))

macro "checkC335At10%" : term => pure (Lean.mkIdent (Lean.mkPrivateNameCore
  `C32Q5CertificatesRows8 `Erdos556External.C32Q5Certificates.check10))

private theorem guard10 : ∀ j : Fin 14, eligible (profile 10) (profile j) →
    C33WeakDetourData.Checks (profile 10) (profile j) (rowC335At10% j) := by decide +kernel

theorem choose10 (j : Fin 14) (h : eligible (profile 10) (profile j)) :
    C33WeakDetourData.Certificate (profile 10) (profile j) :=
  C33WeakDetourData.certificate _ _ _ (checkC335At10% j h) (guard10 j h)

macro "rowC335At11%" : term => pure (Lean.mkIdent (Lean.mkPrivateNameCore
  `C32Q5CertificatesRows8 `Erdos556External.C32Q5Certificates.row11))

macro "checkC335At11%" : term => pure (Lean.mkIdent (Lean.mkPrivateNameCore
  `C32Q5CertificatesRows8 `Erdos556External.C32Q5Certificates.check11))

private theorem guard11 : ∀ j : Fin 14, eligible (profile 11) (profile j) →
    C33WeakDetourData.Checks (profile 11) (profile j) (rowC335At11% j) := by decide +kernel

theorem choose11 (j : Fin 14) (h : eligible (profile 11) (profile j)) :
    C33WeakDetourData.Certificate (profile 11) (profile j) :=
  C33WeakDetourData.certificate _ _ _ (checkC335At11% j h) (guard11 j h)

end Erdos556External.C33Q5Certificates
end

-- C33Q5CertificatesChoose
section
namespace Erdos556External.C33Q5Certificates
open C32WeakDetourData
open C32Q5Certificates (profile profile_cover)
set_option autoImplicit false

private theorem table (i j : Fin 14) (h : eligible (profile i) (profile j)) :
    C33WeakDetourData.Certificate (profile i) (profile j) := by
  fin_cases i
  · exact choose0 j h
  · exact choose1 j h
  · exact choose2 j h
  · exact choose3 j h
  · exact choose4 j h
  · exact choose5 j h
  · exact choose6 j h
  · exact choose7 j h
  · exact choose8 j h
  · exact choose9 j h
  · exact choose10 j h
  · exact choose11 j h
  · exact choose12 j h
  · exact choose13 j h

theorem choose (B C : Finset (Core 5)) (left : ValidProfile B) (right : ValidProfile C)
    (room : eligible B C) : C33WeakDetourData.Certificate B C := by
  obtain ⟨i,rfl⟩ := profile_cover B left
  obtain ⟨j,rfl⟩ := profile_cover C right
  exact table i j room

#print axioms choose
end Erdos556External.C33Q5Certificates
end
