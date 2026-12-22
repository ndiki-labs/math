module
public meta import Lean.PrivateName
import all C35Weak
import all C32Q6CertificatesRows0
import all C32Q6CertificatesRows12
import all C32Q6CertificatesRows16
import all C32Q6CertificatesRows20
import all C32Q6CertificatesRows24
import all C32Q6CertificatesRows4
import all C32Q6CertificatesRows8

-- C35Q6CertificatesRows0
section
namespace Erdos556External.C35Q6Certificates
open C32WeakDetourData
open C32Q6Certificates (profile)
set_option autoImplicit false
set_option maxRecDepth 32768
set_option maxHeartbeats 0

macro "rowC356At0%" : term => pure (Lean.mkIdent (Lean.mkPrivateNameCore
  `C32Q6CertificatesRows0 `Erdos556External.C32Q6Certificates.row0))

macro "checkC356At0%" : term => pure (Lean.mkIdent (Lean.mkPrivateNameCore
  `C32Q6CertificatesRows0 `Erdos556External.C32Q6Certificates.check0))

private theorem guard0 : ∀ j : Fin 26, eligible (profile 0) (profile j) →
    C35WeakDetourData.Checks (profile 0) (profile j) (rowC356At0% j) := by decide +kernel

theorem choose0 (j : Fin 26) (h : eligible (profile 0) (profile j)) :
    C35WeakDetourData.Certificate (profile 0) (profile j) :=
  C35WeakDetourData.certificate _ _ _ (checkC356At0% j h) (guard0 j h)

macro "rowC356At1%" : term => pure (Lean.mkIdent (Lean.mkPrivateNameCore
  `C32Q6CertificatesRows0 `Erdos556External.C32Q6Certificates.row1))

macro "checkC356At1%" : term => pure (Lean.mkIdent (Lean.mkPrivateNameCore
  `C32Q6CertificatesRows0 `Erdos556External.C32Q6Certificates.check1))

private theorem guard1 : ∀ j : Fin 26, eligible (profile 1) (profile j) →
    C35WeakDetourData.Checks (profile 1) (profile j) (rowC356At1% j) := by decide +kernel

theorem choose1 (j : Fin 26) (h : eligible (profile 1) (profile j)) :
    C35WeakDetourData.Certificate (profile 1) (profile j) :=
  C35WeakDetourData.certificate _ _ _ (checkC356At1% j h) (guard1 j h)

macro "rowC356At2%" : term => pure (Lean.mkIdent (Lean.mkPrivateNameCore
  `C32Q6CertificatesRows0 `Erdos556External.C32Q6Certificates.row2))

macro "checkC356At2%" : term => pure (Lean.mkIdent (Lean.mkPrivateNameCore
  `C32Q6CertificatesRows0 `Erdos556External.C32Q6Certificates.check2))

private theorem guard2 : ∀ j : Fin 26, eligible (profile 2) (profile j) →
    C35WeakDetourData.Checks (profile 2) (profile j) (rowC356At2% j) := by decide +kernel

theorem choose2 (j : Fin 26) (h : eligible (profile 2) (profile j)) :
    C35WeakDetourData.Certificate (profile 2) (profile j) :=
  C35WeakDetourData.certificate _ _ _ (checkC356At2% j h) (guard2 j h)

macro "rowC356At3%" : term => pure (Lean.mkIdent (Lean.mkPrivateNameCore
  `C32Q6CertificatesRows0 `Erdos556External.C32Q6Certificates.row3))

macro "checkC356At3%" : term => pure (Lean.mkIdent (Lean.mkPrivateNameCore
  `C32Q6CertificatesRows0 `Erdos556External.C32Q6Certificates.check3))

private theorem guard3 : ∀ j : Fin 26, eligible (profile 3) (profile j) →
    C35WeakDetourData.Checks (profile 3) (profile j) (rowC356At3% j) := by decide +kernel

theorem choose3 (j : Fin 26) (h : eligible (profile 3) (profile j)) :
    C35WeakDetourData.Certificate (profile 3) (profile j) :=
  C35WeakDetourData.certificate _ _ _ (checkC356At3% j h) (guard3 j h)

end Erdos556External.C35Q6Certificates
end

-- C35Q6CertificatesRows12
section
namespace Erdos556External.C35Q6Certificates
open C32WeakDetourData
open C32Q6Certificates (profile)
set_option autoImplicit false
set_option maxRecDepth 32768
set_option maxHeartbeats 0

macro "rowC356At12%" : term => pure (Lean.mkIdent (Lean.mkPrivateNameCore
  `C32Q6CertificatesRows12 `Erdos556External.C32Q6Certificates.row12))

macro "checkC356At12%" : term => pure (Lean.mkIdent (Lean.mkPrivateNameCore
  `C32Q6CertificatesRows12 `Erdos556External.C32Q6Certificates.check12))

private theorem guard12 : ∀ j : Fin 26, eligible (profile 12) (profile j) →
    C35WeakDetourData.Checks (profile 12) (profile j) (rowC356At12% j) := by decide +kernel

theorem choose12 (j : Fin 26) (h : eligible (profile 12) (profile j)) :
    C35WeakDetourData.Certificate (profile 12) (profile j) :=
  C35WeakDetourData.certificate _ _ _ (checkC356At12% j h) (guard12 j h)

macro "rowC356At13%" : term => pure (Lean.mkIdent (Lean.mkPrivateNameCore
  `C32Q6CertificatesRows12 `Erdos556External.C32Q6Certificates.row13))

macro "checkC356At13%" : term => pure (Lean.mkIdent (Lean.mkPrivateNameCore
  `C32Q6CertificatesRows12 `Erdos556External.C32Q6Certificates.check13))

private theorem guard13 : ∀ j : Fin 26, eligible (profile 13) (profile j) →
    C35WeakDetourData.Checks (profile 13) (profile j) (rowC356At13% j) := by decide +kernel

theorem choose13 (j : Fin 26) (h : eligible (profile 13) (profile j)) :
    C35WeakDetourData.Certificate (profile 13) (profile j) :=
  C35WeakDetourData.certificate _ _ _ (checkC356At13% j h) (guard13 j h)

macro "rowC356At14%" : term => pure (Lean.mkIdent (Lean.mkPrivateNameCore
  `C32Q6CertificatesRows12 `Erdos556External.C32Q6Certificates.row14))

macro "checkC356At14%" : term => pure (Lean.mkIdent (Lean.mkPrivateNameCore
  `C32Q6CertificatesRows12 `Erdos556External.C32Q6Certificates.check14))

private theorem guard14 : ∀ j : Fin 26, eligible (profile 14) (profile j) →
    C35WeakDetourData.Checks (profile 14) (profile j) (rowC356At14% j) := by decide +kernel

theorem choose14 (j : Fin 26) (h : eligible (profile 14) (profile j)) :
    C35WeakDetourData.Certificate (profile 14) (profile j) :=
  C35WeakDetourData.certificate _ _ _ (checkC356At14% j h) (guard14 j h)

macro "rowC356At15%" : term => pure (Lean.mkIdent (Lean.mkPrivateNameCore
  `C32Q6CertificatesRows12 `Erdos556External.C32Q6Certificates.row15))

macro "checkC356At15%" : term => pure (Lean.mkIdent (Lean.mkPrivateNameCore
  `C32Q6CertificatesRows12 `Erdos556External.C32Q6Certificates.check15))

private theorem guard15 : ∀ j : Fin 26, eligible (profile 15) (profile j) →
    C35WeakDetourData.Checks (profile 15) (profile j) (rowC356At15% j) := by decide +kernel

theorem choose15 (j : Fin 26) (h : eligible (profile 15) (profile j)) :
    C35WeakDetourData.Certificate (profile 15) (profile j) :=
  C35WeakDetourData.certificate _ _ _ (checkC356At15% j h) (guard15 j h)

end Erdos556External.C35Q6Certificates
end

-- C35Q6CertificatesRows16
section
namespace Erdos556External.C35Q6Certificates
open C32WeakDetourData
open C32Q6Certificates (profile)
set_option autoImplicit false
set_option maxRecDepth 32768
set_option maxHeartbeats 0

macro "rowC356At16%" : term => pure (Lean.mkIdent (Lean.mkPrivateNameCore
  `C32Q6CertificatesRows16 `Erdos556External.C32Q6Certificates.row16))

macro "checkC356At16%" : term => pure (Lean.mkIdent (Lean.mkPrivateNameCore
  `C32Q6CertificatesRows16 `Erdos556External.C32Q6Certificates.check16))

private theorem guard16 : ∀ j : Fin 26, eligible (profile 16) (profile j) →
    C35WeakDetourData.Checks (profile 16) (profile j) (rowC356At16% j) := by decide +kernel

theorem choose16 (j : Fin 26) (h : eligible (profile 16) (profile j)) :
    C35WeakDetourData.Certificate (profile 16) (profile j) :=
  C35WeakDetourData.certificate _ _ _ (checkC356At16% j h) (guard16 j h)

macro "rowC356At17%" : term => pure (Lean.mkIdent (Lean.mkPrivateNameCore
  `C32Q6CertificatesRows16 `Erdos556External.C32Q6Certificates.row17))

macro "checkC356At17%" : term => pure (Lean.mkIdent (Lean.mkPrivateNameCore
  `C32Q6CertificatesRows16 `Erdos556External.C32Q6Certificates.check17))

private theorem guard17 : ∀ j : Fin 26, eligible (profile 17) (profile j) →
    C35WeakDetourData.Checks (profile 17) (profile j) (rowC356At17% j) := by decide +kernel

theorem choose17 (j : Fin 26) (h : eligible (profile 17) (profile j)) :
    C35WeakDetourData.Certificate (profile 17) (profile j) :=
  C35WeakDetourData.certificate _ _ _ (checkC356At17% j h) (guard17 j h)

macro "rowC356At18%" : term => pure (Lean.mkIdent (Lean.mkPrivateNameCore
  `C32Q6CertificatesRows16 `Erdos556External.C32Q6Certificates.row18))

macro "checkC356At18%" : term => pure (Lean.mkIdent (Lean.mkPrivateNameCore
  `C32Q6CertificatesRows16 `Erdos556External.C32Q6Certificates.check18))

private theorem guard18 : ∀ j : Fin 26, eligible (profile 18) (profile j) →
    C35WeakDetourData.Checks (profile 18) (profile j) (rowC356At18% j) := by decide +kernel

theorem choose18 (j : Fin 26) (h : eligible (profile 18) (profile j)) :
    C35WeakDetourData.Certificate (profile 18) (profile j) :=
  C35WeakDetourData.certificate _ _ _ (checkC356At18% j h) (guard18 j h)

macro "rowC356At19%" : term => pure (Lean.mkIdent (Lean.mkPrivateNameCore
  `C32Q6CertificatesRows16 `Erdos556External.C32Q6Certificates.row19))

macro "checkC356At19%" : term => pure (Lean.mkIdent (Lean.mkPrivateNameCore
  `C32Q6CertificatesRows16 `Erdos556External.C32Q6Certificates.check19))

private theorem guard19 : ∀ j : Fin 26, eligible (profile 19) (profile j) →
    C35WeakDetourData.Checks (profile 19) (profile j) (rowC356At19% j) := by decide +kernel

theorem choose19 (j : Fin 26) (h : eligible (profile 19) (profile j)) :
    C35WeakDetourData.Certificate (profile 19) (profile j) :=
  C35WeakDetourData.certificate _ _ _ (checkC356At19% j h) (guard19 j h)

end Erdos556External.C35Q6Certificates
end

-- C35Q6CertificatesRows20
section
namespace Erdos556External.C35Q6Certificates
open C32WeakDetourData
open C32Q6Certificates (profile)
set_option autoImplicit false
set_option maxRecDepth 32768
set_option maxHeartbeats 0

macro "rowC356At20%" : term => pure (Lean.mkIdent (Lean.mkPrivateNameCore
  `C32Q6CertificatesRows20 `Erdos556External.C32Q6Certificates.row20))

macro "checkC356At20%" : term => pure (Lean.mkIdent (Lean.mkPrivateNameCore
  `C32Q6CertificatesRows20 `Erdos556External.C32Q6Certificates.check20))

private theorem guard20 : ∀ j : Fin 26, eligible (profile 20) (profile j) →
    C35WeakDetourData.Checks (profile 20) (profile j) (rowC356At20% j) := by decide +kernel

theorem choose20 (j : Fin 26) (h : eligible (profile 20) (profile j)) :
    C35WeakDetourData.Certificate (profile 20) (profile j) :=
  C35WeakDetourData.certificate _ _ _ (checkC356At20% j h) (guard20 j h)

macro "rowC356At21%" : term => pure (Lean.mkIdent (Lean.mkPrivateNameCore
  `C32Q6CertificatesRows20 `Erdos556External.C32Q6Certificates.row21))

macro "checkC356At21%" : term => pure (Lean.mkIdent (Lean.mkPrivateNameCore
  `C32Q6CertificatesRows20 `Erdos556External.C32Q6Certificates.check21))

private theorem guard21 : ∀ j : Fin 26, eligible (profile 21) (profile j) →
    C35WeakDetourData.Checks (profile 21) (profile j) (rowC356At21% j) := by decide +kernel

theorem choose21 (j : Fin 26) (h : eligible (profile 21) (profile j)) :
    C35WeakDetourData.Certificate (profile 21) (profile j) :=
  C35WeakDetourData.certificate _ _ _ (checkC356At21% j h) (guard21 j h)

macro "rowC356At22%" : term => pure (Lean.mkIdent (Lean.mkPrivateNameCore
  `C32Q6CertificatesRows20 `Erdos556External.C32Q6Certificates.row22))

macro "checkC356At22%" : term => pure (Lean.mkIdent (Lean.mkPrivateNameCore
  `C32Q6CertificatesRows20 `Erdos556External.C32Q6Certificates.check22))

private theorem guard22 : ∀ j : Fin 26, eligible (profile 22) (profile j) →
    C35WeakDetourData.Checks (profile 22) (profile j) (rowC356At22% j) := by decide +kernel

theorem choose22 (j : Fin 26) (h : eligible (profile 22) (profile j)) :
    C35WeakDetourData.Certificate (profile 22) (profile j) :=
  C35WeakDetourData.certificate _ _ _ (checkC356At22% j h) (guard22 j h)

macro "rowC356At23%" : term => pure (Lean.mkIdent (Lean.mkPrivateNameCore
  `C32Q6CertificatesRows20 `Erdos556External.C32Q6Certificates.row23))

macro "checkC356At23%" : term => pure (Lean.mkIdent (Lean.mkPrivateNameCore
  `C32Q6CertificatesRows20 `Erdos556External.C32Q6Certificates.check23))

private theorem guard23 : ∀ j : Fin 26, eligible (profile 23) (profile j) →
    C35WeakDetourData.Checks (profile 23) (profile j) (rowC356At23% j) := by decide +kernel

theorem choose23 (j : Fin 26) (h : eligible (profile 23) (profile j)) :
    C35WeakDetourData.Certificate (profile 23) (profile j) :=
  C35WeakDetourData.certificate _ _ _ (checkC356At23% j h) (guard23 j h)

end Erdos556External.C35Q6Certificates
end

-- C35Q6CertificatesRows24
section
namespace Erdos556External.C35Q6Certificates
open C32WeakDetourData
open C32Q6Certificates (profile)
set_option autoImplicit false
set_option maxRecDepth 32768
set_option maxHeartbeats 0

macro "rowC356At24%" : term => pure (Lean.mkIdent (Lean.mkPrivateNameCore
  `C32Q6CertificatesRows24 `Erdos556External.C32Q6Certificates.row24))

macro "checkC356At24%" : term => pure (Lean.mkIdent (Lean.mkPrivateNameCore
  `C32Q6CertificatesRows24 `Erdos556External.C32Q6Certificates.check24))

private theorem guard24 : ∀ j : Fin 26, eligible (profile 24) (profile j) →
    C35WeakDetourData.Checks (profile 24) (profile j) (rowC356At24% j) := by decide +kernel

theorem choose24 (j : Fin 26) (h : eligible (profile 24) (profile j)) :
    C35WeakDetourData.Certificate (profile 24) (profile j) :=
  C35WeakDetourData.certificate _ _ _ (checkC356At24% j h) (guard24 j h)

macro "rowC356At25%" : term => pure (Lean.mkIdent (Lean.mkPrivateNameCore
  `C32Q6CertificatesRows24 `Erdos556External.C32Q6Certificates.row25))

macro "checkC356At25%" : term => pure (Lean.mkIdent (Lean.mkPrivateNameCore
  `C32Q6CertificatesRows24 `Erdos556External.C32Q6Certificates.check25))

private theorem guard25 : ∀ j : Fin 26, eligible (profile 25) (profile j) →
    C35WeakDetourData.Checks (profile 25) (profile j) (rowC356At25% j) := by decide +kernel

theorem choose25 (j : Fin 26) (h : eligible (profile 25) (profile j)) :
    C35WeakDetourData.Certificate (profile 25) (profile j) :=
  C35WeakDetourData.certificate _ _ _ (checkC356At25% j h) (guard25 j h)

end Erdos556External.C35Q6Certificates
end

-- C35Q6CertificatesRows4
section
namespace Erdos556External.C35Q6Certificates
open C32WeakDetourData
open C32Q6Certificates (profile)
set_option autoImplicit false
set_option maxRecDepth 32768
set_option maxHeartbeats 0

macro "rowC356At4%" : term => pure (Lean.mkIdent (Lean.mkPrivateNameCore
  `C32Q6CertificatesRows4 `Erdos556External.C32Q6Certificates.row4))

macro "checkC356At4%" : term => pure (Lean.mkIdent (Lean.mkPrivateNameCore
  `C32Q6CertificatesRows4 `Erdos556External.C32Q6Certificates.check4))

private theorem guard4 : ∀ j : Fin 26, eligible (profile 4) (profile j) →
    C35WeakDetourData.Checks (profile 4) (profile j) (rowC356At4% j) := by decide +kernel

theorem choose4 (j : Fin 26) (h : eligible (profile 4) (profile j)) :
    C35WeakDetourData.Certificate (profile 4) (profile j) :=
  C35WeakDetourData.certificate _ _ _ (checkC356At4% j h) (guard4 j h)

macro "rowC356At5%" : term => pure (Lean.mkIdent (Lean.mkPrivateNameCore
  `C32Q6CertificatesRows4 `Erdos556External.C32Q6Certificates.row5))

macro "checkC356At5%" : term => pure (Lean.mkIdent (Lean.mkPrivateNameCore
  `C32Q6CertificatesRows4 `Erdos556External.C32Q6Certificates.check5))

private theorem guard5 : ∀ j : Fin 26, eligible (profile 5) (profile j) →
    C35WeakDetourData.Checks (profile 5) (profile j) (rowC356At5% j) := by decide +kernel

theorem choose5 (j : Fin 26) (h : eligible (profile 5) (profile j)) :
    C35WeakDetourData.Certificate (profile 5) (profile j) :=
  C35WeakDetourData.certificate _ _ _ (checkC356At5% j h) (guard5 j h)

macro "rowC356At6%" : term => pure (Lean.mkIdent (Lean.mkPrivateNameCore
  `C32Q6CertificatesRows4 `Erdos556External.C32Q6Certificates.row6))

macro "checkC356At6%" : term => pure (Lean.mkIdent (Lean.mkPrivateNameCore
  `C32Q6CertificatesRows4 `Erdos556External.C32Q6Certificates.check6))

private theorem guard6 : ∀ j : Fin 26, eligible (profile 6) (profile j) →
    C35WeakDetourData.Checks (profile 6) (profile j) (rowC356At6% j) := by decide +kernel

theorem choose6 (j : Fin 26) (h : eligible (profile 6) (profile j)) :
    C35WeakDetourData.Certificate (profile 6) (profile j) :=
  C35WeakDetourData.certificate _ _ _ (checkC356At6% j h) (guard6 j h)

macro "rowC356At7%" : term => pure (Lean.mkIdent (Lean.mkPrivateNameCore
  `C32Q6CertificatesRows4 `Erdos556External.C32Q6Certificates.row7))

macro "checkC356At7%" : term => pure (Lean.mkIdent (Lean.mkPrivateNameCore
  `C32Q6CertificatesRows4 `Erdos556External.C32Q6Certificates.check7))

private theorem guard7 : ∀ j : Fin 26, eligible (profile 7) (profile j) →
    C35WeakDetourData.Checks (profile 7) (profile j) (rowC356At7% j) := by decide +kernel

theorem choose7 (j : Fin 26) (h : eligible (profile 7) (profile j)) :
    C35WeakDetourData.Certificate (profile 7) (profile j) :=
  C35WeakDetourData.certificate _ _ _ (checkC356At7% j h) (guard7 j h)

end Erdos556External.C35Q6Certificates
end

-- C35Q6CertificatesRows8
section
namespace Erdos556External.C35Q6Certificates
open C32WeakDetourData
open C32Q6Certificates (profile)
set_option autoImplicit false
set_option maxRecDepth 32768
set_option maxHeartbeats 0

macro "rowC356At8%" : term => pure (Lean.mkIdent (Lean.mkPrivateNameCore
  `C32Q6CertificatesRows8 `Erdos556External.C32Q6Certificates.row8))

macro "checkC356At8%" : term => pure (Lean.mkIdent (Lean.mkPrivateNameCore
  `C32Q6CertificatesRows8 `Erdos556External.C32Q6Certificates.check8))

private theorem guard8 : ∀ j : Fin 26, eligible (profile 8) (profile j) →
    C35WeakDetourData.Checks (profile 8) (profile j) (rowC356At8% j) := by decide +kernel

theorem choose8 (j : Fin 26) (h : eligible (profile 8) (profile j)) :
    C35WeakDetourData.Certificate (profile 8) (profile j) :=
  C35WeakDetourData.certificate _ _ _ (checkC356At8% j h) (guard8 j h)

macro "rowC356At9%" : term => pure (Lean.mkIdent (Lean.mkPrivateNameCore
  `C32Q6CertificatesRows8 `Erdos556External.C32Q6Certificates.row9))

macro "checkC356At9%" : term => pure (Lean.mkIdent (Lean.mkPrivateNameCore
  `C32Q6CertificatesRows8 `Erdos556External.C32Q6Certificates.check9))

private theorem guard9 : ∀ j : Fin 26, eligible (profile 9) (profile j) →
    C35WeakDetourData.Checks (profile 9) (profile j) (rowC356At9% j) := by decide +kernel

theorem choose9 (j : Fin 26) (h : eligible (profile 9) (profile j)) :
    C35WeakDetourData.Certificate (profile 9) (profile j) :=
  C35WeakDetourData.certificate _ _ _ (checkC356At9% j h) (guard9 j h)

macro "rowC356At10%" : term => pure (Lean.mkIdent (Lean.mkPrivateNameCore
  `C32Q6CertificatesRows8 `Erdos556External.C32Q6Certificates.row10))

macro "checkC356At10%" : term => pure (Lean.mkIdent (Lean.mkPrivateNameCore
  `C32Q6CertificatesRows8 `Erdos556External.C32Q6Certificates.check10))

private theorem guard10 : ∀ j : Fin 26, eligible (profile 10) (profile j) →
    C35WeakDetourData.Checks (profile 10) (profile j) (rowC356At10% j) := by decide +kernel

theorem choose10 (j : Fin 26) (h : eligible (profile 10) (profile j)) :
    C35WeakDetourData.Certificate (profile 10) (profile j) :=
  C35WeakDetourData.certificate _ _ _ (checkC356At10% j h) (guard10 j h)

macro "rowC356At11%" : term => pure (Lean.mkIdent (Lean.mkPrivateNameCore
  `C32Q6CertificatesRows8 `Erdos556External.C32Q6Certificates.row11))

macro "checkC356At11%" : term => pure (Lean.mkIdent (Lean.mkPrivateNameCore
  `C32Q6CertificatesRows8 `Erdos556External.C32Q6Certificates.check11))

private theorem guard11 : ∀ j : Fin 26, eligible (profile 11) (profile j) →
    C35WeakDetourData.Checks (profile 11) (profile j) (rowC356At11% j) := by decide +kernel

theorem choose11 (j : Fin 26) (h : eligible (profile 11) (profile j)) :
    C35WeakDetourData.Certificate (profile 11) (profile j) :=
  C35WeakDetourData.certificate _ _ _ (checkC356At11% j h) (guard11 j h)

end Erdos556External.C35Q6Certificates
end

-- C35Q6CertificatesChoose
section
namespace Erdos556External.C35Q6Certificates
open C32WeakDetourData
open C32Q6Certificates (profile profile_cover)
set_option autoImplicit false

private theorem table (i j : Fin 26) (h : eligible (profile i) (profile j)) :
    C35WeakDetourData.Certificate (profile i) (profile j) := by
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
  · exact choose14 j h
  · exact choose15 j h
  · exact choose16 j h
  · exact choose17 j h
  · exact choose18 j h
  · exact choose19 j h
  · exact choose20 j h
  · exact choose21 j h
  · exact choose22 j h
  · exact choose23 j h
  · exact choose24 j h
  · exact choose25 j h

theorem choose (B C : Finset (Core 6)) (left : ValidProfile B) (right : ValidProfile C)
    (room : eligible B C) : C35WeakDetourData.Certificate B C := by
  obtain ⟨i,rfl⟩ := profile_cover B left
  obtain ⟨j,rfl⟩ := profile_cover C right
  exact table i j room

#print axioms choose
end Erdos556External.C35Q6Certificates
end
