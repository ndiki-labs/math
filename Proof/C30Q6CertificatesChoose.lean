module
import all C30Q6CertificatesRows0
import all C30Q6CertificatesRows4
import all C30Q6CertificatesRows8
import all C30Q6CertificatesRows12
import all C30Q6CertificatesRows16
import all C30Q6CertificatesRows20
import all C30Q6CertificatesRows24

namespace Erdos556External.C30Q6Certificates
open C32WeakDetourData
open C32Q6Certificates (profile profile_cover)
set_option autoImplicit false

private theorem table (i j : Fin 26) (h : eligible (profile i) (profile j)) :
    C30WeakDetourData.Certificate (profile i) (profile j) := by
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
    (room : eligible B C) : C30WeakDetourData.Certificate B C := by
  obtain ⟨i,rfl⟩ := profile_cover B left
  obtain ⟨j,rfl⟩ := profile_cover C right
  exact table i j room

#print axioms choose
end Erdos556External.C30Q6Certificates
