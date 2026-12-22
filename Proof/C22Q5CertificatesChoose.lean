module
import all C22Q5CertificatesRows0
import all C22Q5CertificatesRows4
import all C22Q5CertificatesRows8
import all C22Q5CertificatesRows12

namespace Erdos556External.C22Q5Certificates
open C32WeakDetourData (Core eligible ValidProfile)
open C22WeakDetourData
open C32Q5Certificates (profile profile_cover)
set_option autoImplicit false
set_option maxHeartbeats 0

private theorem table (i j : Fin 14) (h : eligible (profile i) (profile j)) :
    Certificate (profile i) (profile j) := by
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
    (room : eligible B C) : Certificate B C := by
  obtain ⟨i,rfl⟩ := profile_cover B left
  obtain ⟨j,rfl⟩ := profile_cover C right
  exact table i j room

#print axioms choose
end Erdos556External.C22Q5Certificates
