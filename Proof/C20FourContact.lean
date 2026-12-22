module
import all C32FourContact
import all C20ContactCell15
import all C20ContactCell16

namespace Erdos556External.C20FourContact
open SimpleGraph Erdos556.OddWindows PathExtension TwoPathExtension
open PathDoubleSweep (contacts)
open C32ContactCertificates
open scoped BigOperators
set_option autoImplicit false
universe u

theorem capacity {p : Nat} (low : 14≤p) (high : p≤29) (S : Finset Nat)
    (range : ∀ v∈S,v<4*(p+1)) (independent : Independent (p+1) S) :
    S.card≤p+1 := by
  by_cases large : 16≤p
  · exact C32FourContact.capacity large high S range independent
  have value : p=14 ∨ p=15 := by omega
  rcases value with rfl|rfl
  · exact bound15 S range independent
  · exact bound16 S range independent

theorem selected {V : Type u} [Fintype V] {p q : Nat} (G : SimpleGraph V)
    (P : Path G.Adj (p+1)) (Q : Path G.Adj (q+1))
    (apart : ∀ i j,P.vertex i≠Q.vertex j) (absent : ¬Extends P)
    (wide : 9≤q) (low : 14≤p) (roof : p≤29) :
    (∑ r : Fin 4,contacts P (Q.vertex ⟨3*r.val,by have := r.isLt;omega⟩))≤p+1 :=
  C32FourContactBound.from_independence G P Q apart absent wide (capacity low roof)

#print axioms selected
end Erdos556External.C20FourContact
