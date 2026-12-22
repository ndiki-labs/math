module
import all C32FourContact
import all C45ContactCell31
import all C45ContactCell32
import all C45ContactCell33
import all C45ContactCell34
import all C45ContactCell35
import all C45ContactCell36
import all C45ContactCell37
import all C45ContactCell38
import all C45ContactCell39
import all C45ContactCell40
import all C45ContactCell41
import all C45ContactCell42
import all C45ContactCell43

namespace Erdos556External.C45FourContact
open SimpleGraph Erdos556.OddWindows PathExtension
open PathDoubleSweep (contacts)
open C32ContactCertificates
open scoped BigOperators
set_option autoImplicit false
universe u

theorem capacity {p : Nat} (low : 16≤p) (high : p≤42) (S : Finset Nat)
    (range : ∀ v∈S,v<4*(p+1)) (independent : Independent (p+1) S) :
    S.card≤p+1 := by
  by_cases short : p≤29
  · exact C32FourContact.capacity low short S range independent
  have value : p=30 ∨ p=31 ∨ p=32 ∨ p=33 ∨ p=34 ∨ p=35 ∨ p=36 ∨ p=37 ∨ p=38 ∨ p=39 ∨ p=40 ∨ p=41 ∨ p=42 := by omega
  rcases value with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact bound31 S range independent
  · exact bound32 S range independent
  · exact bound33 S range independent
  · exact bound34 S range independent
  · exact bound35 S range independent
  · exact bound36 S range independent
  · exact bound37 S range independent
  · exact bound38 S range independent
  · exact bound39 S range independent
  · exact bound40 S range independent
  · exact bound41 S range independent
  · exact bound42 S range independent
  · exact bound43 S range independent

theorem selected {V : Type u} [Fintype V] {p q : Nat} (G : SimpleGraph V)
    (P : Path G.Adj (p+1)) (Q : Path G.Adj (q+1))
    (apart : ∀ i j,P.vertex i≠Q.vertex j) (absent : ¬Extends P)
    (wide : 9≤q) (low : 16≤p) (roof : p≤42) :
    (∑ r : Fin 4,contacts P (Q.vertex ⟨3*r.val,by have := r.isLt;omega⟩))≤p+1 :=
  C32FourContactBound.from_independence G P Q apart absent wide (capacity low roof)

#print axioms selected
end Erdos556External.C45FourContact
