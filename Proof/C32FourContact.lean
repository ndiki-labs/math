module
import all C32FourContactBound
import all C32ContactCell17
import all C32ContactCell18
import all C32ContactCell19
import all C32ContactCell20
import all C32ContactCell21
import all C32ContactCell22
import all C32ContactCell23
import all C32ContactCell24
import all C32ContactCell25
import all C32ContactCell26
import all C32ContactCell27
import all C32ContactCell28
import all C32ContactCell29
import all C32ContactCell30

namespace Erdos556External.C32FourContact
open SimpleGraph Erdos556.OddWindows PathExtension TwoPathExtension
open PathDoubleSweep (contacts)
open C32ContactCertificates
open scoped BigOperators
set_option autoImplicit false
universe u

theorem capacity {p : Nat} (low : 16≤p) (high : p≤29) (S : Finset Nat)
    (range : ∀ v∈S,v<4*(p+1)) (independent : Independent (p+1) S) :
    S.card≤p+1 := by
  have value : p=16 ∨ p=17 ∨ p=18 ∨ p=19 ∨ p=20 ∨ p=21 ∨ p=22 ∨ p=23 ∨ p=24 ∨ p=25 ∨ p=26 ∨ p=27 ∨ p=28 ∨ p=29 := by omega
  rcases value with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact bound17 S range independent
  · exact bound18 S range independent
  · exact bound19 S range independent
  · exact bound20 S range independent
  · exact bound21 S range independent
  · exact bound22 S range independent
  · exact bound23 S range independent
  · exact bound24 S range independent
  · exact bound25 S range independent
  · exact bound26 S range independent
  · exact bound27 S range independent
  · exact bound28 S range independent
  · exact bound29 S range independent
  · exact bound30 S range independent

theorem selected {V : Type u} [Fintype V] {p q : Nat} (G : SimpleGraph V)
    (P : Path G.Adj (p+1)) (Q : Path G.Adj (q+1))
    (apart : ∀ i j,P.vertex i≠Q.vertex j) (absent : ¬Extends P)
    (wide : 9≤q) (low : 16≤p) (roof : p≤29) :
    (∑ r : Fin 4,contacts P (Q.vertex ⟨3*r.val,by have := r.isLt;omega⟩))≤p+1 :=
  C32FourContactBound.from_independence G P Q apart absent wide (capacity low roof)

#print axioms selected
end Erdos556External.C32FourContact
