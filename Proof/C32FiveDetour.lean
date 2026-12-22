module
import all C32WeakDetour
import all C32Q5CertificatesChoose

namespace Erdos556External.C32FiveDetour
open SimpleGraph Erdos556.OddWindows PathExtension TwoPathExtension
set_option autoImplicit false
universe u

theorem extend {V : Type u} [Fintype V] {p δ surplus : Nat} (G : SimpleGraph V)
    (minimum : ∀ x,δ≤degree G.Adj x) (margin : Fintype.card V+surplus≤4*δ)
    (floor : 1≤surplus) (stock : 22≤δ) (credit : 26≤δ+surplus) (room : 25≤δ ∨ 10≤surplus)
    (long : 16≤p) (roof : p≤29) (P : Path G.Adj (p+1)) (Q : Path G.Adj 6)
    (apart : ∀ i j,P.vertex i≠Q.vertex j) : Extends P ∨ OutsideExtension P Q :=
  C32WeakDetour.extend G (by decide) (by decide) C32Q5Certificates.choose
    minimum margin floor stock credit room long roof P Q apart

#print axioms extend
end Erdos556External.C32FiveDetour
