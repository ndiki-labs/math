module
import all Even22SixDetourMechanics10
import all Odd31SixFanCertificate10

namespace Erdos556External.Even22SixDetour10
open SimpleGraph Erdos556.OddWindows PathExtension TwoPathExtension
set_option autoImplicit false
universe u

theorem extend {V : Type u} [Fintype V] {p δ : Nat} (G : SimpleGraph V)
    (minimum : ∀ x,δ≤degree G.Adj x) (margin : Fintype.card V+10≤4*δ)
    (stock : 35≤δ) (long : 10≤p) (roof : p≤41)
    (P : Path G.Adj (p+1)) (Q : Path G.Adj 7) (apart : ∀ i j,P.vertex i≠Q.vertex j) :
    Extends P ∨ OutsideExtension P Q :=
  Even22SixDetourMechanics10.extend Odd31SixFanCertificate10.choose G minimum margin stock long roof P Q apart

#print axioms extend
end Erdos556External.Even22SixDetour10
