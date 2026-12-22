module
import all Even20SixDetourMechanics6
import all Even20SixFanCertificate6

namespace Erdos556External.Even20SixDetour6
open SimpleGraph Erdos556.OddWindows PathExtension TwoPathExtension
set_option autoImplicit false
universe u

theorem extend {V : Type u} [Fintype V] {p δ : Nat} (G : SimpleGraph V)
    (minimum : ∀ x,δ≤degree G.Adj x) (margin : Fintype.card V+6≤4*δ)
    (stock : 36≤δ) (long : 14≤p) (roof : p≤37)
    (P : Path G.Adj (p+1)) (Q : Path G.Adj 7) (apart : ∀ i j,P.vertex i≠Q.vertex j) :
    Extends P ∨ OutsideExtension P Q :=
  Even20SixDetourMechanics6.extend Even20SixFanCertificate6.choose G minimum margin stock long roof P Q apart

#print axioms extend
end Erdos556External.Even20SixDetour6
