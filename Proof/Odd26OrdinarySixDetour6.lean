module
import all Odd26OrdinarySixDetourMechanics6
import all Even20SixFanCertificate6

namespace Erdos556External.Odd26OrdinarySixDetour6
open SimpleGraph Erdos556.OddWindows PathExtension TwoPathExtension
set_option autoImplicit false
universe u

theorem extend {V : Type u} [Fintype V] {p δ : Nat} (G : SimpleGraph V)
    (minimum : ∀ x,δ≤degree G.Adj x) (margin : Fintype.card V+6≤4*δ)
    (stock : 42≤δ) (long : 14≤p) (roof : p≤50)
    (P : Path G.Adj (p+1)) (Q : Path G.Adj 7) (apart : ∀ i j,P.vertex i≠Q.vertex j) :
    Extends P ∨ OutsideExtension P Q :=
  Odd26OrdinarySixDetourMechanics6.extend Even20SixFanCertificate6.choose G minimum margin stock long roof P Q apart

#print axioms extend
end Erdos556External.Odd26OrdinarySixDetour6
