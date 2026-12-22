module
import all Odd29SixDetourMechanics9
import all Odd29SixFanCertificate9

namespace Erdos556External.Odd29SixDetour9
open SimpleGraph Erdos556.OddWindows PathExtension TwoPathExtension
set_option autoImplicit false
universe u

theorem extend {V : Type u} [Fintype V] {p δ : Nat} (G : SimpleGraph V)
    (minimum : ∀ x,δ≤degree G.Adj x) (margin : Fintype.card V+9≤4*δ)
    (stock : 45≤δ) (long : 10≤p) (roof : p≤56)
    (P : Path G.Adj (p+1)) (Q : Path G.Adj 7) (apart : ∀ i j,P.vertex i≠Q.vertex j) :
    Extends P ∨ OutsideExtension P Q :=
  Odd29SixDetourMechanics9.extend Odd29SixFanCertificate9.choose G minimum margin stock long roof P Q apart

#print axioms extend
end Erdos556External.Odd29SixDetour9
