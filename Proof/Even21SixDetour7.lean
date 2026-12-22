module
import all Even21SixDetourMechanics7
import all Even21SixFanCertificate7

namespace Erdos556External.Even21SixDetour7
open SimpleGraph Erdos556.OddWindows PathExtension TwoPathExtension
set_option autoImplicit false
universe u

theorem extend {V : Type u} [Fintype V] {p δ : Nat} (G : SimpleGraph V)
    (minimum : ∀ x,δ≤degree G.Adj x) (margin : Fintype.card V+7≤4*δ)
    (stock : 36≤δ) (long : 14≤p) (roof : p≤39)
    (P : Path G.Adj (p+1)) (Q : Path G.Adj 7) (apart : ∀ i j,P.vertex i≠Q.vertex j) :
    Extends P ∨ OutsideExtension P Q :=
  Even21SixDetourMechanics7.extend Even21SixFanCertificate7.choose G minimum margin stock long roof P Q apart

#print axioms extend
end Erdos556External.Even21SixDetour7
