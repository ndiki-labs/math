module
import all Odd25Strong11SixDetourMechanics
import all Even21SixFanCertificate7

namespace Erdos556External.Odd25Strong11SixDetour
open SimpleGraph Erdos556.OddWindows PathExtension TwoPathExtension
set_option autoImplicit false
universe u

theorem extend {V : Type u} [Fintype V] {p δ : Nat} (G : SimpleGraph V)
    (minimum : ∀ x,δ≤degree G.Adj x) (margin : Fintype.card V+11≤4*δ)
    (stock : 32≤δ) (long : 14≤p) (roof : p≤48)
    (P : Path G.Adj (p+1)) (Q : Path G.Adj 7) (apart : ∀ i j,P.vertex i≠Q.vertex j) :
    Extends P ∨ OutsideExtension P Q :=
  Odd25Strong11SixDetourMechanics.extend Even21SixFanCertificate7.choose G minimum margin stock long roof P Q apart

#print axioms extend
end Erdos556External.Odd25Strong11SixDetour
