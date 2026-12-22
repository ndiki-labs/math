module
import all Odd23TriangleModes

namespace Erdos556External.Odd23TriangleBook
open SimpleGraph Erdos556.OddWindows PathExtension TwoPathExtension
open Odd23TriangleAdvance Odd23TriangleNumbers Odd23TriangleModes
set_option autoImplicit false
set_option maxRecDepth 32768
set_option maxHeartbeats 0

private theorem all_orders (s : Fin 186) (lo : 93≤s.val) :
    (possible (triangle s.val 2) && possible (triangle s.val 3) && possible (bipartite s.val))=true := by
  have tables : ∀ j : Fin 186,93≤j.val →
      (possible (triangle j.val 2) && possible (triangle j.val 3) && possible (bipartite j.val))=true := by
    decide +kernel
  exact tables s lo

theorem seed (s : Fin 186) (lo : 93≤s.val) {t : Nat} (tLo : 2≤t) (tHi : t≤3) :
    Supported (triangle s.val t) := by
  obtain ⟨both,_⟩ := Bool.and_eq_true_iff.mp (all_orders s lo)
  obtain ⟨a,b⟩ := Bool.and_eq_true_iff.mp both
  rcases (show t=2 ∨ t=3 by omega) with rfl|rfl
  · exact supported _ a
  exact supported _ b

theorem bip (s : Fin 186) (lo : 93≤s.val) : Supported (bipartite s.val) :=
  supported _ (Bool.and_eq_true_iff.mp (all_orders s lo)).2

theorem advance {V : Type} [Fintype V] {p δ : Nat} (G : SimpleGraph V) (actual : Mode)
    (approved : Supported actual) (stock : actual.stock≤δ)
    (dense : Fintype.card V+actual.margin≤4*δ) (ambient : 49≤Fintype.card V)
    (minimum : ∀ v,δ≤degree G.Adj v)
    (connected : ∀ D : Set V,D.ncard<actual.routes → (G.induce Dᶜ).Connected)
    (free : ∀ x y z,G.Adj x y→G.Adj x z→¬G.Adj y z)
    (P : Path G.Adj (p+1)) (start : 3≤p) (last : p≤43) : Extends P := by
  obtain ⟨m,⟨routes,degree,margin⟩,floor,ways⟩ := approved
  exact Odd23TriangleAdvance.extend G m floor (degree.trans stock) (by omega) ambient minimum
    (fun D few=>connected D (few.trans_le routes)) free P start last (ways p start last)

#print axioms seed
#print axioms bip
#print axioms advance
end Erdos556External.Odd23TriangleBook
