module
import all C43TriangleNumbers
import all C43TriangleWeak

namespace Erdos556External.C43TriangleBook
open SimpleGraph Erdos556.OddWindows PathExtension TwoPathExtension
open Odd22TriangleAdvance (Mode)
open C43TriangleNumbers C43TriangleModes
set_option autoImplicit false
set_option maxRecDepth 32768
set_option maxHeartbeats 0

private def tests (s : Nat) : Bool :=
  (possible (triangle s 2) 39 || decide (Low (triangle s 2))) &&
    possible (triangle s 3) 38 && possible (bipartite s) 39

private theorem all_orders (s : Fin 170) (lo : 85≤s.val) : tests s.val=true := by
  have tables : ∀ j : Fin 170,85≤j.val → tests j.val=true := by decide +kernel
  exact tables s lo

theorem seed (s : Fin 170) (lo : 85≤s.val) {t : Nat} (tLo : 2≤t) (tHi : t≤3) :
    Supported (triangle s.val t) (roof t) ∨ Low (triangle s.val t) := by
  obtain ⟨both,_⟩ := Bool.and_eq_true_iff.mp (all_orders s lo)
  obtain ⟨a,b⟩ := Bool.and_eq_true_iff.mp both
  rcases (show t=2 ∨ t=3 by omega) with rfl|rfl
  · exact (Bool.or_eq_true_iff.mp a).elim (fun old=>Or.inl (supported _ 39 old))
      (fun new=>Or.inr (of_decide_eq_true new))
  exact Or.inl (supported _ 38 b)

theorem bip (s : Fin 170) (lo : 85≤s.val) : Supported (bipartite s.val) 39 :=
  supported _ 39 (Bool.and_eq_true_iff.mp (all_orders s lo)).2

theorem advance {V : Type} [Fintype V] {p δ needed : Nat} (G : SimpleGraph V) (actual : Mode)
    (approved : Supported actual needed) (stock : actual.stock≤δ)
    (dense : Fintype.card V+actual.margin≤4*δ) (ambient : 49≤Fintype.card V)
    (minimum : ∀ v,δ≤degree G.Adj v)
    (connected : ∀ D : Set V,D.ncard<actual.routes → (G.induce Dᶜ).Connected)
    (free : ∀ x y z,G.Adj x y→G.Adj x z→¬G.Adj y z)
    (P : Path G.Adj (p+1)) (start : 3≤p) (bound : p≤39) (last : p≤needed) : Extends P := by
  obtain ⟨e,⟨routes,degree,margin,_⟩,floor,ways⟩ := approved
  exact C43TriangleAdvance.extend G e.mode floor (degree.trans stock) (by omega) ambient minimum
    (fun D few=>connected D (few.trans_le routes)) free P start bound (ways p start last)

theorem advance_seed {V : Type} [Fintype V] {p δ needed : Nat}
    (G : SimpleGraph V) (actual : Mode)
    (approved : Supported actual needed ∨ Low actual) (stock : actual.stock≤δ)
    (dense : Fintype.card V+actual.margin≤4*δ) (ambient : 49≤Fintype.card V)
    (minimum : ∀ v,δ≤degree G.Adj v)
    (connected : ∀ D : Set V,D.ncard<actual.routes → (G.induce Dᶜ).Connected)
    (free : ∀ x y z,G.Adj x y→G.Adj x z→¬G.Adj y z)
    (P : Path G.Adj (p+1)) (start : 3≤p) (bound : p≤39) (last : p≤needed) : Extends P := by
  rcases approved with usual|⟨links,degree,margin⟩
  · exact advance G actual usual stock dense ambient minimum connected free P start bound last
  exact C43TriangleWeak.extend G (degree.trans stock) (by omega) ambient minimum
    (fun D few=>connected D (few.trans_le links)) free P start bound

#print axioms seed
#print axioms bip
#print axioms advance_seed
end Erdos556External.C43TriangleBook
