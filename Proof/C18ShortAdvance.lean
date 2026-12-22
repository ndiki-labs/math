module
import all C20ShortAdvance

/-! Christian Hissibini, private. The six-edge growth bound proved for
the C20 induction also works for the C18 short paths, and uniformly at
the smaller even lengths whenever the same local hypotheses hold. -/
namespace Erdos556External.C18ShortAdvance
open SimpleGraph Erdos556.OddWindows TwoPathExtension ShortExteriorSplice
set_option autoImplicit false
universe u

theorem grow_to {V : Type u} [Fintype V] {p δ k t : Nat} (G : SimpleGraph V)
    (minimum : ∀ v,δ≤degree G.Adj v) (stock : p<δ)
    (network : ∀ D : Set V,D.ncard < k → (G.induce Dᶜ).Connected) (links : (p+2)/2 < k)
    (dense : Fintype.card V+1 ≤ 4*δ)
    (P : Path G.Adj (p+1)) (long : 3≤p) (short : p≤15) (room : p+6≤t) :
    ExtendsBy P (t-p) := by
  obtain ⟨gap,pos,small,Q,first,last⟩ :=
    C20ShortAdvance.grow G minimum stock network links dense P long short
  exact ⟨gap,pos,by omega,Q,first,last⟩

theorem advance {V : Type u} [Fintype V] {p δ k : Nat} (G : SimpleGraph V)
    (minimum : ∀ v,δ≤degree G.Adj v) (stock : p<δ)
    (network : ∀ D : Set V,D.ncard < k → (G.induce Dᶜ).Connected) (links : (p+2)/2 < k)
    (dense : Fintype.card V+1 ≤ 4*δ)
    (P : Path G.Adj (p+1)) (long : 3≤p) (short : p≤11) : ExtendsBy P (17-p) :=
  grow_to (t:=17) G minimum stock network links dense P long (by omega) (by omega)

theorem advance_profile {V : Type u} [Fintype V] {p δ k : Nat} (G : SimpleGraph V)
    (minimum : ∀ v,δ≤degree G.Adj v) (stock : 12≤δ)
    (network : ∀ D : Set V,D.ncard < k → (G.induce Dᶜ).Connected) (links : 9≤k)
    (dense : Fintype.card V+1 ≤ 4*δ)
    (P : Path G.Adj (p+1)) (long : 3≤p) (short : p≤11) : ExtendsBy P (17-p) :=
  advance G minimum (by omega) network (by omega) dense P long short

#print axioms grow_to
#print axioms advance
#print axioms advance_profile
end Erdos556External.C18ShortAdvance
