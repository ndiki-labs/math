module
import all Erdos556External.BipartiteShortPaths
import all Erdos556External.MaximalReservePaths
import Mathlib.Combinatorics.SimpleGraph.DegreeSum

/-! Christian Hissibini. The low-degree vertex used in the large-side
case of the bipartite path bound comes from an actual longest path.
Only an endpoint's opposite-parity positions can be its neighbours. -/
namespace Erdos556External.BipartitePathLowDegree

open SimpleGraph Erdos556.OddWindows Erdos556.IndexedPaths LayerRoutes
open scoped Classical
set_option autoImplicit false
universe u

private def take {V : Type u} {G : SimpleGraph V} {q p : Nat} (P : Path G.Adj (q+1))
    (within : p≤q) : Path G.Adj (p+1) where
  vertex i := P.vertex ⟨i.val,by have := i.isLt; omega⟩
  injective := by
    intro i j same
    exact Fin.ext (congrArg (fun z : Fin (q+1) => z.val) (P.injective same))
  step i := P.step ⟨i.val,by have := i.isLt; omega⟩

theorem exists_low_degree {V : Type u} [Fintype V] [Nonempty V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (part : V → Bool) (crosses : ∀ x y,G.Adj x y → part x≠part y)
    (c : Nat) (absent : ¬ Nonempty (Path G.Adj (2*c+2))) :
    ∃ v, G.degree v≤c := by
  classical
  let allowed (p : Nat) := Nonempty (Path G.Adj (p+1))
  have zero : allowed 0 := by
    obtain ⟨v⟩ := (inferInstance : Nonempty V)
    exact ⟨ofList [v] ⟨by simp,.single _⟩ rfl⟩
  have count (p : Nat) (present : allowed p) : p≤Fintype.card V := by
    obtain ⟨P⟩ := present
    have size := Fintype.card_le_of_injective P.vertex P.injective
    rw [Fintype.card_fin] at size
    omega
  obtain ⟨p,⟨P⟩,maximal⟩ := MaximalReservePaths.bounded_maximum allowed zero (Fintype.card V) count
  have short : p≤2*c := by
    by_contra long
    exact absent ⟨take (p := 2*c+1) P (by omega)⟩
  let x := P.vertex ⟨0,by omega⟩
  let pool := List.ofFn P.vertex
  let route : Route G.Adj pool p x (P.vertex ⟨p,by omega⟩) :=
    ⟨P,rfl,rfl,fun i => List.mem_ofFn.2 ⟨i,rfl⟩⟩
  have locate (y : G.neighborSet x) : ∃ i : Fin (p+1), P.vertex i=y.val := by
    by_contra missing
    have fresh : y.val ∉ pool := fun present => missing (List.mem_ofFn.1 present)
    let longer := route.prepend y.val fresh y.property.symm
    have contradiction := maximal (p+1) ⟨longer.path⟩
    omega
  let position (y : G.neighborSet x) := Classical.choose (locate y)
  have located (y : G.neighborSet x) : P.vertex (position y) = y.val := Classical.choose_spec (locate y)
  have odd (y : G.neighborSet x) : (position y).val%2=1 := by
    let i := position y
    let Q := take (p := i.val) P (by have := i.isLt;omega)
    have first : Q.vertex ⟨0,by omega⟩=x := rfl
    have last : Q.vertex ⟨i.val,by omega⟩=y.val := by
      change P.vertex ⟨i.val,by have := i.isLt;omega⟩=_
      exact located y
    have par := BipartiteShortPaths.path_parity G part crosses Q
    simpa only [BipartiteLayerTransport.parity,first,last,if_neg (crosses _ _ y.property)] using par
  let index (y : G.neighborSet x) : Fin c :=
    ⟨(position y).val/2,by have := (position y).isLt;have := odd y;omega⟩
  have injective : Function.Injective index := by
    intro a b same
    have quotients := congrArg Fin.val same
    change (position a).val/2=(position b).val/2 at quotients
    have positions : position a=position b := Fin.ext (by have := odd a;have := odd b;omega)
    exact Subtype.ext ((located a).symm.trans ((congrArg P.vertex positions).trans (located b)))
  have size := Fintype.card_le_of_injective index injective
  rw [Fintype.card_fin,card_neighborSet_eq_degree] at size
  exact ⟨x,size⟩

#check exists_low_degree
#print axioms exists_low_degree

end Erdos556External.BipartitePathLowDegree
