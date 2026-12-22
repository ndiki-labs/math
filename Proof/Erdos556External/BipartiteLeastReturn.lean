module
import all Erdos556External.BipartitePackingFlip

/-! Christian Hissibini. The least attainable return index among
maximum packings with the required front contact. The comparison
class survives later rotations and first-side exchanges. -/
namespace Erdos556External.BipartiteLeastReturn

open SimpleGraph BipartiteMaximumPathPacking BipartitePackingResidue
open BipartitePackingCounts BipartiteForwardPacking BipartitePackingEnds
open BipartiteGRSReduction (population)
open scoped Classical
set_option autoImplicit false
universe u

structure Returning {V : Type u} [Fintype V] {G : SimpleGraph V} {side : V → Bool}
    (best : Best G side) (index : Nat) where
  before : List (PairedPath G side)
  here : PairedPath G side
  later : List (PairedPath G side)
  place : best.current.paths=before++here::later
  atIndex : before.length=index
  vertex : V
  residual : vertex∈leftover best.current false
  path : Forward vertex (here::later) (first here)

structure Least {V : Type u} [Fintype V] (G : SimpleGraph V) (side : V → Bool) where
  best : Best G side
  front : FrontContact best false
  index : Nat
  result : Returning best index
  least : ∀ (other : Best G side),FrontContact other false → ∀ j,j < index → ¬Nonempty (Returning other j)

theorem has_neighbour_of_connected {V : Type u} {G : SimpleGraph V} (connected : G.Connected)
    {x y : V} (different : x≠y) : ∃ z,G.Adj x z := by
  obtain ⟨path⟩ := connected x y
  cases path with
  | nil => exact False.elim (different rfl)
  | cons edge _ => exact ⟨_,edge⟩

theorem return_exists {V : Type u} [Fintype V] {G : SimpleGraph V}
    {side : V → Bool} (proper : ∀ x y,G.Adj x y → side x≠side y)
    (connected : G.Connected) (balanced : population side false=population side true)
    (best : Best G side) (front : FrontContact best false) :
    ∃ index,Nonempty (Returning best index) := by
  classical
  obtain ⟨P,tail,head,y,yFresh,edge⟩ := front
  have ySide : side y=true := adjacent_part proper (first_part P) edge
  have yIn : y∈leftover best.current true := (leftover_iff best.current true y).2 ⟨ySide,yFresh⟩
  have a := counts best.current false
  have b := counts best.current true
  have same : (leftover best.current false).card=(leftover best.current true).card := by omega
  have positive : 0<(leftover best.current true).card := Finset.card_pos.2 ⟨y,yIn⟩
  obtain ⟨x,onX⟩ := Finset.card_pos.1 (by omega : 0<(leftover best.current false).card)
  obtain ⟨xSide,xFresh⟩ := (leftover_iff best.current false x).1 onX
  have different : x≠y := by
    intro eq
    have clash := congrArg side eq
    rw [xSide,ySide] at clash
    cases clash
  obtain ⟨z,contact⟩ := has_neighbour_of_connected connected different
  have used : z∈supports best.current.paths := by
    by_contra remainder
    exact residue_independent proper best xFresh remainder contact
  obtain ⟨Q,inQ,valid⟩ := List.mem_flatMap.1 used
  obtain ⟨before,later,place⟩ := List.append_of_mem inQ
  have zSide : side z=true := adjacent_part proper xSide contact
  obtain ⟨j,rfl⟩ := slot_of_member Q true valid zSide
  let zero : Fin Q.pairs := ⟨0,Q.positive⟩
  have start : xSlot Q zero=first Q := rfl
  have route : Forward x (Q::later) (first Q) := by
    rw [←start]
    exact Forward.stop Q later zero j (Nat.zero_le _) contact.symm
  exact ⟨before.length,⟨⟨before,Q,later,place,rfl,x,onX,route⟩⟩⟩

theorem choose {V : Type u} [Fintype V] {G : SimpleGraph V}
    {side : V → Bool} (proper : ∀ x y,G.Adj x y → side x≠side y)
    (connected : G.Connected) (balanced : population side false=population side true)
    (best : Best G side) (front : FrontContact best false) :
    Nonempty (Least G side) := by
  classical
  let use (i : Nat) : Prop := ∃ P : Best G side,FrontContact P false ∧ Nonempty (Returning P i)
  have inhabited : ∃ i,use i := by
    obtain ⟨i,h⟩ := return_exists proper connected balanced best front
    exact ⟨i,best,front,h⟩
  obtain ⟨Q,frontQ,⟨route⟩⟩ := Nat.find_spec inhabited
  exact ⟨⟨Q,frontQ,Nat.find inhabited,route,fun P leading j lower witnessed =>
    Nat.find_min inhabited lower ⟨P,leading,witnessed⟩⟩⟩

theorem positive {V : Type u} [Fintype V] {G : SimpleGraph V} {side : V → Bool}
    (proper : ∀ x y,G.Adj x y → side x≠side y) (L : Least G side) : 0<L.index := by
  by_contra! eqZero
  have none : L.result.before=[] := List.length_eq_zero_iff.1 (by rw [L.result.atIndex];omega)
  have place : L.best.current.paths=L.result.here::L.result.later := by
    simpa only [none,List.nil_append] using L.result.place
  obtain ⟨P,tail,head,y,yFresh,edge⟩ := L.front
  have same : P=L.result.here := (List.cons.inj (head.symm.trans place)).1
  have incoming : G.Adj (first L.result.here) y := same ▸ edge
  have xFresh := ((leftover_iff L.best.current false L.result.vertex).1 L.result.residual).2
  have path : Forward L.result.vertex L.best.current.paths (first L.result.here) :=
    place.symm ▸ L.result.path
  exact no_opposite_residual proper L.best xFresh yFresh path incoming

theorem earlier_avoids_residue {V : Type u} [Fintype V] {G : SimpleGraph V} {side : V → Bool}
    (L : Least G side) {P : PairedPath G side} (earlier : P∈L.result.before)
    (j : Fin P.pairs) {x : V} (fresh : x∈leftover L.best.current false) :
    ¬G.Adj (ySlot P j) x := by
  intro edge
  obtain ⟨pre,mid,occurs⟩ := List.append_of_mem earlier
  let tail := mid++L.result.here::L.result.later
  have place : L.best.current.paths=pre++P::tail := by
    simpa only [occurs,List.append_assoc,List.cons_append,tail] using L.result.place
  let zero : Fin P.pairs := ⟨0,P.positive⟩
  have plan : Forward x (P::tail) (first P) := Forward.stop P tail zero j (Nat.zero_le _) edge
  have length := congrArg List.length occurs
  simp only [List.length_append,List.length_cons,L.result.atIndex] at length
  exact L.least L.best L.front pre.length (by omega)
    ⟨⟨pre,P,tail,place,rfl,x,fresh,plan⟩⟩

theorem earlier_avoids_first {V : Type u} [Fintype V] {G : SimpleGraph V} {side : V → Bool}
    (L : Least G side) {P : PairedPath G side} (earlier : P∈L.result.before)
    (j : Fin P.pairs) : ¬G.Adj (ySlot P j) (first L.result.here) := by
  intro edge
  obtain ⟨pre,mid,occurs⟩ := List.append_of_mem earlier
  let tail := mid++L.result.here::L.result.later
  have place : L.best.current.paths=pre++P::tail := by
    simpa only [occurs,List.append_assoc,List.cons_append,tail] using L.result.place
  let zero : Fin P.pairs := ⟨0,P.positive⟩
  have rest : Forward L.result.vertex tail (first L.result.here) := lift_prefix mid L.result.path
  have plan : Forward L.result.vertex (P::tail) (first P) :=
    Forward.jump P zero j (Nat.zero_le _) edge rest
  have length := congrArg List.length occurs
  simp only [List.length_append,List.length_cons,L.result.atIndex] at length
  exact L.least L.best L.front pre.length (by omega)
    ⟨⟨pre,P,tail,place,rfl,L.result.vertex,L.result.residual,plan⟩⟩

theorem first_within {V : Type u} [Fintype V] {G : SimpleGraph V} {side : V → Bool}
    (proper : ∀ x y,G.Adj x y → side x≠side y) (L : Least G side)
    {x : V} (edge : G.Adj (first L.result.here) x) : x∈L.result.here.support := by
  by_contra outside
  by_cases earlier : x∈supports L.result.before
  · obtain ⟨P,one,two⟩ := List.mem_flatMap.1 earlier
    have thisSide : side x=true := adjacent_part proper (first_part L.result.here) edge
    obtain ⟨j,rfl⟩ := slot_of_member P true two thisSide
    exact earlier_avoids_first L one j edge.symm
  by_cases later : x∈supports L.result.later
  · exact (not_later proper L.best L.result.before L.result.later L.result.here L.result.place later).1 edge
  have fresh : x∉supports L.best.current.paths := by
    rw [L.result.place]
    simp only [supports,List.flatMap_append,List.flatMap_cons,List.mem_append,not_or]
    exact ⟨earlier,outside,later⟩
  have residual := (leftover_iff L.best.current false L.result.vertex).1 L.result.residual
  have path : Forward L.result.vertex L.best.current.paths (first L.result.here) :=
    L.result.place.symm ▸ lift_prefix L.result.before L.result.path
  exact no_opposite_residual proper L.best residual.2 fresh path edge

#check choose
#print axioms choose
#check first_within
#print axioms first_within

end Erdos556External.BipartiteLeastReturn
