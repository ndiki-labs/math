module
import all Erdos556External.SeparatorGeometry
import Mathlib.Combinatorics.SimpleGraph.Metric
import Mathlib.Data.Fintype.Option

/-! Christian Hissibini. The short rooted path in the large side
when its closed neighbourhoods cannot appear three times disjointly. -/
namespace Erdos556External.ShortRootedGeodesic

open SimpleGraph SeparatorGeometry Erdos556.OddWindows
open scoped Classical
set_option autoImplicit false
universe u

/-- Transport a native simple walk to the exact-edge-count component path. -/
def of_walk {V : Type u} {G : SimpleGraph V} {x y : V}
    (p : G.Walk x y) (simple : p.IsPath) : ComponentPath G p.length x y :=
  ⟨⟨fun i => p.getVert i.val,
      fun i j same => Fin.ext (simple.getVert_injOn (Nat.le_of_lt_succ i.isLt)
        (Nat.le_of_lt_succ j.isLt) same),
      fun i => p.adj_getVert_succ i.isLt⟩,
    p.getVert_zero,p.getVert_length⟩

private abbrev Ball {V : Type u} (G : SimpleGraph V) (v : V) := {w : V // w=v ∨ G.Adj v w}

private theorem size_of_ball {V : Type u} [Fintype V] (G : SimpleGraph V) (v : V) :
    TwoPathExtension.degree G.Adj v+1≤Fintype.card (Ball G v) := by
  classical
  let f : Option {w // G.Adj v w} → Ball G v
    | none => ⟨v,Or.inl rfl⟩
    | some w => ⟨w.val,Or.inr w.property⟩
  have once : Function.Injective f := by
    intro a b equal
    cases a with
    | none =>
      cases b with
      | none => rfl
      | some b =>
        have same : v=b.val := congrArg Subtype.val equal
        exact False.elim (G.irrefl (same.symm ▸ b.property))
    | some a =>
      cases b with
      | none =>
        have same : a.val=v := congrArg Subtype.val equal
        exact False.elim (G.irrefl (same ▸ a.property))
      | some b =>
        have same : a.val=b.val := congrArg (fun z : Ball G v => z.val) equal
        exact congrArg some (Subtype.ext same)
  have count := Fintype.card_le_of_injective f once
  rw [Fintype.card_option] at count
  exact count

theorem short {V : Type u} [Fintype V] (G : SimpleGraph V) (connected : G.Connected)
    {x y : V} (different : x≠y) {δ : Nat}
    (minimum : ∀ v,δ≤TwoPathExtension.degree G.Adj v) (few : Fintype.card V<3*(δ+1)) :
    ∃ q : Nat,1≤q ∧ q≤5 ∧ Nonempty (ComponentPath G q x y) := by
  classical
  obtain ⟨p,simple,shortest⟩ := connected.exists_path_of_dist x y
  have nonzero : G.dist x y≠0 :=
    dist_ne_zero_iff_ne_and_reachable.2 ⟨different,connected x y⟩
  refine ⟨p.length,by omega,?_,⟨of_walk p simple⟩⟩
  by_contra long
  let a := p.getVert 0
  let b := p.getVert 3
  let c := p.getVert 6
  have prefix_distance (n : Nat) (fits : n≤p.length) : G.dist x (p.getVert n)=n := by
    have h := length_eq_dist_of_subwalk shortest (p.isSubwalk_take n)
    rw [Walk.take_length,min_eq_left fits] at h
    exact h.symm
  have da : G.dist x a=0 := prefix_distance 0 (by omega)
  have db : G.dist x b=3 := prefix_distance 3 (by omega)
  have dc : G.dist x c=6 := prefix_distance 6 (by omega)
  have near {v w : V} (inside : w=v ∨ G.Adj v w) :
      G.dist x w≤G.dist x v+1 ∧ G.dist x v≤G.dist x w+1 := by
    rcases inside with rfl|edge
    · omega
    rcases edge.diff_dist_adj (u := x) with h|h|h <;> omega
  have disjoint {v w : V} (apart : G.dist x v+3≤G.dist x w)
      (left : Ball G v) (right : Ball G w) : left.val≠right.val := by
    intro same
    have l := near left.property
    have r := near right.property
    rw [same] at l
    omega
  let union : Ball G a⊕(Ball G b⊕Ball G c) → V :=
    Sum.elim Subtype.val (Sum.elim Subtype.val Subtype.val)
  have once : Function.Injective union := by
    rintro (a'|(b'|c')) (a''|(b''|c'')) same
    · exact congrArg Sum.inl (Subtype.ext same)
    · exact False.elim (disjoint (by omega : G.dist x a+3≤G.dist x b) a' b'' same)
    · exact False.elim (disjoint (by omega : G.dist x a+3≤G.dist x c) a' c'' same)
    · exact False.elim (disjoint (by omega : G.dist x a+3≤G.dist x b) a'' b' same.symm)
    · exact congrArg Sum.inr (congrArg Sum.inl (Subtype.ext same))
    · exact False.elim (disjoint (by omega : G.dist x b+3≤G.dist x c) b' c'' same)
    · exact False.elim (disjoint (by omega : G.dist x a+3≤G.dist x c) a'' c' same.symm)
    · exact False.elim (disjoint (by omega : G.dist x b+3≤G.dist x c) b'' c' same.symm)
    · exact congrArg Sum.inr (congrArg Sum.inr (Subtype.ext same))
  have count := Fintype.card_le_of_injective union once
  simp only [Fintype.card_sum] at count
  have sa := size_of_ball G a
  have sb := size_of_ball G b
  have sc := size_of_ball G c
  have ma := minimum a
  have mb := minimum b
  have mc := minimum c
  omega

#check short
#print axioms short

end Erdos556External.ShortRootedGeodesic
