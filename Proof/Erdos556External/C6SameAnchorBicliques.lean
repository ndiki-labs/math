module
import all Erdos556External.C6SquareBlocks

/-! Christian Hissibini. For two distinct bicliques with the same
orientation at a shared edge, maximality forces one upper anchor
to be a leaf of the other biclique. -/
namespace Erdos556External.C6SameAnchorBicliques

open C6ShortCyclePaths C6IsolatedBlock C6IsolatedBlockEdges C6MaximalBicliques C6SquareBlocks SimpleGraph
set_option autoImplicit false
universe u

private theorem cyclic_full {V : Type u} {G : SimpleGraph V} {a b : V} (ab : a ≠ b)
    (u v : Leaf G a b) (uv : u.val ≠ v.val) : CyclicBiclique G (full G a b) := by
  let left : Set V := {a,b}
  let right : Set V := {x | G.Adj a x ∧ G.Adj b x}
  have apart : Disjoint left right := by
    rw [Set.disjoint_left]
    intro z hz edge
    have atAnchor : z = a ∨ z = b := by simpa [left] using hz
    rcases atAnchor with equal | equal
    · exact G.irrefl (equal ▸ edge.1)
    · exact G.irrefl (equal ▸ edge.2)
  have below := (chosen_subgraph (G := G) ab (fun _ => a) (fun _ => .inl rfl)).2.1
  refine ⟨below, left, right, apart, ⟨a, by simp [left], b, by simp [left], ab⟩,
    ⟨u.val, u.property, v.val, v.property, uv⟩, ?_⟩
  intro x y
  change (full G a b).Adj x y ↔ (x ∈ left ∧ y ∈ right) ∨ (y ∈ left ∧ x ∈ right)
  simp only [full_adj, Incidence, left, right, Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_setOf_eq]

/-- A maximal biclique with two leaves can be read from its other side. -/
theorem rotate_square {V : Type u} {G : SimpleGraph V}
    {x y a s : V} (maximal : Maximal (CyclicBiclique G) (full G x a))
    (xy : G.Adj x y) (ay : G.Adj a y) (xs : G.Adj x s) (as' : G.Adj a s)
    (xa : x ≠ a) (ys : y ≠ s) (only : ∀ t : Leaf G x a, t.val = y ∨ t.val = s) :
    full G x a = full G y s := by
  have eligible := cyclic_full ys ⟨x,xy.symm,xs.symm⟩ ⟨a,ay.symm,as'.symm⟩ xa
  have rotate : full G x a ≤ full G y s := by
    have oriented {p q : V} (root : p = x ∨ p = a) (leaf : G.Adj x q ∧ G.Adj a q) :
        (full G y s).Adj p q := by
      apply full_adj.2
      have atRoot : q = y ∨ q = s := only ⟨q,leaf⟩
      rcases root with rfl | rfl
      · exact .inr ⟨atRoot,xy.symm,xs.symm⟩
      · exact .inr ⟨atRoot,ay.symm,as'.symm⟩
    intro p q edge
    rcases full_adj.1 edge with ⟨root,leaf⟩ | ⟨root,leaf⟩
    · exact oriented root leaf
    · exact (oriented root leaf).symm
  exact le_antisymm rotate (maximal.2 eligible rotate)

private theorem cannot_rotate_to_larger {V : Type u} {G : SimpleGraph V}
    {x y a b s : V} (maximal : Maximal (CyclicBiclique G) (full G x a))
    (xy : G.Adj x y) (ay : G.Adj a y) (by' : G.Adj b y)
    (xs : G.Adj x s) (as' : G.Adj a s) (bs : G.Adj b s)
    (xa : x ≠ a) (xb : x ≠ b) (ab : a ≠ b) (ys : y ≠ s)
    (only : ∀ t : Leaf G x a, t.val = y ∨ t.val = s) : False := by
  have same := rotate_square maximal xy ay xs as' xa ys only
  have edge : (full G y s).Adj y b := full_adj.2 (.inl ⟨.inl rfl,by'.symm,bs.symm⟩)
  rcases full_adj.1 (same.symm ▸ edge) with ⟨root,_⟩ | ⟨root,_⟩
  · exact root.elim xy.ne' ay.ne'
  · exact root.elim xb.symm ab.symm

private theorem collide {V : Type u} {G : SimpleGraph V}
    (no6 : ¬ HasCycle G 6) {x y a b : V} (xy : G.Adj x y) (ay : G.Adj a y)
    (by' : G.Adj b y) (xa : x ≠ a) (xb : x ≠ b) (ab : a ≠ b)
    (l : Leaf G x a) (r : Leaf G x b) (ly : l.val ≠ y) (ry : r.val ≠ y)
    (lb : l.val ≠ b) (ra : r.val ≠ a) : l.val = r.val := by
  rcases squares_overlap no6 xy l.property.1 l.property.2.symm ay
      r.property.1 r.property.2.symm by' xa ly xb ry with same | hitsB | hitsA | anchors
  · exact same
  · exact (lb hitsB).elim
  · exact (ra hitsA.symm).elim
  · exact (ab anchors).elim

/-- Shared orientation and maximality force an anchor into the other leaf side. -/
theorem crossing_anchor {V : Type u} {G : SimpleGraph V}
    (no6 : ¬ HasCycle G 6) {x y a b : V} (xy : G.Adj x y) (ay : G.Adj a y)
    (by' : G.Adj b y) (xa : x ≠ a) (xb : x ≠ b) (ab : a ≠ b)
    (maximal : Maximal (CyclicBiclique G) (full G x a))
    (l : Leaf G x a) (r : Leaf G x b) (ly : l.val ≠ y) (ry : r.val ≠ y) :
    (G.Adj x a ∧ G.Adj b a) ∨ (G.Adj x b ∧ G.Adj a b) := by
  classical
  by_contra neither
  have avoidLeft (t : Leaf G x a) : t.val ≠ b :=
    fun eq => neither (.inr (eq ▸ t.property))
  have avoidRight (t : Leaf G x b) : t.val ≠ a :=
    fun eq => neither (.inl (eq ▸ t.property))
  have same := collide no6 xy ay by' xa xb ab l r ly ry (avoidLeft l) (avoidRight r)
  have only (t : Leaf G x a) : t.val = y ∨ t.val = l.val := by
    by_cases ty : t.val = y
    · exact .inl ty
    exact .inr ((collide no6 xy ay by' xa xb ab t r ty ry (avoidLeft t) (avoidRight r)).trans same.symm)
  exact cannot_rotate_to_larger maximal xy ay by' l.property.1 l.property.2
    (same.symm ▸ r.property.2) xa xb ab ly.symm only

/-- If exactly one anchor crosses, the opposite leaf side is the two
specified vertices, so the smaller biclique can be rotated to the triangle. -/
theorem leaf_side_of_one_crossing {V : Type u} {G : SimpleGraph V}
    (no6 : ¬ HasCycle G 6) {x y a b : V} (xy : G.Adj x y) (ay : G.Adj a y)
    (by' : G.Adj b y) (xa : x ≠ a) (xb : x ≠ b) (ab : a ≠ b)
    (maximal : Maximal (CyclicBiclique G) (full G x a))
    (crossed : G.Adj x a ∧ G.Adj b a) (uncrossed : ¬ (G.Adj x b ∧ G.Adj a b))
    (l : Leaf G x a) (ly : l.val ≠ y) :
    ∀ t, G.Adj x t ∧ G.Adj b t ↔ t = y ∨ t = a := by
  classical
  intro t
  constructor
  · intro edges
    by_cases ty : t = y
    · exact .inl ty
    by_cases ta : t = a
    · exact .inr ta
    let r : Leaf G x b := ⟨t,edges⟩
    have avoidLeft (v : Leaf G x a) : v.val ≠ b := fun eq => uncrossed (eq ▸ v.property)
    have same := collide no6 xy ay by' xa xb ab l r ly ty (avoidLeft l) ta
    have only (v : Leaf G x a) : v.val = y ∨ v.val = l.val := by
      by_cases vy : v.val = y
      · exact .inl vy
      exact .inr ((collide no6 xy ay by' xa xb ab v r vy ty (avoidLeft v) ta).trans same.symm)
    exact (cannot_rotate_to_larger maximal xy ay by' l.property.1 l.property.2
      (same.symm ▸ edges.2) xa xb ab ly.symm only).elim
  · rintro (rfl | rfl)
    · exact ⟨xy,by'⟩
    · exact crossed

/-- With both crossings, the shared core is complete on four vertices.
Either one leaf side stops at the core, or both share one extra vertex. -/
theorem leaf_sides_of_two_crossings {V : Type u} {G : SimpleGraph V}
    (no6 : ¬ HasCycle G 6) {x y a b : V} (xy : G.Adj x y) (ay : G.Adj a y)
    (by' : G.Adj b y) (xa : x ≠ a) (xb : x ≠ b) (ab : a ≠ b) :
    (∀ l : Leaf G x a, l.val = y ∨ l.val = b) ∨
    (∀ r : Leaf G x b, r.val = y ∨ r.val = a) ∨
    (∃ l : Leaf G x a, l.val ≠ y ∧ l.val ≠ b ∧
      (G.Adj x l.val ∧ G.Adj b l.val) ∧
      (∀ u : Leaf G x a, u.val = y ∨ u.val = b ∨ u.val = l.val) ∧
      (∀ v : Leaf G x b, v.val = y ∨ v.val = a ∨ v.val = l.val)) := by
  classical
  by_cases left : ∀ l : Leaf G x a, l.val = y ∨ l.val = b
  · exact .inl left
  by_cases right : ∀ r : Leaf G x b, r.val = y ∨ r.val = a
  · exact .inr (.inl right)
  obtain ⟨l, failedL⟩ := Classical.not_forall.mp left
  obtain ⟨r, failedR⟩ := Classical.not_forall.mp right
  have ly : l.val ≠ y := fun eq => failedL (.inl eq)
  have lb : l.val ≠ b := fun eq => failedL (.inr eq)
  have ry : r.val ≠ y := fun eq => failedR (.inl eq)
  have ra : r.val ≠ a := fun eq => failedR (.inr eq)
  have common := collide no6 xy ay by' xa xb ab l r ly ry lb ra
  refine .inr (.inr ⟨l, ly, lb, common.symm ▸ r.property, ?_, ?_⟩)
  · intro u
    by_cases uy : u.val = y
    · exact .inl uy
    by_cases ub : u.val = b
    · exact .inr (.inl ub)
    exact .inr (.inr ((collide no6 xy ay by' xa xb ab u r uy ry ub ra).trans common.symm))
  · intro v
    by_cases vy : v.val = y
    · exact .inl vy
    by_cases va : v.val = a
    · exact .inr (.inl va)
    exact .inr (.inr (collide no6 xy ay by' xa xb ab l v ly vy lb va).symm)

#check rotate_square
#check crossing_anchor
#check leaf_side_of_one_crossing
#check leaf_sides_of_two_crossings
#print axioms rotate_square
#print axioms crossing_anchor
#print axioms leaf_side_of_one_crossing
#print axioms leaf_sides_of_two_crossings

end Erdos556External.C6SameAnchorBicliques
