module
import all Erdos556External.C6SquareBlocks

/-! Christian Hissibini. Two maximal bicliques can orient their common
edge oppositely. When both leaf sides have at least three vertices
and the two other anchors differ, each side has exactly three leaves
and their union is the five-vertex configuration. -/
namespace Erdos556External.C6OppositeBicliques

open C6ShortCyclePaths C6IsolatedBlock C6SquareBlocks
set_option autoImplicit false
universe u

/-- The exact leaf sets in the opposite-orientation case with four anchors. -/
theorem leaf_sets {V : Type u} {G : SimpleGraph V} (no6 : ¬ HasCycle G 6)
    {x y a b : V} (xy : G.Adj x y) (ay : G.Adj a y) (bx : G.Adj b x)
    (xa : x ≠ a) (yb : y ≠ b) (ab : a ≠ b)
    (largeLeft : ∃ u v : Leaf G x a, u.val ≠ y ∧ v.val ≠ y ∧ u.val ≠ v.val)
    (largeRight : ∃ u v : Leaf G y b, u.val ≠ x ∧ v.val ≠ x ∧ u.val ≠ v.val) :
    ∃ c : V, c ≠ x ∧ c ≠ y ∧ c ≠ a ∧ c ≠ b ∧
      (∀ t, G.Adj x t ∧ G.Adj a t ↔ t = y ∨ t = b ∨ t = c) ∧
      (∀ t, G.Adj y t ∧ G.Adj b t ↔ t = x ∨ t = a ∨ t = c) := by
  classical
  obtain ⟨l₁, l₂, l₁y, l₂y, leftDistinct⟩ := largeLeft
  obtain ⟨r₁, r₂, r₁x, r₂x, rightDistinct⟩ := largeRight
  have alternativeLeft : ∃ l : Leaf G x a, l.val ≠ y ∧ l.val ≠ b := by
    by_cases first : l₁.val = b
    · exact ⟨l₂, l₂y, fun eq => leftDistinct (first.trans eq.symm)⟩
    · exact ⟨l₁, l₁y, first⟩
  have alternativeRight : ∃ r : Leaf G y b, r.val ≠ x ∧ r.val ≠ a := by
    by_cases first : r₁.val = a
    · exact ⟨r₂, r₂x, fun eq => rightDistinct (first.trans eq.symm)⟩
    · exact ⟨r₁, r₁x, first⟩
  obtain ⟨l, ly, lb⟩ := alternativeLeft
  obtain ⟨r, rx, ra⟩ := alternativeRight
  have collide (u : Leaf G x a) (v : Leaf G y b) (uy : u.val ≠ y) (ub : u.val ≠ b)
      (vx : v.val ≠ x) (va : v.val ≠ a) : u.val = v.val := by
    have overlap := squares_overlap no6 xy u.property.1 u.property.2.symm ay
      bx.symm v.property.2 v.property.1.symm xa uy vx.symm yb.symm
    rcases overlap with us | same | anchors | as'
    · exact (ub us).elim
    · exact same
    · exact (ab anchors).elim
    · exact (va as'.symm).elim
  have common : l.val = r.val := collide l r ly lb rx ra
  have leftOnly (u : Leaf G x a) (uy : u.val ≠ y) (ub : u.val ≠ b) : u.val = l.val :=
    (collide u r uy ub rx ra).trans common.symm
  have rightOnly (v : Leaf G y b) (vx : v.val ≠ x) (va : v.val ≠ a) : v.val = l.val :=
    (collide l v ly lb vx va).symm
  have joinsLeft : G.Adj x b ∧ G.Adj a b := by
    by_cases first : l₁.val = b
    · exact first ▸ l₁.property
    by_cases second : l₂.val = b
    · exact second ▸ l₂.property
    exact (leftDistinct ((leftOnly l₁ l₁y first).trans (leftOnly l₂ l₂y second).symm)).elim
  have joinsRight : G.Adj y a ∧ G.Adj b a := by
    by_cases first : r₁.val = a
    · exact first ▸ r₁.property
    by_cases second : r₂.val = a
    · exact second ▸ r₂.property
    exact (rightDistinct ((rightOnly r₁ r₁x first).trans (rightOnly r₂ r₂x second).symm)).elim
  refine ⟨l.val, l.property.1.ne', ly, l.property.2.ne', lb, ?_, ?_⟩
  · intro t
    constructor
    · intro edges
      by_cases ty : t = y
      · exact .inl ty
      by_cases tb : t = b
      · exact .inr (.inl tb)
      exact .inr (.inr (leftOnly ⟨t, edges⟩ ty tb))
    · rintro (rfl | rfl | rfl)
      · exact ⟨xy, ay⟩
      · exact joinsLeft
      · exact l.property
  · intro t
    constructor
    · intro edges
      by_cases tx : t = x
      · exact .inl tx
      by_cases ta : t = a
      · exact .inr (.inl ta)
      exact .inr (.inr (rightOnly ⟨t, edges⟩ tx ta))
    · rintro (rfl | rfl | rfl)
      · exact ⟨xy.symm, bx⟩
      · exact joinsRight
      · exact common.symm ▸ r.property

#check leaf_sets
#print axioms leaf_sets

end Erdos556External.C6OppositeBicliques
