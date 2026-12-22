module
import all Erdos556External.C6SquareBlocks

/-! Christian Hissibini. For opposite orientations whose other anchor
coincides, the two leaf sides either stay disjoint away from the
triangle, or an intersecting leaf creates the four-vertex core. -/
namespace Erdos556External.C6SharedAnchorOpposite

open C6ShortCyclePaths C6IsolatedBlock
set_option autoImplicit false
universe u

private theorem extras_equal {V : Type u} {G : SimpleGraph V} (no6 : ¬ HasCycle G 6)
    {x y a : V} (xy : x ≠ y) (xa : x ≠ a) (ya : y ≠ a)
    (c l : Leaf G x a) (r : Leaf G y a) (yc : G.Adj y c.val)
    (ly : l.val ≠ y) (rx : r.val ≠ x) (lc : l.val ≠ c.val) (rc : r.val ≠ c.val) :
    l.val = r.val := by
  classical
  by_contra lr
  exact no6 ((c6PathFact% Erdos556External.C6ShortCyclePaths.hex)
    l.property.1 l.property.2.symm r.property.2 r.property.1.symm yc c.property.1.symm
    (by simp [List.nodup_cons, l.property.1.ne, xa, rx.symm, xy, c.property.1.ne,
      l.property.2.ne', lr, ly, lc, r.property.2.ne, ya.symm, c.property.2.ne,
      r.property.1.ne', rc, yc.ne]))

/-- The exact possibilities for the leaf sides when the third anchor is shared. -/
theorem leaf_overlap {V : Type u} {G : SimpleGraph V} (no6 : ¬ HasCycle G 6)
    {x y a : V} (xy : x ≠ y) (xa : x ≠ a) (ya : y ≠ a) :
    (∀ (l : Leaf G x a) (r : Leaf G y a), l.val ≠ y → r.val ≠ x → l.val ≠ r.val) ∨
      ∃ c : Leaf G x a, G.Adj y c.val ∧
        ((∀ l : Leaf G x a, l.val = y ∨ l.val = c.val) ∨
         (∀ r : Leaf G y a, r.val = x ∨ r.val = c.val) ∨
         ∃ d : Leaf G x a, d.val ≠ y ∧ d.val ≠ c.val ∧ G.Adj y d.val ∧
           (∀ l : Leaf G x a, l.val = y ∨ l.val = c.val ∨ l.val = d.val) ∧
           (∀ r : Leaf G y a, r.val = x ∨ r.val = c.val ∨ r.val = d.val)) := by
  classical
  by_cases overlap : ∃ (l : Leaf G x a) (r : Leaf G y a), l.val ≠ y ∧ r.val ≠ x ∧ l.val = r.val
  · obtain ⟨c, r, _, _, equal⟩ := overlap
    have yc : G.Adj y c.val := equal.symm ▸ r.property.1
    refine .inr ⟨c,yc,?_⟩
    by_cases left : ∀ l : Leaf G x a, l.val = y ∨ l.val = c.val
    · exact .inl left
    by_cases right : ∀ r : Leaf G y a, r.val = x ∨ r.val = c.val
    · exact .inr (.inl right)
    obtain ⟨d, failedLeft⟩ := Classical.not_forall.mp left
    obtain ⟨s, failedRight⟩ := Classical.not_forall.mp right
    have dy : d.val ≠ y := fun eq => failedLeft (.inl eq)
    have dc : d.val ≠ c.val := fun eq => failedLeft (.inr eq)
    have sx : s.val ≠ x := fun eq => failedRight (.inl eq)
    have sc : s.val ≠ c.val := fun eq => failedRight (.inr eq)
    have common := extras_equal no6 xy xa ya c d s yc dy sx dc sc
    refine .inr (.inr ⟨d,dy,dc,common.symm ▸ s.property.1,?_,?_⟩)
    · intro l
      by_cases ly : l.val = y
      · exact .inl ly
      by_cases lc : l.val = c.val
      · exact .inr (.inl lc)
      exact .inr (.inr ((extras_equal no6 xy xa ya c l s yc ly sx lc sc).trans common.symm))
    · intro t
      by_cases tx : t.val = x
      · exact .inl tx
      by_cases tc : t.val = c.val
      · exact .inr (.inl tc)
      exact .inr (.inr (extras_equal no6 xy xa ya c d t yc dy tx dc tc).symm)
  · exact .inl (fun l r ly rx equal => overlap ⟨l,r,ly,rx,equal⟩)

#check leaf_overlap
#print axioms leaf_overlap

end Erdos556External.C6SharedAnchorOpposite
