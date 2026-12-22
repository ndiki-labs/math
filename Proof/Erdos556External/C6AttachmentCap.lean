module
public meta import Lean.PrivateName
import all Erdos556External.C6ShortCyclePaths
import Lean

/-! Actual attachment constraints needed in the structural nine-vertex base.
Christian Hissibini. C6-NINE-VERTEX-ATTACHMENTS-r3.md selects the consumer. -/
namespace Erdos556External.C6AttachmentCap

open C6ShortCyclePaths Erdos556.OddWindows
set_option autoImplicit false
universe u

/-- The vertices neither equal nor adjacent to the centre. -/
abbrev Exterior {V : Type u} (G : SimpleGraph V) (v : V) :=
  {x : V // x ≠ v ∧ ¬ G.Adj v x}

/-- An exterior vertex with a neighbour in the centre's neighbourhood. -/
def Attached {V : Type u} (G : SimpleGraph V) (v : V) (x : Exterior G v) : Prop :=
  ∃ a : G.neighborSet v, G.Adj a.val x.val

macro "c6PathFact%" name:ident : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `Erdos556External.C6ShortCyclePaths name.getId))

private theorem independent_neighbours {V : Type u} (G : SimpleGraph V)
    (no3 : ¬ HasCycle G 3) (r : V) (a b : G.neighborSet r) :
    ¬ G.Adj a.val b.val := by
  intro ab
  have ra : G.Adj r a.val := a.property
  have rb : G.Adj r b.val := b.property
  let P : Path G.Adj 3 := Erdos556.IndexedPaths.ofList [r,a.val,b.val]
    ⟨by simp [List.nodup_cons, ra.ne, rb.ne, ab.ne],
      .cons ra (.cons ab (.single _))⟩ rfl
  exact no3 ((c6PathFact% Erdos556External.C6ShortCyclePaths.close) P (by decide) rb.symm)

private theorem attachment_unique {V : Type u} (G : SimpleGraph V)
    (no4 : ¬ HasCycle G 4) (r : V) (x : Exterior G r) (a b : G.neighborSet r)
    (ax : G.Adj a.val x.val) (bx : G.Adj b.val x.val) : a = b := by
  classical
  by_contra unequal
  have different : a.val ≠ b.val := fun h => unequal (Subtype.ext h)
  have ra : G.Adj r a.val := a.property
  have rb : G.Adj r b.val := b.property
  let P : Path G.Adj 4 := Erdos556.IndexedPaths.ofList [r,a.val,x.val,b.val]
    ⟨by simp [List.nodup_cons, ra.ne, x.property.1.symm, rb.ne, ax.ne, different, bx.ne'],
      .cons ra (.cons ax (.cons bx.symm (.single _)))⟩ rfl
  exact no4 ((c6PathFact% Erdos556External.C6ShortCyclePaths.close) P (by decide) rb.symm)

private theorem different_sides {V : Type u} {G : SimpleGraph V} {r : V}
    (a : G.neighborSet r) (x : Exterior G r) : a.val ≠ x.val := by
  intro equal
  apply x.property.2
  rw [← equal]
  exact a.property

private theorem exterior_attached_neighbours_unique {V : Type u} (G : SimpleGraph V)
    (no4 : ¬ HasCycle G 4) (no6 : ¬ HasCycle G 6) (r : V)
    (z x y : Exterior G r) (hx : Attached G r x) (hy : Attached G r y)
    (zx : G.Adj z.val x.val) (zy : G.Adj z.val y.val) : x = y := by
  classical
  by_contra unequal
  have xy : x.val ≠ y.val := fun h => unequal (Subtype.ext h)
  obtain ⟨a, ax⟩ := hx
  obtain ⟨b, by'⟩ := hy
  by_cases shared : a = b
  · subst b
    let P : Path G.Adj 4 := Erdos556.IndexedPaths.ofList [a.val,x.val,z.val,y.val]
      ⟨by simp [List.nodup_cons, ax.ne, different_sides a z, by'.ne, zx.ne', xy, zy.ne],
        .cons ax (.cons zx.symm (.cons zy (.single _)))⟩ rfl
    exact no4 ((c6PathFact% Erdos556External.C6ShortCyclePaths.close) P (by decide) by'.symm)
  have ab : a.val ≠ b.val := fun h => shared (Subtype.ext h)
  have ra : G.Adj r a.val := a.property
  have rb : G.Adj r b.val := b.property
  let P : Path G.Adj 6 := Erdos556.IndexedPaths.ofList [r,a.val,x.val,z.val,y.val,b.val]
    ⟨by simp [List.nodup_cons, ra.ne, rb.ne, x.property.1.symm, z.property.1.symm,
      y.property.1.symm, ax.ne, different_sides a z, different_sides a y, ab,
      zx.ne', xy, (different_sides b x).symm, zy.ne, (different_sides b z).symm, by'.ne'],
      .cons ra (.cons ax (.cons zx.symm (.cons zy (.cons by'.symm (.single _)))))⟩ rfl
  exact no6 ((c6PathFact% Erdos556External.C6ShortCyclePaths.close) P (by decide) rb.symm)

/-- Geometry of the partition around any centre. -/
theorem attachment_geometry {V : Type u} (G : SimpleGraph V)
    (no3 : ¬ HasCycle G 3) (no4 : ¬ HasCycle G 4) (no6 : ¬ HasCycle G 6) (v : V) :
    (∀ a b : G.neighborSet v, ¬ G.Adj a.val b.val) ∧
    (∀ (x : Exterior G v) (a b : G.neighborSet v),
      G.Adj a.val x.val → G.Adj b.val x.val → a = b) ∧
    (∀ z x y : Exterior G v, Attached G v x → Attached G v y →
      G.Adj z.val x.val → G.Adj z.val y.val → x = y) :=
  ⟨independent_neighbours G no3 v, attachment_unique G no4 v,
    exterior_attached_neighbours_unique G no4 no6 v⟩

#check attachment_geometry
#print axioms attachment_geometry

end Erdos556External.C6AttachmentCap
