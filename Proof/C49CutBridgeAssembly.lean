module
import all Erdos556External.SeparatorGeometry
import all Erdos556External.ExteriorBlockReduction

/-! Glue the two prescribed-endpoint paths across the minimum separator.
Only the left path contains additional separator vertices. -/
namespace Erdos556External.C49CutBridgeAssembly

open Erdos556 SimpleGraph RamseyC9 LayerRoutes SeparatorGeometry

universe u
set_option autoImplicit false

theorem closes {V : Type u} {n p q : Nat} (G : SimpleGraph V) (ambient : Graph n)
    (embed : V ↪ Fin n) (preserves : ∀ x y,G.Adj x y → ambient.Adj (embed x) (embed y))
    (D : Set V) (B : (G.induce Dᶜ).ConnectedComponent) (A : Finset (Fin n))
    (s t : D) (different : s≠t) (x y : B) (sx : Contact B s x) (ty : Contact B t y)
    (right : ComponentPath B.toSimpleGraph q x y)
    (left : Route ambient.Adj A.toList p (embed t.val) (embed s.val))
    (far : ∀ z : B,embed z.val.val∉A) (pPos : 1≤p) (size : p+(q+2)=49) :
    ExteriorBlockReduction.ContainsExact ambient 49 := by
  let a : V := t.val
  let b : V := s.val
  have neq : a≠b := fun eq => different (Subtype.ext eq.symm)
  let back := componentRoute right
  have freshA : a∉List.ofFn (fun i => (right.path.vertex i).val.val) :=
    fun h => let ⟨off,_⟩ := side_witness right h; off t.property
  have freshB : b∉List.ofFn (fun i => (right.path.vertex i).val.val) :=
    fun h => let ⟨off,_⟩ := side_witness right h; off s.property
  obtain ⟨backward⟩ := attach_two_ends back b a freshB freshA neq.symm
    sx (show G.Adj a y.val.val from ty).symm
  let lead : ambient.SimplePath p (embed a) (embed b) :=
    ⟨left.path.vertex,left.path.injective,left.starts,left.ends,left.path.step⟩
  let tail : ambient.SimplePath (q+2) (embed b) (embed a) :=
    ⟨fun i => embed (backward.path.vertex i),embed.injective.comp backward.path.injective,
      congrArg embed backward.starts,congrArg embed backward.ends,
      fun i => preserves _ _ (backward.path.step i)⟩
  have cycle : ExteriorBlockReduction.ContainsExact ambient (p+(q+2)) := by
    apply ambient.cycle_of_two_paths lead tail (by omega) (by omega)
    intro i j beforeI beforeJ collide
    change left.path.vertex i=embed (backward.path.vertex j) at collide
    rcases List.mem_cons.mp (backward.inside j) with isB | rest
    · have endA : lead.vertex i=embed b := collide.trans (congrArg embed isB)
      have val := congrArg Fin.val (lead.injective (endA.trans lead.last.symm))
      change i.val=p at val
      omega
    rcases List.mem_cons.mp rest with isA | rightList
    · have endB : tail.vertex j=embed a := congrArg embed isA
      have val := congrArg Fin.val (tail.injective (endB.trans tail.last.symm))
      change j.val=q+2 at val
      omega
    obtain ⟨k,hk⟩ := List.mem_ofFn.mp rightList
    exact far (right.path.vertex k) ((collide.trans (congrArg embed hk.symm)) ▸ Finset.mem_toList.mp (left.inside i))
  exact size ▸ cycle

#print axioms closes
end Erdos556External.C49CutBridgeAssembly
