module
import all C13PathsOnDisjointSets
import Mathlib.Data.Fintype.Pi

/-! Christian Hissibini, private. Close a cycle from actual terminal
routes, or force all terminal attachments of a pentagon to one anchor. -/
namespace Erdos556External.C13TerminalPentagonAnchors

open RamseyC12 C12RostaFrame C12RostaRed C13ShortestOddRim
open C12ShortCircumference (relation)
open C13PathsOnDisjointSets (On connect closes)
open RamseyC9 (cycleStep)
set_option autoImplicit false

private def Arc (a b : Fin 5) (d : Nat) : Prop :=
  cycleStep a d=b ∨ cycleStep b d=a

private instance (a b : Fin 5) (d : Nat) : Decidable (Arc a b d) := by
  unfold Arc
  infer_instance

private theorem even_arc : ∀ a b : Fin 5,∃ d : Fin 5,d.val%2=0 ∧ Arc a b d.val := by
  decide +kernel

private theorem odd_arc : ∀ a b : Fin 5,a≠b → ∃ d : Fin 5,d.val%2=1 ∧ Arc a b d.val := by
  decide +kernel

private theorem with_return {n m l d : Nat} (G : Graph n) (P : Rim G 5) (F : Fin m ↪ Fin n)
    (clean : Disjoint (Set.range P.vertices) (Set.range F))
    {a b : Fin 5} {x y : Fin m} (route : (relation (G.induced F F.injective)).SimplePath l x y)
    (enter : (relation G).Adj (P.vertices a) (F x)) (leave : (relation G).Adj (P.vertices b) (F y))
    (turn : Arc b a d) (fits : d < 5) (len : d+l+2=13) : G.ContainsCycle 13 := by
  obtain ⟨base⟩ := C13PathsOnDisjointSets.rim G P fits turn
  let last : On (relation G) l (F x) (F y) (Set.range F) :=
    ⟨RamseyC9.Graph.SimplePath.liftInduced F F.injective route,fun i => ⟨route.vertex i,rfl⟩⟩
  let merged := connect base last clean enter
  have result := closes G merged ((relation G).symmetric leave)
  rwa [show d+1+l+1=13 by omega] at result

def ReturnOptions {m : Nat} (H : RamseyC9.Graph m) (x y : Fin m) : Prop :=
  (Nonempty (H.SimplePath 8 x y) ∧ Nonempty (H.SimplePath 10 x y)) ∨
  (∀ l, 7≤l → l≤11 → l%2=1 → Nonempty (H.SimplePath l x y))

theorem coincide {n m : Nat} (G : Graph n) (P : Rim G 5) (F : Fin m ↪ Fin n)
    (clean : Disjoint (Set.range P.vertices) (Set.range F)) (avoid : ¬G.ContainsCycle 13)
    {a b : Fin 5} {x y : Fin m} (routes : ReturnOptions (relation (G.induced F F.injective)) x y)
    (atX : (relation G).Adj (P.vertices a) (F x)) (atY : (relation G).Adj (P.vertices b) (F y)) :
    a=b := by
  rcases routes with ⟨eight,ten⟩ | opposite
  · by_contra ne
    obtain ⟨d,parity,turn⟩ := odd_arc b a (fun eq => ne eq.symm)
    have h := d.isLt
    rcases (show d.val=1 ∨ d.val=3 by omega) with length | length
    · obtain ⟨walk⟩ := ten
      exact avoid (with_return G P F clean walk atX atY turn h (by omega))
    obtain ⟨walk⟩ := eight
    exact avoid (with_return G P F clean walk atX atY turn h (by omega))
  exfalso
  obtain ⟨d,parity,turn⟩ := even_arc b a
  have h := d.isLt
  obtain ⟨walk⟩ := opposite (11-d.val) (by omega) (by omega) (by omega)
  exact avoid (with_return G P F clean walk atX atY turn h (by omega))

theorem unique_anchor {n m : Nat} (G : Graph n) (P : Rim G 5) (F : Fin m ↪ Fin n)
    (clean : Disjoint (Set.range P.vertices) (Set.range F)) (avoid : ¬G.ContainsCycle 13)
    (routes : ∀ {x y}, x≠y → ReturnOptions (relation (G.induced F F.injective)) x y)
    {x y : Fin m} (distinct : x≠y) {a b : Fin 5}
    (atX : (relation G).Adj (P.vertices a) (F x))
    (atY : (relation G).Adj (P.vertices b) (F y)) :
    ∀ c z, (relation G).Adj (P.vertices c) (F z) → c=a := by
  intro c z link
  by_cases same : z=x
  · subst z
    exact (coincide G P F clean avoid (routes distinct) link atY).trans
      (coincide G P F clean avoid (routes distinct) atX atY).symm
  exact coincide G P F clean avoid (routes same) link atX

#print axioms unique_anchor
end Erdos556External.C13TerminalPentagonAnchors
