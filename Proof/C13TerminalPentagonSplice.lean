module
import all C13TerminalPentagonAnchors

/-! Christian Hissibini, private. Close a C13 through one inter-pentagon
edge and the prescribed terminal paths on the original graph. -/
namespace Erdos556External.C13TerminalPentagonSplice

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

private theorem arcs_even : ∀ a b u v : Fin 5, ∃ i j : Fin 5,
    Arc a u i.val ∧ Arc v b j.val ∧ (i.val+j.val)%2=0 := by decide +kernel

private theorem arcs_odd : ∀ a b u v : Fin 5, (a≠u ∨ b≠v) → ∃ i j : Fin 5,
    Arc a u i.val ∧ Arc v b j.val ∧ (i.val+j.val)%2=1 ∧ i.val+j.val≤5 := by decide +kernel

private theorem join {n m l d e : Nat} (G : Graph n) (P Q : Rim G 5) (F : Fin m ↪ Fin n)
    (apart : Disjoint (Set.range P.vertices) (Set.range Q.vertices))
    (pClean : Disjoint (Set.range P.vertices) (Set.range F))
    (qClean : Disjoint (Set.range Q.vertices) (Set.range F))
    {x y : Fin m} {a b u v : Fin 5}
    (ax : (relation G).Adj (P.vertices a) (F x)) (by' : (relation G).Adj (Q.vertices b) (F y))
    (bridge : (relation G).Adj (P.vertices u) (Q.vertices v))
    (route : (relation (G.induced F F.injective)).SimplePath l x y)
    (left : Arc a u d) (right : Arc v b e) (dFit : d<5) (eFit : e<5)
    (length : d+e+l+3=13) : G.ContainsCycle 13 := by
  obtain ⟨L⟩ := C13PathsOnDisjointSets.rim G P dFit left
  obtain ⟨R⟩ := C13PathsOnDisjointSets.rim G Q eFit right
  let both := connect L R apart bridge
  let endPath : On (relation G) l (F y) (F x) (Set.range F) :=
    ⟨RamseyC9.Graph.SimplePath.liftInduced F F.injective route.reverse,fun i => ⟨route.reverse.vertex i,rfl⟩⟩
  let whole := connect both endPath (Set.disjoint_union_left.mpr ⟨pClean,qClean⟩) by'
  have cycle := closes G whole ((relation G).symmetric ax)
  rwa [show d+1+e+1+l+1=13 by omega] at cycle

theorem closes_with_one_cut {n m : Nat} (G : Graph n) (P Q : Rim G 5) (F : Fin m ↪ Fin n)
    (apart : Disjoint (Set.range P.vertices) (Set.range Q.vertices))
    (pClean : Disjoint (Set.range P.vertices) (Set.range F))
    (qClean : Disjoint (Set.range Q.vertices) (Set.range F))
    {x y : Fin m} {a b u v : Fin 5}
    (ax : (relation G).Adj (P.vertices a) (F x)) (by' : (relation G).Adj (Q.vertices b) (F y))
    (bridge : (relation G).Adj (P.vertices u) (Q.vertices v))
    (routes :
      (∀ l, 2≤l → l≤10 → l%2=0 → Nonempty ((relation (G.induced F F.injective)).SimplePath l x y)) ∨
      ((a≠u ∨ b≠v) ∧
        ∀ l, 5≤l → l≤9 → l%2=1 → Nonempty ((relation (G.induced F F.injective)).SimplePath l x y))) :
    G.ContainsCycle 13 := by
  rcases routes with same | ⟨new,opposite⟩
  · obtain ⟨i,j,first,last,parity⟩ := arcs_even a b u v
    have iFit := i.isLt
    have jFit := j.isLt
    obtain ⟨route⟩ := same (10-i.val-j.val) (by omega) (by omega) (by omega)
    exact join G P Q F apart pClean qClean ax by' bridge route first last iFit jFit (by omega)
  obtain ⟨i,j,first,last,parity,cap⟩ := arcs_odd a b u v new
  obtain ⟨route⟩ := opposite (10-i.val-j.val) (by omega) (by omega) (by omega)
  exact join G P Q F apart pClean qClean ax by' bridge route first last i.isLt j.isLt (by omega)

#print axioms closes_with_one_cut
end Erdos556External.C13TerminalPentagonSplice
