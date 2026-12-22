module
import all C13ExteriorRimSplice
import all C12SpokeNormalization

/-! Christian Hissibini, private. Join real exterior paths to the
even arc of the shortest nine-cycle. -/
namespace Erdos556External.C13GirthNineAnchors

open RamseyC12 C12RimSplice C12RostaFrame C12RostaRed C13RimExterior C13ShortestOddRim
open C12ShortCircumference (relation)
open RamseyC9 (cycleStep)
set_option autoImplicit false

theorem no_edge_with_two_routes {n : Nat} (G : Graph n) (r : Rim G 9) (E : Exterior G r)
    (shorter : MissingShorterOdd G 9) (avoid : ¬G.ContainsCycle 13) {x y : Fin (n-9)}
    (contactX : 0<E.contact x) (contactY : 0<E.contact y)
    (three : (relation E.graph).SimplePath 3 x y)
    (five : (relation E.graph).SimplePath 5 x y) :
    ¬(relation E.graph).Adj x y := by
  intro adjacent
  obtain ⟨a,ha⟩ := Finset.card_pos.mp contactX
  obtain ⟨b,hb⟩ := Finset.card_pos.mp contactY
  have edge : G.adj (E.label x) (E.label y)=true := adjacent
  have distinct : E.label x≠E.label y := by
    intro same
    rw [same,G.loopless] at edge
    cases edge
  have exclude {u v : Fin (n-9)} (c : Fin 9) (d : Nat) (known : d<9) (even : d%2=0)
      (outC : c∈touches r (E.label u)) (outD : cycleStep c d∈touches r (E.label v))
      (joint : G.adj (E.label u) (E.label v)=true) (apart : E.label u≠E.label v)
      (P3 : (relation E.graph).SimplePath 3 v u)
      (P5 : (relation E.graph).SimplePath 5 v u) : False := by
    have actual := addTwo G r known (E.label v) (E.label u) (E.fresh v) (E.fresh u)
      apart.symm ((G.symm _ _).trans joint) c outC outD
    have enough : 9≤d+3 := by
      by_contra! small
      exact shorter (d+3) (by omega) small actual
    have cases : d=6 ∨ d=8 := by omega
    rcases cases with rfl | rfl
    · exact avoid (C13ExteriorRimSplice.along_exterior G r E (d:=6) (by decide) c P5 outD outC)
    exact avoid (C13ExteriorRimSplice.along_exterior G r E (d:=8) (by decide) c P3 outD outC)
  obtain ⟨d,move⟩ := (C12SpokeNormalization.idx_bijection a).2 b
  change cycleStep a d.val=b at move
  by_cases even : d.val%2=0
  · exact exclude a d.val d.isLt even ha (move.symm ▸ hb) edge distinct three.reverse five.reverse
  have positive : 0<d.val := by omega
  have back := shift_reverse a b d.isLt.le move.symm
  exact exclude b (9-d.val) (by omega) (by omega) hb (back ▸ ha) ((G.symm _ _).trans edge) distinct.symm three five

set_option pp.fullNames true in
#check @no_edge_with_two_routes
#print axioms no_edge_with_two_routes
end Erdos556External.C13GirthNineAnchors
