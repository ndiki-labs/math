module
import all Erdos556External.FourTailClosure

/-! Private #556, Christian Hissibini. Three unused positions: actual
mixed/distinct attachment consumers and recruitment of the residual.
Candidate only. No claim that the remaining residual is refuted.
-/
namespace Erdos556External.AlternatingCycleWindow
open RamseyC9 ExteriorBlockReduction
set_option autoImplicit false

private theorem close_two_fresh {N d : Nat} (B : Graph N) {a b : Fin N}
    (P : B.SimplePath d a b) (positive : 1≤d) (x y : Fin N)
    (different : x≠y) (xOutside : ∀ i,x≠P.vertex i) (yOutside : ∀ i,y≠P.vertex i)
    (first : B.Adj b x) (middle : B.Adj x y) (last : B.Adj y a) :
    ContainsExact B (d+3) := by
  let chain : Fin 2 → Fin N := fun i => if i.val=0 then x else y
  have injective : Function.Injective chain := by
    intro i j equal
    dsimp only [chain] at equal
    split at equal <;> split at equal
    · exact Fin.ext (by omega)
    · exact False.elim (different equal)
    · exact False.elim (different equal.symm)
    · exact Fin.ext (show i.val=j.val by have := i.isLt;have := j.isLt;omega)
  have avoid : ∀ i k,chain i≠P.vertex k := by
    intro i k
    dsimp only [chain]
    split
    · exact xOutside k
    · exact yOutside k
  have edges : ∀ i : Fin 1,B.Adj (chain i.castSucc) (chain i.succ) := by
    intro i
    have only : i=0 := Fin.ext (show i.val=0 by have := i.isLt;omega)
    subst i
    exact middle
  have actual := FreshChainClosure.cycle_by_adjoining_fresh_chain B P positive
    (t:=2) (by decide) chain injective avoid first edges last
  exact actual

def Prepared.shortCommon {N m : Nat} {G H : Graph N}
    (P : Prepared G H m) (u v : Fin N) (i : Fin 3) : Prop :=
  P.commonTail u v i.castSucc

theorem Prepared.close_short_mixed_first {N m : Nat} {G H : Graph N}
    (P : Prepared G H m) (room : P.window.lastOffset+4≤P.length)
    (u : Fin N) (inside : u∈P.E) (avoid : ∀ k,u≠P.path.vertex k)
    (i : Fin 3) (common : P.shortCommon u (P.window.outer 0) i)
    (direct : (if P.red_first then H else G).Adj u
      (P.window.outer (Fin.last P.window.anchors))) :
    ContainsExact (if P.red_first then H else G) (2*P.window.anchors+3) := by
  let B := if P.red_first then H else G
  let x := P.cycle (P.tailPosition i.castSucc)
  have small : P.window.lastOffset+1+i.val<P.length := by have := i.isLt;omega
  exact close_two_fresh B P.path (by have := P.window.positive;omega) u x
    (P.outside u inside _) avoid
    (P.cycle_position_outside_path _ (by omega) small)
    (B.symmetric direct) common.1 (B.symmetric common.2)

theorem Prepared.close_short_mixed_last {N m : Nat} {G H : Graph N}
    (P : Prepared G H m) (room : P.window.lastOffset+4≤P.length)
    (u : Fin N) (inside : u∈P.E) (avoid : ∀ k,u≠P.path.vertex k)
    (i : Fin 3) (common : P.shortCommon u
      (P.window.outer (Fin.last P.window.anchors)) i)
    (direct : (if P.red_first then H else G).Adj u (P.window.outer 0)) :
    ContainsExact (if P.red_first then H else G) (2*P.window.anchors+3) := by
  let B := if P.red_first then H else G
  let x := P.cycle (P.tailPosition i.castSucc)
  have small : P.window.lastOffset+1+i.val<P.length := by have := i.isLt;omega
  exact close_two_fresh B P.path (by have := P.window.positive;omega) x u
    (Ne.symm (P.outside u inside _))
    (P.cycle_position_outside_path _ (by omega) small) avoid
    common.2 (B.symmetric common.1) direct

theorem Prepared.close_short_distinct {N m : Nat} {G H : Graph N}
    (P : Prepared G H m) (room : P.window.lastOffset+4≤P.length)
    (u : Fin N) (inside : u∈P.E) (avoid : ∀ k,u≠P.path.vertex k)
    (i j : Fin 3) (different : i≠j)
    (first : P.shortCommon u (P.window.outer 0) i)
    (last : P.shortCommon u (P.window.outer (Fin.last P.window.anchors)) j) :
    ContainsExact (if P.red_first then H else G) (2*P.window.anchors+4) := by
  have iSmall : P.window.lastOffset+1+i.val<P.length := by have := i.isLt;omega
  have jSmall : P.window.lastOffset+1+j.val<P.length := by have := j.isLt;omega
  exact P.close_at_two_unused_positions u inside avoid
    (P.window.lastOffset+1+i.val) (P.window.lastOffset+1+j.val)
    (by omega) (by omega) iSmall jSmall
    (fun equal => different (Fin.ext (by omega))) first last

theorem Prepared.short_direct_or_common {N m : Nat} {G H : Graph N}
    (P : Prepared G H m) (covers : ∀ x y,x≠y → G.Adj x y ∨ H.Adj x y)
    (u v : Fin N) (uIn : u∈P.E) (vIn : v∈P.E) (different : u≠v) :
    (if P.red_first then H else G).Adj u v ∨ ∃ i : Fin 3,P.shortCommon u v i := by
  rcases P.cover_red_blue covers u v different with red | blue
  · obtain ⟨j,edges⟩ := MaximalCycleClosingWindows.common_two_from_red_exterior_edge P.four
      (if P.red_first then G else H) (if P.red_first then H else G) (P.cover_red_blue covers)
      P.cycle P.cycle_injective P.red_rim P.red_cycle_maximum
      (cycleStep P.window.base (P.window.lastOffset+1)) u v
      (P.outside u uIn) (P.outside v vIn) different red
    refine Or.inr ⟨j.castSucc,?_⟩
    change (if P.red_first then H else G).Adj u
      (P.cycle (cycleStep P.window.base (P.window.lastOffset+1+j.val))) ∧
      (if P.red_first then H else G).Adj v
      (P.cycle (cycleStep P.window.base (P.window.lastOffset+1+j.val)))
    simpa only [cycleStep_add] using edges
  · exact Or.inl blue

end Erdos556External.AlternatingCycleWindow
