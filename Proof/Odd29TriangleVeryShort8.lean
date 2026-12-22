module
public meta import Lean.PrivateName
import all Odd29TriangleShortStandard8
import all OddTrianglePathFour8
import all OddTrianglePathFive8
import all OddTrianglePathSix8
import all OddTrianglePathSeven8
import all Erdos556External.OddAdaptivePathAdvance

namespace Erdos556External.Odd29TriangleVeryShort8
open SimpleGraph Erdos556.OddWindows PathExtension TwoPathExtension
set_option autoImplicit false

macro "odd33TriangleShortFact%" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `Erdos556External.OddAdaptivePathAdvance
    `Erdos556External.OddAdaptivePathAdvance.short_path_extension))

theorem extend {V : Type} [Fintype V] {p δ : Nat} (G : SimpleGraph V)
    (stock : 46≤δ) (density : Fintype.card V+8≤4*δ) (ambient : 112≤Fintype.card V)
    (minimum : ∀ v,δ≤degree G.Adj v)
    (connected : ∀ D : Set V,D.ncard<p+1 → (G.induce Dᶜ).Connected)
    (free : ∀ x y z,G.Adj x y→G.Adj x z→¬G.Adj y z)
    (P : Path G.Adj (p+1)) (lo : 3≤p) (hi : p≤16) : Extends P := by
  by_cases short : p≤3
  · exact odd33TriangleShortFact% G minimum (by omega) (by omega) P lo
  by_cases four : p=4
  · subst p
    exact OddTrianglePathFour8.extend G minimum (by omega) density free P
  by_cases five : p=5
  · subst p
    exact OddTrianglePathFive8.extend G minimum (by omega) density free P
  by_cases six : p=6
  · subst p
    exact OddTrianglePathSix8.extend G minimum (by omega) density free P
  by_cases seven : p=7
  · subst p
    exact OddTrianglePathSeven8.extend G minimum (by omega) density free P
  exact Odd29TriangleShortStandard8.extend G
    stock density ambient minimum connected free P (by omega) hi

#check extend
#print axioms extend
end Erdos556External.Odd29TriangleVeryShort8
