module
public meta import Lean.PrivateName
import all Odd32TriangleShortStandard9
import all Odd33TriangleFive9
import all Odd33TriangleSix9
import all OddTrianglePathFive9
import all OddTrianglePathSix9
import all OddTrianglePathSeven9
import all Erdos556External.OddAdaptivePathAdvance

namespace Erdos556External.Odd32TriangleVeryShort9
open SimpleGraph Erdos556.OddWindows PathExtension TwoPathExtension
set_option autoImplicit false

macro "odd33TriangleShortFact%" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `Erdos556External.OddAdaptivePathAdvance
    `Erdos556External.OddAdaptivePathAdvance.short_path_extension))

theorem extend {V : Type} [Fintype V] {p δ : Nat} (G : SimpleGraph V)
    (stock : 39≤δ) (density : Fintype.card V+9≤4*δ) (ambient : 124≤Fintype.card V)
    (minimum : ∀ v,δ≤degree G.Adj v)
    (connected : ∀ D : Set V,D.ncard<p+1 → (G.induce Dᶜ).Connected)
    (free : ∀ x y z,G.Adj x y→G.Adj x z→¬G.Adj y z)
    (P : Path G.Adj (p+1)) (lo : 3≤p) (hi : p≤16) : Extends P := by
  by_cases short : p≤4
  · exact odd33TriangleShortFact% G minimum (by omega) (by omega) P lo
  by_cases five : p=5
  · subst p
    exact OddTrianglePathFive9.extend G minimum (by omega) density free P
  by_cases six : p=6
  · subst p
    exact OddTrianglePathSix9.extend G minimum (by omega) density free P
  by_cases seven : p=7
  · subst p
    exact OddTrianglePathSeven9.extend G minimum (by omega) density free P
  exact Odd32TriangleShortStandard9.extend (m:=32) G Odd33TriangleFive9.extend Odd33TriangleSix9.extend
    (by decide) (by omega) density ambient minimum connected free P (by omega) hi

#check extend
#print axioms extend
end Erdos556External.Odd32TriangleVeryShort9
