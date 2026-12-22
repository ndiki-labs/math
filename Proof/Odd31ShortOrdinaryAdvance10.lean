module
public meta import Lean.PrivateName
import all Odd31ShortOrdinary10
import all OddPathSix10
import all OddPathSeven10
import all OddPathEight10
import all OddPathNine10
import all Erdos556External.OddAdaptivePathAdvance

namespace Erdos556External.Odd31ShortOrdinaryAdvance10
open SimpleGraph Erdos556.OddWindows PathExtension TwoPathExtension
set_option autoImplicit false

macro "odd31OrdinaryVeryShort%" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `Erdos556External.OddAdaptivePathAdvance
    `Erdos556External.OddAdaptivePathAdvance.short_path_extension))

theorem extend {V : Type} [Fintype V] {p δ : Nat} (G : SimpleGraph V)
    (short : Odd31CloseDetour10.ShortDetours)
    (stock : 47≤δ) (density : Fintype.card V+10≤4*δ) (ambient : 120≤Fintype.card V)
    (minimum : ∀ v,δ≤degree G.Adj v)
    (connected : ∀ D : Set V,D.ncard<p+1 → (G.induce Dᶜ).Connected)
    (P : Path G.Adj (p+1)) (lower : 3≤p) (upper : p≤16) : Extends P := by
  by_cases small : p≤5
  · exact odd31OrdinaryVeryShort% G minimum (by omega) (by omega) P lower
  rcases (show p=6 ∨ p=7 ∨ p=8 ∨ p=9 ∨ 10≤p by omega) with rfl|rfl|rfl|rfl|long
  · exact OddPathSix10.extend G minimum (by omega) density P
  · exact OddPathSeven10.extend G minimum (by omega) density P
  · exact OddPathEight10.extend G minimum stock density P
  · exact OddPathNine10.extend G minimum stock density P
  exact Odd31ShortOrdinary10.extend (m:=31) G short (by decide) stock density
    (by simpa using ambient) minimum connected P long upper

#print axioms extend
end Erdos556External.Odd31ShortOrdinaryAdvance10
