module
public meta import Lean.PrivateName
import all Odd31ShortOrdinary11
import all Odd31FourDetour11
import all Odd31FiveDetour11
import all Odd31SixDetour11
import all OddPathSeven11
import all OddPathEight11
import all OddPathNine11Stock39
import all Erdos556External.OddAdaptivePathAdvance

namespace Erdos556External.Odd31ShortOrdinaryAdvance11
open SimpleGraph Erdos556.OddWindows PathExtension TwoPathExtension
set_option autoImplicit false

macro "odd32OrdinaryVeryShort%" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `Erdos556External.OddAdaptivePathAdvance
    `Erdos556External.OddAdaptivePathAdvance.short_path_extension))

theorem short_detours : Odd31CloseDetour11.ShortDetours := by
  intro V _ δ p q G minimum margin stock lower upper kind P Q apart
  rcases kind with rfl|rfl|rfl
  · exact Odd31FourDetour11.extend G minimum margin stock lower upper P Q apart
  · exact Odd31FiveDetour11.extend G minimum margin stock lower upper P Q apart
  exact Odd31SixDetour11.extend G minimum margin stock lower upper P Q apart

theorem extend {V : Type} [Fintype V] {p δ : Nat} (G : SimpleGraph V)
    (stock : 39≤δ) (density : Fintype.card V+11≤4*δ) (ambient : 120≤Fintype.card V)
    (minimum : ∀ v,δ≤degree G.Adj v)
    (connected : ∀ D : Set V,D.ncard<p+1 → (G.induce Dᶜ).Connected)
    (P : Path G.Adj (p+1)) (lower : 3≤p) (upper : p≤16) : Extends P := by
  by_cases short : p≤6
  · exact odd32OrdinaryVeryShort% G minimum (by omega) (by omega) P lower
  rcases (show p=7 ∨ p=8 ∨ p=9 ∨ 10≤p by omega) with rfl|rfl|rfl|long
  · exact OddPathSeven11.extend G minimum (by omega) density P
  · exact OddPathEight11.extend G minimum (by omega) density P
  · exact OddPathNine11Stock39.extend G minimum stock density P
  exact Odd31ShortOrdinary11.extend (m:=31) G short_detours (by decide) stock density
    (by simpa using ambient) minimum connected P long upper

#print axioms short_detours
#print axioms extend
end Erdos556External.Odd31ShortOrdinaryAdvance11
