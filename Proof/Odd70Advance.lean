module
public meta import Lean.PrivateName
import all Odd70RampLateQualified
import all Odd70ShortStandard
import all Erdos556External.OddAdaptivePathAdvance

/-! Christian Hissibini, private. Every path length used by the ramp at
indices 70 and 71, including the short paths after the odd seed. -/
namespace Erdos556External.Odd70Advance

open SimpleGraph Erdos556.OddWindows PathExtension TwoPathExtension Odd70RampLateAdvance
set_option autoImplicit false

macro "shortAdvanceFact%" name:ident : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `Erdos556External.OddAdaptivePathAdvance name.getId))

theorem extend {V : Type} [Fintype V] {m sectors p δ : Nat} (G : SimpleGraph V)
    (lower : 70≤m) (upper : m≤71) (choice : sectors=3 ∨ sectors=4 ∨ sectors=5)
    (last : p≤2*m-2) (stock : degreeFloor m sectors≤δ)
    (density : Fintype.card V+surplus sectors≤4*δ) (ambient : 4*m-4≤Fintype.card V)
    (minimum : ∀ v,δ≤degree G.Adj v)
    (connected : ∀ D : Set V,D.ncard<8*sectors+1 → (G.induce Dᶜ).Connected)
    (smallPath : Fintype.card V+21≤4*δ ∨ (∀ x y z,G.Adj x y → G.Adj x z → ¬G.Adj y z))
    (P : Path G.Adj (p+1)) (start : 3≤p) : Extends P := by
  by_cases long : 17≤p
  · exact Odd70RampLateQualified.extend G lower upper choice last stock density ambient minimum connected P long
  have minimumStock : m+5≤δ := by unfold degreeFloor at stock;split at stock <;> omega
  have margin : 17≤surplus sectors := by rcases choice with rfl|rfl|rfl <;> decide
  by_cases short : p≤12
  · exact (shortAdvanceFact% Erdos556External.OddAdaptivePathAdvance.short_path_extension)
      G minimum (by omega) (by omega) P start
  rcases smallPath with spare | triangleFree
  · exact (shortAdvanceFact% Erdos556External.OddAdaptivePathAdvance.short_path_extension)
      G minimum (by omega) (by omega) P start
  exact Odd70ShortStandard.extend G lower choice minimumStock (by omega) ambient minimum connected
    triangleFree P (by omega) (by omega)

#print axioms extend
end Erdos556External.Odd70Advance
