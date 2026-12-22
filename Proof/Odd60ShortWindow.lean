module
public meta import Lean.PrivateName
import all Odd70ClosurePaths

/-! A short seed has at most ten edges, so the same extension supplies
the two-edge window beginning at nine. -/
namespace Erdos556External.Odd60ShortWindow

open SimpleGraph Erdos556.OddWindows
open SeparatorGeometry (ComponentPath)
set_option autoImplicit false

macro "nineSeed%" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `Odd70ClosurePaths `Erdos556External.Odd70ClosurePaths.short_seed))

macro "nineAdvance%" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `Erdos556External.OddAdaptivePathAdvance
    `Erdos556External.OddAdaptivePathAdvance.short_path_extension))

theorem short_window {V : Type} [Fintype V] {δ target : Nat} (G : SimpleGraph V)
    (minimum : ∀ v,δ≤TwoPathExtension.degree G.Adj v)
    (density : Fintype.card V+max 20 (target+10)≤4*δ) (stock : target+3≤δ) (lo : 9≤target)
    (connected : ∀ D : Set V,D.ncard≤2 → (G.induce Dᶜ).Connected)
    (x y : V) (different : x≠y) :
    ∃ q, target≤q ∧ q≤target+1 ∧ Nonempty (ComponentPath G q x y) := by
  have seedDensity : Fintype.card V+20≤4*δ :=
    (Nat.add_le_add_left (Nat.le_max_left _ _) _).trans density
  have extensionDensity : Fintype.card V+(target+10)≤4*δ :=
    (Nat.add_le_add_left (Nat.le_max_right _ _) _).trans density
  obtain ⟨p,lower,upper,P,first,last⟩ := nineSeed% G minimum seedDensity connected x y different
  have go : ∀ d k : Nat,target-k=d → 3≤k → k≤target+1 →
      ∀ Q : Path G.Adj (k+1),Q.vertex ⟨0,by omega⟩=x → Q.vertex ⟨k,by omega⟩=y →
        ∃ q,target≤q ∧ q≤target+1 ∧ Nonempty (ComponentPath G q x y) := by
    intro d
    induction d using Nat.strongRecOn with
    | ind d ih =>
      intro k distance start cap Q starts ends
      by_cases reached : target≤k
      · exact ⟨k,reached,cap,⟨⟨Q,starts,ends⟩⟩⟩
      obtain ⟨j,jlo,jhi,R,head,tail⟩ :=
        nineAdvance%
          G minimum (by omega) (by omega) Q start
      exact ih (target-(k+j)) (by omega) (k+j) rfl (by omega) (by omega) R
        (head.trans starts) (tail.trans ends)
  exact go (target-p) p rfl lower (by omega) P first last

#print axioms short_window
end Erdos556External.Odd60ShortWindow
