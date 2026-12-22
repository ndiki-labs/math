module
import all C13Order47Chain

/-! Christian Hissibini, private. Reachability after deletion recruits an
actual edge crossing any surviving nontrivial cut. -/
namespace Erdos556External.C13CutAfterDeletion

open RamseyC9
set_option autoImplicit false

theorem crosses {n : Nat} (G : Graph n) (two : G.IsTwoConnected)
    (A : Set (Fin n)) {removed x y : Fin n} (xIn : x ∈ A) (yOut : y ∉ A)
    (xFresh : x ≠ removed) (yFresh : y ≠ removed) :
    ∃ u v, u ∈ A ∧ v ∉ A ∧ u ≠ removed ∧ v ≠ removed ∧ G.Adj u v := by
  obtain ⟨m,P,fresh⟩ := two.2 removed x y xFresh yFresh
  by_contra! none
  have inside (i : Nat) (bounded : i ≤ m) : P.vertex ⟨i,by omega⟩ ∈ A := by
    induction i with
    | zero => simpa only [P.first] using xIn
    | succ i ih =>
      let j : Fin m := ⟨i,by omega⟩
      have prev := ih (by omega)
      have edge := P.consecutive j
      change G.Adj (P.vertex ⟨i,by omega⟩) (P.vertex ⟨i+1,by omega⟩) at edge
      by_contra other
      exact none _ _ prev other (fresh _) (fresh _) edge
  have last : P.vertex (Fin.last m) ∈ A := inside m (Nat.le_refl m)
  exact yOut (by simpa only [P.last] using last)

#print axioms crosses
end Erdos556External.C13CutAfterDeletion
