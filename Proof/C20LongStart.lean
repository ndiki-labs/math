module
import all C20LongTree

namespace Erdos556External.C20LongStart
open SimpleGraph Erdos556.OddWindows PathExtension TwoPathExtension
open C28ChordBounds (chord)
open C20LongTree (Target)
set_option autoImplicit false
universe u

theorem extend {V : Type u} [Fintype V]
    {p q δ minimumP surplus present possible : Nat} (G : SimpleGraph V)
    (minimum : ∀ x,δ≤degree G.Adj x) (stock : 14≤δ)
    (density : Fintype.card V+surplus≤4*δ)
    (P : Path G.Adj (p+1)) (Q : Path G.Adj (q+1)) (apart : ∀ i j,P.vertex i≠Q.vertex j)
    (pLo : 16≤p) (pHi : p≤17) (pReady : minimumP≤p)
    (qLo : 7≤q) (qHi : q≤9) (room : 6≤surplus ∧ (8≤q → 13≤surplus))
    (presentShape : ∀ i j : Fin (q+1),chord present i j=true →
      i.val+1=j.val ∨ j.val+1=i.val)
    (possibleShape : ∀ i j : Fin (q+1),i≠j → chord possible i j=true)
    (coverage : Target.{u} q minimumP surplus present possible) :
    Extends P ∨ OutsideExtension P Q := by
  have physical (i j : Fin (q+1)) (step : i.val+1=j.val) : G.Adj (Q.vertex i) (Q.vertex j) := by
    have order := j.isLt
    let k : Fin q := ⟨i.val,by omega⟩
    have start : k.castSucc=i := Fin.ext rfl
    have finish : k.succ=j := Fin.ext step
    have move := Q.step k
    change G.Adj (Q.vertex k.castSucc) (Q.vertex k.succ) at move
    simpa only [start,finish] using move
  apply coverage G minimum density stock P Q apart pLo pHi pReady qLo qHi room
  · intro i j h
    rcases presentShape i j h with forward|reverse
    · exact physical i j forward
    exact (physical j i reverse).symm
  intro i j edge
  exact possibleShape i j (fun eq=>edge.ne' (congrArg Q.vertex eq.symm))

#print axioms extend
end Erdos556External.C20LongStart
