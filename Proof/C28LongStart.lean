module
import all C28LongTree

namespace Erdos556External.C28LongStart
open SimpleGraph Erdos556.OddWindows PathExtension TwoPathExtension
open C28ChordBounds (chord)
open C28LongTree (Target)
set_option autoImplicit false
universe u

theorem extend {V : Type u} [Fintype V] {p q δ present possible : Nat} (G : SimpleGraph V)
    (minimum : ∀ x,δ≤degree G.Adj x) (stock : 21≤δ)
    (density : Fintype.card V+3≤4*δ)
    (P : Path G.Adj (p+1)) (Q : Path G.Adj (q+1)) (apart : ∀ i j,P.vertex i≠Q.vertex j)
    (pLo : 23≤p) (pHi : p≤25) (qLo : 7≤q) (qHi : q≤p-16)
    (presentShape : ∀ i j : Fin (q+1),chord present i j=true →
      i.val+1=j.val ∨ j.val+1=i.val)
    (possibleShape : ∀ i j : Fin (q+1),i≠j → chord possible i j=true)
    (coverage : Target.{u} q present possible) :
    Extends P ∨ OutsideExtension P Q := by
  have physical (i j : Fin (q+1)) (step : i.val+1=j.val) : G.Adj (Q.vertex i) (Q.vertex j) := by
    have order := j.isLt
    let k : Fin q := ⟨i.val,by omega⟩
    have start : k.castSucc=i := Fin.ext rfl
    have finish : k.succ=j := Fin.ext step
    have move := Q.step k
    change G.Adj (Q.vertex k.castSucc) (Q.vertex k.succ) at move
    simpa only [start,finish] using move
  apply coverage G minimum density stock P Q apart pLo pHi qLo qHi
  · intro i j h
    rcases presentShape i j h with forward|reverse
    · exact physical i j forward
    exact (physical j i reverse).symm
  intro i j edge
  exact possibleShape i j (fun eq=>edge.ne' (congrArg Q.vertex eq.symm))

#print axioms extend
end Erdos556External.C28LongStart
