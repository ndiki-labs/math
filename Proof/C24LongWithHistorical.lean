module
import all TeamC24LongDetours
import all TeamC32LongDetours

namespace Erdos556External.C24LongWithHistorical
open SimpleGraph Erdos556.OddWindows PathExtension TwoPathExtension
set_option autoImplicit false

theorem extend {V : Type} [Fintype V] {s d p q : Nat} (G : SimpleGraph V)
    (minimum : ∀ v,d-1≤degree G.Adj v) (size : Fintype.card V=s-1)
    (P : Path G.Adj (p+1)) (Q : Path G.Adj (q+1))
    (apart : ∀ i j,P.vertex i≠Q.vertex j) (long : 7≤q)
    (certified : (∃ a,4≤a ∧ a≤6 ∧ TeamC32LongDetours.LongMargin s d p q a) ∨
      (20≤p ∧ p≤21 ∧ 18≤d ∧ s+7≤4*d ∧ (q≤p-13 ∨ q≤p-12 ∧ s+16≤4*d))) : Extends P ∨ OutsideExtension P Q := by
  rcases certified with old|⟨pLo,pHi,stock,density,mode⟩
  · exact TeamC32LongDetours.extend G minimum size P Q apart long old
  exact TeamC24LongDetours.extend G minimum (by omega) (by omega)
    P Q apart pLo pHi long (by
      rcases mode with ordinary|⟨room,high⟩
      · exact Or.inl ordinary
      exact Or.inr ⟨room,by omega⟩)

#print axioms extend
end Erdos556External.C24LongWithHistorical
