module
import all TeamC20LongDetours
import all TeamC32LongDetours

namespace Erdos556External.C20LongWithHistorical
open SimpleGraph Erdos556.OddWindows PathExtension TwoPathExtension
set_option autoImplicit false

theorem extend {V : Type} [Fintype V] {s d p q : Nat} (G : SimpleGraph V)
    (minimum : ∀ v,d-1≤degree G.Adj v) (size : Fintype.card V=s-1)
    (P : Path G.Adj (p+1)) (Q : Path G.Adj (q+1))
    (apart : ∀ i j,P.vertex i≠Q.vertex j) (long : 7≤q)
    (certified : (∃ a,4≤a ∧ a≤6 ∧ TeamC32LongDetours.LongMargin s d p q a) ∨
      (15≤d ∧ ((p=16 ∧ q=7 ∧ s+16≤4*d) ∨
        (p=17 ∧ ((q=7 ∧ s+9≤4*d) ∨ (q=8 ∧ s+16≤4*d))))) ) :
    Extends P ∨ OutsideExtension P Q := by
  rcases certified with old|⟨stock,mode⟩
  · exact TeamC32LongDetours.extend G minimum size P Q apart long old
  exact TeamC20LongDetours.extend G minimum (by omega) P Q apart (by omega)

#print axioms extend
end Erdos556External.C20LongWithHistorical
