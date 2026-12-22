module
import all Erdos556External.HamiltonOrderReversal
import Mathlib.Combinatorics.SimpleGraph.Basic

/-! Christian Hissibini, private. Repair one missing step by reversing
the interval between the two real chords of a symmetric graph. -/
namespace Erdos556External.HamiltonPathReversal

set_option autoImplicit false
set_option warningAsError true
universe u

theorem heal_gap {V : Type u} {n defect first last : Nat}
    (G : SimpleGraph V) (f : Fin n ≃ V)
    (bounds : first<last ∧ last+1<n) (mark : defect=first ∨ defect=last)
    (ok : ∀ i : Nat,∀ hi : i+1<n,i≠defect →
      G.Adj (f ⟨i,by omega⟩) (f ⟨i+1,hi⟩))
    (left : G.Adj (f ⟨first,by omega⟩) (f ⟨last,by omega⟩))
    (right : G.Adj (f ⟨first+1,by omega⟩) (f ⟨last+1,by omega⟩)) :
    ∃ g : Fin n ≃ V,
      g ⟨0,by omega⟩=f ⟨0,by omega⟩ ∧
      g ⟨n-1,by omega⟩=f ⟨n-1,by omega⟩ ∧
      ∀ i : Nat,∀ hi : i+1<n,G.Adj (g ⟨i,by omega⟩) (g ⟨i+1,hi⟩) :=
  HamiltonOrderReversal.heal_gap G.Adj (fun edge => edge.symm)
    f bounds mark ok left right

#print axioms heal_gap

end Erdos556External.HamiltonPathReversal
