module
import all Odd33ChargedWindow

namespace Erdos556External.Odd32Window56

open SimpleGraph Erdos556.OddWindows PathExtension TwoPathExtension Even47DetourIncidence
open PathDoubleSweep (contacts)
open scoped Classical BigOperators
set_option autoImplicit false
universe u

private theorem cheap {V : Type u} [Fintype V] (G : SimpleGraph V)
    (P : Path G.Adj 57) (Q : Path G.Adj 11) (apart : ∀ i j,P.vertex i≠Q.vertex j)
    (absent : ¬Extends P) :
    ∃ h : Nat,∃ room : h+3≤10,
      fourSum (fun r : Fin 4=>contacts P (firstRows Q h room r))≤32 := by
  by_contra! none
  let f (i : Fin 11) := contacts P (Q.vertex i)
  have total := contacts_total G P Q apart absent
  have indices : (Finset.univ : Finset (Fin 11))={0,1,2,3,4,5,6,7,8,9,10} := by decide
  have all : f 0+f 1+f 2+f 3+f 4+f 5+f 6+f 7+f 8+f 9+f 10≤67 := by
    simpa [indices,f,Nat.add_assoc] using total
  have h0 := none 0 (by decide)
  have h3 := none 3 (by decide)
  have h4 := none 4 (by decide)
  have h7 := none 7 (by decide)
  change 32<f 0+f 1+f 2+f 3 at h0
  change 32<f 3+f 4+f 5+f 6 at h3
  change 32<f 4+f 5+f 6+f 7 at h4
  change 32<f 7+f 8+f 9+f 10 at h7
  have sparse := BicycleLengthBound.contacts_sparse G P absent (Q.vertex 3) (fun i=>apart i 3)
  change 2*f 3≤58 at sparse
  omega

theorem extend {V : Type u} [Fintype V] {δ : Nat} (G : SimpleGraph V)
    (minimum : ∀ x,δ≤degree G.Adj x) (stock : 40≤δ) (margin : Fintype.card V+11≤4*δ)
    (P : Path G.Adj 57) (Q : Path G.Adj 11) (apart : ∀ i j,P.vertex i≠Q.vertex j) :
    Extends P ∨ OutsideExtension P Q := by
  apply Odd33ChargedWindow.extend G minimum P Q apart (by decide) (cheap G P Q apart)
  refine ⟨5,by decide,by decide,?_⟩
  unfold OddLongDetoursCharged.parityCredit OddLongDetoursCharged.evenSavings
  omega

#print axioms extend
end Erdos556External.Odd32Window56
