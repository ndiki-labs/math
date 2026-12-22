module
import all Odd32StrictComb

namespace Erdos556External.Odd32PaidWindows

open SimpleGraph Erdos556.OddWindows PathExtension TwoPathExtension Even47DetourIncidence
open PathDoubleSweep (contacts)
open scoped Classical BigOperators
set_option autoImplicit false
universe u

theorem cheap45 {V : Type u} [Fintype V] (G : SimpleGraph V)
    (P : Path G.Adj 46) (Q : Path G.Adj 11) (apart : ∀ i j,P.vertex i≠Q.vertex j)
    (absent : ¬Extends P) :
    ∃ h : Nat,∃ room : h+3≤10,
      fourSum (fun r : Fin 4=>contacts P (firstRows Q h room r))≤27 := by
  by_contra! none
  let f (i : Fin 11) := contacts P (Q.vertex i)
  have total := contacts_total G P Q apart absent
  have indices : (Finset.univ : Finset (Fin 11))={0,1,2,3,4,5,6,7,8,9,10} := by decide
  have all : f 0+f 1+f 2+f 3+f 4+f 5+f 6+f 7+f 8+f 9+f 10≤56 := by
    simpa [indices,f,Nat.add_assoc] using total
  have h0 := none 0 (by decide)
  have h3 := none 3 (by decide)
  have h4 := none 4 (by decide)
  have h7 := none 7 (by decide)
  change 27<f 0+f 1+f 2+f 3 at h0
  change 27<f 3+f 4+f 5+f 6 at h3
  change 27<f 4+f 5+f 6+f 7 at h4
  change 27<f 7+f 8+f 9+f 10 at h7
  have sparse := BicycleLengthBound.contacts_sparse G P absent (Q.vertex 3) (fun i=>apart i 3)
  change 2*f 3≤47 at sparse
  omega

theorem cheap61 {V : Type u} [Fintype V] (G : SimpleGraph V)
    (P : Path G.Adj 62) (Q : Path G.Adj 19) (apart : ∀ i j,P.vertex i≠Q.vertex j)
    (absent : ¬Extends P) :
    ∃ h : Nat,∃ room : h+3≤18,
      fourSum (fun r : Fin 4=>contacts P (firstRows Q h room r))≤19 := by
  by_contra! none
  let f (i : Fin 19) := contacts P (Q.vertex i)
  have total := contacts_total G P Q apart absent
  have indices : (Finset.univ : Finset (Fin 19))={0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18} := by decide
  have ordinary : f 0+f 1+f 2+f 3+f 4+f 5+f 6+f 7+f 8+f 9+f 10
       +f 11+f 12+f 13+f 14+f 15+f 16+f 17+f 18≤80 := by
    simpa [indices,f,Nat.add_assoc] using total
  have h3 := none 3 (by decide)
  have h7 := none 7 (by decide)
  have h11 := none 11 (by decide)
  have h15 := none 15 (by decide)
  change 19<f 3+f 4+f 5+f 6 at h3
  change 19<f 7+f 8+f 9+f 10 at h7
  change 19<f 11+f 12+f 13+f 14 at h11
  change 19<f 15+f 16+f 17+f 18 at h15
  have zero : f 0=0 := by omega
  have missing (i : Fin 62) : ¬G.Adj (Q.vertex 0) (P.vertex i) := by
    intro edge
    have pos : 0<f 0 := Fintype.card_pos_iff.mpr ⟨⟨i,edge⟩⟩
    omega
  have strict := Odd32StrictComb.contacts_total G P Q apart absent missing
  have below : f 0+f 1+f 2+f 3+f 4+f 5+f 6+f 7+f 8+f 9+f 10
       +f 11+f 12+f 13+f 14+f 15+f 16+f 17+f 18≤79 := by
    simpa [indices,f,Nat.add_assoc] using strict
  omega

#print axioms cheap45
#print axioms cheap61
end Erdos556External.Odd32PaidWindows
