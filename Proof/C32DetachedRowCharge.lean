module
import all Odd33TaggedAccounting
import all Odd35LocalRoute
import all CroppedUnorderedGapBudget

namespace Erdos556External.C32DetachedRowCharge
open SimpleGraph Erdos556.OddWindows PathExtension TwoPathExtension Even47DetourIncidence
open PathDoubleSweep (contacts)
open ThreeSegmentFan (Exterior)
open scoped Classical BigOperators
set_option autoImplicit false
universe u

theorem impossible {V : Type u} [Fintype V] {p q δ surplus t n : Nat} (G : SimpleGraph V)
    (minimum : ∀ x, δ≤degree G.Adj x) (margin : Fintype.card V+surplus≤4*δ)
    (P : Path G.Adj (p+1)) (Q : Path G.Adj (q+1)) (apart : ∀ i j,P.vertex i≠Q.vertex j)
    (standard : ¬Extends P) (rows : Fin 5→Outside P)
    (tag : Fin t→Exterior P Q apart) (once : Function.Injective tag)
    (separate : ∀ i j : Fin 5,i≠j→∀ z : Exterior P Q apart,(∀ a,z≠tag a)→
      G.Adj (rows i).val z.val.val→G.Adj (rows j).val z.val.val→False)
    (T : Path G.Adj (n+1)) (disjoint : ∀ i j,P.vertex i≠T.vertex j)
    (placement : Fin 4→Fin (n+1)) (injective : Function.Injective placement)
    (onCarrier : ∀ i,T.vertex (placement i)=(rows (i.castAdd 1)).val)
    {weight : Nat}
    (onTags : (∑ i,contacts Q (rows i).val)+
      (∑ a : Fin t,Fintype.card {i : Fin 5 // G.Adj (rows i).val (tag a).val.val})≤weight)
    (strict : n+1+(p+2)/2+weight < δ+surplus+q+2+t+(p+n+1)/5) : False := by
  classical
  have onP := CroppedUnorderedGapBudget.selected_injective G P T disjoint standard placement injective
  simp only [onCarrier] at onP
  have totalContacts : (∑ i : Fin 5,contacts P (rows i).val)=
      (∑ i : Fin 4,contacts P (rows (i.castAdd 1)).val)+contacts P (rows 4).val := by
    have four : (Finset.univ : Finset (Fin 4))={0,1,2,3} := by decide +kernel
    have five : (Finset.univ : Finset (Fin 5))={0,1,2,3,4} := by decide +kernel
    rw [four,five]
    rw [Finset.sum_insert (by decide : (0 : Fin 4)∉({1,2,3} : Finset (Fin 4))),
      Finset.sum_insert (by decide : (1 : Fin 4)∉({2,3} : Finset (Fin 4))),
      Finset.sum_insert (by decide : (2 : Fin 4)∉({3} : Finset (Fin 4))),Finset.sum_singleton]
    rw [Finset.sum_insert (by decide : (0 : Fin 5)∉({1,2,3,4} : Finset (Fin 5))),
      Finset.sum_insert (by decide : (1 : Fin 5)∉({2,3,4} : Finset (Fin 5))),
      Finset.sum_insert (by decide : (2 : Fin 5)∉({3,4} : Finset (Fin 5))),
      Finset.sum_insert (by decide : (3 : Fin 5)∉({4} : Finset (Fin 5))),Finset.sum_singleton]
    change contacts P (rows 0).val+(contacts P (rows 1).val+(contacts P (rows 2).val+
      (contacts P (rows 3).val+contacts P (rows 4).val)))=
      contacts P (rows 0).val+(contacts P (rows 1).val+(contacts P (rows 2).val+contacts P (rows 3).val))+
        contacts P (rows 4).val
    omega
  have detached := BicycleLengthBound.contacts_sparse G P standard (rows 4).val (rows 4).property
  have order := split_order G P Q apart
  have charged := Odd33TaggedAccounting.charge G minimum P Q apart rows tag once separate
  rw [totalContacts] at charged
  omega

#print axioms impossible
end Erdos556External.C32DetachedRowCharge
