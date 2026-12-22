module
import all C32CarrierCharge
import all Odd33TaggedAccounting
import all CroppedUnorderedGapBudget

namespace Erdos556External.C30CarrierCharge
open SimpleGraph Erdos556.OddWindows PathExtension TwoPathExtension Even47DetourIncidence
open PathDoubleSweep (contacts)
open ThreeSegmentFan (Exterior)
open scoped Classical BigOperators
set_option autoImplicit false
universe u

theorem impossible {V : Type u} [Fintype V] {p q δ surplus t n r d : Nat} (G : SimpleGraph V)
    (minimum : ∀ x, δ≤degree G.Adj x) (margin : Fintype.card V+surplus≤4*δ)
    (length : 4≤r+d)
    (P : Path G.Adj (p+1)) (Q : Path G.Adj (q+1)) (apart : ∀ i j,P.vertex i≠Q.vertex j)
    (standard : ¬Extends P) (rows : Fin (r+d)→Outside P)
    (tag : Fin t→Exterior P Q apart) (once : Function.Injective tag)
    (separate : ∀ i j : Fin (r+d),i≠j→∀ z : Exterior P Q apart,(∀ a,z≠tag a)→
      G.Adj (rows i).val z.val.val→G.Adj (rows j).val z.val.val→False)
    (T : Path G.Adj (n+1)) (disjoint : ∀ i j,P.vertex i≠T.vertex j)
    (placement : Fin r→Fin (n+1)) (injective : Function.Injective placement)
    (onCarrier : ∀ i,T.vertex (placement i)=(rows (i.castAdd d)).val)
    {weight : Nat}
    (onTags : (∑ i,contacts Q (rows i).val)+
      (∑ a : Fin t,Fintype.card {i : Fin (r+d) // G.Adj (rows i).val (tag a).val.val})≤weight)
    (strict : n+1+d*((p+2)/2)+weight < (r+d-4)*δ+surplus+q+2+t+(p+n+1)/(r+1)) : False := by
  classical
  have onP := CroppedUnorderedGapBudget.selected_injective G P T disjoint standard placement injective
  simp only [onCarrier] at onP
  have one (i : Fin d) : contacts P (rows (i.natAdd r)).val≤(p+2)/2 := by
    have pay := BicycleLengthBound.contacts_sparse G P standard (rows (i.natAdd r)).val (rows (i.natAdd r)).property
    omega
  have detached := Finset.sum_le_sum (s:=Finset.univ) (fun i _=>one i)
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,Nat.nsmul_eq_mul] at detached
  have order := split_order G P Q apart
  have charged := Odd33TaggedAccounting.charge G minimum P Q apart rows tag once separate
  rw [C32CarrierCharge.sum_split] at charged
  have exactTotal : (r+d)*δ=4*δ+(r+d-4)*δ := by
    rw [←Nat.add_mul]
    congr 1
    omega
  rw [exactTotal] at charged
  omega

#print axioms impossible
end Erdos556External.C30CarrierCharge
