module
import all C28LongOutsideCharge

namespace Erdos556External.C22LongRank
open SimpleGraph Erdos556.OddWindows PathExtension TwoPathExtension
open PathDoubleSweep (contacts)
open ThreeSegmentFan (Exterior)
open C28LongOutsideCharge (hits)
open scoped Classical BigOperators
set_option autoImplicit false
universe u v

/-- A numerical bound at degree 16 transfers to every larger degree when
the number of counted rows is at least four times the exterior coefficient. -/
theorem close {V : Type u} [Fintype V] {p q δ surplus : Nat} (G : SimpleGraph V)
    (minimum : ∀ x,δ≤degree G.Adj x) (stock : 16≤δ)
    (density : Fintype.card V+surplus≤4*δ)
    (P : Path G.Adj (p+1)) (Q : Path G.Adj (q+1)) (apart : ∀ i j,P.vertex i≠Q.vertex j)
    (rows : Finset (Fin (q+1))) {K : Type v} {n b pCap qCap : Nat}
    (clusters : Fin n→Finset K) (neighbors : K→Finset (Exterior P Q apart))
    (pBound : (∑ i ∈ rows,contacts P (Q.vertex i))≤pCap)
    (qBound : (∑ i ∈ rows,contacts Q (Q.vertex i))≤qCap)
    (clamps : ∀ i,(∑ e ∈ clusters i,(neighbors e).card)≤3)
    (test : ∀ z : Exterior P Q apart,
      hits rows (fun i=>G.Adj (Q.vertex i) z.val.val)≤
      b+∑ k : Fin n,hits (clusters k) (fun i=>z∈neighbors i))
    (quantity : 4*b≤rows.card)
    (numeric : pCap+qCap+b*(64-surplus-(p+q+2))+3*n<rows.card*16) : False := by
  classical
  let Z := Exterior P Q apart
  let m (i : Fin (q+1)) := hits Finset.univ (fun z : Z=>G.Adj (Q.vertex i) z.val.val)
  have outside := C28LongOutsideCharge.charge rows (fun (i : Fin (q+1)) (z : Z)=>
    G.Adj (Q.vertex i) z.val.val) (base:=b) clusters neighbors clamps test
  change (∑ i ∈ rows,m i)≤b*Fintype.card Z+3*n at outside
  have counted (i : Fin (q+1)) :
      δ≤contacts P (Q.vertex i)+contacts Q (Q.vertex i)+m i := by
    let x : Outside P := ⟨Q.vertex i,fun j=>apart j i⟩
    have parts := ShortWindowDetours.two_path_degree_split G P Q apart x
    have ext : outsideContacts (liftOutside P Q apart) x=m i := by
      rw [ShortWindowDetours.exterior_contacts G P Q apart x,Nat.card_eq_fintype_card]
      unfold m hits
      exact Fintype.card_of_subtype (Finset.univ.filter (fun z : Z=>G.Adj (Q.vertex i) z.val.val))
        (by intro z;simp [x])
    rw [ext] at parts
    exact (minimum x.val).trans_eq parts
  have total := Finset.sum_le_sum (fun i (_ : i∈rows)=>counted i)
  simp only [Finset.sum_add_distrib,Finset.sum_const,Nat.nsmul_eq_mul] at total
  have size := Even47DetourIncidence.split_order G P Q apart
  change Fintype.card V=p+q+2+Fintype.card Z at size
  have stockZ : Fintype.card Z≤(64-surplus-(p+q+2))+4*(δ-16) := by omega
  have scalable : b*(4*(δ-16))≤rows.card*(δ-16) := by
    rw [←Nat.mul_assoc,Nat.mul_comm b 4]
    exact Nat.mul_le_mul_right _ quantity
  have cut : b*Fintype.card Z≤b*(64-surplus-(p+q+2))+rows.card*(δ-16) := calc
    _ ≤ b*((64-surplus-(p+q+2))+4*(δ-16)) := Nat.mul_le_mul_left _ stockZ
    _ = b*(64-surplus-(p+q+2))+b*(4*(δ-16)) := Nat.mul_add _ _ _
    _ ≤ b*(64-surplus-(p+q+2))+rows.card*(δ-16) := Nat.add_le_add_left scalable _
  have paid : rows.card*δ=rows.card*16+rows.card*(δ-16) := by
    rw [←Nat.mul_add,show 16+(δ-16)=δ by omega]
  omega

#print axioms close
end Erdos556External.C22LongRank
