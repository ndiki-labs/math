module
import all Odd33TaggedAccounting
import all CroppedUnorderedGapBudget

namespace Erdos556External.C32CarrierCharge
open SimpleGraph Erdos556.OddWindows PathExtension TwoPathExtension Even47DetourIncidence
open PathDoubleSweep (contacts)
open ThreeSegmentFan (Exterior)
open scoped Classical BigOperators
set_option autoImplicit false
universe u

theorem sum_split {r d : Nat} (f : Fin (r+d)→Nat) :
    (∑ i,f i)=(∑ i : Fin r,f (Fin.castAdd d i))+(∑ j : Fin d,f (Fin.natAdd r j)) := by
  classical
  let a : Fin r ↪ Fin (r+d) := ⟨Fin.castAdd d,fun i j same=>Fin.ext (congrArg (fun x : Fin (r+d)=>x.val) same)⟩
  let b : Fin d ↪ Fin (r+d) := ⟨Fin.natAdd r,fun i j same=>Fin.ext (by
    have h := congrArg (fun x : Fin (r+d)=>x.val) same
    change r+i.val=r+j.val at h
    omega)⟩
  let A := Finset.univ.map a
  let B := Finset.univ.map b
  have full : Finset.univ=A∪B := by
    ext i
    simp only [Finset.mem_univ,true_iff,Finset.mem_union]
    refine Fin.addCases (m:=r) (n:=d) ?_ ?_ i
    · intro j
      exact .inl (Finset.mem_map.mpr ⟨j,Finset.mem_univ _,rfl⟩)
    intro j
    exact .inr (Finset.mem_map.mpr ⟨j,Finset.mem_univ _,rfl⟩)
  have apart : Disjoint A B := by
    rw [Finset.disjoint_left]
    intro i first last
    obtain ⟨x,_,left⟩ := Finset.mem_map.mp first
    obtain ⟨y,_,right⟩ := Finset.mem_map.mp last
    have eq := congrArg Fin.val (left.trans right.symm)
    change x.val=r+y.val at eq
    have h := x.isLt
    omega
  rw [full,Finset.sum_union apart]
  simp only [A,B,Finset.sum_map] <;> rfl

theorem impossible {V : Type u} [Fintype V] {p q δ surplus t n r d : Nat} (G : SimpleGraph V)
    (minimum : ∀ x, δ≤degree G.Adj x) (margin : Fintype.card V+surplus≤4*δ)
    (stock : 22≤δ) (floor : 1≤surplus) (room : 25≤δ ∨ 10≤surplus)
    (length : 4≤r+d) (few : r+d≤7)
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
    (strict : n+1+d*((p+2)/2)+weight < (r+d-4)*25+1+q+2+t+(p+n+1)/(r+1)) : False := by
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
  rw [sum_split] at charged
  have pay : (r+d-4)*25+1≤(r+d-4)*δ+surplus := by
    by_cases large : 25≤δ
    · have bound := Nat.mul_le_mul_left (r+d-4) large
      omega
    have enough : 10≤surplus := room.resolve_left large
    have dcap : 25-δ≤3 := by omega
    have rcap : r+d-4≤3 := by omega
    have missing : (r+d-4)*(25-δ)≤9 :=
      (Nat.mul_le_mul_left _ dcap).trans (Nat.mul_le_mul_right _ rcap)
    have split : (r+d-4)*25=(r+d-4)*δ+(r+d-4)*(25-δ) := by
      rw [←Nat.mul_add]
      congr 1
      omega
    omega
  have exactTotal : (r+d)*δ=4*δ+(r+d-4)*δ := by
    rw [←Nat.add_mul]
    congr 1
    omega
  rw [exactTotal] at charged
  omega

#print axioms impossible
end Erdos556External.C32CarrierCharge
