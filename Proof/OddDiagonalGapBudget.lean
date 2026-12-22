module
import all Erdos556External.Even47DetourIncidence
import all Erdos556External.FourBlockSelectionExact

namespace Erdos556External.OddDiagonalGapBudget
open SimpleGraph Erdos556.OddWindows PathExtension TwoPathExtension Even47DetourIncidence
open PathDoubleSweep (contacts)
open scoped Classical BigOperators
set_option autoImplicit false
universe u

private theorem splice {V : Type u} {p q : Nat} (G : SimpleGraph V)
    (P : Path G.Adj (p+1)) (Q : Path G.Adj (q+1)) (apart : ∀ i j,P.vertex i≠Q.vertex j)
    {i i' : Fin (p+1)} {j j' : Fin (q+1)}
    (pOrder : i.val < i'.val) (qOrder : j.val ≤ j'.val)
    (gapLo : j'.val-j.val ≤ i'.val-i.val) (gapHi : i'.val-i.val ≤ j'.val-j.val+1)
    (enter : G.Adj (P.vertex i) (Q.vertex j)) (leave : G.Adj (P.vertex i') (Q.vertex j')) :
    Extends P := by
  let r := j'.val-j.val
  let R : Path G.Adj (r+1) := Q.window (D:=r) ⟨j.val,by have h:=j'.isLt;dsimp [r];omega⟩
  have fresh (i : Fin (p+1)) (a : Fin (r+1)) : P.vertex i≠R.vertex a := apart i _
  have first : R.vertex ⟨0,by omega⟩=Q.vertex j := by
    change Q.vertex ⟨j.val+0,_⟩=Q.vertex j
    congr 1
  have last : R.vertex ⟨r,by omega⟩=Q.vertex j' := by
    change Q.vertex ⟨j.val+r,_⟩=Q.vertex j'
    congr 1
    apply Fin.ext
    dsimp [r]
    omega
  exact bridge_detour P R fresh i i' pOrder (by dsimp [r];omega) (by dsimp [r];omega)
    (by rwa [first]) (by rw [last];exact leave.symm)

theorem total {V : Type u} [Fintype V] {p q : Nat} (G : SimpleGraph V)
    (P : Path G.Adj (p+1)) (Q : Path G.Adj (q+1)) (apart : ∀ i j,P.vertex i≠Q.vertex j)
    (absent : ¬Extends P) :
    (∑ j : Fin (q+1),contacts P (Q.vertex j))+(p+q+1)/(q+2)≤p+q+1 := by
  classical
  let C := {z : Fin (p+1)×Fin (q+1) // G.Adj (P.vertex z.1) (Q.vertex z.2)}
  let code (z : C) : Fin (p+q+1) := ⟨z.val.1.val+q-z.val.2.val,by
    have a := z.val.1.isLt
    have b := z.val.2.isLt
    omega⟩
  have codeOnce : Function.Injective code := by
    intro x y eq
    have hit := congrArg Fin.val eq
    change x.val.1.val+q-x.val.2.val=y.val.1.val+q-y.val.2.val at hit
    have xj := x.val.2.isLt
    have yj := y.val.2.isLt
    have coordinates : x.val.1.val + y.val.2.val = y.val.1.val + x.val.2.val := by omega
    rcases lt_trichotomy x.val.2.val y.val.2.val with before|equal|after
    · have pBefore : x.val.1.val < y.val.1.val := by omega
      have sameGap : y.val.1.val-x.val.1.val = y.val.2.val-x.val.2.val := by omega
      exact (absent (splice G P Q apart pBefore before.le sameGap.ge (by omega)
        x.property y.property)).elim
    · exact Subtype.ext (Prod.ext (Fin.ext (by omega)) (Fin.ext equal))
    have pAfter : y.val.1.val < x.val.1.val := by omega
    have sameGap : x.val.1.val-y.val.1.val = x.val.2.val-y.val.2.val := by omega
    exact (absent (splice G P Q apart pAfter after.le sameGap.ge (by omega)
      y.property x.property)).elim
  have falls (x y : C) (near : (code x).val+1=(code y).val) : y.val.2.val<x.val.2.val := by
    by_contra! ordered
    change x.val.1.val+q-x.val.2.val+1=y.val.1.val+q-y.val.2.val at near
    have xj := x.val.2.isLt
    have yj := y.val.2.isLt
    have coordinates : x.val.1.val + y.val.2.val + 1 = y.val.1.val + x.val.2.val := by omega
    have pBefore : x.val.1.val < y.val.1.val := by omega
    have biggerGap : y.val.1.val-x.val.1.val = y.val.2.val-x.val.2.val+1 := by omega
    exact absent (splice G P Q apart pBefore ordered (by omega) biggerGap.le
      x.property y.property)
  let block (i : Fin ((p+q+1)/(q+2))) (j : Fin (q+2)) : Fin (p+q+1) :=
    ⟨i.val*(q+2)+j.val,by
      have enough : (i.val+1)*(q+2)≤p+q+1 :=
        (Nat.mul_le_mul_right _ i.isLt).trans (Nat.div_mul_le_self _ _)
      rw [Nat.add_mul,Nat.one_mul] at enough
      have room := j.isLt
      omega⟩
  have gap (i : Fin ((p+q+1)/(q+2))) : ∃ j : Fin (q+2),∀ z : C,code z≠block i j := by
    by_contra! full
    choose pick equal using full
    have drop (n : Nat) (fit : n+1<q+2) :
        (pick ⟨n+1,fit⟩).val.2.val<(pick ⟨n,by omega⟩).val.2.val := by
      apply falls
      rw [equal,equal]
      rfl
    have walk (n : Nat) (room : n<q+2) :
        (pick ⟨n,room⟩).val.2.val+n≤(pick ⟨0,by omega⟩).val.2.val := by
      induction n with
      | zero => simp
      | succ j ih =>
        have old := ih (by omega)
        have shorter := drop j room
        omega
    have too := walk (q+1) (by omega)
    have bound := (pick ⟨0,by omega⟩).val.2.isLt
    omega
  choose omitted unused using gap
  let injection : C ⊕ Fin ((p+q+1)/(q+2)) → Fin (p+q+1) :=
    Sum.elim code (fun i=>block i (omitted i))
  have once : Function.Injective injection := by
    intro x y same
    rcases x with x|x <;> rcases y with y|y
    · exact congrArg Sum.inl (codeOnce same)
    · exact (unused y x same).elim
    · exact (unused x y same.symm).elim
    change block x (omitted x)=block y (omitted y) at same
    have value := congrArg Fin.val same
    change x.val*(q+2)+(omitted x).val=y.val*(q+2)+(omitted y).val at value
    apply congrArg Sum.inr
    apply Fin.ext
    rcases lt_trichotomy x.val y.val with before|eq|after
    · have disjoint := Nat.mul_le_mul_right (q+2) before
      rw [Nat.succ_mul] at disjoint
      have room := (omitted x).isLt
      omega
    · exact eq
    have disjoint := Nat.mul_le_mul_right (q+2) after
    rw [Nat.succ_mul] at disjoint
    have room := (omitted y).isLt
    omega
  have bound := Fintype.card_le_of_injective injection once
  rw [Fintype.card_sum,Fintype.card_fin,Fintype.card_fin] at bound
  let E := (Σ j : Fin (q+1),{i : Fin (p+1) // G.Adj (Q.vertex j) (P.vertex i)})
  let switch : E ≃ C :=
    ⟨fun t=>⟨(t.2.val,t.1),t.2.property.symm⟩,fun t=>⟨t.val.2,⟨t.val.1,t.property.symm⟩⟩,
      by rintro ⟨j,i,h⟩;rfl,by rintro ⟨⟨i,j⟩,h⟩;rfl⟩
  have count := Fintype.card_congr switch
  dsimp only [E] at count
  rw [Fintype.card_sigma] at count
  change (∑ j : Fin (q+1),contacts P (Q.vertex j))=Fintype.card C at count
  omega

theorem family {V : Type u} [Fintype V] {p q n : Nat} (G : SimpleGraph V)
    (P : Path G.Adj (p+1)) (Q : Path G.Adj (q+1)) (apart : ∀ i j,P.vertex i≠Q.vertex j)
    (absent : ¬Extends P) (rows : Fin n→Fin (q+1)) (distinct : Function.Injective rows) :
    (∑ r : Fin n,contacts P (Q.vertex (rows r)))+(p+q+1)/(q+2)≤p+q+1 := by
  classical
  let count (j : Fin (q+1)) := contacts P (Q.vertex j)
  have sub : (∑ r : Fin n,count (rows r))≤∑ j : Fin (q+1),count j := by
    rw [←Finset.sum_image distinct.injOn]
    exact Finset.sum_le_sum_of_subset (Finset.subset_univ _)
  have all := total G P Q apart absent
  change (∑ j : Fin (q+1),count j)+(p+q+1)/(q+2)≤p+q+1 at all
  change (∑ r : Fin n,count (rows r))+(p+q+1)/(q+2)≤p+q+1
  omega

#print axioms total
#print axioms family
end Erdos556External.OddDiagonalGapBudget
