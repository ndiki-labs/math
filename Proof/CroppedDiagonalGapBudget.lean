module
import all Erdos556External.Even47DetourIncidence
import all Erdos556External.FourBlockSelectionExact

namespace Erdos556External.CroppedDiagonalGapBudget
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

theorem selected {V : Type u} [Fintype V] {p q n : Nat} (G : SimpleGraph V)
    (P : Path G.Adj (p+1)) (Q : Path G.Adj (q+1)) (apart : ∀ i j,P.vertex i≠Q.vertex j)
    (absent : ¬Extends P) (rows : Fin n→Fin (q+1)) (orderedRows : StrictMono rows) :
    (∑ j : Fin n,contacts P (Q.vertex (rows j)))+(p+q+1)/(n+1)≤p+q+1 := by
  classical
  let C := {z : Fin (p+1)×Fin n // G.Adj (P.vertex z.1) (Q.vertex (rows z.2))}
  let code (z : C) : Fin (p+q+1) := ⟨z.val.1.val+q-(rows z.val.2).val,by
    have a := z.val.1.isLt
    have b := (rows z.val.2).isLt
    omega⟩
  have codeOnce : Function.Injective code := by
    intro x y eq
    have hit := congrArg Fin.val eq
    change x.val.1.val+q-(rows x.val.2).val=y.val.1.val+q-(rows y.val.2).val at hit
    have xj := (rows x.val.2).isLt
    have yj := (rows y.val.2).isLt
    have coordinates : x.val.1.val + (rows y.val.2).val = y.val.1.val + (rows x.val.2).val := by omega
    rcases lt_trichotomy (rows x.val.2).val (rows y.val.2).val with before|equal|after
    · have pBefore : x.val.1.val < y.val.1.val := by omega
      have sameGap : y.val.1.val-x.val.1.val = (rows y.val.2).val-(rows x.val.2).val := by omega
      exact (absent (splice G P Q apart pBefore before.le sameGap.ge (by omega)
        x.property y.property)).elim
    · exact Subtype.ext (Prod.ext (Fin.ext (by omega)) (orderedRows.injective (Fin.ext equal)))
    have pAfter : y.val.1.val < x.val.1.val := by omega
    have sameGap : x.val.1.val-y.val.1.val = (rows x.val.2).val-(rows y.val.2).val := by omega
    exact (absent (splice G P Q apart pAfter after.le sameGap.ge (by omega)
      y.property x.property)).elim
  have falls (x y : C) (near : (code x).val+1=(code y).val) : (rows y.val.2).val<(rows x.val.2).val := by
    by_contra! ordered
    change x.val.1.val+q-(rows x.val.2).val+1=y.val.1.val+q-(rows y.val.2).val at near
    have xj := (rows x.val.2).isLt
    have yj := (rows y.val.2).isLt
    have coordinates : x.val.1.val + (rows y.val.2).val + 1 = y.val.1.val + (rows x.val.2).val := by omega
    have pBefore : x.val.1.val < y.val.1.val := by omega
    have biggerGap : y.val.1.val-x.val.1.val = (rows y.val.2).val-(rows x.val.2).val+1 := by omega
    exact absent (splice G P Q apart pBefore ordered (by omega) biggerGap.le
      x.property y.property)
  let block (i : Fin ((p+q+1)/(n+1))) (j : Fin (n+1)) : Fin (p+q+1) :=
    ⟨i.val*(n+1)+j.val,by
      have enough : (i.val+1)*(n+1)≤p+q+1 :=
        (Nat.mul_le_mul_right _ i.isLt).trans (Nat.div_mul_le_self _ _)
      rw [Nat.add_mul,Nat.one_mul] at enough
      have room := j.isLt
      omega⟩
  have gap (i : Fin ((p+q+1)/(n+1))) : ∃ j : Fin (n+1),∀ z : C,code z≠block i j := by
    by_contra! full
    choose pick equal using full
    have drop (k : Nat) (fit : k+1<n+1) :
        (rows (pick ⟨k+1,fit⟩).val.2).val < (rows (pick ⟨k,by omega⟩).val.2).val := by
      apply falls
      rw [equal,equal]
      rfl
    have walk (k : Nat) (room : k<n+1) :
        (pick ⟨k,room⟩).val.2.val+k≤(pick ⟨0,by omega⟩).val.2.val := by
      induction k with
      | zero => simp
      | succ j ih =>
        have old := ih (by omega)
        have shorterOriginal := drop j room
        have shorter : (pick ⟨j+1,room⟩).val.2.val < (pick ⟨j,by omega⟩).val.2.val := by
          by_contra! reversed
          exact (not_lt_of_ge (orderedRows.monotone reversed)) shorterOriginal
        omega
    have too := walk n (by omega)
    have bound := (pick ⟨0,by omega⟩).val.2.isLt
    omega
  choose omitted unused using gap
  let injection : C ⊕ Fin ((p+q+1)/(n+1)) → Fin (p+q+1) :=
    Sum.elim code (fun i=>block i (omitted i))
  have once : Function.Injective injection := by
    intro x y same
    rcases x with x|x <;> rcases y with y|y
    · exact congrArg Sum.inl (codeOnce same)
    · exact (unused y x same).elim
    · exact (unused x y same.symm).elim
    change block x (omitted x)=block y (omitted y) at same
    have value := congrArg Fin.val same
    change x.val*(n+1)+(omitted x).val=y.val*(n+1)+(omitted y).val at value
    apply congrArg Sum.inr
    apply Fin.ext
    rcases lt_trichotomy x.val y.val with before|eq|after
    · have disjoint := Nat.mul_le_mul_right (n+1) before
      rw [Nat.succ_mul] at disjoint
      have room := (omitted x).isLt
      omega
    · exact eq
    have disjoint := Nat.mul_le_mul_right (n+1) after
    rw [Nat.succ_mul] at disjoint
    have room := (omitted y).isLt
    omega
  have bound := Fintype.card_le_of_injective injection once
  rw [Fintype.card_sum,Fintype.card_fin,Fintype.card_fin] at bound
  let E := (Σ j : Fin n,{i : Fin (p+1) // G.Adj (Q.vertex (rows j)) (P.vertex i)})
  let switch : E ≃ C :=
    ⟨fun t=>⟨(t.2.val,t.1),t.2.property.symm⟩,fun t=>⟨t.val.2,⟨t.val.1,t.property.symm⟩⟩,
      by rintro ⟨j,i,h⟩;rfl,by rintro ⟨⟨i,j⟩,h⟩;rfl⟩
  have count := Fintype.card_congr switch
  dsimp only [E] at count
  rw [Fintype.card_sigma] at count
  change (∑ j : Fin n,contacts P (Q.vertex (rows j)))=Fintype.card C at count
  omega

#print axioms selected

theorem arbitrary {V : Type u} [Fintype V] {p q n : Nat} (G : SimpleGraph V)
    (P : Path G.Adj (p+1)) (Q : Path G.Adj (q+1)) (apart : ∀ i j,P.vertex i≠Q.vertex j)
    (absent : ¬Extends P) (rows : Fin n→Fin (q+1)) (distinct : Function.Injective rows) :
    (∑ i : Fin n,contacts P (Q.vertex (rows i)))+(p+q+1)/(n+1)≤p+q+1 := by
  classical
  let prev (i : Fin n) := Finset.univ.filter (fun j : Fin n=>rows j < rows i)
  let rank (i : Fin n) : Fin n :=
    ⟨(prev i).card,by
      have absent : i∉prev i := by simp [prev]
      have contain : prev i ⊆ Finset.univ.erase i := by
        intro j hj
        exact Finset.mem_erase.mpr ⟨fun eq=>absent (eq ▸ hj),Finset.mem_univ _⟩
      have count := Finset.card_le_card contain
      rw [Finset.card_erase_of_mem (Finset.mem_univ _),Finset.card_univ,Fintype.card_fin] at count
      have indexBound := i.isLt
      omega⟩
  have moves (i j : Fin n) (increases : rows i < rows j) : rank i < rank j := by
    change (prev i).card < (prev j).card
    apply Finset.card_lt_card
    refine Finset.ssubset_iff_subset_ne.mpr ⟨?_,?_⟩
    · intro k hk
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Finset.mem_filter.mp hk).2.trans increases⟩
    intro equal
    have later : i∈prev j := Finset.mem_filter.mpr ⟨Finset.mem_univ _,increases⟩
    rw [←equal] at later
    exact (lt_irrefl _) (Finset.mem_filter.mp later).2
  have one : Function.Injective rank := by
    intro i j equal
    rcases lt_trichotomy (rows i) (rows j) with lo|same|hi
    · exact False.elim ((ne_of_lt (moves i j lo)) equal)
    · exact distinct same
    exact False.elim ((ne_of_gt (moves j i hi)) equal)
  let perm := Equiv.ofBijective rank ⟨one,Finite.surjective_of_injective one⟩
  let ordered (i : Fin n) := rows (perm.symm i)
  have sorted : StrictMono ordered := by
    intro i j before
    by_contra! backwards
    have left : rank (perm.symm i)=i := perm.apply_symm_apply i
    have right : rank (perm.symm j)=j := perm.apply_symm_apply j
    change rows (perm.symm j)≤rows (perm.symm i) at backwards
    rcases lt_or_eq_of_le backwards with lt|eq
    · have wrong := moves _ _ lt
      rw [right,left] at wrong
      exact (lt_asymm before) wrong
    exact (ne_of_lt before) (left.symm.trans ((congrArg rank (distinct eq)).symm.trans right))
  have counted := selected G P Q apart absent ordered sorted
  have sum := Equiv.sum_comp perm.symm (fun i=>contacts P (Q.vertex (rows i)))
  change (∑ i : Fin n,contacts P (Q.vertex (ordered i)))=
    ∑ i : Fin n,contacts P (Q.vertex (rows i)) at sum
  rwa [sum] at counted

#print axioms arbitrary
end Erdos556External.CroppedDiagonalGapBudget
