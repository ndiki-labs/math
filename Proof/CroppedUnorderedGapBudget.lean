module
public meta import Lean.PrivateName
import all CroppedDiagonalGapBudget

namespace Erdos556External.CroppedUnorderedGapBudget
open SimpleGraph Erdos556.OddWindows PathExtension TwoPathExtension Even47DetourIncidence
open PathDoubleSweep (contacts)
open scoped Classical BigOperators
set_option autoImplicit false
universe u

macro "croppedC42Splice%" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `CroppedDiagonalGapBudget
    `Erdos556External.CroppedDiagonalGapBudget.splice))

theorem selected_injective {V : Type u} [Fintype V] {p q n : Nat} (G : SimpleGraph V)
    (P : Path G.Adj (p+1)) (Q : Path G.Adj (q+1)) (apart : ∀ i j,P.vertex i≠Q.vertex j)
    (absent : ¬Extends P) (rows : Fin n→Fin (q+1)) (distinctRows : Function.Injective rows) :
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
      exact (absent (croppedC42Splice% G P Q apart pBefore before.le sameGap.ge (by omega)
        x.property y.property)).elim
    · exact Subtype.ext (Prod.ext (Fin.ext (by omega)) (distinctRows (Fin.ext equal)))
    have pAfter : y.val.1.val < x.val.1.val := by omega
    have sameGap : x.val.1.val-y.val.1.val = (rows x.val.2).val-(rows y.val.2).val := by omega
    exact (absent (croppedC42Splice% G P Q apart pAfter after.le sameGap.ge (by omega)
      y.property x.property)).elim
  have falls (x y : C) (near : (code x).val+1=(code y).val) : (rows y.val.2).val<(rows x.val.2).val := by
    by_contra! ordered
    change x.val.1.val+q-(rows x.val.2).val+1=y.val.1.val+q-(rows y.val.2).val at near
    have xj := (rows x.val.2).isLt
    have yj := (rows y.val.2).isLt
    have coordinates : x.val.1.val + (rows y.val.2).val + 1 = y.val.1.val + (rows x.val.2).val := by omega
    have pBefore : x.val.1.val < y.val.1.val := by omega
    have biggerGap : y.val.1.val-x.val.1.val = (rows y.val.2).val-(rows x.val.2).val+1 := by omega
    exact absent (croppedC42Splice% G P Q apart pBefore ordered (by omega) biggerGap.le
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
    let rank (k : Fin (n+1)) : Fin n := (pick k).val.2
    have descends (i j : Nat) (ordered : i < j) (room : j<n+1) :
        (rows (rank ⟨j,room⟩)).val < (rows (rank ⟨i,by omega⟩)).val := by
      induction j with
      | zero => omega
      | succ j ih =>
        have next := drop j room
        by_cases boundary : i=j
        · subst i
          exact next
        exact lt_trans next (ih (by omega) (by omega))
    have rankOnce : Function.Injective rank := by
      intro i j equal
      by_contra different
      have values : i.val≠j.val := fun same=>different (Fin.ext same)
      rcases lt_or_gt_of_ne values with left|right
      · have decrease := descends i.val j.val left j.isLt
        rw [equal] at decrease
        exact (lt_irrefl _ decrease)
      have decrease := descends j.val i.val right i.isLt
      rw [equal] at decrease
      exact (lt_irrefl _ decrease)
    have impossible := Fintype.card_le_of_injective rank rankOnce
    simp only [Fintype.card_fin] at impossible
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

#print axioms selected_injective
end Erdos556External.CroppedUnorderedGapBudget
