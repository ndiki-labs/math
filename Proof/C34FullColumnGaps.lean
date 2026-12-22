module
import all C36Q3Keep
import Mathlib.Data.Finset.Sort

namespace Erdos556External.C34FullColumnGaps
open scoped Classical
set_option autoImplicit false

/-- Five columns can be retained between each pair of successive full columns.
An optional initial or final group of five enlarges the bound when it fits. -/
theorem count {p : Nat} (full : Fin (p+1) → Prop)
    (F : Finset (Fin (p+1))) (occurs : ∀ a∈F,full a)
    (spaced : ∀ a∈F,∀ b∈F,a≠b → a.val+5≤b.val ∨ b.val+5≤a.val)
    (nonempty : 0 < F.card) (left right : Bool)
    (atLeft : left=true → 5 ≤ (F.orderEmbOfFin rfl ⟨0,nonempty⟩).val)
    (atRight : right=true → (F.orderEmbOfFin rfl ⟨F.card-1,by omega⟩).val+5≤p) :
    5*(F.card-1+(if left then 1 else 0)+(if right then 1 else 0)) ≤
      (C36Q3Keep.kept full).card := by
  classical
  let ordered := F.orderEmbOfFin rfl
  let first := ordered ⟨0,nonempty⟩
  let last := ordered ⟨F.card-1,by omega⟩
  let m := F.card-1
  let lw : Nat := if left then 1 else 0
  let rw : Nat := if right then 1 else 0
  let base (i : Fin m) : Fin F.card := ⟨i.val,by have h:=i.isLt; dsimp [m] at h;omega⟩
  let next (i : Fin m) : Fin F.card := ⟨i.val+1,by have h:=i.isLt; dsimp [m] at h;omega⟩
  have membership (i : Fin F.card) : full (ordered i) :=
    occurs _ (F.orderEmbOfFin_mem rfl i)
  have across (i : Fin m) : (ordered (base i)).val+5 ≤ (ordered (next i)).val := by
    have before : base i < next i := by
      show i.val < i.val+1
      omega
    have monotone := ordered.strictMono before
    rcases spaced _ (F.orderEmbOfFin_mem rfl (base i)) _
      (F.orderEmbOfFin_mem rfl (next i)) (ne_of_lt monotone) with forward|backward
    · exact forward
    change (ordered (base i)).val < (ordered (next i)).val at monotone
    change (ordered (next i)).val+5 ≤ (ordered (base i)).val at backward
    omega
  let displacement (i : Fin m) := if (ordered (next i)).val=(ordered (base i)).val+5 then 0 else 1
  let place (i : Fin m) (j : Fin 5) : Nat := (ordered (base i)).val+displacement i+j.val
  have range (i : Fin m) (j : Fin 5) :
      (ordered (base i)).val ≤ place i j ∧ place i j < (ordered (next i)).val := by
    have separation := across i
    have jBound := j.isLt
    dsimp [place,displacement]
    split <;> omega
  let middle (ij : Fin m × Fin 5) : Fin (p+1) :=
    ⟨place ij.1 ij.2,(range ij.1 ij.2).2.trans (ordered (next ij.1)).isLt⟩
  have safeMiddle (ij : Fin m × Fin 5) : middle ij∈C36Q3Keep.kept full := by
    rcases ij with ⟨i,j⟩
    apply (C36Q3Keep.mem_kept full _).2
    have jBound := j.isLt
    have ab := across i
    by_cases exactGap : (ordered (next i)).val=(ordered (base i)).val+5
    · refine ⟨ordered (next i),membership _,?_,?_,?_⟩
      · exact fun eq=>Nat.ne_of_lt (range i j).2 (congrArg Fin.val eq)
      · have h := (range i j).2
        change place i j ≤ (ordered (next i)).val+5
        omega
      change (ordered (next i)).val ≤ place i j+5
      have h := (range i j).1
      omega
    refine ⟨ordered (base i),membership _,?_,?_,?_⟩
    · intro eq
      have same : place i j=(ordered (base i)).val := congrArg Fin.val eq
      simp [place,displacement,exactGap] at same
      omega
    · change place i j ≤ (ordered (base i)).val+5
      simp [place,displacement,exactGap]
      omega
    change (ordered (base i)).val ≤ place i j+5
    have h := (range i j).1
    omega
  have onceMiddle : Function.Injective middle := by
    rintro ⟨i,j⟩ ⟨a,b⟩ same
    have sameVal : place i j=place a b := congrArg Fin.val same
    have sep (i a : Fin m) (j b : Fin 5) (prior : i < a) : place i j < place a b := by
      have orderedIndex : next i ≤ base a := by show i.val+1 ≤ a.val;omega
      exact ((range i j).2.trans_le (ordered.monotone orderedIndex)).trans_le (range a b).1
    have row : i=a := by
      rcases lt_trichotomy i a with lt|eq|gt
      · exact False.elim (Nat.ne_of_lt (sep i a j b lt) sameVal)
      · exact eq
      exact False.elim (Nat.ne_of_lt (sep a i b j gt) sameVal.symm)
    subst a
    have column : j=b := Fin.ext (by dsimp [place] at sameVal;omega)
    subst b
    rfl
  let prior (j : Fin (lw*5)) : Fin (p+1) :=
    ⟨first.val-(j.val+1),by have h:=first.isLt;omega⟩
  let after (j : Fin (rw*5)) : Fin (p+1) := ⟨last.val+j.val+1,by
    have lim := j.isLt
    have hr : right=true := by cases t : right <;> simp [rw,t] at lim ⊢
    have enough := atRight hr
    change last.val+5 ≤ p at enough
    simp [rw,hr] at lim
    omega⟩
  have beforeFirst (j : Fin (lw*5)) : (prior j).val<first.val := by
    have lim := j.isLt
    have hl : left=true := by cases t : left <;> simp [lw,t] at lim ⊢
    have enough := atLeft hl
    change 5≤first.val at enough
    simp [lw,hl] at lim
    change first.val-(j.val+1)<first.val
    omega
  have safePrior (j : Fin (lw*5)) : prior j∈C36Q3Keep.kept full := by
    have lim := j.isLt
    have hl : left=true := by cases t : left <;> simp [lw,t] at lim ⊢
    simp [lw,hl] at lim
    have earlier := beforeFirst j
    apply (C36Q3Keep.mem_kept full _).2
    exact ⟨first,membership _,fun e=>Nat.ne_of_lt earlier (congrArg Fin.val e),
      by omega,by change first.val≤first.val-(j.val+1)+5;omega⟩
  have safeAfter (j : Fin (rw*5)) : after j∈C36Q3Keep.kept full := by
    have lim := j.isLt
    have hr : right=true := by cases t : right <;> simp [rw,t] at lim ⊢
    simp [rw,hr] at lim
    apply (C36Q3Keep.mem_kept full _).2
    refine ⟨last,membership _,fun e=>?_,?_,?_⟩
    · have same : last.val+j.val+1=last.val := congrArg Fin.val e
      omega
    · change last.val+j.val+1≤last.val+5
      omega
    change last.val≤last.val+j.val+1+5
    omega
  have midBounds (w : Fin m × Fin 5) :
      first.val ≤ (middle w).val ∧ (middle w).val ≤ last.val := by
    have bound := (range w.1 w.2)
    have atStart : (⟨0,nonempty⟩ : Fin F.card) ≤ base w.1 := by change 0 ≤ w.1.val;omega
    have lim := w.1.isLt
    have atEnd : next w.1 ≤ (⟨F.card-1,by omega⟩ : Fin F.card) := by
      change w.1.val+1 ≤ F.card-1
      dsimp [m] at lim
      omega
    exact ⟨(ordered.monotone atStart).trans bound.1,bound.2.le.trans (ordered.monotone atEnd)⟩
  have least : first.val ≤ last.val :=
    ordered.monotone (show (⟨0,nonempty⟩ : Fin F.card) ≤ ⟨F.card-1,by omega⟩ by
      change 0 ≤ F.card-1
      omega)
  let lift : Fin (lw*5) ⊕ ((Fin m × Fin 5) ⊕ Fin (rw*5)) → ↥(C36Q3Keep.kept full)
    | .inl j => ⟨prior j,safePrior j⟩
    | .inr (.inl j) => ⟨middle j,safeMiddle j⟩
    | .inr (.inr j) => ⟨after j,safeAfter j⟩
  have once : Function.Injective lift := by
    intro a b eq
    have same := congrArg (fun v : ↥(C36Q3Keep.kept full)=>v.val.val) eq
    rcases a with a|a <;> rcases b with b|b
    · have ai := beforeFirst a
      have bi := beforeFirst b
      have roomA := a.isLt
      have roomB := b.isLt
      have hl : left=true := by cases t : left <;> simp [lw,t] at roomA ⊢
      have enough := atLeft hl
      change 5≤first.val at enough
      simp [lw,hl] at roomA roomB
      change first.val-(a.val+1)=first.val-(b.val+1) at same
      exact congrArg Sum.inl (Fin.ext (by omega))
    · rcases b with b|b
      · have ai := beforeFirst a
        have bi := (midBounds b).1
        change (prior a).val=(middle b).val at same
        omega
      have ai := beforeFirst a
      change (prior a).val=last.val+b.val+1 at same
      omega
    · rcases a with a|a
      · have ai := (midBounds a).1
        have bi := beforeFirst b
        change (middle a).val=(prior b).val at same
        omega
      have bi := beforeFirst b
      change last.val+a.val+1=(prior b).val at same
      omega
    rcases a with a|a <;> rcases b with b|b
    · exact congrArg (fun x=>Sum.inr (Sum.inl x)) (onceMiddle (Fin.ext same))
    · have ai := (midBounds a).2
      change (middle a).val=last.val+b.val+1 at same
      omega
    · have bi := (midBounds b).2
      change last.val+a.val+1=(middle b).val at same
      omega
    change last.val+a.val+1=last.val+b.val+1 at same
    exact congrArg (fun x=>Sum.inr (Sum.inr x)) (Fin.ext (by omega))
  have sizes := Fintype.card_le_of_injective lift once
  simp only [Fintype.card_sum,Fintype.card_prod,Fintype.card_fin,Fintype.card_coe] at sizes
  change 5*(m+lw+rw) ≤ _
  omega

#print axioms count
end Erdos556External.C34FullColumnGaps
