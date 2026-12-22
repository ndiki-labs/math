module
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Linarith

/-! Private Erdős #556 collaboration under Christian Hissibini.
Remove a row covering a missing pair whenever the permitted deficit
would otherwise fail after truncation. The retained entries are literal
subsets of the two original shores. -/
namespace Erdos556External.TeamC72Trim

set_option autoImplicit false

def missing {α β : Type} (present : α → β → Bool) (A : Finset α) (B : Finset β) :
    Finset (α × β) :=
  (A ×ˢ B).filter (fun xy => present xy.1 xy.2=false)

private theorem missing_mono {α β : Type} (present : α→β→Bool)
    {A X : Finset α} {B Y : Finset β} (left : A ⊆ X) (right : B ⊆ Y) :
    missing present A B ⊆ missing present X Y := by
  intro xy h
  rcases Finset.mem_filter.mp h with ⟨row,absent⟩
  rcases Finset.mem_product.mp row with ⟨first,last⟩
  exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨left first,right last⟩,absent⟩

private theorem trim_left {α β : Type} [DecidableEq α] (present : α→β→Bool)
    (A : Finset α) (B : Finset β) (k : Nat) (two : 2≤k) (room : k≤A.card)
    (budget : (missing present A B).card+2≤A.card) :
    ∃ R⊆A, R.card=k ∧ (missing present R B).card+2≤k := by
  by_cases fits : (missing present A B).card+2≤k
  · obtain ⟨R,inside,count⟩ := Finset.exists_subset_card_eq (s:=A) (n:=k) room
    have bound := Finset.card_le_card (missing_mono present inside (Finset.Subset.refl B))
    exact ⟨R,inside,count,by omega⟩
  have nonempty : (missing present A B).Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨⟨a,b⟩,bad⟩ := nonempty
  have member : a∈A := (Finset.mem_product.mp (Finset.mem_filter.mp bad).1).1
  have fewer : (A.erase a).card+1=A.card := Finset.card_erase_add_one member
  have paid : (missing present (A.erase a) B).card < (missing present A B).card := by
    classical
    apply Finset.card_lt_card
    refine Finset.ssubset_iff_subset_ne.mpr ⟨
      missing_mono present (Finset.erase_subset ..) (Finset.Subset.refl B),?_⟩
    intro equality
    rw [←equality] at bad
    exact Finset.notMem_erase a A (Finset.mem_product.mp (Finset.mem_filter.mp bad).1).1
  obtain ⟨R,inside,size,strict⟩ := trim_left present (A.erase a) B k two (by omega) (by omega)
  exact ⟨R,inside.trans (Finset.erase_subset ..),size,strict⟩
termination_by A.card
decreasing_by exact Finset.card_erase_lt_of_mem member

theorem trim {α β : Type} [DecidableEq α] (present : α→β→Bool)
    (A : Finset α) (B : Finset β) (k : Nat) (two : 2≤k)
    (left : k≤A.card) (right : k≤B.card)
    (budget : (missing present A B).card+2≤A.card) :
    ∃ X⊆A, ∃ Y⊆B, X.card=k ∧ Y.card=k ∧ (missing present X Y).card+2≤k := by
  obtain ⟨X, xIn, xCount, fewer⟩ := trim_left present A B k two left budget
  obtain ⟨Y, yIn, yCount⟩ := Finset.exists_subset_card_eq (s:=B) (n:=k) right
  have bound := Finset.card_le_card (missing_mono present (Finset.Subset.refl X) yIn)
  exact ⟨X,xIn,Y,yIn,xCount,yCount,by omega⟩

theorem deficit {n a b e : Nat} (positive : 1≤n) (size : a+b=n) (fit : e≤a*b)
    (dense : (n-1)*(n-1)+4<4*e) : a*b-e+2≤a := by
  let d := a*b-e
  have exact : e+d=a*b := Nat.add_sub_of_le fit
  have exactI : (e : ℤ)+(d : ℤ)=(a : ℤ)*(b : ℤ) := by exact_mod_cast exact
  have sizeI : (a : ℤ)+(b : ℤ)=n := by exact_mod_cast size
  have shift : ((n-1 : Nat) : ℤ)=(n : ℤ)-1 := by exact_mod_cast (Int.ofNat_sub positive)
  have denseI : (((n-1 : Nat) : ℤ))*(((n-1 : Nat) : ℤ))+4<4*(e : ℤ) := by exact_mod_cast dense
  rw [shift,←sizeI] at denseI
  have more : (d : ℤ)+1<(a : ℤ) := by
    nlinarith only [denseI,exactI,sq_nonneg ((b : ℤ)-(a : ℤ)-1)]
  exact_mod_cast (show (d : ℤ)+2≤(a : ℤ) by omega)

#print axioms trim
#print axioms deficit

end Erdos556External.TeamC72Trim
