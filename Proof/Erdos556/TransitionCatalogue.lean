module
import all Erdos556.SevenPivotOrder

/-! Private #556, Christian Hissibini.
Exact catalogue of the 3(g-1) candidate-pivot/other-witness pairs and three
bypass pairs in the reserve union bound. Coverage is constructive.
-/
namespace Erdos556.TransitionCatalogue

open SevenPivotOrder

def otherIndex {g : Nat} (skip : Fin g) (j : Fin (g-1)) : Fin g :=
  ⟨if j.val < skip.val then j.val else j.val+1, by
    split <;> have h := j.isLt <;> omega⟩

theorem otherIndex_ne {g : Nat} (skip : Fin g) (j : Fin (g-1)) :
    otherIndex skip j ≠ skip := by
  intro equal
  have value := congrArg Fin.val equal
  dsimp [otherIndex] at value
  split at value <;> omega

theorem otherIndex_covers {g : Nat} (skip j : Fin g) (different : j ≠ skip) :
    ∃ i : Fin (g-1), otherIndex skip i=j := by
  have notEq : j.val ≠ skip.val := fun eq => different (Fin.ext eq)
  by_cases before : j.val < skip.val
  · refine ⟨⟨j.val, by have := skip.isLt; omega⟩, ?_⟩
    apply Fin.ext
    simp [otherIndex, before]
  · refine ⟨⟨j.val-1, by have := j.isLt; omega⟩, ?_⟩
    apply Fin.ext
    have after : ¬ j.val-1 < skip.val := by omega
    simp [otherIndex, after, show j.val-1+1=j.val by omega]

def encode {t : Nat} (i : Fin 3) (j : Fin t) : Fin (3*t) :=
  ⟨j.val+t*i.val, by
    have h := Nat.mul_le_mul_left t (Nat.succ_le_of_lt i.isLt)
    rw [Nat.mul_succ] at h
    have hj := j.isLt
    omega⟩

def decodePivot {t : Nat} (positive : 0 < t) (p : Fin (3*t)) : Fin 3 :=
  ⟨p.val/t, (Nat.div_lt_iff_lt_mul positive).mpr p.isLt⟩

def decodeOther {t : Nat} (positive : 0 < t) (p : Fin (3*t)) : Fin t :=
  ⟨p.val%t, Nat.mod_lt _ positive⟩

theorem decodePivot_encode {t : Nat} (positive : 0 < t) (i : Fin 3) (j : Fin t) :
    decodePivot positive (encode i j)=i := by
  apply Fin.ext
  dsimp [decodePivot, encode]
  rw [Nat.add_mul_div_left _ _ positive, Nat.div_eq_of_lt j.isLt]
  simp

theorem decodeOther_encode {t : Nat} (positive : 0 < t) (i : Fin 3) (j : Fin t) :
    decodeOther positive (encode i j)=j := by
  apply Fin.ext
  simp [decodeOther, encode, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt j.isLt]

def ordinaryFirst {g : Nat} (k : Nat) (room : k+7 ≤ g) (p : Fin (3*(g-1))) : Fin g :=
  pivotIndex k room (decodePivot (by omega) p)

def ordinarySecond {g : Nat} (k : Nat) (room : k+7 ≤ g) (p : Fin (3*(g-1))) : Fin g :=
  otherIndex (ordinaryFirst k room p) (decodeOther (by omega) p)

theorem ordinary_nonself {g : Nat} (k : Nat) (room : k+7 ≤ g) (p : Fin (3*(g-1))) :
    ordinarySecond k room p ≠ ordinaryFirst k room p := otherIndex_ne _ _

theorem ordinaryFirst_in_block {g : Nat} (k : Nat) (room : k+7 ≤ g) (p : Fin (3*(g-1))) :
    k ≤ (ordinaryFirst k room p).val ∧ (ordinaryFirst k room p).val < k+7 := by
  have bound := (decodePivot (by omega) p).isLt
  dsimp [ordinaryFirst, pivotIndex]
  omega

theorem ordinary_covers {g : Nat} (k : Nat) (room : k+7 ≤ g) (i : Fin 3) (j : Fin g)
    (different : pivotIndex k room i ≠ j) :
    ∃ p : Fin (3*(g-1)), ordinaryFirst k room p=pivotIndex k room i ∧ ordinarySecond k room p=j := by
  obtain ⟨other, hit⟩ := otherIndex_covers (pivotIndex k room i) j (Ne.symm different)
  refine ⟨encode i other, ?_, ?_⟩
  · simp [ordinaryFirst, decodePivot_encode]
  · simpa [ordinaryFirst, ordinarySecond, decodePivot_encode, decodeOther_encode] using hit

theorem before_in_block {g : Nat} (k : Nat) (room : k+7 ≤ g) (i : Fin 3) :
    k ≤ (beforeIndex k room i).val ∧ (beforeIndex k room i).val < k+7 := by
  have h := i.isLt
  dsimp [beforeIndex]
  omega

theorem after_in_block {g : Nat} (k : Nat) (room : k+7 ≤ g) (i : Fin 3) :
    k ≤ (afterIndex k room i).val ∧ (afterIndex k room i).val < k+7 := by
  have h := i.isLt
  dsimp [afterIndex]
  omega

end Erdos556.TransitionCatalogue
