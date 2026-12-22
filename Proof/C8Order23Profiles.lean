module
import all C8Order23Geometry
import all C8RimCoverOrder23Data

/-! Christian Hissibini, private. Reflected profiles of order 23,
including the two borderline exterior cases. -/
namespace Erdos556External.C8Order23Profiles
open C8ExteriorProfile C8Order23Geometry
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 8192

def rimCap (m : Nat) : Nat := if m=22 then 90 else C8RimCover.cycleCap m

def score (m : Nat) (xs : List Nat) : Nat :=
  xs.sum+min (C8SmallExteriorCap.cap xs.length) (edgeBudget m xs)

private def rowsOK (m : Nat) : Bool :=
  (catalogue (contactCap m) (23-m) 0).all (fun xs=>decide (rimCap m+score m xs<112))

private theorem regularRows (m : Nat) (lo : 12≤m) (hi : m≤22) (outside : m≤14 ∨ 18≤m) :
    rowsOK m=true := by
  have which : m=12 ∨ m=13 ∨ m=14 ∨ m=18 ∨ m=19 ∨ m=20 ∨ m=21 ∨ m=22 := by omega
  rcases which with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide +kernel

theorem ordinary {m : Nat} (lo : 12≤m) (hi : m≤22) (outside : m≤14 ∨ 18≤m)
    {xs : List Nat} (h : xs∈catalogue (contactCap m) (23-m) 0) :
    rimCap m+score m xs<112 :=
  of_decide_eq_true (List.all_eq_true.mp (regularRows m lo hi outside) xs h)

theorem fifteen {xs : List Nat} (h : xs∈catalogue 6 8 0) :
    xs.sum+min (min (C8SmallExteriorCap.cap 8) (edgeBudget 15 xs))
      (highCap 8 (xs.countP (fun v=>decide (5≤v))))<58 := by
  have bound : (catalogue 6 8 0).all (fun xs=>decide
      (xs.sum+min (min (C8SmallExteriorCap.cap 8) (edgeBudget 15 xs))
        (highCap 8 (xs.countP (fun v=>decide (5≤v))))<58))=true := by decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp bound xs h)

theorem sixteen {xs : List Nat} (h : xs∈catalogue 6 7 0) (dense : 56≤score 16 xs) :
    xs.sum≤35 ∧ 7≤xs.countP (· == 5) := by
  have bound : (catalogue 6 7 0).all (fun xs=>decide
    (56≤score 16 xs → xs.sum≤35 ∧ 7≤xs.countP (· == 5)))=true := by decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp bound xs h) dense

theorem seventeen {xs : List Nat} (h : xs∈catalogue 7 6 0) (dense : 46≤score 17 xs) :
    xs.sum≤32 ∧ 1≤xs.countP (· == 6) ∧ ∀ x∈xs,5≤x := by
  have bound : (catalogue 7 6 0).all (fun xs=>decide
    (46≤score 17 xs → xs.sum≤32 ∧ 1≤xs.countP (· == 6) ∧ ∀ x∈xs,5≤x))=true := by decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp bound xs h) dense

end Erdos556External.C8Order23Profiles
