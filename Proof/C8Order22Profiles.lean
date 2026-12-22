module
import all C8NearCompleteExterior
import all C8RimCoverOrder22Data

/-! Christian Hissibini, private. Verified exterior contact budgets
at the two exceptional profiles of order 22. -/
namespace Erdos556External.C8Order22Profiles
open C8ExteriorProfile C8NearCompleteExterior
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 4096

theorem thirteen {xs : List Nat} (h : xs∈catalogue 6 9 0)
    (dense : 69≤total 13 xs) : xs.sum≤36 ∧ 6≤xs.countP (· == 4) := by
  have bound : ∀ xs ∈ catalogue 6 9 0,69≤total 13 xs →
      xs.sum≤36 ∧ 6≤xs.countP (· == 4) := by decide +kernel
  exact bound xs h dense

theorem fifteen {xs : List Nat} (h : xs∈catalogue 6 7 0)
    (dense : 54≤total 15 xs) : xs.sum≤35 ∧ 5≤xs.countP (· == 5) := by
  have bound : ∀ xs ∈ catalogue 6 7 0,54≤total 15 xs →
      xs.sum≤35 ∧ 5≤xs.countP (· == 5) := by decide +kernel
  exact bound xs h dense

theorem ordinary {m : Nat} (lo : m=14 ∨ 16≤m) (hi : m≤21)
    {xs : List Nat} (h : xs∈catalogue (C8LongestAttachments.contactCap m) (22-m) 0) :
    C8RimCover.cycleCap m+total m xs<108 := by
  have bound : ∀ m : Fin 22,m.val=14 ∨ 16≤m.val →
      ∀ xs ∈ catalogue (C8LongestAttachments.contactCap m.val) (22-m.val) 0,
        C8RimCover.cycleCap m.val+total m.val xs<108 := by decide +kernel
  exact bound ⟨m,by omega⟩ lo xs h

end Erdos556External.C8Order22Profiles
