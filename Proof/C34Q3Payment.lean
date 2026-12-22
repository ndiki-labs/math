module
import all C34FullWindowCount

namespace Erdos556External.C34Q3Payment

set_option autoImplicit false

theorem bound {p surplus links rest score anchors retained : Nat}
    (long : 14 ≤ p) (roof : p ≤ 31) (five : 5 ≤ surplus)
    (wide : 16 ≤ p ∨ 6 ≤ surplus) (payment : 22 ≤ links+surplus)
    (complete : Bool)
    (cap : score ≤ 4*((p+5)/5))
    (price : score ≤ 3*((p+5)/5)+anchors+
      (if complete then 0 else ((p+1)/5+1)/2))
    (ledger : p+4+surplus+rest ≤ score+(if complete then 12 else 10))
    (one : 1 ≤ anchors → 5 ≤ retained)
    (two : 20 ≤ p → 2 ≤ anchors → 10 ≤ retained)
    (three : 25 ≤ p → 3 ≤ anchors → 11 ≤ retained)
    (gaps : 5*(anchors-1) ≤ retained) :
    p+2+rest < links+retained := by
  let k := (p+5)/5
  change score ≤ 4*k at cap
  change score ≤ 3*k+anchors+(if complete then 0 else ((p+1)/5+1)/2) at price
  have fit : 5*k ≤ p+5 ∧ p+5 ≤ 5*k+4 := by dsimp [k];omega
  have small : k ≤ 7 := by dsimp [k];omega
  by_cases initial : k ≤ 4
  · have gain := one (by cases complete <;> simp at price ledger <;> omega)
    cases complete <;> simp at ledger <;> omega
  by_cases middle : k=5
  · have gain := two (by omega) (by cases complete <;> simp at price ledger <;> omega)
    cases complete <;> simp at ledger <;> omega
  by_cases late : k=6
  · cases complete
    · simp at price ledger
      have gain := three (by omega) (by omega)
      omega
    simp at price ledger
    omega
  cases complete <;> simp at price ledger <;> omega

#print axioms bound
end Erdos556External.C34Q3Payment
