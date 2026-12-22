module
import all C36Q3Keep
import all C36Q3Counts

namespace Erdos556External.C36Q3CutSize
open scoped Classical
set_option autoImplicit false

theorem bound {p surplus links rest score : Nat}
    (long : 14 ≤ p) (roof : p ≤ 33) (five : 5 ≤ surplus)
    (wide : 16 ≤ p ∨ 6 ≤ surplus) (payment : 25 ≤ links+surplus)
    (full : Fin (p+1) → Prop) (complete : Bool)
    (cap : score ≤ 4*((p+5)/5))
    (price : score ≤ 3*((p+5)/5)+(Finset.univ.filter full).card+
      (if complete then 0 else ((p+5)/5+1)/2))
    (ledger : p+4+surplus+rest ≤ score+(if complete then 12 else 10))
    (separated : ∀ a, full a → ∀ b, full b → a ≠ b → a.val+5 ≤ b.val ∨ b.val+5 ≤ a.val) :
    p+2+rest < links+(C36Q3Keep.kept full).card := by
  classical
  let F : Finset (Fin (p+1)) := Finset.univ.filter full
  let I := C36Q3Keep.inner F
  let k := (p+5)/5
  let keep := C36Q3Keep.kept full
  change p+2+rest < links+keep.card
  change score ≤ 4*k at cap
  change score ≤ 3*k+F.card+(if complete then 0 else (k+1)/2) at price
  have howMany : 3 ≤ k ∧ k ≤ 7 := by dsimp [k]; omega
  have floor : 5*k ≤ p+5 := by dsimp [k]; omega
  have spread : ∀ a∈F,∀ b∈F,a≠b → a.val+5≤b.val ∨ b.val+5≤a.val := by
    intro a ha b hb ne
    exact separated a (Finset.mem_filter.mp ha).2 b (Finset.mem_filter.mp hb).2 ne
  have innerCap : F.card ≤ I.card+2 := C36Q3Keep.inner_count F spread
  have enough5 (pos : 0 < F.card) : 5 ≤ keep.card := by
    obtain ⟨a,ha⟩ := Finset.card_pos.mp pos
    exact C36Q3Keep.five full (by omega) a (Finset.mem_filter.mp ha).2
  have enough10 (pos : 0 < I.card) : 10 ≤ keep.card := by
    obtain ⟨a,ha⟩ := Finset.card_pos.mp pos
    obtain ⟨haF,left,right⟩ := Finset.mem_filter.mp ha
    exact C36Q3Keep.ten full a (Finset.mem_filter.mp haF).2 left right
  have enough15 (two : 1 < I.card) : 15 ≤ keep.card := by
    obtain ⟨a,ha,b,hb,ne⟩ := Finset.one_lt_card.mp two
    obtain ⟨haF,al,ar⟩ := Finset.mem_filter.mp ha
    obtain ⟨hbF,bl,br⟩ := Finset.mem_filter.mp hb
    have af := (Finset.mem_filter.mp haF).2
    have bf := (Finset.mem_filter.mp hbF).2
    rcases spread a haF b hbF ne with ab|ba
    · exact C36Q3Keep.fifteen full a b af bf al ab br
    exact C36Q3Keep.fifteen full b a bf af bl ba ar
  by_cases first : k ≤ 4
  · have gain := enough5 (by cases complete <;> simp at price ledger <;> omega)
    cases complete <;> simp at ledger <;> omega
  by_cases middle : k = 5
  · cases complete
    · simp at price ledger
      have gain := enough5 (by omega)
      omega
    simp at price ledger
    by_cases top : score = 20
    · have gain := enough10 (by omega)
      omega
    have gain := enough5 (by omega)
    omega
  by_cases penultimate : k = 6
  · have gain := enough10 (by cases complete <;> simp at price ledger <;> omega)
    cases complete <;> simp at ledger <;> omega
  cases complete
  · simp at ledger
    omega
  simp at price ledger
  have gain := enough15 (by omega)
  omega

#print axioms bound
end Erdos556External.C36Q3CutSize
