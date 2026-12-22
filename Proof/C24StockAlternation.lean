module
import all C24ShortWindowBridge

namespace Erdos556External.C24StockAlternation
set_option autoImplicit false

theorem complete_class (fan complete : Nat→Prop)
    (every : ∀ i : Nat,1 ≤ i → i ≤ 11 →
      (fan i ∧ ¬fan (i+1) ∧ complete i) ∨
      (¬fan i ∧ fan (i+1) ∧ complete (i+3))) :
    (fan 11 ∧ ∀ j : Fin 7,complete (2*j.val+1)) ∨
      (fan 2 ∧ ∀ j : Fin 7,complete (2*j.val+2)) := by
  have present (i : Nat) (lo : 1 ≤ i) (hi : i ≤ 11) (h : fan i) :
      ¬fan (i+1) ∧ complete i := by
    rcases every i lo hi with ⟨_,next,degree⟩|⟨absent,_,_⟩
    · exact ⟨next,degree⟩
    exact (absent h).elim
  have missing (i : Nat) (lo : 1 ≤ i) (hi : i ≤ 11) (h : ¬fan i) :
      fan (i+1) ∧ complete (i+3) := by
    rcases every i lo hi with ⟨hit,_,_⟩|⟨_,next,degree⟩
    · exact (h hit).elim
    exact ⟨next,degree⟩
  by_cases first : fan 1
  · have step1 := present 1 (by decide) (by decide) first
    have step2 := missing 2 (by decide) (by decide) step1.1
    have step3 := present 3 (by decide) (by decide) step2.1
    have step4 := missing 4 (by decide) (by decide) step3.1
    have step5 := present 5 (by decide) (by decide) step4.1
    have step6 := missing 6 (by decide) (by decide) step5.1
    have step7 := present 7 (by decide) (by decide) step6.1
    have step8 := missing 8 (by decide) (by decide) step7.1
    have step9 := present 9 (by decide) (by decide) step8.1
    have step10 := missing 10 (by decide) (by decide) step9.1
    have step11 := present 11 (by decide) (by decide) step10.1
    refine Or.inl ⟨step10.1,?_⟩
    intro j
    fin_cases j
    · exact step1.2
    · exact step3.2
    · exact step5.2
    · exact step7.2
    · exact step9.2
    · exact step11.2
    · exact step10.2
  have step1 := missing 1 (by decide) (by decide) first
  have step2 := present 2 (by decide) (by decide) step1.1
  have step3 := missing 3 (by decide) (by decide) step2.1
  have step4 := present 4 (by decide) (by decide) step3.1
  have step5 := missing 5 (by decide) (by decide) step4.1
  have step6 := present 6 (by decide) (by decide) step5.1
  have step7 := missing 7 (by decide) (by decide) step6.1
  have step8 := present 8 (by decide) (by decide) step7.1
  have step9 := missing 9 (by decide) (by decide) step8.1
  have step10 := present 10 (by decide) (by decide) step9.1
  have step11 := missing 11 (by decide) (by decide) step10.1
  refine Or.inr ⟨step1.1,?_⟩
  intro j
  fin_cases j
  · exact step2.2
  · exact step4.2
  · exact step6.2
  · exact step8.2
  · exact step10.2
  · exact step9.2
  · exact step11.2

#print axioms complete_class
end Erdos556External.C24StockAlternation
