module
import all Erdos556External.SelectedDegreeBudget

/-! Private Erdős #556 collaboration under Christian Hissibini.
A prescribed contact on a minimum separator can be paired with
another contact that reaches a distinct vertex of the first shore. -/
namespace Erdos556External.C68CutContacts

open RamseyC9 Finset
set_option autoImplicit false

theorem distinct_ends {n : Nat} (G : Graph n) (A S : Finset (Fin n)) {best : Fin n}
    (chosen : best ∈ S) (many : 2 ≤ S.card)
    (touches : ∀ s ∈ S, ∃ a ∈ A, G.Adj s a)
    (spread : ∀ a ∈ A, ∃ s ∈ S, ∃ b ∈ A, b ≠ a ∧ G.Adj s b) :
    ∃ other ∈ S, other ≠ best ∧
      ∃ first ∈ A, ∃ last ∈ A, first ≠ last ∧ G.Adj best first ∧ G.Adj other last := by
  classical
  obtain ⟨first,onA,firstLink⟩ := touches best chosen
  obtain ⟨new,within,last,onA',different,lastLink⟩ := spread first onA
  by_cases distinct : new ≠ best
  · exact ⟨new,within,distinct,first,onA,last,onA',different.symm,firstLink,lastLink⟩
  have equal : new = best := not_ne_iff.mp distinct
  subst new
  have more : 0 < (S.erase best).card := by rw [card_erase_of_mem chosen]; omega
  obtain ⟨s,smem⟩ := card_pos.mp more
  obtain ⟨unlike,stock⟩ := mem_erase.mp smem
  obtain ⟨a,onA'',link⟩ := touches s stock
  by_cases use : first ≠ a
  · exact ⟨s,stock,unlike,first,onA,a,onA'',use,firstLink,link⟩
  have same : first = a := not_ne_iff.mp use
  subst a
  exact ⟨s,stock,unlike,last,onA',first,onA,different,lastLink,link⟩

#print axioms distinct_ends

end Erdos556External.C68CutContacts
