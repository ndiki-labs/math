module
import all Erdos556External.SelectedDegreeBudget

/-! Private Erdős #556 collaboration under Christian Hissibini.
Moving a separator vertex with no contact to the opposite shore
or deleting the unique contacted shore vertex would give a smaller cut. -/
namespace Erdos556External.C68MinimumSeparator

open RamseyC9 Finset
open scoped Classical
set_option autoImplicit false

def Cut {n : Nat} (G : Graph n) (whole left sep right : Finset (Fin n)) : Prop :=
  Disjoint left sep ∧ Disjoint left right ∧ Disjoint sep right ∧
    left ∪ sep ∪ right = whole ∧ left.Nonempty ∧ right.Nonempty ∧
    ∀ x∈left, ∀ y∈right, ¬G.Adj x y

def Minimal {n : Nat} (G : Graph n) (whole sep : Finset (Fin n)) : Prop :=
  ∀ left' sep' right', Cut G whole left' sep' right' → sep.card ≤ sep'.card

theorem contacts_left {n : Nat} (G : Graph n) (whole A S B : Finset (Fin n))
    (cut : Cut G whole A S B) (small : Minimal G whole S) :
    ∀ s∈S,∃ a∈A,G.Adj s a := by
  classical
  obtain ⟨sepA,sepB,sepBoth,cover,onA,onB,avoid⟩ := cut
  intro s hs
  by_contra! none
  have a_not_s : s∉A := fun ha => disjoint_left.mp sepA ha hs
  have cut' : Cut G whole A (S.erase s) (insert s B) := by
    refine ⟨disjoint_left.mpr ?_,disjoint_left.mpr ?_,disjoint_left.mpr ?_,?_,onA,?_,?_⟩
    · intro v h1 h2
      exact disjoint_left.mp sepA h1 (mem_erase.mp h2).2
    · intro v h1 h2
      rcases mem_insert.mp h2 with same | old
      · exact a_not_s (same ▸ h1)
      · exact disjoint_left.mp sepB h1 old
    · intro v h1 h2
      rcases mem_erase.mp h1 with ⟨neq,inside⟩
      rcases mem_insert.mp h2 with same | old
      · exact neq same
      · exact disjoint_left.mp sepBoth inside old
    · rw [←cover]
      ext v
      by_cases eq : v=s
      · subst v
        simp [hs]
      · simp [eq,or_assoc,or_left_comm,or_comm]
    · exact ⟨s,mem_insert_self _ _⟩
    · intro a ha b hb adjacent
      rcases mem_insert.mp hb with rfl | old
      · exact none a ha (G.symmetric adjacent)
      · exact avoid a ha b old adjacent
  have less := small A (S.erase s) (insert s B) cut'
  have positive := card_pos.mpr ⟨s,hs⟩
  rw [card_erase_of_mem hs] at less
  omega

theorem contacts_right {n : Nat} (G : Graph n) (whole A S B : Finset (Fin n))
    (cut : Cut G whole A S B) (small : Minimal G whole S) :
    ∀ s∈S,∃ b∈B,G.Adj s b := by
  obtain ⟨sepA,sepB,sepBoth,cover,onA,onB,avoid⟩ := cut
  have flipped : Cut G whole B S A :=
    ⟨sepBoth.symm,sepB.symm,sepA.symm,
      by simpa only [union_assoc,union_left_comm,union_comm] using cover,
      onB,onA,fun b hb a ha adjacent => avoid a ha b hb (G.symmetric adjacent)⟩
  exact contacts_left G whole B S A flipped small

theorem spread_left {n : Nat} (G : Graph n) (whole A S B : Finset (Fin n))
    (cut : Cut G whole A S B) (small : Minimal G whole S)
    (manyA : 2 ≤ A.card) (manyS : 2 ≤ S.card) :
    ∀ a∈A, ∃ s∈S, ∃ b∈A, b≠a ∧ G.Adj s b := by
  classical
  obtain ⟨sepA,sepB,_,cover,_,onB,avoid⟩ := cut
  intro a ha
  by_contra! none
  have fresh : (A.erase a).Nonempty := by
    apply card_pos.mp
    rw [card_erase_of_mem ha]
    omega
  have cut' : Cut G whole (A.erase a) {a} (S ∪ B) := by
    refine ⟨disjoint_left.mpr ?_,disjoint_left.mpr ?_,disjoint_left.mpr ?_,?_,fresh,?_,?_⟩
    · intro b hb single
      exact (mem_erase.mp hb).1 (mem_singleton.mp single)
    · intro b hb chosen
      rcases mem_union.mp chosen with between | right
      · exact disjoint_left.mp sepA (mem_erase.mp hb).2 between
      · exact disjoint_left.mp sepB (mem_erase.mp hb).2 right
    · intro b hb chosen
      have hA : b∈A := (mem_singleton.mp hb).symm ▸ ha
      rcases mem_union.mp chosen with between | right
      · exact disjoint_left.mp sepA hA between
      · exact disjoint_left.mp sepB hA right
    · rw [←cover]
      ext v
      by_cases eq : v=a
      · subst v
        simp [ha]
      · simp [eq,or_assoc,or_left_comm,or_comm]
    · obtain ⟨b,hb⟩ := onB
      exact ⟨b,mem_union_right _ hb⟩
    · intro b hb s hs near
      obtain ⟨neq,onA⟩ := mem_erase.mp hb
      rcases mem_union.mp hs with between | right
      · exact none s between b onA neq (G.symmetric near)
      · exact avoid b onA s right near
  have less := small (A.erase a) {a} (S∪B) cut'
  rw [card_singleton] at less
  omega

#print axioms contacts_left
#print axioms contacts_right
#print axioms spread_left

end Erdos556External.C68MinimumSeparator
