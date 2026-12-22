module
import all C68MinimumSeparator

/-! Private Erdős #556 collaboration under Christian Hissibini.
Any actual cut yields a cut with minimal separator cardinality,
still smaller than a connectivity threshold that the original cut fails. -/
namespace Erdos556External.C68SelectMinimum

open RamseyC9 Finset C68MinimumSeparator
set_option autoImplicit false

theorem choose {n : Nat} (G : Graph n) (whole : Finset (Fin n))
    (A S B : Finset (Fin n)) (original : Cut G whole A S B) :
    ∃ left sep right, Cut G whole left sep right ∧ Minimal G whole sep ∧ sep.card ≤ S.card := by
  classical
  let cuts (k : Nat) := ∃ a s b, Cut G whole a s b ∧ s.card=k
  have existsCut : ∃ k, cuts k := ⟨S.card,A,S,B,original,rfl⟩
  obtain ⟨a,s,b,cut,size⟩ := Nat.find_spec existsCut
  refine ⟨a,s,b,cut,?_,?_⟩
  · intro a' s' b' smaller
    by_contra! h
    exact Nat.find_min existsCut (size ▸ h) ⟨a',s',b',smaller,rfl⟩
  · rw [size]
    exact Nat.find_min' existsCut ⟨A,S,B,original,rfl⟩

#print axioms choose

end Erdos556External.C68SelectMinimum
