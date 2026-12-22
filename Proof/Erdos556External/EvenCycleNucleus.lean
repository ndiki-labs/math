module
import all Erdos556External.EvenCycleParity
import all Erdos556.Statement

/-! Private #556, Christian Hissibini.
Required actual-colouring nucleus consumer of Nikiforov--Schelp Lemma14.
An actual even cycle is SUPPLIED; no Ramsey existence of that cycle is
asserted. Its same vertices recruit disjoint cliques of sizes m,m+1 in
the other colour and a complete cut in the cycle colour.
-/
namespace Erdos556External.EvenCycleNucleus
open RamseyC9 ExteriorBlockReduction
set_option autoImplicit false

private theorem graph_kernel_specialised (N m : Nat) (two : 2 ≤ m) :
    ∀ (G H : Graph N) (cycle : Fin (2*m+2) → Fin N),Function.Injective cycle →
    (∀ i,G.Adj (cycle i) (cycle (cycleStep i 1))) →
    (∀ i j,i ≠ j → G.Adj (cycle i) (cycle j) ∨ H.Adj (cycle i) (cycle j)) →
    (¬ ContainsExact G (2*m+1)) → (¬ ContainsExact H (2*m+1)) →
    ∃ (left : Fin m → Fin N) (right : Fin (m+1) → Fin N),
      Function.Injective left ∧ Function.Injective right ∧
      (∀ i,∃ j,left i=cycle j) ∧ (∀ i,∃ j,right i=cycle j) ∧
      (∀ i j,left i ≠ right j) ∧
      (∀ i j,i ≠ j → H.Adj (left i) (left j)) ∧
      (∀ i j,i ≠ j → H.Adj (right i) (right j)) ∧
      (∀ i j,G.Adj (left i) (right j)) := by
  have generic := @EvenCycleParity.two_clique_kernel_of_even_cycle N (m+1) (by omega)
  rw [show 2*(m+1)=2*m+2 by omega,
    show 2*m+2-1=2*m+1 by omega,
    show (m+1)-1=m by omega] at generic
  exact generic

theorem nucleus_from_real_even_cycle {N m : Nat} (two : 2 ≤ m)
    (colour : Erdos556.EdgeColouring N) (symmetric : ∀ x y,colour x y=colour y x)
    (c d : Fin 3) (cycle : Fin (2*m+2) → Fin N) (injective : Function.Injective cycle)
    (rim : ∀ i,colour (cycle i) (cycle (Erdos556.next i))=c)
    (palette : ∀ i j,i ≠ j → colour (cycle i) (cycle j)=c ∨ colour (cycle i) (cycle j)=d)
    (cycleFree : ¬ Erdos556.MonochromaticCycle (2*m+1) colour) :
    ∃ (left : Fin m → Fin N) (right : Fin (m+1) → Fin N),
      Function.Injective left ∧ Function.Injective right ∧
      (∀ i,∃ j,left i=cycle j) ∧ (∀ i,∃ j,right i=cycle j) ∧
      (∀ i j,left i ≠ right j) ∧
      (∀ i j,i ≠ j → colour (left i) (left j)=d) ∧
      (∀ i j,i ≠ j → colour (right i) (right j)=d) ∧
      (∀ i j,colour (left i) (right j)=c) := by
  let G := colourGraph colour symmetric c
  let H := colourGraph colour symmetric d
  have actualRim : ∀ i,G.Adj (cycle i) (cycle (cycleStep i 1)) := by
    intro i
    exact ⟨fun same => Erdos556.next_ne (by omega) i (injective same),rim i⟩
  have covers : ∀ i j,i ≠ j → G.Adj (cycle i) (cycle j) ∨ H.Adj (cycle i) (cycle j) := by
    intro i j different
    have distinct : cycle i ≠ cycle j := fun same => different (injective same)
    rcases palette i j different with first | second
    · exact Or.inl ⟨distinct,first⟩
    · exact Or.inr ⟨distinct,second⟩
  have avoid (e : Fin 3) : ¬ ContainsExact (colourGraph colour symmetric e) (2*m+1) := by
    rintro ⟨vertices,distinct,edges⟩
    exact cycleFree ⟨vertices,distinct,e,fun i => (edges i).2⟩
  obtain ⟨left,right,leftDistinct,rightDistinct,inLeft,inRight,apart,leftClique,rightClique,cut⟩ :=
    graph_kernel_specialised N m two G H cycle injective actualRim covers (avoid c) (avoid d)
  exact ⟨left,right,leftDistinct,rightDistinct,inLeft,inRight,apart,
    fun i j different => (leftClique i j different).2,
    fun i j different => (rightClique i j different).2,fun i j => (cut i j).2⟩

#check nucleus_from_real_even_cycle
#print axioms nucleus_from_real_even_cycle
end Erdos556External.EvenCycleNucleus

