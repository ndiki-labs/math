module
import all C13BalancedPreparation
import all Erdos556External.CliqueKernelClosure

/-! Christian Hissibini, private. Exclude the balanced 10+10 stable
kernel of C13 using the existing actual two-clique consumer. -/
namespace Erdos556External.C13BalancedKernel

open Erdos556 CliqueKernelClosure
set_option autoImplicit false

theorem cycle_of_complete_cut {N : Nat} (many : 49≤N)
    (colour : EdgeColouring N) (symmetric : ∀ x y,colour x y=colour y x)
    (red green blue : Fin 3) (rg : red≠green) (rb : red≠blue) (gb : green≠blue)
    (A B : List (Fin N)) (aND : A.Nodup) (bND : B.Nodup)
    (apart : ∀ x∈A,∀ y∈B,x≠y)
    (aSize : 10≤A.length ∧ A.length≤12) (bSize : 10≤B.length ∧ B.length≤12)
    (aClique : ∀ x∈A,∀ y∈A,x≠y → colour x y=blue)
    (bClique : ∀ x∈B,∀ y∈B,x≠y → colour x y=blue)
    (cut : ∀ x∈A,∀ y∈B,colour x y=green) : MonochromaticCycle 13 colour := by
  classical
  apply Classical.byContradiction
  intro cycleFree
  have palette : ∀ c : Fin 3,c=red ∨ c=green ∨ c=blue := fun c => colour_palette red green blue c rg rb gb
  obtain ⟨P⟩ := C13BalancedPreparation.recruit (m:=6) (by decide) many colour symmetric red green blue rg rb gb A B aND bND apart
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) aClique bClique cut cycleFree
  rcases P.large with largeX|largeY
  · obtain ⟨W⟩ := CliqueKernelWeakClass.recruit (by omega) colour symmetric red green blue palette A B aND bND
      (by omega) (by omega) apart cut cycleFree P largeX
    exact contradiction_from_prepared (by omega) colour symmetric red green blue gb palette A B P W largeX cycleFree
  · let Q := P.swap
    have reverseApart : ∀ b∈B,∀ a∈A,b≠a := fun b hb a ha => (apart a ha b hb).symm
    have reverseCut : ∀ b∈B,∀ a∈A,colour b a=green := fun b hb a ha => (symmetric b a).trans (cut a ha b hb)
    obtain ⟨W⟩ := CliqueKernelWeakClass.recruit (by omega) colour symmetric red green blue palette B A bND aND
      (by omega) (by omega) reverseApart reverseCut cycleFree Q largeY
    exact contradiction_from_prepared (by omega) colour symmetric red green blue gb palette B A Q W largeY cycleFree

theorem cycle_of_balanced_cliques {N : Nat} (many : 49≤N)
    (colour : EdgeColouring N) (symmetric : ∀ x y,colour x y=colour y x)
    (red green blue : Fin 3) (rg : red≠green) (rb : red≠blue) (gb : green≠blue)
    (A B : List (Fin N)) (aND : A.Nodup) (bND : B.Nodup)
    (apart : ∀ x∈A,∀ y∈B,x≠y)
    (aSize : A.length=10) (bSize : B.length=10)
    (aClique : ∀ x∈A,∀ y∈A,x≠y → colour x y=blue)
    (bClique : ∀ x∈B,∀ y∈B,x≠y → colour x y=blue)
    (cut : ∀ x∈A,∀ y∈B,colour x y=green) : MonochromaticCycle 13 colour := by
  exact cycle_of_complete_cut many colour symmetric red green blue rg rb gb A B aND bND apart
    (by omega) (by omega) aClique bClique cut

#print axioms cycle_of_complete_cut
#check @cycle_of_balanced_cliques
#print axioms cycle_of_balanced_cliques
end Erdos556External.C13BalancedKernel
