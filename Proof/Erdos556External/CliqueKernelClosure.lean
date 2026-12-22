module
import all Erdos556External.CliqueKernelTwoWeak
import all Erdos556External.CliqueKernelSingleton
import all Erdos556External.CliqueKernelSymmetry
import all Erdos556External.OddTwoColourStability

/-! Private #556, Christian Hissibini. CANDIDATE until replay/admission.
Large-order variant of r85 C11-STABLES: combine the real recruited
forests, partition, red paths and the two W branches. Conclude an exact
odd cycle from two actual blue cliques and their complete green cut.
This is not the master theorem or the hereditary initial departure.
-/
namespace Erdos556External.CliqueKernelClosure
open Erdos556 CliqueKernelPreparation CliqueKernelWeakClass
set_option autoImplicit false

theorem colour_palette (red green blue a : Fin 3)
    (rg : red≠green) (rb : red≠blue) (gb : green≠blue) : a=red ∨ a=green ∨ a=blue := by
  apply Classical.byContradiction
  intro absent
  have ar : a.val≠red.val := fun eq => absent (Or.inl (Fin.ext eq))
  have ag : a.val≠green.val := fun eq => absent (Or.inr (Or.inl (Fin.ext eq)))
  have ab : a.val≠blue.val := fun eq => absent (Or.inr (Or.inr (Fin.ext eq)))
  have rg' : red.val≠green.val := fun eq => rg (Fin.ext eq)
  have rb' : red.val≠blue.val := fun eq => rb (Fin.ext eq)
  have gb' : green.val≠blue.val := fun eq => gb (Fin.ext eq)
  have ra := red.isLt
  have ga := green.isLt
  have ba := blue.isLt
  have aa := a.isLt
  omega

theorem contradiction_from_prepared {N m : Nat} (six : 6≤m) (colour : EdgeColouring N)
    (symmetric : ∀ x y,colour x y=colour y x) (red green blue : Fin 3) (gb : green≠blue)
    (palette : ∀ c : Fin 3,c=red ∨ c=green ∨ c=blue)
    (A B : List (Fin N)) (P : Prepared (m:=m) colour red green blue A B) (W : Weak P)
    (large : 2*m+1≤P.X.length) (cycleFree : ¬MonochromaticCycle (2*m+1) colour) : False := by
  have redFree : (∀ x∈P.X,∀ y∈P.Y,colour x y≠red) ∧
      (∀ u∈P.Y,∀ v∈P.Y,u≠v → colour u v≠red) := by
    by_cases twoWeak : 2≤W.W.length
    · exact ⟨CliqueKernelTwoWeak.no_red_across (by omega) colour symmetric red green blue A B P W large twoWeak cycleFree,
        CliqueKernelTwoWeak.no_red_inside_y (by omega) colour symmetric red green blue A B P W large twoWeak cycleFree⟩
    · have small : W.W.length≤1 := by omega
      obtain ⟨w,hw,_⟩ := ThreeTransitions.chooseFresh W.W [] W.distinct (by have positive := W.positive;simp;omega)
      constructor
      · intro x hx y hy edge
        by_cases same : x=w
        · subst x
          exact CliqueKernelSingleton.no_red_weak_to_y (by omega) colour symmetric red green blue A B P W small cycleFree w hw y hy edge
        · exact cycleFree (CliqueKernelTwoWeak.cross_edge_cycle (by omega) colour symmetric red green blue A B P W large
            x y w hx hy hw (Ne.symm same) edge)
      · exact CliqueKernelSingleton.no_red_inside_y (by omega) colour symmetric red green blue A B P W small cycleFree
  have hostPalette : ∀ x∈P.X++P.Y,∀ y∈P.X++P.Y,x≠y → colour x y=green ∨ colour x y=blue := by
    intro x hx y hy different
    have absent : colour x y≠red := by
      rcases List.mem_append.mp hx with xX|xY
      · rcases List.mem_append.mp hy with yX|yY
        · exact W.redFreeX x xX y yX different
        · exact redFree.1 x xX y yY
      · rcases List.mem_append.mp hy with yX|yY
        · intro edge
          exact redFree.1 y yX x xY ((symmetric y x).trans edge)
        · exact redFree.2 x xY y yY different
    exact (palette (colour x y)).resolve_left absent
  apply cycleFree
  exact OddTwoColourStability.cycle_on_two_coloured_list six colour symmetric green blue gb
    (P.X++P.Y) P.partitionND
      (by simpa only [List.length_append,P.order] using Nat.le_refl (4*m+1)) hostPalette

/-- No intermediate forest, partition, degree, independent class, matching
or no-cycle premise is supplied to this actual graph consumer. -/
theorem cycle_of_actual_two_cliques {N m : Nat} (ten : 10≤m) (many : 8*m+1≤N)
    (colour : EdgeColouring N) (symmetric : ∀ x y,colour x y=colour y x)
    (red green blue : Fin 3) (rg : red≠green) (rb : red≠blue) (gb : green≠blue)
    (A B : List (Fin N)) (aND : A.Nodup) (bND : B.Nodup)
    (apart : ∀ x∈A,∀ y∈B,x≠y)
    (aLower : 2*m-4≤A.length) (aUpper : A.length≤2*m)
    (bLower : 2*m-4≤B.length) (bUpper : B.length≤2*m)
    (aClique : ∀ x∈A,∀ y∈A,x≠y → colour x y=blue)
    (bClique : ∀ x∈B,∀ y∈B,x≠y → colour x y=blue)
    (cut : ∀ x∈A,∀ y∈B,colour x y=green) : MonochromaticCycle (2*m+1) colour := by
  classical
  apply Classical.byContradiction
  intro cycleFree
  have palette : ∀ c : Fin 3,c=red ∨ c=green ∨ c=blue := fun c => colour_palette red green blue c rg rb gb
  obtain ⟨P⟩ := CliqueKernelPreparation.recruit ten many colour symmetric red green blue rg rb gb A B aND bND apart
    aLower aUpper bLower bUpper aClique bClique cut cycleFree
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

#print axioms Erdos556External.CliqueKernelClosure.cycle_of_actual_two_cliques
end Erdos556External.CliqueKernelClosure
