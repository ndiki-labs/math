module
import all Erdos556External.OppositeNucleiBridge

/-! Private #556, Christian Hissibini.
Entire P,Q-green branch of r85 IMPAIRS-NOYAUX-7M-4 after actual
two nuclei and five clean witnesses are supplied. Select three
witnesses complete to one U-clique, recruit low-defect contacts
through the forbidden cross returns, then build the exact odd cycle.
Recruitment of the nuclei/five clean witnesses and the P,Q-red
branch are not asserted. WIP pending independent replay/admission.
-/
namespace Erdos556External.GreenNucleusBridge
open RamseyC9 CompleteCutPaths
set_option autoImplicit false

theorem cycle_from_two_opposite_nuclei_and_five_witnesses {N m : Nat} (six : 6≤m)
    (colour : Erdos556.EdgeColouring N) (symmetric : ∀ x y,colour x y=colour y x)
    (red green : Fin 3)
    (A B Q : Fin m → Fin N) (P : Fin (m-1) → Fin N) (W : Fin 5 → Fin N)
    (aDistinct : Function.Injective A) (bDistinct : Function.Injective B)
    (pDistinct : Function.Injective P) (qDistinct : Function.Injective Q)
    (wDistinct : Function.Injective W)
    (aB : ∀ i j,A i≠B j) (pQ : ∀ i j,P i≠Q j)
    (pA : ∀ i j,P i≠A j) (qA : ∀ i j,Q i≠A j)
    (pB : ∀ i j,P i≠B j) (qB : ∀ i j,Q i≠B j)
    (aClique : ∀ i j,i≠j → colour (A i) (A j)=red)
    (bClique : ∀ i j,i≠j → colour (B i) (B j)=red)
    (pClique : ∀ i j,i≠j → colour (P i) (P j)=green)
    (qClique : ∀ i j,i≠j → colour (Q i) (Q j)=green)
    (aBCut : ∀ i j,colour (A i) (B j)=green)
    (pQCut : ∀ i j,colour (P i) (Q j)=red)
    (outside : ∀ i,(∀ j,A j≠W i) ∧ (∀ j,B j≠W i) ∧
      (∀ j,P j≠W i) ∧ (∀ j,Q j≠W i))
    (palette : ∀ i u,InCut A B u ∨ InCut P Q u →
      colour (W i) u=red ∨ colour (W i) u=green) :
    Erdos556.MonochromaticCycle (2*m+1) colour := by
  classical
  apply Classical.byContradiction
  intro cycleFree
  obtain ⟨chosen,chosenDistinct,complete⟩ := three_complete_witnesses_from_five
    (by omega) colour symmetric red green A B W aDistinct bDistinct aB aBCut
    (fun i => ⟨(outside i).1,(outside i).2.1⟩)
    (fun i u inside => palette i u (Or.inl inside)) cycleFree
  let witnesses := W ∘ chosen
  have witnessDistinct : Function.Injective witnesses := wDistinct.comp chosenDistinct
  rcases complete with allA | allB
  · exact cycleFree (OppositeNucleiBridge.cycle_from_opposite_nuclei_and_three_witnesses
      six colour symmetric red green P Q A witnesses pDistinct qDistinct aDistinct witnessDistinct
      pQ pA qA pClique qClique aClique pQCut
      (fun i => ⟨(outside (chosen i)).2.2.1,(outside (chosen i)).2.2.2,(outside (chosen i)).1⟩)
      allA (fun i u inside => palette (chosen i) u (Or.inr inside)))
  · exact cycleFree (OppositeNucleiBridge.cycle_from_opposite_nuclei_and_three_witnesses
      six colour symmetric red green P Q B witnesses pDistinct qDistinct bDistinct witnessDistinct
      pQ pB qB pClique qClique bClique pQCut
      (fun i => ⟨(outside (chosen i)).2.2.1,(outside (chosen i)).2.2.2,(outside (chosen i)).2.1⟩)
      allB (fun i u inside => palette (chosen i) u (Or.inr inside)))

#check cycle_from_two_opposite_nuclei_and_five_witnesses
#print axioms cycle_from_two_opposite_nuclei_and_five_witnesses
end Erdos556External.GreenNucleusBridge
