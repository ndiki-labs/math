module
import all Erdos556External.RedNucleusBridge

/-! Private #556, Christian Hissibini.
Both colour arrangements of the source nucleus bridge. Actual
two nuclei and five clean exterior witnesses remain explicit;
all witness selection, contact recruitment, reservations and
simple-cycle constructions are proved. WIP pending fresh replay.
-/
namespace Erdos556External.NucleiBridge
open RamseyC9 CompleteCutPaths
set_option autoImplicit false

theorem cycle_from_actual_nuclei_and_five_witnesses {N m : Nat} (six : 6≤m)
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
    (aBCut : ∀ i j,colour (A i) (B j)=green)
    (secondNucleus :
      ((∀ i j,i≠j → colour (P i) (P j)=red) ∧
       (∀ i j,i≠j → colour (Q i) (Q j)=red) ∧
       (∀ i j,colour (P i) (Q j)=green)) ∨
      ((∀ i j,i≠j → colour (P i) (P j)=green) ∧
       (∀ i j,i≠j → colour (Q i) (Q j)=green) ∧
       (∀ i j,colour (P i) (Q j)=red)))
    (outside : ∀ i,(∀ j,A j≠W i) ∧ (∀ j,B j≠W i) ∧
      (∀ j,P j≠W i) ∧ (∀ j,Q j≠W i))
    (palette : ∀ i u,InCut A B u ∨ InCut P Q u →
      colour (W i) u=red ∨ colour (W i) u=green) :
    Erdos556.MonochromaticCycle (2*m+1) colour := by
  rcases secondNucleus with ⟨pClique,qClique,cut⟩ | ⟨pClique,qClique,cut⟩
  · classical
    apply Classical.byContradiction
    intro cycleFree
    obtain ⟨chosen,chosenDistinct,complete⟩ := three_complete_witnesses_from_five
      (by omega) colour symmetric red green A B W aDistinct bDistinct aB aBCut
      (fun i => ⟨(outside i).1,(outside i).2.1⟩)
      (fun i u inside => palette i u (Or.inl inside)) cycleFree
    let witnesses := W ∘ chosen
    have witnessDistinct : Function.Injective witnesses := wDistinct.comp chosenDistinct
    rcases complete with allA | allB
    · exact cycleFree (RedNucleusBridge.cycle_from_same_colour_nuclei_and_three_witnesses
        six colour symmetric red green P Q A witnesses pDistinct qDistinct aDistinct witnessDistinct
        pQ pA qA pClique qClique aClique cut
        (fun i => ⟨(outside (chosen i)).2.2.1,(outside (chosen i)).2.2.2,(outside (chosen i)).1⟩)
        allA (fun i u inside => palette (chosen i) u (Or.inr inside)))
    · exact cycleFree (RedNucleusBridge.cycle_from_same_colour_nuclei_and_three_witnesses
        six colour symmetric red green P Q B witnesses pDistinct qDistinct bDistinct witnessDistinct
        pQ pB qB pClique qClique bClique cut
        (fun i => ⟨(outside (chosen i)).2.2.1,(outside (chosen i)).2.2.2,(outside (chosen i)).2.1⟩)
        allB (fun i u inside => palette (chosen i) u (Or.inr inside)))
  · exact GreenNucleusBridge.cycle_from_two_opposite_nuclei_and_five_witnesses six
      colour symmetric red green A B Q P W aDistinct bDistinct pDistinct qDistinct wDistinct
      aB pQ pA qA pB qB aClique bClique pClique qClique aBCut cut outside palette

#check cycle_from_actual_nuclei_and_five_witnesses
#print axioms cycle_from_actual_nuclei_and_five_witnesses
end Erdos556External.NucleiBridge
