module
import all Erdos556External.TwoExtraCutCycle
import all Erdos556External.GreenNucleusBridge

/-! Private #556, Christian Hissibini.
The P,Q-red source branch: retain two prescribed contacts when shrinking Q,
recruit two low-defect witnesses, forbid their green contacts to P using
three distinct reserved slots, and close the red cycle. WIP.
-/
namespace Erdos556External.RedNucleusBridge
open RamseyC9 CompleteCutPaths
set_option autoImplicit false

private theorem retain_two_contacts {m : Nat} (three : 3≤m) (a b : Fin m) (different : a≠b) :
    ∃ labels : Fin (m-1) → Fin m,Function.Injective labels ∧
      labels ⟨0,by omega⟩=a ∧ labels ⟨m-2,by omega⟩=b := by
  let complete : Graph m := ⟨(· ≠ ·),Ne.symm,fun _ h => h rfl⟩
  obtain ⟨path,_⟩ := complete.clique_paths (length:=m-2) id
    (fun _ _ equal => equal) (fun _ _ different => different)
    a b different (by omega) (by omega)
  let labels := fun i : Fin (m-1) => path.vertex ⟨i.val,by have := i.isLt;omega⟩
  refine ⟨labels,?_,path.first,path.last⟩
  intro i j equal
  have values := congrArg (fun k : Fin (m-2+1) => k.val) (path.injective equal)
  exact Fin.ext values

theorem cycle_from_same_colour_nuclei_and_three_witnesses {N m : Nat} (six : 6≤m)
    (colour : Erdos556.EdgeColouring N) (symmetric : ∀ x y,colour x y=colour y x)
    (red green : Fin 3)
    (P : Fin (m-1) → Fin N) (Q R : Fin m → Fin N) (W : Fin 3 → Fin N)
    (pDistinct : Function.Injective P) (qDistinct : Function.Injective Q)
    (rDistinct : Function.Injective R) (wDistinct : Function.Injective W)
    (pQ : ∀ i j,P i≠Q j) (pR : ∀ i j,P i≠R j) (qR : ∀ i j,Q i≠R j)
    (pClique : ∀ i j,i≠j → colour (P i) (P j)=red)
    (qClique : ∀ i j,i≠j → colour (Q i) (Q j)=red)
    (rClique : ∀ i j,i≠j → colour (R i) (R j)=red)
    (cut : ∀ i j,colour (P i) (Q j)=green)
    (outside : ∀ i,(∀ j,P j≠W i) ∧ (∀ j,Q j≠W i) ∧ (∀ j,R j≠W i))
    (rComplete : ∀ i j,colour (W i) (R j)=red)
    (palette : ∀ i u,InCut P Q u → colour (W i) u=red ∨ colour (W i) u=green) :
    Erdos556.MonochromaticCycle (2*m+1) colour := by
  classical
  apply Classical.byContradiction
  intro cycleFree
  let edge := fun i : Fin 3 => fun j : Fin m => colour (W i) (Q j)=red
  have incident : ∀ i j k l,edge i j → edge k l → i=k ∨ j=l := by
    intro i j k l first last
    by_cases sameW : i=k
    · exact Or.inl sameW
    by_cases sameEnd : j=l
    · exact Or.inr sameEnd
    obtain ⟨labels,labelDistinct,firstLabel,lastLabel⟩ := retain_two_contacts (by omega) j l sameEnd
    let subQ := Q ∘ labels
    let p₀ : Fin (m-1) := ⟨0,by omega⟩
    let p₁ : Fin (m-1) := ⟨m-2,by omega⟩
    let r₀ : Fin m := ⟨0,by omega⟩
    let r₁ : Fin m := ⟨1,by omega⟩
    have firstContact : colour (W i) (subQ p₀)=red := by
      change colour (W i) (Q (labels p₀))=red
      rw [firstLabel]
      exact first
    have lastContact : colour (W k) (subQ p₁)=red := by
      change colour (W k) (Q (labels p₁))=red
      rw [lastLabel]
      exact last
    have cycle := NucleusWitnessCycle.cycle_from_real_cliques_and_two_witnesses
      (by omega) colour symmetric red subQ R (qDistinct.comp labelDistinct) rDistinct
      (fun h t => qR (labels h) t)
      (fun h t different => qClique (labels h) (labels t) (fun equal => different (labelDistinct equal)))
      rClique (W i) (W k) (fun equal => sameW (wDistinct equal))
      (fun h => ⟨(outside i).2.1 (labels h),(outside k).2.1 (labels h)⟩)
      (fun h => ⟨(outside i).2.2 h,(outside k).2.2 h⟩)
      p₀ p₁ r₀ r₁
      (by intro equal;have values := congrArg Fin.val equal;change 0=m-2 at values;omega)
      (by intro equal;have values := congrArg Fin.val equal;change 0=1 at values;omega)
      firstContact lastContact (rComplete i r₀) (rComplete k r₁)
    exact False.elim (cycleFree cycle)
  have close (a b : Fin 3) (different : a≠b)
      (fewRed : ∀ i,i=a ∨ i=b → ∀ j k,edge i j → edge i k → j=k) :
      Erdos556.MonochromaticCycle (2*m+1) colour := by
    have fewGreen (i : Fin 3) (which : i=a ∨ i=b) :
        ∀ j k,colour (W i) (Q j)≠green → colour (W i) (Q k)≠green → j=k := by
      intro j k badJ badK
      exact fewRed i which j k
        ((palette i (Q j) (Or.inr ⟨j,rfl⟩)).resolve_right badJ)
        ((palette i (Q k) (Or.inr ⟨k,rfl⟩)).resolve_right badK)
    have allPFirst (p) : colour (W a) (P p)=red := by
      rcases palette a (P p) (Or.inl ⟨p,rfl⟩) with redEdge | greenEdge
      · exact redEdge
      · exact False.elim (cycleFree (TwoExtraCutCycle.cycle_from_two_almost_complete_extra_vertices
          six colour symmetric green P Q pDistinct qDistinct pQ cut
          (W a) (W b) (fun equal => different (wDistinct equal))
          (fun h => ⟨(outside a).1 h,(outside b).1 h⟩)
          (fun h => ⟨(outside a).2.1 h,(outside b).2.1 h⟩)
          (fewGreen a (Or.inl rfl)) (fewGreen b (Or.inr rfl)) p greenEdge))
    have allPSecond (p) : colour (W b) (P p)=red := by
      rcases palette b (P p) (Or.inl ⟨p,rfl⟩) with redEdge | greenEdge
      · exact redEdge
      · exact False.elim (cycleFree (TwoExtraCutCycle.cycle_from_two_almost_complete_extra_vertices
          six colour symmetric green P Q pDistinct qDistinct pQ cut
          (W b) (W a) (fun equal => different (wDistinct equal.symm))
          (fun h => ⟨(outside b).1 h,(outside a).1 h⟩)
          (fun h => ⟨(outside b).2.1 h,(outside a).2.1 h⟩)
          (fewGreen b (Or.inr rfl)) (fewGreen a (Or.inl rfl)) p greenEdge))
    let p₀ : Fin (m-1) := ⟨0,by omega⟩
    let p₁ : Fin (m-1) := ⟨1,by omega⟩
    let r₀ : Fin m := ⟨0,by omega⟩
    let r₁ : Fin m := ⟨1,by omega⟩
    exact NucleusWitnessCycle.cycle_from_real_cliques_and_two_witnesses
      (by omega) colour symmetric red P R pDistinct rDistinct pR pClique rClique
      (W a) (W b) (fun equal => different (wDistinct equal))
      (fun h => ⟨(outside a).1 h,(outside b).1 h⟩)
      (fun h => ⟨(outside a).2.2 h,(outside b).2.2 h⟩)
      p₀ p₁ r₀ r₁
      (by intro equal;have values := congrArg Fin.val equal;change 0=1 at values;omega)
      (by intro equal;have values := congrArg Fin.val equal;change 0=1 at values;omega)
      (allPFirst p₀) (allPSecond p₁) (rComplete a r₀) (rComplete b r₁)
  rcases star_of_incident (edge:=edge) (0 : Fin 3) incident with ⟨center,star⟩ | ⟨center,star⟩
  · obtain ⟨pick,distinct,fresh⟩ := choose_indices (s:=2) [center] (by simp)
    apply cycleFree
    apply close (pick 0) (pick 1) (by
      intro equal
      have values := congrArg Fin.val (distinct equal)
      change 0=1 at values
      omega)
    intro i which j _ first _
    have notCenter : i≠center := by
      rcases which with atFirst | atSecond
      · subst i;simpa using fresh 0
      · subst i;simpa using fresh 1
    exact False.elim (notCenter (star i j first))
  · apply cycleFree
    apply close 0 1 (by decide)
    intro i _ j k first last
    exact (star i j first).trans (star i k last).symm

#check cycle_from_same_colour_nuclei_and_three_witnesses
#print axioms cycle_from_same_colour_nuclei_and_three_witnesses
end Erdos556External.RedNucleusBridge
