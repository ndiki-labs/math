module
import all Erdos556External.ConsecutiveCycleRequirement
import all Erdos556External.BoolDomainTransport
import all Erdos556External.EvenCycleNucleus
import all Erdos556External.NucleiBridge

/-! Private #556, Christian Hissibini.
r85 IMPAIRS-NOYAUX-7M-4, 'Deux noyaux de tailles différentes'.
Only the particular consecutive-cycle Ramsey bound is SUPPLIED.
The actual even cycle, nucleus vertices, supports and exclusions are built.
WIP: no admission or unconditional Ramsey/master claim.
-/
namespace Erdos556External.NucleusRecruitment
open Erdos556 ConsecutiveCycleRequirement RamseyC9 CompleteCutPaths
set_option autoImplicit false

private theorem actual_even_cycle {N m : Nat} (two : 2≤m) (upper : Upper m)
    (xs : List (Fin N)) (distinct : xs.Nodup) (size : 3*m+1≤xs.length)
    (colour : Erdos556.EdgeColouring N) (symmetric : ∀ x y,colour x y=colour y x)
    (c d : Fin 3)
    (palette : ∀ x∈xs,∀ y∈xs,x≠y → colour x y=c ∨ colour x y=d)
    (cycleFree : ¬ MonochromaticCycle (2*m+1) colour) :
    ∃ cycle : Fin (2*m+2) → Fin N, Function.Injective cycle ∧
      (∀ i,cycle i∈xs) ∧
      ((∀ i,colour (cycle i) (cycle (next i))=c) ∨
       (∀ i,colour (cycle i) (cycle (next i))=d)) := by
  classical
  let indices : Fin (3*m+1) → Fin xs.length := fun i => ⟨i.val,Nat.lt_of_lt_of_le i.isLt size⟩
  have indicesDistinct : Function.Injective indices := by
    intro i j equal
    have values : (indices i).val=(indices j).val := congrArg (fun k : Fin xs.length => k.val) equal
    exact Fin.ext values
  let labels := BoolDomainTransport.label xs ∘ indices
  have labelDistinct : Function.Injective labels :=
    (BoolDomainTransport.label_injective xs distinct).comp indicesDistinct
  have labelIn : ∀ i,labels i∈xs := fun _ => List.getElem_mem _
  let paint := fun i j => BoolDomainTransport.matrix xs colour c (indices i) (indices j)
  have paintSymmetric : ∀ i j,paint i j=paint j i := by
    intro i j
    exact BoolDomainTransport.matrix_symmetric xs colour symmetric c _ _
  have lift (n : Nat) (large : 2≤n) (given : TwoColourCycle n paint) :
      ∃ cycle : Fin n → Fin N, Function.Injective cycle ∧
        (∀ i,cycle i∈xs) ∧
        ((∀ i,colour (cycle i) (cycle (next i))=c) ∨
         (∀ i,colour (cycle i) (cycle (next i))=d)) := by
    obtain ⟨order,orderDistinct,shade,rim⟩ := given
    refine ⟨labels ∘ order,labelDistinct.comp orderDistinct,fun i => labelIn _,?_⟩
    cases shade
    · right
      intro i
      have edge := rim i
      change decide (colour (labels (order i)) (labels (order (next i)))=c)=false at edge
      have avoid : colour (labels (order i)) (labels (order (next i)))≠c := of_decide_eq_false edge
      exact (palette _ (labelIn _) _ (labelIn _)
        (fun equal => next_ne large i (orderDistinct (labelDistinct equal)))).resolve_left avoid
    · left
      intro i
      exact of_decide_eq_true (rim i)
  rcases upper paint paintSymmetric with odd | even
  · obtain ⟨cycle,cycleDistinct,_,rim⟩ := lift _ (by omega) odd
    exfalso
    rcases rim with first | second
    · exact cycleFree ⟨cycle,cycleDistinct,c,first⟩
    · exact cycleFree ⟨cycle,cycleDistinct,d,second⟩
  · exact lift _ (by omega) even

theorem nucleus_from_actual_list_under_consecutive_upper {N m : Nat} (two : 2≤m)
    (upper : Upper m) (xs : List (Fin N)) (distinct : xs.Nodup) (size : 3*m+1≤xs.length)
    (colour : Erdos556.EdgeColouring N) (symmetric : ∀ x y,colour x y=colour y x)
    (c d : Fin 3)
    (palette : ∀ x∈xs,∀ y∈xs,x≠y → colour x y=c ∨ colour x y=d)
    (cycleFree : ¬ MonochromaticCycle (2*m+1) colour) :
    ∃ (left : Fin m → Fin N) (right : Fin (m+1) → Fin N),
      Function.Injective left ∧ Function.Injective right ∧
      (∀ i,left i∈xs) ∧ (∀ i,right i∈xs) ∧ (∀ i j,left i≠right j) ∧
      (((∀ i j,i≠j → colour (left i) (left j)=c) ∧
        (∀ i j,i≠j → colour (right i) (right j)=c) ∧
        (∀ i j,colour (left i) (right j)=d)) ∨
       ((∀ i j,i≠j → colour (left i) (left j)=d) ∧
        (∀ i j,i≠j → colour (right i) (right j)=d) ∧
        (∀ i j,colour (left i) (right j)=c))) := by
  obtain ⟨cycle,cycleDistinct,inXs,rim⟩ := actual_even_cycle two upper xs distinct size
    colour symmetric c d palette cycleFree
  have cyclePalette : ∀ i j,i≠j → colour (cycle i) (cycle j)=c ∨ colour (cycle i) (cycle j)=d := by
    intro i j different
    exact palette _ (inXs i) _ (inXs j) (fun equal => different (cycleDistinct equal))
  rcases rim with first | second
  · obtain ⟨left,right,leftDistinct,rightDistinct,inLeft,inRight,apart,leftClique,rightClique,cut⟩ :=
      EvenCycleNucleus.nucleus_from_real_even_cycle two colour symmetric c d cycle cycleDistinct first
        cyclePalette cycleFree
    refine ⟨left,right,leftDistinct,rightDistinct,?_,?_,apart,Or.inr ⟨leftClique,rightClique,cut⟩⟩
    · intro i;obtain ⟨j,equal⟩ := inLeft i;exact equal ▸ inXs j
    · intro i;obtain ⟨j,equal⟩ := inRight i;exact equal ▸ inXs j
  · obtain ⟨left,right,leftDistinct,rightDistinct,inLeft,inRight,apart,leftClique,rightClique,cut⟩ :=
      EvenCycleNucleus.nucleus_from_real_even_cycle two colour symmetric d c cycle cycleDistinct second
        (fun i j different => (cyclePalette i j different).symm) cycleFree
    refine ⟨left,right,leftDistinct,rightDistinct,?_,?_,apart,Or.inl ⟨leftClique,rightClique,cut⟩⟩
    · intro i;obtain ⟨j,equal⟩ := inLeft i;exact equal ▸ inXs j
    · intro i;obtain ⟨j,equal⟩ := inRight i;exact equal ▸ inXs j

private theorem indices_avoiding_value {a b N : Nat} (f : Fin a → Fin N)
    (distinct : Function.Injective f) (room : b+1≤a) (v : Fin N) :
    ∃ chosen : Fin b → Fin a, Function.Injective chosen ∧ ∀ i,f (chosen i)≠v := by
  classical
  by_cases occupied : ∃ j,f j=v
  · obtain ⟨j,hit⟩ := occupied
    obtain ⟨chosen,chosenDistinct,avoid⟩ := choose_indices (s:=b) [j] (by simpa using room)
    refine ⟨chosen,chosenDistinct,?_⟩
    intro i equal
    exact avoid i (by simp [distinct (equal.trans hit.symm)])
  · obtain ⟨chosen,chosenDistinct,_⟩ := choose_indices (n:=a) (s:=b) [] (by simpa using Nat.le_trans (Nat.le_succ b) room)
    exact ⟨chosen,chosenDistinct,fun i equal => occupied ⟨chosen i,equal⟩⟩

theorem cycle_from_clean_sides_under_consecutive_upper {N m : Nat} (six : 6≤m)
    (upper : Upper m) (U V : List (Fin N)) (uDistinct : U.Nodup) (vDistinct : V.Nodup)
    (uSize : 3*m+1≤U.length) (vSize : 3*m≤V.length)
    (apart : ∀ u∈U,∀ v∈V,u≠v)
    (colour : Erdos556.EdgeColouring N) (symmetric : ∀ x y,colour x y=colour y x)
    (c d : Fin 3)
    (uPalette : ∀ x∈U,∀ y∈U,x≠y → colour x y=c ∨ colour x y=d)
    (vPalette : ∀ x∈V,∀ y∈V,x≠y → colour x y=c ∨ colour x y=d)
    (W : Fin 5 → Fin N) (wDistinct : Function.Injective W)
    (wOutside : ∀ i,W i∉U ∧ W i∉V)
    (wPalette : ∀ i x,x∈U ∨ x∈V → colour (W i) x=c ∨ colour (W i) x=d) :
    MonochromaticCycle (2*m+1) colour := by
  classical
  apply Classical.byContradiction
  intro cycleFree
  obtain ⟨A,Blarge,aDistinct,bLargeDistinct,aIn,bLargeIn,aBLarge,firstConfig⟩ :=
    nucleus_from_actual_list_under_consecutive_upper (by omega) upper U uDistinct uSize
      colour symmetric c d uPalette cycleFree
  obtain ⟨bIndices,bIndexDistinct,_⟩ := choose_indices (n:=m+1) (s:=m) [] (by simp)
  let B := Blarge ∘ bIndices
  have bDistinct : Function.Injective B := bLargeDistinct.comp bIndexDistinct
  have bIn : ∀ i,B i∈U := fun i => bLargeIn _
  have aB : ∀ i j,A i≠B j := fun i j => aBLarge i _
  let extended := W 0::V
  have extendedDistinct : extended.Nodup := List.nodup_cons.mpr ⟨(wOutside 0).2,vDistinct⟩
  have extendedSize : 3*m+1≤extended.length := by simp only [extended,List.length_cons];omega
  have extendedPalette : ∀ x∈extended,∀ y∈extended,x≠y → colour x y=c ∨ colour x y=d := by
    intro x xIn y yIn different
    rcases List.mem_cons.mp xIn with xIs | xV
    · subst x
      rcases List.mem_cons.mp yIn with yIs | yV
      · exact False.elim (different yIs.symm)
      · exact wPalette 0 y (Or.inr yV)
    · rcases List.mem_cons.mp yIn with yIs | yV
      · subst y
        rw [symmetric]
        exact wPalette 0 x (Or.inr xV)
      · exact vPalette x xV y yV different
  obtain ⟨Plarge,Qlarge,pLargeDistinct,qLargeDistinct,pLargeIn,qLargeIn,pQLarge,secondConfig⟩ :=
    nucleus_from_actual_list_under_consecutive_upper (by omega) upper extended extendedDistinct extendedSize
      colour symmetric c d extendedPalette cycleFree
  obtain ⟨pIndices,pIndexDistinct,pAvoid⟩ := indices_avoiding_value (b:=m-1) Plarge pLargeDistinct (by omega) (W 0)
  obtain ⟨qIndices,qIndexDistinct,qAvoid⟩ := indices_avoiding_value (b:=m) Qlarge qLargeDistinct (by omega) (W 0)
  let P := Plarge ∘ pIndices
  let Q := Qlarge ∘ qIndices
  have pDistinct : Function.Injective P := pLargeDistinct.comp pIndexDistinct
  have qDistinct : Function.Injective Q := qLargeDistinct.comp qIndexDistinct
  have pIn : ∀ i,P i∈V := by
    intro i
    exact (List.mem_cons.mp (pLargeIn (pIndices i))).resolve_left (pAvoid i)
  have qIn : ∀ i,Q i∈V := by
    intro i
    exact (List.mem_cons.mp (qLargeIn (qIndices i))).resolve_left (qAvoid i)
  have pQ : ∀ i j,P i≠Q j := fun i j => pQLarge _ _
  have pA : ∀ i j,P i≠A j := fun i j => Ne.symm (apart _ (aIn j) _ (pIn i))
  have qA : ∀ i j,Q i≠A j := fun i j => Ne.symm (apart _ (aIn j) _ (qIn i))
  have pB : ∀ i j,P i≠B j := fun i j => Ne.symm (apart _ (bIn j) _ (pIn i))
  have qB : ∀ i j,Q i≠B j := fun i j => Ne.symm (apart _ (bIn j) _ (qIn i))
  have outside : ∀ i,(∀ j,A j≠W i) ∧ (∀ j,B j≠W i) ∧ (∀ j,P j≠W i) ∧ (∀ j,Q j≠W i) := by
    intro i
    exact ⟨fun j equal => (wOutside i).1 (equal ▸ aIn j),
      fun j equal => (wOutside i).1 (equal ▸ bIn j),
      fun j equal => (wOutside i).2 (equal ▸ pIn j),
      fun j equal => (wOutside i).2 (equal ▸ qIn j)⟩
  have palette : ∀ i x,InCut A B x ∨ InCut P Q x → colour (W i) x=c ∨ colour (W i) x=d := by
    intro i x inside
    apply wPalette i x
    rcases inside with first | second
    · left
      rcases first with ⟨j,equal⟩ | ⟨j,equal⟩
      · exact equal ▸ aIn j
      · exact equal ▸ bIn j
    · right
      rcases second with ⟨j,equal⟩ | ⟨j,equal⟩
      · exact equal ▸ pIn j
      · exact equal ▸ qIn j
  have secondSmall :
      ((∀ i j,i≠j → colour (P i) (P j)=c) ∧
       (∀ i j,i≠j → colour (Q i) (Q j)=c) ∧
       (∀ i j,colour (P i) (Q j)=d)) ∨
      ((∀ i j,i≠j → colour (P i) (P j)=d) ∧
       (∀ i j,i≠j → colour (Q i) (Q j)=d) ∧
       (∀ i j,colour (P i) (Q j)=c)) := by
    rcases secondConfig with ⟨pClique,qClique,cut⟩ | ⟨pClique,qClique,cut⟩
    · exact Or.inl ⟨fun i j different => pClique _ _ (fun equal => different (pIndexDistinct equal)),
        fun i j different => qClique _ _ (fun equal => different (qIndexDistinct equal)),fun i j => cut _ _⟩
    · exact Or.inr ⟨fun i j different => pClique _ _ (fun equal => different (pIndexDistinct equal)),
        fun i j different => qClique _ _ (fun equal => different (qIndexDistinct equal)),fun i j => cut _ _⟩
  rcases firstConfig with ⟨aClique,bClique,cut⟩ | ⟨aClique,bClique,cut⟩
  · exact cycleFree (NucleiBridge.cycle_from_actual_nuclei_and_five_witnesses six colour symmetric c d
      A B Q P W aDistinct bDistinct pDistinct qDistinct wDistinct aB pQ pA qA pB qB
      aClique (fun i j different => bClique _ _ (fun equal => different (bIndexDistinct equal)))
      (fun i j => cut _ _) secondSmall outside palette)
  · exact cycleFree (NucleiBridge.cycle_from_actual_nuclei_and_five_witnesses six colour symmetric d c
      A B Q P W aDistinct bDistinct pDistinct qDistinct wDistinct aB pQ pA qA pB qB
      aClique (fun i j different => bClique _ _ (fun equal => different (bIndexDistinct equal)))
      (fun i j => cut _ _) secondSmall.symm outside (fun i x inside => (palette i x inside).symm))

#check nucleus_from_actual_list_under_consecutive_upper
#print axioms nucleus_from_actual_list_under_consecutive_upper
#check cycle_from_clean_sides_under_consecutive_upper
#print axioms cycle_from_clean_sides_under_consecutive_upper
end Erdos556External.NucleusRecruitment
