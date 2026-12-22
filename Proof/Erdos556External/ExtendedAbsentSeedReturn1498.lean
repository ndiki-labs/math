module
import all Erdos556External.ExtendedAbsentSeedPath1498

/-! Private necessary R65 absent-seed returns. Christian Hissibini.
Reuse generic outside_W/internal_palette from R64, and the window data's
proved capacity fields. No duplicate generic helper or reserve-size wrapper.
All paths and opposite-side anchors are physically recruited, including
four original B in the red weighted return. Final root supplies clique caps.
-/
namespace Erdos556External.ExtendedAbsentSeedReturn1498
open Erdos556 DominantBudgetRecruitment ActualFullClasses FanPathReturns ReserveWindow798
open CoupledAbsentSeedReturn798 (outside_W internal_palette)
set_option autoImplicit false
set_option maxRecDepth 16384

theorem green_cycle_from_no_red_seed {N m : Nat} (lowerM : 1323≤m) (upperM : m≤1498)
    (colour : EdgeColouring N) (symmetric : ∀ x y,colour x y=colour y x)
    (red green blue : Fin 3) (different : red≠green)
    (sides : Bool → List (Fin N)) (exterior : List (Fin N))
    (frame : CleanCut colour red green blue sides exterior (CoreBudgetTail.cutoff m))
    (F : CoupledReturnFactory798.Factory frame) (first : CoupledFirstWindow798.FirstData F) (windows : ExtendedWindowIterations1498.Data first)
    (sizes : ∀ side,ExtendedCoupledProfiles1498.L m≤(frame.clean side).length)
    (cliqueBounds : ∀ side (xs : List (Fin N)) c,c=red ∨ c=green → xs.Nodup → xs⊆frame.clean side →
      (∀ x∈xs,∀ y∈xs,x≠y → colour x y=c) → xs.length<SourceParityAttachments798.cliqueCeiling m)
    (cycleFree : ¬MonochromaticCycle (2*m+1) colour)
    (absent : ¬AbsentSeedStructure.Seed colour first.other
      (lowContacts colour F.chosen F.W 3 (frame.clean false)) (frame.clean false)) :
    MonochromaticCycle (2*m+1) colour := by
  have choice : F.chosen=red ∨ F.chosen=green := by
    rcases first.choice with ⟨chosen,_⟩|⟨chosen,_⟩
    · exact Or.inl chosen
    · exact Or.inr chosen
  obtain ⟨stocks,_,_,_⟩ := ExtendedFullClasses1498.from_iterations colour red green blue sides exterior frame F first windows
  have numerical := ExtendedAbsentSeedPath1498.profile lowerM upperM
  obtain ⟨p,inside,left,right⟩ := ExtendedAbsentSeedPath1498.from_full_class (n:=gap m+9) lowerM upperM colour symmetric red green blue
    different sides exterior frame F sizes cliqueBounds cycleFree false first.other F.chosen 3 choice
    (internal_palette frame F first false) absent (stocks false).2 (by omega) (Nat.le_refl _)
  have enough := windows.exactProfile.2.2.2.2.1
  have gBig : 9≤witnessOrder m := by unfold witnessOrder;omega
  let A := fun i : Fin ((witnessOrder m-6)+1) =>
    windows.finalRound.redFamily.vertex true ⟨i.val,by have := i.isLt;omega⟩
  have ai : Function.Injective A := by
    intro i j equal
    have values := congrArg (fun k : Fin ((ExtendedCoupledProfiles1498.stage m 2).1) => k.val)
      ((windows.finalRound.redFamily.injective true) equal)
    exact Fin.ext values
  have aIn : ∀ i,A i∈frame.clean true := fun i => windows.finalRound.redFamily.inside true _
  have wa : ∀ i j,F.W i≠A j := fun i j => Ne.symm (outside_W frame F true _ (aIn j) i)
  have pw : ∀ i j,p.vertex i≠F.W j := fun i j => outside_W frame F false _ (inside i) j
  have pa : ∀ i j,p.vertex i≠A j := fun i j =>
    (List.nodup_append.mp frame.distinct).2.2 _ (inside i) _ (aIn j)
  have aBad : ∀ i,(missing colour F.chosen F.W (A i)).length≤2 := fun i => windows.finalRound.redFamily.defectCap true _
  have right' : 4≤(contacts colour F.chosen F.W (p.vertex ⟨gap m+8,by omega⟩)).length := by
    have index : (⟨gap m+8,by omega⟩ : Fin (gap m+9))=⟨(gap m+9)-1,by omega⟩ :=
      Fin.ext (by change gap m+8=(gap m+9)-1;omega)
    rw [index]
    exact right
  have length : gap m+2*witnessOrder m=2*m+1 := by unfold gap witnessOrder;omega
  exact cycle_from_fan_bounds (D:=gap m+8) (t:=witnessOrder m-6) (h:=2)
    colour symmetric F.chosen p F.W A F.injective ai wa pw pa aBad left right' (by omega) (by omega)

#print axioms Erdos556External.ExtendedAbsentSeedReturn1498.green_cycle_from_no_red_seed

theorem red_cycle_from_no_green_seed {N m : Nat} (lowerM : 1323≤m) (upperM : m≤1498)
    (colour : EdgeColouring N) (symmetric : ∀ x y,colour x y=colour y x)
    (red green blue : Fin 3) (different : red≠green)
    (sides : Bool → List (Fin N)) (exterior : List (Fin N))
    (frame : CleanCut colour red green blue sides exterior (CoreBudgetTail.cutoff m))
    (F : CoupledReturnFactory798.Factory frame) (first : CoupledFirstWindow798.FirstData F) (windows : ExtendedWindowIterations1498.Data first)
    (sizes : ∀ side,ExtendedCoupledProfiles1498.L m≤(frame.clean side).length)
    (cliqueBounds : ∀ side (xs : List (Fin N)) c,c=red ∨ c=green → xs.Nodup → xs⊆frame.clean side →
      (∀ x∈xs,∀ y∈xs,x≠y → colour x y=c) → xs.length<SourceParityAttachments798.cliqueCeiling m)
    (cycleFree : ¬MonochromaticCycle (2*m+1) colour)
    (absent : ¬AbsentSeedStructure.Seed colour F.chosen
      (lowContacts colour first.other F.W 2 (frame.clean false)) (frame.clean false)) :
    MonochromaticCycle (2*m+1) colour := by
  classical
  have choice : first.other=red ∨ first.other=green := by
    rcases first.choice with ⟨_,other⟩|⟨_,other⟩
    · exact Or.inr other
    · exact Or.inl other
  obtain ⟨stocks,_,_,_⟩ := ExtendedFullClasses1498.from_iterations colour red green blue sides exterior frame F first windows
  have numerical := ExtendedAbsentSeedPath1498.profile lowerM upperM
  obtain ⟨p,inside,left,right⟩ := ExtendedAbsentSeedPath1498.from_full_class (n:=gap m+5) lowerM upperM colour symmetric red green blue
    different sides exterior frame F sizes cliqueBounds cycleFree false F.chosen first.other 2 choice
    (fun x hx y hy ne => (internal_palette frame F first false x hx y hy ne).symm)
    absent (stocks false).1 numerical.1 (by omega)
  have enough := windows.exactProfile.2.2.2.2.2.1
  have gBig : 9≤witnessOrder m := by unfold witnessOrder;omega
  have fourB : 4≤CoupledWindowProfiles798.b m := windows.exactProfile.2.2.1
  have bInside : ∀ side i,first.anchors side i∈frame.clean side :=
    first.inside
  obtain ⟨nearby,_,nearbySize,_,A,ai,aInside,aClass,special⟩ := WeightedWindowReserve.reserve_four_B
    (r:=(witnessOrder m-8)+5) false (by omega) fourB (by omega)
    frame.clean frame.distinct first.anchors windows.finalRound.greenFamily.vertex first.injective windows.finalRound.greenFamily.injective
    bInside windows.finalRound.greenFamily.inside
  have noLocal : nearby=[] := by
    apply List.eq_nil_of_length_eq_zero
    omega
  have aIn : ∀ i,A i∈frame.clean true := by
    intro i
    rcases aInside i with opposite|localMember
    · exact opposite
    · exact False.elim (by simpa only [noLocal,List.not_mem_nil] using localMember)
  have bDefects : ∀ side i,(missing colour first.other F.W (first.anchors side i)).length≤1 := first.defects
  have aBad : ∀ i,(missing colour first.other F.W (A i)).length≤3 := by
    intro i
    rcases aClass i with ⟨j,equal⟩|⟨side,j,equal⟩
    · rw [equal]
      change (missing colour first.other F.W (first.anchors true j)).length≤3
      have bound := bDefects true j
      omega
    · rw [equal]
      exact windows.finalRound.greenFamily.defectCap side j
  have aSpecial : ∀ i,i.val≤2 ∨ i.val=(witnessOrder m-8)+4 →
      (missing colour first.other F.W (A i)).length≤1 := by
    intro i hi
    obtain ⟨j,equal⟩ := special i (by omega)
    rw [equal]
    exact bDefects true j
  have wa : ∀ i j,F.W i≠A j := fun i j => Ne.symm (outside_W frame F true _ (aIn j) i)
  have pw : ∀ i j,p.vertex i≠F.W j := fun i j => outside_W frame F false _ (inside i) j
  have pa : ∀ i j,p.vertex i≠A j := fun i j =>
    (List.nodup_append.mp frame.distinct).2.2 _ (inside i) _ (aIn j)
  have right' : 3≤(contacts colour first.other F.W (p.vertex ⟨gap m+4,by omega⟩)).length := by
    have index : (⟨gap m+4,by omega⟩ : Fin (gap m+5))=⟨(gap m+5)-1,by omega⟩ :=
      Fin.ext (by change gap m+4=(gap m+5)-1;omega)
    rw [index]
    exact right
  have length : gap m+2*witnessOrder m=2*m+1 := by unfold gap witnessOrder;omega
  exact WeightedFanReturn.cycle_from_weighted_fans (D:=gap m+4) (n:=witnessOrder m-8)
    colour symmetric first.other p F.W A F.injective ai wa pw pa aBad aSpecial left right' (by omega) (by omega)

#print axioms Erdos556External.ExtendedAbsentSeedReturn1498.red_cycle_from_no_green_seed
end Erdos556External.ExtendedAbsentSeedReturn1498
