module
import all Erdos556External.CoupledFirstWindow798

/-! Private necessary candidate for ActualIteratedWindows798.recruit.
Christian Hissibini. r85 BLOC2-SEUIL-798: three genuine F/U rounds.
The singleton reserves, local deletions, paths and bad endpoints are
recruited by the proved generic producers, on the same actual sides/W.
No graph degree is transferred to a restricted witness view.
-/
namespace Erdos556External.CoupledWindowIterations798
open Erdos556 BipartiteLayerTransport DominantBudgetRecruitment CommonNeighbourPools
open ReserveWindow798 CoupledWindowProfiles798 CoupledFirstWindow798 FanPathReturns
set_option autoImplicit false

structure Family {N g : Nat} (colour : EdgeColouring N) (contactColour defectColour : Fin 3)
    (W : Fin g → Fin N) (sides : Bool → List (Fin N)) (count cap : Nat) where
  vertex : Bool → Fin count → Fin N
  injective : ∀ side,Function.Injective (vertex side)
  apart : ∀ i j,vertex false i≠vertex true j
  inside : ∀ side i,vertex side i∈sides side
  contactCap : ∀ side i,(contacts colour contactColour W (vertex side i)).length≤cap
  defectCap : ∀ side i,(missing colour defectColour W (vertex side i)).length≤cap

structure Round {N m : Nat} {colour : EdgeColouring N} {red green blue : Fin 3}
    {sides : Bool → List (Fin N)} {exterior : List (Fin N)}
    {frame : CleanCut colour red green blue sides exterior (CoreBudgetTail.cutoff m)}
    {F : CoupledReturnFactory798.Factory frame} (first : FirstData F) (i : Nat) where
  redFamily : Family colour first.other F.chosen F.W frame.clean (stage m i).1 2
  greenFamily : Family colour F.chosen first.other F.W frame.clean (stage m i).2 3

structure Data {N m : Nat} {colour : EdgeColouring N} {red green blue : Fin 3}
    {sides : Bool → List (Fin N)} {exterior : List (Fin N)}
    {frame : CleanCut colour red green blue sides exterior (CoreBudgetTail.cutoff m)}
    {F : CoupledReturnFactory798.Factory frame} (first : FirstData F) where
  early : Round first 0
  middle : Round first 1
  finalRound : Round first 2
  apartFinal : ∀ s t i j,finalRound.redFamily.vertex s i≠finalRound.greenFamily.vertex t j
  exactProfile : CoupledWindowProfiles798.Valid m

theorem recruit {N m : Nat} (lowerM : 798≤m) (upperM : m≤1322)
    (colour : EdgeColouring N) (symmetric : ∀ x y,colour x y=colour y x)
    (red green blue : Fin 3) (sides : Bool → List (Fin N)) (exterior : List (Fin N))
    (frame : CleanCut colour red green blue sides exterior (CoreBudgetTail.cutoff m))
    (F : CoupledReturnFactory798.Factory frame) (first : FirstData F)
    (sizes : ∀ side,L m≤(frame.clean side).length)
    (cycleFree : ¬MonochromaticCycle (2*m+1) colour) : Nonempty (Data first) := by
  classical
  have profile := valid_profile lowerM upperM
  have gBig : 9≤witnessOrder m := profile.1
  have balance : gap m+2*witnessOrder m=2*m+1 := by unfold gap witnessOrder;omega
  have rows : ∀ i : Fin 3,RowValid m i.val := profile.2.2.2.1
  have wOutside : ∀ side,∀ x∈frame.clean side,∀ j,x≠F.W j := by
    intro side x hx j
    obtain ⟨a,equal⟩ := F.inJ j
    rw [equal]
    apply frame.outside x
    cases side <;> simp [pool,hx]
  have switch (x y : Fin N) (edge : colour x y=red ∨ colour x y=green) :
      colour x y=F.chosen ∨ colour x y=first.other := by
    rcases first.choice with ⟨chosen,other⟩ | ⟨chosen,other⟩
    · simpa [chosen,other] using edge
    · simpa [chosen,other] using edge.symm
  have insidePalette : ∀ side,∀ x∈frame.clean side,∀ y∈frame.clean side,x≠y →
      colour x y=F.chosen ∨ colour x y=first.other := by
    intro side x hx y hy ne
    exact switch x y (frame.internalPalette side x hx y hy ne)
  have cutPalette : ∀ side,∀ x∈frame.clean side,∀ j,
      colour x (F.W j)=F.chosen ∨ colour x (F.W j)=first.other := by
    intro side x hx j
    obtain ⟨a,equal⟩ := F.inJ j
    rw [equal]
    exact switch _ _ (frame.cutPalette side x hx a)
  have greenStep {count : Nat}
      (call : CallValid m (greenInput m count) (gap m+8))
      (room : witnessOrder m-5≤2*count)
      (A : Family colour first.other F.chosen F.W frame.clean count 2) :
      Nonempty (Family colour F.chosen first.other F.W frame.clean (greenCount m count) 3) := by
    obtain ⟨fourteen,low,high,stock⟩ := q_domain (by omega) call.1 call.2.1
    have cost : (witnessOrder m-6)+1-count=witnessOrder m-5-count := by omega
    have enough : max (2*q m (greenInput m count)-1) (2*m+q m (greenInput m count)/2)≤
        L m-((witnessOrder m-6)+1-count) := by simpa only [cost,greenInput] using stock
    obtain ⟨A,ai,apart,inside,contacts,defects⟩ := FanWindowRecruitment.recruit_fan_class
      (t:=witnessOrder m-6) (h:=2) (L:=L m) (u:=q m (greenInput m count)) (D:=gap m+8)
      (by omega) fourteen low high enough call.2.2.1 call.2.2.2 (by omega)
      (by omega) (by omega) colour symmetric F.chosen first.other cycleFree frame.clean frame.distinct sizes
      F.W F.injective wOutside insidePalette cutPalette A.vertex A.injective A.inside A.defectCap
    exact ⟨⟨A,ai,apart,inside,contacts,defects⟩⟩
  have weightedStep {count : Nat}
      (call : CallValid m (redInput m count) (gap m+4))
      (room : witnessOrder m-3≤2*count)
      (U : Family colour F.chosen first.other F.W frame.clean count 3) :
      Nonempty (Family colour first.other F.chosen F.W frame.clean (redCount m count) 2) := by
    obtain ⟨fourteen,low,high,stock⟩ := q_domain (by omega) call.1 call.2.1
    have cost : (witnessOrder m-8)+5-count=witnessOrder m-3-count := by omega
    have enough : max (2*q m (redInput m count)-1) (2*m+q m (redInput m count)/2)≤
        L m-((witnessOrder m-8)+5-count) := by simpa only [cost,redInput] using stock
    obtain ⟨A,ai,apart,inside,contacts,defects⟩ := WeightedWindowRecruitment.recruit_weighted_fan_class
      (n:=witnessOrder m-8) (L:=L m) (u:=q m (redInput m count)) (D:=gap m+4)
      (by omega) fourteen low high enough call.2.2.1 call.2.2.2 (by omega) profile.2.2.1
      (by omega) (by omega) colour symmetric first.other F.chosen cycleFree frame.clean frame.distinct sizes
      F.W F.injective wOutside
      (fun s x hx y hy ne => (insidePalette s x hx y hy ne).symm)
      (fun s x hx j => (cutPalette s x hx j).symm)
      first.anchors U.vertex first.injective U.injective first.inside U.inside first.defects U.defectCap
    exact ⟨⟨A,ai,apart,inside,contacts,defects⟩⟩
  have firstRed : Nonempty (Family colour first.other F.chosen F.W frame.clean (redCount m (b m)) 2) := by
    have row := rows ⟨0,by decide⟩
    have call : CallValid m (redInput m (b m)) (gap m+4) := row.1
    have room : witnessOrder m-3≤2*b m := row.2.2.1
    obtain ⟨fourteen,low,high,stock⟩ := q_domain (by omega) call.1 call.2.1
    have cost : (witnessOrder m-4)+1-b m=witnessOrder m-3-b m := by omega
    have enough : max (2*q m (redInput m (b m))-1) (2*m+q m (redInput m (b m))/2)≤
        L m-((witnessOrder m-4)+1-b m) := by simpa only [cost,redInput] using stock
    obtain ⟨A,ai,apart,inside,contacts,defects⟩ := FanWindowRecruitment.recruit_fan_class
      (t:=witnessOrder m-4) (h:=1) (L:=L m) (u:=q m (redInput m (b m))) (D:=gap m+4)
      (by omega) fourteen low high enough call.2.2.1 call.2.2.2 (by omega)
      (by omega) (by omega) colour symmetric first.other F.chosen cycleFree frame.clean frame.distinct sizes
      F.W F.injective wOutside
      (fun s x hx y hy ne => (insidePalette s x hx y hy ne).symm)
      (fun s x hx j => (cutPalette s x hx j).symm)
      first.anchors first.injective first.inside first.defects
    exact ⟨⟨A,ai,apart,inside,contacts,defects⟩⟩
  obtain ⟨R0⟩ := firstRed
  obtain ⟨U0⟩ := greenStep (rows ⟨0,by decide⟩).2.1 (rows ⟨0,by decide⟩).2.2.2 R0
  let early : Round first 0 := ⟨R0,U0⟩
  have nextRound {i : Nat} (hi : i+1<3) (prev : Round first i) : Nonempty (Round first (i+1)) := by
    have row := rows ⟨i+1,hi⟩
    have prevCount : previous m (i+1)=(stage m i).2 := by simp [previous]
    obtain ⟨R⟩ := weightedStep (by simpa only [prevCount] using row.1)
      (by simpa only [prevCount] using row.2.2.1) prev.greenFamily
    obtain ⟨U⟩ := greenStep row.2.1 row.2.2.2 R
    exact ⟨⟨R,U⟩⟩
  obtain ⟨middle⟩ := nextRound (by decide : 0+1<3) early
  obtain ⟨late⟩ := nextRound (by decide : 1+1<3) middle
  refine ⟨{
    early := early
    middle := middle
    finalRound := late
    apartFinal := ?_
    exactProfile := profile }⟩
  intro s t i j equal
  have defect := late.redFamily.defectCap s i
  have contact := late.greenFamily.contactCap t j
  rw [←equal] at contact
  have total := ActualTailFourWindows.contacts_missing_total colour F.chosen F.W (late.redFamily.vertex s i)
  omega

#check recruit
#print axioms recruit
end Erdos556External.CoupledWindowIterations798
