module
import all Erdos556External.ActualTailFirstWindow
import all Erdos556External.FanWindowRecruitment
import all Erdos556External.TailVariableWindows

/-! Private #556, Christian Hissibini. r85 uniform return, first red and
next green window on actual cleaned sides. The source L is FIXED:
floor(72m/25)-1. All later families use this common order. -/
namespace Erdos556External.TailRedGreenWindows
open Erdos556 DominantBudgetRecruitment ActualTailReturnFactory ActualTailFirstWindow
open TailFirstWindow ReserveWindow798 FanPathReturns
set_option autoImplicit false

def L (m : Nat) := 72*m/25-1

theorem source_g (m : Nat) : TailVariableWindows.g m=witnessOrder m := rfl
theorem source_d (m : Nat) : TailVariableWindows.d m=gap m := rfl

theorem source_b {m : Nat} (tail : 1499≤m) :
    TailVariableWindows.b m=firstOrder m-gap m := by
  unfold TailVariableWindows.b
  rw [TailVariableWindows.first_order_source tail]
  rfl

structure TwoWindowData {N m : Nat} {colour : EdgeColouring N} {red green blue : Fin 3}
    {sides : Bool → List (Fin N)} {exterior : List (Fin N)}
    {frame : CleanCut colour red green blue sides exterior (CoreBudgetTail.cutoff m)}
    {F : Factory frame} (first : FirstWindowData F) where
  redFamily : Bool → Fin (TailVariableWindows.f0 m (L m)) → Fin N
  redInjective : ∀ side,Function.Injective (redFamily side)
  redApart : ∀ i j,redFamily false i≠redFamily true j
  redInside : ∀ side i,redFamily side i∈frame.clean side
  redContacts : ∀ side i,(contacts colour first.other F.W (redFamily side i)).length≤2
  greenDefects : ∀ side i,(missing colour F.chosen F.W (redFamily side i)).length≤2
  greenFamily : Bool → Fin (TailVariableWindows.u0 m (L m)) → Fin N
  greenInjective : ∀ side,Function.Injective (greenFamily side)
  greenApart : ∀ i j,greenFamily false i≠greenFamily true j
  greenInside : ∀ side i,greenFamily side i∈frame.clean side
  greenContacts : ∀ side i,(contacts colour F.chosen F.W (greenFamily side i)).length≤3
  redDefects : ∀ side i,(missing colour first.other F.W (greenFamily side i)).length≤3

theorem recruit_red_and_green_windows {N m : Nat} (tail : 1499≤m)
    (colour : EdgeColouring N) (symmetric : ∀ x y,colour x y=colour y x)
    (red green blue : Fin 3) (sides : Bool → List (Fin N)) (exterior : List (Fin N))
    (frame : CleanCut colour red green blue sides exterior (CoreBudgetTail.cutoff m))
    (F : Factory frame) (first : FirstWindowData F)
    (sizes : ∀ side,72*m<25*(frame.clean side).length+50)
    (cycleFree : ¬MonochromaticCycle (2*m+1) colour) : Nonempty (TwoWindowData first) := by
  classical
  have initialLength : gap m+2*witnessOrder m=2*m+1 := by unfold gap witnessOrder;omega
  have gBig : 7≤witnessOrder m := by unfold witnessOrder;omega
  have lowerL : 72*m/25-1≤L m := Nat.le_refl _
  have upperL : L m≤3*m+1 := by unfold L;omega
  have lowerSide : ∀ side,L m≤(frame.clean side).length := by
    intro side
    have bound := sizes side
    unfold L
    omega
  have wOutside : ∀ side,∀ x∈frame.clean side,∀ j,x≠F.W j := by
    intro side x hx j
    obtain ⟨a,equal⟩ := F.inJ j
    rw [equal]
    apply frame.outside x
    · cases side <;> simp [BipartiteLayerTransport.pool,hx]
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
  have firstInside : ∀ side i,first.anchors side i∈frame.clean side :=
    fun side i => free_subset F side (first.inside side i)
  have firstDefects : ∀ side i,(missing colour first.other F.W (first.anchors side i)).length≤1 := by
    intro side i
    obtain ⟨exceptional,fan⟩ := first.fans side i
    have subset : missing colour first.other F.W (first.anchors side i) ⊆ [exceptional] := by
      intro j hj
      have absent := (mem_missing colour first.other F.W _ j).mp hj
      have same : j=exceptional := by
        apply Classical.byContradiction
        intro ne
        exact absent (fan j ne)
      simpa using same
    have count := ((List.nodup_finRange (witnessOrder m)).filter
      (fun j => decide (colour (first.anchors side i) (F.W j)≠first.other))).length_le_of_subset subset
    simpa [FanPathReturns.missing] using count
  obtain ⟨bBound,loss1Bound,f0Bound,loss2Bound,u0Bound,loss3Bound,f1Bound,f1Enough,u1Bound,
    margin,stock1,stock2,stock3,stock0,redWindow,greenWindow,weightedWindow,lastWindow⟩ :=
    TailVariableWindows.all_window_profiles tail lowerL upperL
  let redOrder := TailVariableWindows.q m (L m-TailVariableWindows.loss1 m)
  have redDomain := TailVariableWindows.q_domain tail stock1 (show L m-TailVariableWindows.loss1 m≤3*m+1 by omega)
  have redCost : (witnessOrder m-4)+1-(firstOrder m-gap m)=TailVariableWindows.loss1 m := by
    unfold TailVariableWindows.loss1
    rw [source_g,source_b tail]
    omega
  have redRoom : (witnessOrder m-4)+1≤2*(firstOrder m-gap m) := by
    have bound := first.number
    unfold witnessOrder
    omega
  have redGap : gap m+4<redOrder ∧ redOrder≤2*(gap m+4) := by
    simpa only [redOrder,source_d] using redWindow
  have redMany : max (2*redOrder-1) (2*m+redOrder/2)≤L m-((witnessOrder m-4)+1-(firstOrder m-gap m)) := by
    rw [redCost]
    exact redDomain.2.2.2.2
  obtain ⟨RF,rfI,rfA,rfIn,rfContacts,rfDefects⟩ := FanWindowRecruitment.recruit_fan_class
    (b:=firstOrder m-gap m) (t:=witnessOrder m-4) (h:=1) (L:=L m) (u:=redOrder) (D:=gap m+4)
    (by omega) redDomain.2.1 redDomain.2.2.1 redDomain.2.2.2.1 redMany redGap.1 redGap.2 redRoom
    (by omega) (by omega) colour symmetric first.other F.chosen cycleFree frame.clean frame.distinct lowerSide F.W F.injective
    wOutside (fun s x hx y hy ne => (insidePalette s x hx y hy ne).symm)
    (fun s x hx j => (cutPalette s x hx j).symm) first.anchors first.injective firstInside firstDefects
  have redCount : TailVariableWindows.f0 m (L m)=redOrder-(gap m+4) := by
    unfold TailVariableWindows.f0
    rw [source_d]
    change redOrder-gap m-4=redOrder-(gap m+4)
    omega
  let redFamily := fun side => fun i : Fin (TailVariableWindows.f0 m (L m)) =>
    RF side ⟨i.val,by rw [←redCount];exact i.isLt⟩
  have redI : ∀ side,Function.Injective (redFamily side) := by
    intro side i j equal
    exact Fin.ext (congrArg (fun k : Fin (redOrder-(gap m+4)) => k.val) (rfI side equal))
  have redIn : ∀ side i,redFamily side i∈frame.clean side := fun side i => rfIn side _
  have redC : ∀ side i,(contacts colour first.other F.W (redFamily side i)).length≤2 := fun side i => rfContacts side _
  have redD : ∀ side i,(missing colour F.chosen F.W (redFamily side i)).length≤2 := fun side i => rfDefects side _
  let greenOrder := TailVariableWindows.q m (L m-TailVariableWindows.loss2 m (L m))
  have greenDomain := TailVariableWindows.q_domain tail stock2 (show L m-TailVariableWindows.loss2 m (L m)≤3*m+1 by omega)
  have greenCost : (witnessOrder m-6)+1-TailVariableWindows.f0 m (L m)=TailVariableWindows.loss2 m (L m) := by
    unfold TailVariableWindows.loss2
    rw [source_g]
    omega
  have greenRoom : (witnessOrder m-6)+1≤2*TailVariableWindows.f0 m (L m) := by
    unfold witnessOrder
    omega
  have greenGap : gap m+8<greenOrder ∧ greenOrder≤2*(gap m+8) := by
    simpa only [greenOrder,source_d] using greenWindow
  have greenMany : max (2*greenOrder-1) (2*m+greenOrder/2)≤L m-((witnessOrder m-6)+1-TailVariableWindows.f0 m (L m)) := by
    rw [greenCost]
    exact greenDomain.2.2.2.2
  obtain ⟨GF,gfI,gfA,gfIn,gfContacts,gfDefects⟩ := FanWindowRecruitment.recruit_fan_class
    (b:=TailVariableWindows.f0 m (L m)) (t:=witnessOrder m-6) (h:=2) (L:=L m) (u:=greenOrder) (D:=gap m+8)
    (by omega) greenDomain.2.1 greenDomain.2.2.1 greenDomain.2.2.2.1 greenMany greenGap.1 greenGap.2 greenRoom
    (by omega) (by omega) colour symmetric F.chosen first.other cycleFree frame.clean frame.distinct lowerSide F.W F.injective
    wOutside insidePalette cutPalette redFamily redI redIn redD
  have greenCount : TailVariableWindows.u0 m (L m)=greenOrder-(gap m+8) := by
    unfold TailVariableWindows.u0
    rw [source_d]
    change greenOrder-gap m-8=greenOrder-(gap m+8)
    omega
  let greenFamily := fun side => fun i : Fin (TailVariableWindows.u0 m (L m)) =>
    GF side ⟨i.val,by rw [←greenCount];exact i.isLt⟩
  have greenI : ∀ side,Function.Injective (greenFamily side) := by
    intro side i j equal
    exact Fin.ext (congrArg (fun k : Fin (greenOrder-(gap m+8)) => k.val) (gfI side equal))
  exact ⟨{
    redFamily := redFamily
    redInjective := redI
    redApart := fun i j => rfA _ _
    redInside := redIn
    redContacts := redC
    greenDefects := redD
    greenFamily := greenFamily
    greenInjective := greenI
    greenApart := fun i j => gfA _ _
    greenInside := fun side i => gfIn side _
    greenContacts := fun side i => gfContacts side _
    redDefects := fun side i => gfDefects side _ }⟩

#print axioms Erdos556External.TailRedGreenWindows.recruit_red_and_green_windows
end Erdos556External.TailRedGreenWindows
