module
import all Erdos556External.CoupledReturnFactory291
import all Erdos556External.CoupledReturnProfiles291

/-! Private R70 actual coupled return recruitment, Christian Hissibini.
Source r85: the SAME exterior p supplies certified original reserve
parameters. The smaller-side Bool assigns only numerical bounds; the
original real clean lists/full pool and the SAME W stay unchanged.
Recruit both real disjoint reserves before every future attached path.
No graph/path/profile/cap/density/stability/reserve supplied to recruit.
NoCycle remains explicit until the still-open forest contradiction.
-/
namespace Erdos556External.ActualCoupledFactory291
open Erdos556 Erdos556Splices BipartiteLayerTransport DominantBudgetRecruitment
open CoupledAdaptiveFrame291
open CoupledRecruitmentProfiles291 (g R0)
set_option autoImplicit false

def numberSide (first side : Bool) : Bool := if side=first then false else true

theorem numberSide_not (first side : Bool) : numberSide first (!side)= !(numberSide first side) := by
  cases first <;> cases side <;> decide

theorem build {m : Nat} (lower : 291≤m) (upper : m≤700)
    {colour : EdgeColouring (8*m+1)} (F : ActualSaturatedStage291.StageData colour)
    (frame : CleanCut colour F.red F.green F.blue (cut F) (outer F)
      (2*g m (outer F).length-3)) (spine : ActualCoupledRecruitment291.Spine F frame) :
    ∃ first : Bool,(∀ side,CoupledReturnProfiles291.sideOrder m (outer F).length (numberSide first side)≤(frame.clean side).length) ∧
      Nonempty (CoupledReturnFactory291.Factory F frame
      (fun side=>CoupledReturnProfiles291.free m (outer F).length (numberSide first side))) := by
  classical
  let p:=(outer F).length
  have admissible:=CoupledRecruitmentProfiles291.actual_admissible lower upper F
  obtain ⟨first,_,small,large,_,_⟩:=CoupledRealOrders291.orient_entire_clean_sides F frame
  have sideLower : ∀ side,CoupledReturnProfiles291.sideOrder m p (numberSide first side)≤(frame.clean side).length := by
    intro side
    by_cases atFirst : side=first
    · subst side
      simpa [numberSide,CoupledReturnProfiles291.sideOrder,p] using small
    · have opposite : side= !first := by cases first <;> cases side <;> simp_all
      subst side
      have different : (!first)≠first := by cases first <;> decide
      simpa [numberSide,different,CoupledReturnProfiles291.sideOrder,p] using large
  let n0:=fun side=>CoupledReturnProfiles291.baseline m p (numberSide first side)
  let free:=fun side=>CoupledReturnProfiles291.free m p (numberSide first side)
  have profiles:=fun side=>CoupledReturnProfiles291.reserves lower upper admissible (numberSide first side)
  have room : ∀ side,n0 side+R0 m p≤(frame.clean side).length := by
    intro side
    have enough:=sideLower side
    have markRoom: R0 m p≤CoupledReturnProfiles291.sideOrder m p (numberSide first side):=(profiles side).1
    change (CoupledReturnProfiles291.sideOrder m p (numberSide first side)-R0 m p)+R0 m p≤_
    rw [Nat.sub_add_cancel markRoom]
    exact enough
  exact ⟨first,sideLower,CoupledReturnFactory291.build lower upper F frame spine
    (CoupledReturnProfiles291.g_upper lower upper admissible) n0 free room (fun side=>(profiles side).2)⟩

theorem recruit {m : Nat} (lower : 291≤m) (upper : m≤700)
    (colour : EdgeColouring (8*m+1)) (symmetric : ∀ x y,colour x y=colour y x)
    (cycleFree : ¬MonochromaticCycle (2*m+1) colour) :
    ∃ F : ActualSaturatedStage291.StageData colour,
      ∃ frame : CleanCut colour F.red F.green F.blue (cut F) (outer F)
        (2*g m (outer F).length-3),
        ∃ first : Bool,(∀ side,CoupledReturnProfiles291.sideOrder m (outer F).length (numberSide first side)≤(frame.clean side).length) ∧
      Nonempty (CoupledReturnFactory291.Factory F frame
          (fun side=>CoupledReturnProfiles291.free m (outer F).length (numberSide first side))) := by
  obtain ⟨F,frame,⟨spine⟩⟩:=ActualCoupledRecruitment291.recruit lower upper colour symmetric cycleFree
  obtain ⟨first,sideLower,factory⟩:=build lower upper F frame spine
  exact ⟨F,frame,first,sideLower,factory⟩

#print axioms numberSide_not
#print axioms build
#print axioms recruit
end Erdos556External.ActualCoupledFactory291
