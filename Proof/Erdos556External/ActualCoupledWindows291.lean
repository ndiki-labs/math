module
import all Erdos556External.CoupledWindowRounds291

/-! Private R70 actual colouring-to-four-round transfer, Christian Hissibini.
r85 coupled orders: reorder the two ENTIRE actual clean lists solely to
index the certified numeric bounds. The original pool, common witness W,
exterior and parameters stay fixed. No path/family/profile is supplied.
NoCycle is still explicit; forest contradiction remains downstream.
-/
namespace Erdos556External.ActualCoupledWindows291
open Erdos556 DominantBudgetRecruitment BipartiteLayerTransport FanPathReturns
open CoupledAdaptiveFrame291 CoupledFirstWindow291 CoupledWindowRounds291
open CoupledRecruitmentProfiles291 (g)
open ActualCoupledFactory291 (numberSide)
set_option autoImplicit false

def realSide (first numeric : Bool) : Bool := if numeric then !first else first

theorem number_real (first numeric : Bool) : numberSide first (realSide first numeric)=numeric := by
  cases first <;> cases numeric <;> decide

theorem real_number (first side : Bool) : realSide first (numberSide first side)=side := by
  cases first <;> cases side <;> decide

structure Data {m : Nat} {colour : EdgeColouring (8*m+1)}
    (F : ActualSaturatedStage291.StageData colour)
    (frame : CleanCut colour F.red F.green F.blue (cut F) (outer F)
      (2*g m (outer F).length-3)) (first : Bool)
    (factory : CoupledReturnFactory291.Factory F frame
      (fun side=>CoupledReturnProfiles291.free m (outer F).length (numberSide first side))) where
  other : Fin 3
  choice : (factory.spine.chosen=F.red ∧ other=F.green) ∨ (factory.spine.chosen=F.green ∧ other=F.red)
  context : Context m (outer F).length colour factory.spine.chosen other factory.spine.W
    (fun numeric=>frame.clean (realSide first numeric))
  rounds : StageFamilies colour factory.spine.chosen other factory.spine.W
    (fun numeric=>frame.clean (realSide first numeric)) 3

theorem build {m : Nat} (lower : 291≤m) (upper : m≤700)
    {colour : EdgeColouring (8*m+1)} (F : ActualSaturatedStage291.StageData colour)
    (frame : CleanCut colour F.red F.green F.blue (cut F) (outer F)
      (2*g m (outer F).length-3)) (first : Bool)
    (sideLower : ∀ side,CoupledReturnProfiles291.sideOrder m (outer F).length
      (numberSide first side)≤(frame.clean side).length)
    (factory : CoupledReturnFactory291.Factory F frame
      (fun side=>CoupledReturnProfiles291.free m (outer F).length (numberSide first side)))
    (cycleFree : ¬MonochromaticCycle (2*m+1) colour) : Nonempty (Data F frame first factory) := by
  classical
  obtain ⟨initial⟩:=CoupledFirstWindow291.build lower upper F frame first factory cycleFree
  let p:=(outer F).length
  let supports:=fun numeric=>frame.clean (realSide first numeric)
  have admissible:=CoupledRecruitmentProfiles291.actual_admissible lower upper F
  have guards:=CoupledReturnProfiles291.valid lower upper admissible
  have palette (x y : Fin (8*m+1)) (edge : colour x y=F.red ∨ colour x y=F.green) :
      colour x y=factory.spine.chosen ∨ colour x y=initial.other := by
    rcases initial.choice with ⟨hc,ho⟩|⟨hc,ho⟩
    · simpa only [hc,ho] using edge
    · simpa only [hc,ho] using edge.symm
  have nd : (supports false++supports true).Nodup := by
    cases first
    · simpa [supports,realSide,pool] using frame.distinct
    · have swapped : (frame.clean true++frame.clean false).Nodup :=
        List.perm_append_comm.nodup_iff.mpr frame.distinct
      simpa [supports,realSide] using swapped
  let context : Context m p colour factory.spine.chosen initial.other factory.spine.W supports := {
    lowerM:=by omega
    cap:=guards.1.1
    symmetric:=F.symmetric
    cycleFree:=cycleFree
    distinct:=nd
    lower:=fun side=>by simpa only [number_real] using sideLower (realSide first side)
    wi:=factory.spine.injective
    outside:=by
      intro side x hx j
      obtain ⟨a,equal⟩:=factory.spine.inJ j
      rw [equal]
      apply frame.outside x _ a
      change x∈frame.clean false++frame.clean true
      cases actual : realSide first side
      · exact List.mem_append_left _ (by simpa only [supports,actual] using hx)
      · exact List.mem_append_right _ (by simpa only [supports,actual] using hx)
    insidePalette:=fun side x hx y hy ne=>palette x y (frame.internalPalette (realSide first side) x hx y hy ne)
    cutPalette:=by
      intro side x hx j
      obtain ⟨a,equal⟩:=factory.spine.inJ j
      rw [equal]
      exact palette x _ (frame.cutPalette (realSide first side) x hx a) }
  have each : ∀ side,∃ labels : Fin (CoupledReturnProfiles291.initial m p side) → Fin (8*m+1),
      Function.Injective labels ∧ (∀ i,labels i∈supports side) ∧
      ∀ i,(missing colour initial.other factory.spine.W (labels i)).length≤1 := by
    intro side
    have raw : ∃ labels : Fin (CoupledReturnProfiles291.initial m p (numberSide first (realSide first side))) → Fin (8*m+1),
        Function.Injective labels ∧ (∀ i,labels i∈supports side) ∧
        ∀ i,(missing colour initial.other factory.spine.W (labels i)).length≤1 :=
      ⟨initial.family.labels (realSide first side),initial.family.injective (realSide first side),
        initial.family.inside (realSide first side),initial.family.defects (realSide first side)⟩
    rw [number_real first side] at raw
    exact raw
  let base : Family colour initial.other factory.spine.W supports (CoupledReturnProfiles291.initial m p) 1 := {
    labels:=fun side=>Classical.choose (each side)
    injective:=fun side=>(Classical.choose_spec (each side)).1
    inside:=fun side=>(Classical.choose_spec (each side)).2.1
    defects:=fun side=>(Classical.choose_spec (each side)).2.2 }
  obtain ⟨rounds⟩:=four_rounds context guards base
  exact ⟨{other:=initial.other,choice:=initial.choice,context:=context,rounds:=rounds}⟩

theorem recruit {m : Nat} (lower : 291≤m) (upper : m≤700)
    (colour : EdgeColouring (8*m+1)) (symmetric : ∀ x y,colour x y=colour y x)
    (cycleFree : ¬MonochromaticCycle (2*m+1) colour) :
    ∃ F : ActualSaturatedStage291.StageData colour,
      ∃ frame : CleanCut colour F.red F.green F.blue (cut F) (outer F)
        (2*g m (outer F).length-3),
        ∃ first : Bool,∃ factory : CoupledReturnFactory291.Factory F frame
          (fun side=>CoupledReturnProfiles291.free m (outer F).length (numberSide first side)),
          Nonempty (Data F frame first factory) := by
  obtain ⟨F,frame,first,sideLower,⟨factory⟩⟩:=ActualCoupledFactory291.recruit lower upper colour symmetric cycleFree
  exact ⟨F,frame,first,factory,build lower upper F frame first sideLower factory cycleFree⟩

#print axioms number_real
#print axioms real_number
#print axioms build
#print axioms recruit
end Erdos556External.ActualCoupledWindows291
