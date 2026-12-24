module
import all Erdos556External.ActualCoupledFactory291
import all Erdos556External.CoupledShortPath291
import all Erdos556External.FanWindowRecruitment

/-! Private R70 actual first families, Christian Hissibini.
Source r85 initial free paths and failed disjoint windows. Recruit paths
using the exact qualified R69 domain, consume real reserved returns, and
deduce actual opposite-colour fans under NoCycle. Only the anchor family
and its necessary defect property are retained; later rounds do not need
the original path as stored data. Consumer unequal iterated windows ->
CoupledOddBand291, still OPEN. No helper admission or Ramsey claim.
-/
namespace Erdos556External.CoupledFirstWindow291
open Erdos556 Erdos556Splices BipartiteLayerTransport DominantBudgetRecruitment
open CommonNeighbourPools ReserveWindow798 ActualTailReturnFactory FanPathReturns
open CoupledAdaptiveFrame291
open CoupledRecruitmentProfiles291 (g R0)
open ActualCoupledFactory291 (numberSide)
set_option autoImplicit false
set_option maxRecDepth 16384

structure Family {N k : Nat} (colour : EdgeColouring N) (c : Fin 3) (W : Fin k → Fin N)
    (supports : Bool → List (Fin N)) (b : Bool → Nat) (h : Nat) where
  labels : (side : Bool) → Fin (b side) → Fin N
  injective : ∀ side,Function.Injective (labels side)
  inside : ∀ side i,labels side i∈supports side
  defects : ∀ side i,(missing colour c W (labels side i)).length≤h

structure InitialData {m : Nat} {colour : EdgeColouring (8*m+1)}
    (F : ActualSaturatedStage291.StageData colour)
    (frame : CleanCut colour F.red F.green F.blue (cut F) (outer F)
      (2*g m (outer F).length-3)) (first : Bool)
    (factory : CoupledReturnFactory291.Factory F frame
      (fun side=>CoupledReturnProfiles291.free m (outer F).length (numberSide first side))) where
  other : Fin 3
  choice : (factory.spine.chosen=F.red ∧ other=F.green) ∨ (factory.spine.chosen=F.green ∧ other=F.red)
  family : Family colour other factory.spine.W frame.clean
    (fun side=>CoupledReturnProfiles291.initial m (outer F).length (numberSide first side)) 1

noncomputable def freeVertices {m : Nat} {colour : EdgeColouring (8*m+1)}
    {F : ActualSaturatedStage291.StageData colour}
    {frame : CleanCut colour F.red F.green F.blue (cut F) (outer F)
      (2*g m (outer F).length-3)} {free : Bool → Nat}
    (factory : CoupledReturnFactory291.Factory F frame free) (side : Bool) :=
  DistinctRepresentatives.available
    (freePool (pool frame.clean) factory.spine.banned (sideTest frame.clean side)) (factory.reserve side)

theorem free_subset {m : Nat} {colour : EdgeColouring (8*m+1)}
    {F : ActualSaturatedStage291.StageData colour}
    {frame : CleanCut colour F.red F.green F.blue (cut F) (outer F)
      (2*g m (outer F).length-3)} {free : Bool → Nat}
    (factory : CoupledReturnFactory291.Factory F frame free) (side : Bool) :
    freeVertices factory side⊆frame.clean side := by
  intro x hx
  have available:=(DistinctRepresentatives.mem_available x _ _).mp hx
  have info:=(mem_freePool _ _ _ x).mp available.1
  exact of_decide_eq_true info.2.2

theorem free_distinct {m : Nat} {colour : EdgeColouring (8*m+1)}
    {F : ActualSaturatedStage291.StageData colour}
    {frame : CleanCut colour F.red F.green F.blue (cut F) (outer F)
      (2*g m (outer F).length-3)} {free : Bool → Nat}
    (factory : CoupledReturnFactory291.Factory F frame free) (side : Bool) :
    (freeVertices factory side).Nodup := (freePool_distinct _ _ _ frame.distinct).filter _

theorem build {m : Nat} (lower : 291≤m) (upper : m≤700)
    {colour : EdgeColouring (8*m+1)} (F : ActualSaturatedStage291.StageData colour)
    (frame : CleanCut colour F.red F.green F.blue (cut F) (outer F)
      (2*g m (outer F).length-3)) (first : Bool)
    (factory : CoupledReturnFactory291.Factory F frame
      (fun side=>CoupledReturnProfiles291.free m (outer F).length (numberSide first side)))
    (cycleFree : ¬MonochromaticCycle (2*m+1) colour) : Nonempty (InitialData F frame first factory) := by
  classical
  let p:=(outer F).length
  let W:=factory.spine.W
  let chosen:=factory.spine.chosen
  let other:=if chosen=F.red then F.green else F.red
  have choices : (chosen=F.red ∧ other=F.green) ∨ (chosen=F.green ∧ other=F.red) := by
    rcases factory.spine.choice with red|green
    · exact Or.inl ⟨red,by simp [other,chosen,red]⟩
    · exact Or.inr ⟨green,by simp [other,chosen,green,Ne.symm F.rg]⟩
  have switch (x y : Fin (8*m+1)) (edge : colour x y=F.red ∨ colour x y=F.green) :
      colour x y=chosen ∨ colour x y=other := by
    rcases choices with ⟨hc,ho⟩|⟨hc,ho⟩
    · simpa only [hc,ho] using edge
    · simpa only [hc,ho] using edge.symm
  have admissible:=CoupledRecruitmentProfiles291.actual_admissible lower upper F
  have guards:=CoupledReturnProfiles291.valid lower upper admissible
  have fullSum : CoupledRecruitmentProfiles291.cutSum m p≤(pool frame.clean).length :=
    (correlated_clean_bounds F frame).1
  have recruitment:=CoupledRecruitmentProfiles291.contracts lower upper admissible fullSum
  have three : 3≤g m p := by
    have hp : CoupledRecruitmentProfiles291.cover m p+6≤g m p:=recruitment.pivotRoom
    omega
  have length : CoupledReturnProfiles291.gap m p+2*g m p=2*m+1 := by
    have cap : g m p≤m:=guards.1.1
    unfold CoupledReturnProfiles291.gap
    omega
  have each : ∀ side,∃ anchors : Fin (CoupledReturnProfiles291.initial m p (numberSide first side)) → Fin (8*m+1),
      Function.Injective anchors ∧ (∀ i,anchors i∈frame.clean side) ∧
      ∀ i,(missing colour other W (anchors i)).length≤1 := by
    intro side
    let n:=numberSide first side
    let D:=CoupledReturnProfiles291.gap m p
    let u:=CoupledReturnProfiles291.pathOrder m (CoupledReturnProfiles291.free m p n) D
    obtain ⟨twentySix,ratio,orderUpper,stock,window,short,_⟩:=guards.2.1 n
    have freeSize : (freeVertices factory side).length=CoupledReturnProfiles291.free m p n:=factory.freeSize side
    have palette : ∀ x∈freeVertices factory side,∀ y∈freeVertices factory side,x≠y →
        colour x y=chosen ∨ colour x y=other := by
      intro x hx y hy ne
      exact switch x y (frame.internalPalette side x (free_subset factory side hx) y (free_subset factory side hy) ne)
    obtain ⟨path,pathInside⟩:=CoupledShortPath291.path_on_actual_list (by omega) twentySix orderUpper ratio
      (freeVertices factory side) (free_distinct factory side) (by rw [freeSize];exact stock)
      colour F.symmetric chosen other palette cycleFree
    have ready : CoupledReturnFactory291.Ready D colour chosen W (freeVertices factory side):=factory.returns side
    have returns : ∀ i : Fin (u-D),
        OddWindows.TwoAttachments (fun x y=>colour x y=chosen) W (path.vertex (OddWindows.left i)) →
        OddWindows.TwoAttachments (fun x y=>colour x y=chosen) W (path.vertex (OddWindows.right i)) →
        Nonempty (OddReturn.ReturnFor colour chosen (path.window (D:=D) i) W) := by
      intro i left right
      obtain ⟨a,b,ab,enter,_⟩:=left
      obtain ⟨c,d,cd,exitC,exitD⟩:=right
      have supported : ∀ j,(path.window (D:=D) i).vertex j∈freeVertices factory side := fun j=>pathInside _
      have ends:=path.window_ends (D:=D) i
      by_cases fresh : c≠a
      · apply ready (path.window (D:=D) i) supported c a fresh
        · rw [ends.2];exact exitC
        · rw [ends.1];exact (F.symmetric _ _).trans enter
      · have same : c=a:=Classical.not_not.mp fresh
        apply ready (path.window (D:=D) i) supported d a (fun eq=>cd (same.trans eq.symm))
        · rw [ends.2];exact exitD
        · rw [ends.1];exact (F.symmetric _ _).trans enter
    have cut : ∀ j k,colour (path.vertex j) (W k)=other ∨ colour (path.vertex j) (W k)=chosen := by
      intro j k
      obtain ⟨a,equal⟩:=factory.spine.inJ k
      have atW : W k=frame.labels a:=equal
      rw [atW]
      exact (switch _ _ (frame.cutPalette side _ (free_subset factory side (pathInside j)) a)).symm
    obtain ⟨anchors,injective,_,fans,_,ends⟩:=OddReturn.redAnchorsOfCycleFree
      other chosen path W window short (show 0<g m p from by omega) length cycleFree returns cut (fun _=>False) (fun _ h=>h)
    refine ⟨anchors,injective,?_,?_⟩
    · intro i
      apply free_subset factory side
      rcases ends i with start|finish
      · rw [start];exact pathInside _
      · rw [finish];exact pathInside _
    · intro i
      obtain ⟨exceptional,fan⟩:=fans i
      have subset : missing colour other W (anchors i)⊆[exceptional] := by
        intro j hj
        have absent:=(mem_missing colour other W _ j).mp hj
        have same : j=exceptional := by
          by_contra ne
          exact absent (fan j ne)
        simpa using same
      have count:=(List.Nodup.length_le_of_subset ((List.nodup_finRange (g m p)).filter (fun j=>decide (colour (anchors i) (W j)≠other)))) subset
      simpa only [FanPathReturns.missing,List.length_cons,List.length_nil] using count
  let anchors:=fun side=>Classical.choose (each side)
  have spec:=fun side=>Classical.choose_spec (each side)
  exact ⟨{
    other:=other
    choice:=choices
    family:={
      labels:=anchors
      injective:=fun side=>(spec side).1
      inside:=fun side=>(spec side).2.1
      defects:=fun side=>(spec side).2.2} }⟩

#print axioms build
end Erdos556External.CoupledFirstWindow291
