module
import all Erdos556External.CoupledRecruitmentProfiles291
import all Erdos556External.CoupledOrder291

/-! Private R70 actual graph recruitment, Christian Hissibini.
Source r85 coupled orders. Recruit F,J, clique caps, low-family caps,
the SAME actual witness order, fresh high pivots and old weak anchors
directly from the colouring. No graph/path/profile/cap/density/stability
is supplied to recruit. NoCycle stays explicit: this is the spine consumed
by the still-open reserve/window/packet closure, not a Ramsey theorem.
-/
namespace Erdos556External.ActualCoupledRecruitment291
open Erdos556 Erdos556Splices BipartiteLayerTransport DominantBudgetRecruitment
open CommonNeighbourPools ReserveWindow798 SevenPivotOrder ActualTailReturnFactory
open CoupledAdaptiveFrame291
open CoupledRecruitmentProfiles291 (g rho cover R0)
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 8000000

structure Spine {m : Nat} {colour : EdgeColouring (8*m+1)}
    (F : ActualSaturatedStage291.StageData colour)
    (frame : CleanCut colour F.red F.green F.blue (cut F) (outer F)
      (2*g m (outer F).length-3)) where
  chosen : Fin 3
  choice : chosen=F.red ∨ chosen=F.green
  cliqueBound : ∀ side (xs : List (Fin (8*m+1))) c,c=F.red ∨ c=F.green →
    xs.Nodup → xs ⊆ frame.clean side →
    (∀ x∈xs,∀ y∈xs,x≠y → colour x y=c) → xs.length<SourceParityAttachments798.cliqueCeiling m
  W : Fin (g m (outer F).length) → Fin (8*m+1)
  injective : Function.Injective W
  inJ : ∀ i,∃ j,W i=frame.labels j
  majority : ∀ i,(pool frame.clean).length≤2*(neighbours (pool frame.clean) colour chosen (W i)).length
  high : Fin (g m (outer F).length) → Prop
  highDegree : ∀ i,high i → 2000*(neighbours (pool frame.clean) colour chosen (W i)).length>
    1000*(pool frame.clean).length+2*rho m (outer F).length*m
  block : ∀ i,i.val<7 → high i
  banned : List (Fin (8*m+1))
  bannedDistinct : banned.Nodup
  bannedBudget : banned.length≤R0 m (outer F).length
  base : Fin (g m (outer F).length) → Option (Fin (8*m+1))
  baseDistinct : ∀ i j x,base i=some x → base j=some x → i=j
  baseBanned : ∀ i x,base i=some x → x∈banned
  baseMember : ∀ i x,base i=some x →
    x∈common (pool frame.clean) colour chosen (W i) (W (next i))
  strong : ∀ i,base i=none → 2*m-g m (outer F).length+1≤
    (common (pool frame.clean) colour chosen (W i) (W (next i))).length

private theorem clique_bounds {m : Nat} {colour : EdgeColouring (8*m+1)}
    (F : ActualSaturatedStage291.StageData colour)
    (frame : CleanCut colour F.red F.green F.blue (cut F) (outer F)
      (2*g m (outer F).length-3))
    (P : CoupledRecruitmentProfiles291.Contracts m (outer F).length (pool frame.clean).length)
    (many : 2*g m (outer F).length-1≤(List.ofFn frame.labels).length)
    (cycleFree : ¬MonochromaticCycle (2*m+1) colour) :
    ∀ side (xs : List (Fin (8*m+1))) c,c=F.red ∨ c=F.green → xs.Nodup → xs⊆frame.clean side →
      (∀ x∈xs,∀ y∈xs,x≠y → colour x y=c) → xs.length<SourceParityAttachments798.cliqueCeiling m := by
  let labels := List.ofFn frame.labels
  have sideSizes := (correlated_clean_bounds F frame).2.1
  have apart : ∀ side,∀ a∈frame.clean side,∀ b∈frame.clean (!side),a≠b := by
    have split := (List.nodup_append.mp frame.distinct).2.2
    intro side a ha b hb
    cases side
    · exact split a ha b hb
    · exact (split b hb a ha).symm
  have outsideJ : ∀ side,∀ w∈labels,∀ x∈frame.clean side++frame.clean (!side),w≠x := by
    intro side w hw x hx
    obtain ⟨j,rfl⟩ := List.mem_ofFn.mp hw
    have member : x∈pool frame.clean := by
      cases side <;> rcases List.mem_append.mp hx with first|last
      · exact List.mem_append_left _ first
      · exact List.mem_append_right _ last
      · exact List.mem_append_right _ first
      · exact List.mem_append_left _ last
    exact (frame.outside x member j).symm
  have palettes : ∀ side,∀ x∈frame.clean side,∀ w∈labels,
      colour x w=F.red ∨ colour x w=F.green := by
    intro side x hx w hw
    obtain ⟨j,rfl⟩ := List.mem_ofFn.mp hw
    exact frame.cutPalette side x hx j
  intro side xs c choice distinct subset clique
  apply Nat.lt_of_not_ge
  intro large
  rcases choice with first|last
  · exact CoupledClique291.exclude_large_clique _ _ P.clique (frame.clean side) (frame.clean (!side))
      labels (frame.eachDistinct side) (frame.eachDistinct (!side)) (List.nodup_ofFn.mpr frame.injective)
      (apart side) (outsideJ side) (sideSizes side) (sideSizes (!side)) many colour F.symmetric F.red F.green F.rg
      (frame.internalPalette side) (frame.internalPalette (!side)) (palettes side) (palettes (!side))
      cycleFree xs distinct subset (fun x hx y hy ne => (clique x hx y hy ne).trans first) large
  · exact CoupledClique291.exclude_large_clique _ _ P.clique (frame.clean side) (frame.clean (!side))
      labels (frame.eachDistinct side) (frame.eachDistinct (!side)) (List.nodup_ofFn.mpr frame.injective)
      (apart side) (outsideJ side) (sideSizes side) (sideSizes (!side)) many colour F.symmetric F.green F.red F.rg.symm
      (fun x hx y hy ne => (frame.internalPalette side x hx y hy ne).symm)
      (fun x hx y hy ne => (frame.internalPalette (!side) x hx y hy ne).symm)
      (fun x hx w hw => (palettes side x hx w hw).symm)
      (fun x hx w hw => (palettes (!side) x hx w hw).symm)
      cycleFree xs distinct subset (fun x hx y hy ne => (clique x hx y hy ne).trans last) large

theorem build {m : Nat} (lower : 291≤m) (upper : m≤700)
    {colour : EdgeColouring (8*m+1)} (F : ActualSaturatedStage291.StageData colour)
    (frame : CleanCut colour F.red F.green F.blue (cut F) (outer F)
      (2*g m (outer F).length-3))
    (cycleFree : ¬MonochromaticCycle (2*m+1) colour) : Nonempty (Spine F frame) := by
  classical
  let p := (outer F).length
  let vertices := pool frame.clean
  let labels := List.ofFn frame.labels
  have bounds := correlated_clean_bounds F frame
  have sumBound : CoupledRecruitmentProfiles291.cutSum m p≤vertices.length := bounds.1
  let P := CoupledRecruitmentProfiles291.contracts lower upper
    (CoupledRecruitmentProfiles291.actual_admissible lower upper F) sumBound
  have positive : 0<g m p := by
    have room : cover m p+6≤g m p := P.pivotRoom
    omega
  have many : 2*g m p-1≤labels.length := by
    have h := frame.many
    have room := P.pivotRoom
    simp only [labels,List.length_ofFn]
    change 2*g m p-3+2≤frame.order at h
    omega
  have cliqueBound := clique_bounds F frame P many cycleFree
  let bit : Fin 2 → Bool := fun i => if i=0 then false else true
  let ss : Fin 2 → List (Fin (8*m+1)) := fun i => frame.clean (bit i)
  have apart : Disjoint (ss 0) (ss 1) := (List.nodup_append.mp frame.distinct).2.2
  have poolMember (side : Bool) (x : Fin (8*m+1)) (hx : x∈frame.clean side) : x∈vertices := by
    cases side
    · exact List.mem_append_left _ hx
    · exact List.mem_append_right _ hx
  have cutPalette : ∀ i,∀ x∈ss i,∀ w∈labels,colour x w=F.red ∨ colour x w=F.green := by
    intro i x hx w hw
    obtain ⟨j,rfl⟩ := List.mem_ofFn.mp hw
    exact frame.cutPalette (bit i) x hx j
  have outsideJ : ∀ i,∀ w∈labels,∀ x∈ss i,w≠x := by
    intro i w hw x hx
    obtain ⟨j,rfl⟩ := List.mem_ofFn.mp hw
    exact (frame.outside x (poolMember (bit i) x hx) j).symm
  have cutUpper : vertices.length≤6*m+2 := by
    have left:=bounds.2.2 false
    have right:=bounds.2.2 true
    simp only [vertices,pool,List.length_append]
    omega
  obtain ⟨capR,capG⟩ := CoupledLowCaps291.both_low_family_caps _ _ _ _ _ _ _ ss P.lowCaps labels
    (fun i => frame.eachDistinct (bit i)) apart (fun i => bounds.2.1 (bit i)) cutUpper
    colour F.symmetric F.red F.green F.rg outsideJ (fun i => frame.internalPalette (bit i)) cutPalette
    (fun i => cliqueBound (bit i)) cycleFree
  have bicolour : ∀ w∈labels,∀ x∈vertices,colour w x=F.red ∨ colour w x=F.green := by
    intro w hw x hx
    rw [F.symmetric w x]
    obtain ⟨j,rfl⟩ := List.mem_ofFn.mp hw
    rcases List.mem_append.mp hx with left|right
    · exact frame.cutPalette false x left j
    · exact frame.cutPalette true x right j
  obtain ⟨chosen,pivots,remaining,choice,pivotSize,witnessSize,witnessDistinct,subset,majority,highDegree⟩ :=
    CoupledOrder291.recruit_witnesses m (rho m p) (g m p) (cover m p) positive P.pivotRoom P.recruitRoom
      vertices labels (List.nodup_ofFn.mpr frame.injective) colour F.red F.green F.rg bicolour capR capG many
  let good := fun u v => u≠v ∧ 2*m-g m p+1≤(common vertices colour chosen u v).length
  obtain ⟨paths,pathCover,few⟩ := CoupledIncidence291.strong_path_cover vertices
    (fun w x => decide (colour w x=chosen)) remaining (List.nodup_append.mp witnessDistinct).2.1
    (2*m-g m p) (cover m p) (CoupledRecruitmentProfiles291.coverTangent m p)
    P.coverBound P.coverTangentBound P.coverRoom
    (fun w hw => majority w (List.mem_append_right pivots hw)) P.coverMargin
  obtain ⟨W,t,weak,WDistinct,WFamily,budget,weakDistinct,incident,coverage,block⟩ :=
    CoupledOrder291.recruit_order (good:=good) (fun x => x∈pivots) pivots remaining
      (g m p) (cover m p) P.coverPositive witnessSize witnessDistinct pivotSize (fun _ hx => hx) paths pathCover few
  have memberW (i) : W i∈pivots++remaining := WFamily.mem_iff.mp (List.mem_ofFn.mpr ⟨i,rfl⟩)
  have inJ (i) : ∃ j,W i=frame.labels j := by
    have member := subset (memberW i)
    obtain ⟨j,equal⟩ := List.mem_ofFn.mp member
    exact ⟨j,equal.symm⟩
  let choices := fun j : Fin t => common vertices colour chosen (W (weak j)) (W (next (weak j)))
  have enough : ∀ j,t≤(choices j).length := by
    intro j
    have bound : rho m p*m/1000+1≤(choices j).length := by
      rcases incident j with left|right
      · apply one_pivot_codegree vertices colour chosen _ _ (rho m p) m
        · have h:=highDegree _ left;simp only [Nat.mul_assoc] at h;omega
        · exact majority _ (memberW _)
      · have h:=one_pivot_codegree vertices colour chosen (W (next (weak j))) (W (weak j))
          (rho m p) m (by have h:=highDegree _ right;simp only [Nat.mul_assoc] at h;omega)
          (majority _ (memberW _))
        have same : common vertices colour chosen (W (next (weak j))) (W (weak j))=
            common vertices colour chosen (W (weak j)) (W (next (weak j))) := by
          apply List.filter_congr
          intro x _
          exact Bool.and_comm _ _
        rw [same] at h
        exact h
    have room:=P.oldRoom
    change t≤2*cover m p+6 at budget
    change 2*cover m p+6≤rho m p*m/1000+1 at room
    omega
  obtain ⟨banned,base,bannedDistinct,removed,baseDistinct,baseBanned,baseMember,absent⟩ :=
    OldAnchorRecruitment.allocate_indexed weak weakDistinct choices
      (fun j => common_distinct vertices colour chosen _ _ frame.distinct) enough
  refine ⟨{
    chosen := chosen
    choice := choice
    cliqueBound := cliqueBound
    W := W
    injective := WDistinct
    inJ := inJ
    majority := fun i => majority _ (memberW i)
    high := fun i => W i∈pivots
    highDegree := fun i hi => highDegree _ hi
    block := block
    banned := banned
    bannedDistinct := bannedDistinct
    bannedBudget := by change banned.length≤2*cover m p+6;omega
    base := base
    baseDistinct := baseDistinct
    baseBanned := baseBanned
    baseMember := by
      intro i x hx
      obtain ⟨j,equal,member⟩ := baseMember i x hx
      simpa only [choices,equal] using member
    strong := ?_ }⟩
  intro i hi
  change 2*m-g m p+1≤(common vertices colour chosen (W i) (W (next i))).length
  have notWeak := (absent i).mp hi
  by_contra small
  have failure : ¬good (W i) (W (next i)) := by intro h;have bound:=h.2;omega
  obtain ⟨j,equal⟩:=coverage i failure
  exact notWeak j equal

theorem recruit {m : Nat} (lower : 291≤m) (upper : m≤700)
    (colour : EdgeColouring (8*m+1)) (symmetric : ∀ x y,colour x y=colour y x)
    (cycleFree : ¬MonochromaticCycle (2*m+1) colour) :
    ∃ F : ActualSaturatedStage291.StageData colour,
      ∃ frame : CleanCut colour F.red F.green F.blue (cut F) (outer F)
        (2*g m (outer F).length-3),Nonempty (Spine F frame) := by
  obtain ⟨F,frame,_⟩:=ActualAdaptiveJ291.recruit lower upper colour symmetric cycleFree
  exact ⟨F,frame,build lower upper F frame cycleFree⟩

#print axioms build
#print axioms recruit
end Erdos556External.ActualCoupledRecruitment291
