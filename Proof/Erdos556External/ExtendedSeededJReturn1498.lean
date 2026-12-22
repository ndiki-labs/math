module
import all Erdos556External.ExtendedSixPathRecruitment1498

/-! Private necessary coupled two-seed closure. Christian Hissibini.
r85 BLOC2-SEUIL-798 uses the exact forest and singleton inequalities;
the false sufficient uniform-tail3m<=5M+5 bound is never assumed.
Only source-normalized seeds are branch assumptions; all paths,
truncations, singletons and seam witnesses are physically recruited.
-/
namespace Erdos556External.ExtendedSeededJReturn1498
open Erdos556 Erdos556Splices DominantBudgetRecruitment
open ActualFullClasses FanPathReturns DistinctRepresentatives ReserveWindow798
open DisjointSixPaths TailSixPathRecruitment
set_option autoImplicit false

private theorem side_union {V : Type} (clean A : Bool → List V)
    (distinct : (clean false++clean true).Nodup) (subset : ∀ s,A s⊆clean s)
    (side : Bool) (x : V) (inside : x∈clean side) :
    x∈A false++A true ↔ x∈A side := by
  have apart := (List.nodup_append.mp distinct).2.2
  cases side
  · constructor
    · intro member
      rcases List.mem_append.mp member with here|there
      · exact here
      · exact False.elim (apart x inside x (subset true there) rfl)
    · exact List.mem_append_left _
  · constructor
    · intro member
      rcases List.mem_append.mp member with there|here
      · exact False.elim (apart x (subset false there) x inside rfl)
      · exact here
    · exact List.mem_append_right _

private theorem union_distinct {V : Type} (clean A : Bool → List V)
    (distinct : (clean false++clean true).Nodup) (each : ∀ s,(A s).Nodup)
    (subset : ∀ s,A s⊆clean s) : (A false++A true).Nodup := by
  exact List.nodup_append.mpr ⟨each false,each true,
    fun x hx y hy => (List.nodup_append.mp distinct).2.2 x (subset false hx) y (subset true hy)⟩

theorem seeded_profile {m e w : Nat} (lowerM : 1323≤m) (upperM : m≤1498)
    (odd : e=1 ∨ e=3)
    (window : w=witnessOrder m-6 ∨ w=witnessOrder m-4) :
    let h := (2*m+1-2*w-e)/2
    e+2*h+2*w=2*m+1 ∧ h≤3*ExtendedCoupledProfiles1498.number m ∧
      (h+2)/3+1≤w ∧ h+w+1≤2*ExtendedCoupledProfiles1498.margin m := by
  obtain ⟨_,_,_,_,_,_,_,_,forest,singletons,stocks,_⟩ :=
    (ExtendedCoupledProfiles1498.valid_profile lowerM upperM).2.2.2
  have gapBalance : gap m+2*witnessOrder m=2*m+1 := by unfold gap witnessOrder;omega
  rcases odd with rfl|rfl <;> rcases window with window|window <;> dsimp only <;> omega

/-- Source-normalized seeds are the only branch assumptions. In
particular, no even path, forest, singleton reserve or matching is
supplied. Both seeds may intersect; only their union is banned before
extracting the even paths. -/
theorem close_if_both_seeds {N m : Nat} (lowerM : 1323≤m) (upperM : m≤1498)
    (colour : EdgeColouring N) (symmetric : ∀ x y,colour x y=colour y x)
    (red green blue : Fin 3) (different : red≠green)
    (sides : Bool → List (Fin N)) (exterior : List (Fin N))
    (frame : CleanCut colour red green blue sides exterior (CoreBudgetTail.cutoff m))
    (F : CoupledReturnFactory798.Factory frame) (first : CoupledFirstWindow798.FirstData F)
    (windows : ExtendedWindowIterations1498.Data first)
    (redSeed : ∃ side,AbsentSeedStructure.Seed colour first.other
      (lowContacts colour F.chosen F.W 3 (frame.clean side)) (frame.clean side))
    (greenSeed : ∃ side,AbsentSeedStructure.Seed colour F.chosen
      (lowContacts colour first.other F.W 2 (frame.clean side)) (frame.clean side)) :
    MonochromaticCycle (2*m+1) colour := by
  classical
  let Fs := fun side => lowContacts colour first.other F.W 2 (frame.clean side)
  let Us := fun side => lowContacts colour F.chosen F.W 3 (frame.clean side)
  let allF := Fs false++Fs true
  let allU := Us false++Us true
  let colourPart := part colour first.other F.W frame.clean
  let colourPreference := preferred first.other
  obtain ⟨stocks,fDefects,uDefects,classApart⟩ := ExtendedFullClasses1498.from_iterations colour red green blue sides exterior frame F first windows
  have fSub : ∀ side,Fs side⊆frame.clean side := by
    intro side x hx;exact ((mem_lowContacts colour first.other F.W 2 (frame.clean side) x).mp hx).1
  have uSub : ∀ side,Us side⊆frame.clean side := by
    intro side x hx;exact ((mem_lowContacts colour F.chosen F.W 3 (frame.clean side) x).mp hx).1
  have fND : ∀ side,(Fs side).Nodup := fun side => (frame.eachDistinct side).filter _
  have uND : ∀ side,(Us side).Nodup := fun side => (frame.eachDistinct side).filter _
  have fullApart : ∀ x∈allF,∀ y∈allU,x≠y := by
    intro x hx y hy
    rcases List.mem_append.mp hx with xf|xt <;> rcases List.mem_append.mp hy with yf|yt
    · exact classApart false false x xf y yf
    · exact classApart false true x xf y yt
    · exact classApart true false x xt y yf
    · exact classApart true true x xt y yt
  have unionIn (A : Bool → List (Fin N)) (subset : ∀ s,A s⊆frame.clean s) :
      A false++A true⊆BipartiteLayerTransport.pool frame.clean := by
    intro x hx
    rcases List.mem_append.mp hx with left|right
    · exact List.mem_append_left _ (subset false left)
    · exact List.mem_append_right _ (subset true right)
  have fInside : allF⊆BipartiteLayerTransport.pool frame.clean := unionIn Fs fSub
  have uInside : allU⊆BipartiteLayerTransport.pool frame.clean := unionIn Us uSub
  have fMany : 2*ExtendedCoupledProfiles1498.margin m≤allF.length := by
    have l := (stocks false).1;have r := (stocks true).1
    change ExtendedCoupledProfiles1498.margin m≤(Fs false).length at l
    change ExtendedCoupledProfiles1498.margin m≤(Fs true).length at r
    simp only [allF,List.length_append];omega
  have uMany : 2*ExtendedCoupledProfiles1498.margin m≤allU.length := by
    have l := (stocks false).2;have r := (stocks true).2
    change ExtendedCoupledProfiles1498.margin m≤(Us false).length at l
    change ExtendedCoupledProfiles1498.margin m≤(Us true).length at r
    simp only [allU,List.length_append];omega
  obtain ⟨rs,rSeed⟩ := redSeed
  obtain ⟨gs,gSeed⟩ := greenSeed
  obtain ⟨rData,rDataInside⟩ := NormalizedOddSeed.from_source_seed colour first.other
    (fun x => decide (x∈allU)) true (Us rs) (frame.clean rs) (uSub rs)
    (fun x hx => by simpa only [decide_eq_true_eq] using side_union frame.clean Us frame.distinct uSub rs x hx) rSeed
  obtain ⟨gData,gDataInside⟩ := NormalizedOddSeed.from_source_seed colour F.chosen
    (fun x => decide (x∈allF)) true (Fs gs) (frame.clean gs) (fSub gs)
    (fun x hx => by simpa only [decide_eq_true_eq] using side_union frame.clean Fs frame.distinct fSub gs x hx) gSeed
  let banned := rData.vertices++gData.vertices
  have banSize : banned.length≤8 := by
    have rSize := rData.size;have gSize := gData.size
    have rOdd := rData.odd;have gOdd := gData.odd
    simp only [banned,List.length_append]
    rcases rOdd with r1|r3 <;> rcases gOdd with g1|g3 <;> omega
  obtain ⟨c,choice,selected,selectedCount,selectedND,same,selectedInside⟩ :=
    ExtendedSixPathRecruitment1498.recruit colour symmetric red green blue different sides exterior frame F first windows banned banSize
  have packetInside : ∀ x∈(selected.map Packet.vertices).flatten,
      x∈BipartiteLayerTransport.pool frame.clean ∧ x∉banned := by
    intro x hx
    obtain ⟨vs,hvs,hx⟩ := List.mem_flatten.mp hx
    obtain ⟨p,hp,equal⟩ := List.mem_map.mp hvs
    obtain ⟨notBanned,side,inF|inU⟩ := selectedInside p hp x (by simpa only [equal] using hx)
    · have member := fSub side inF
      exact ⟨by cases side <;> simp [BipartiteLayerTransport.pool,member],notBanned⟩
    · have member := uSub side inU
      exact ⟨by cases side <;> simp [BipartiteLayerTransport.pool,member],notBanned⟩
  have wOutside : ∀ x∈BipartiteLayerTransport.pool frame.clean,∀ j,x≠F.W j := by
    intro x hx j
    obtain ⟨a,equal⟩ := F.inJ j
    rw [equal]
    exact frame.outside x hx a
  have coloursDifferent : first.other≠F.chosen := by
    rcases first.choice with ⟨chosen,other⟩|⟨chosen,other⟩
    · simpa [chosen,other] using Ne.symm different
    · simpa [chosen,other] using different
  have redCompatible : ∀ p∈selected,∀ x∈p.vertices,x∈allU ↔ colourPart x=colourPreference first.other := by
    intro p hp x hx
    obtain ⟨_,side,inF|inU⟩ := selectedInside p hp x hx
    · have member : x∈allF := by
        change x∈Fs false++Fs true
        cases side
        · exact List.mem_append_left _ inF
        · exact List.mem_append_right _ inF
      have absent : x∉allU := fun h => fullApart x member x h rfl
      simp [colourPart,colourPreference,part,preferred,allF,Fs,member,absent]
    · have member : x∈allU := by
        change x∈Us false++Us true
        cases side
        · exact List.mem_append_left _ inU
        · exact List.mem_append_right _ inU
      have absent : x∉allF := fun h => fullApart x h x member rfl
      simp [colourPart,colourPreference,part,preferred,allF,Fs,member,absent]
  have greenCompatible : ∀ p∈selected,∀ x∈p.vertices,x∈allF ↔ colourPart x=colourPreference F.chosen := by
    intro p hp x hx
    simp [colourPart,colourPreference,part,preferred,allF,Fs,Ne.symm coloursDifferent]
  have finish (stock : List (Fin N)) (sd : stock.Nodup)
      (seed : NormalizedOddSeed.Data colour c (fun x => decide (x∈stock)) true)
      (seedInside : seed.vertices⊆BipartiteLayerTransport.pool frame.clean) (seedBanned : seed.vertices⊆banned)
      (stockInside : stock⊆BipartiteLayerTransport.pool frame.clean) (stockSize : 2*ExtendedCoupledProfiles1498.margin m≤stock.length)
      (compatible : ∀ p∈selected,∀ x∈p.vertices,x∈stock ↔ colourPart x=colourPreference c)
      (w defect : Nat) (window : w=witnessOrder m-6 ∨ w=witnessOrder m-4)
      (room : w+2*defect≤witnessOrder m)
      (bad : ∀ x∈stock,(missing colour c F.W x).length≤defect) : MonochromaticCycle (2*m+1) colour := by
    let h := (2*m+1-2*w-seed.edges)/2
    have numerical := seeded_profile lowerM upperM seed.odd window
    change seed.edges+2*h+2*w=2*m+1 ∧ h≤3*ExtendedCoupledProfiles1498.number m ∧ (h+2)/3+1≤w ∧ h+w+1≤2*ExtendedCoupledProfiles1498.margin m at numerical
    have fresh : ∀ x∈seed.vertices,x∉(selected.map Packet.vertices).flatten := by
      intro x hx inPaths
      exact (packetInside x inPaths).2 (seedBanned hx)
    apply SeededForestCycle.close colour symmetric c colourPart first.other F.chosen colourPreference stock sd seed
      selected same selectedND fresh (by simpa only [selectedCount] using numerical.2.1)
      compatible numerical.2.2.1 (le_trans numerical.2.2.2 stockSize) F.W F.injective _ bad room numerical.1 (by omega)
    intro j x hx
    rcases List.mem_append.mp hx with prior|inStock
    · rcases List.mem_append.mp prior with inSeed|inPaths
      · exact Ne.symm (wOutside x (seedInside inSeed) j)
      · exact Ne.symm (wOutside x (packetInside x inPaths).1 j)
    · exact Ne.symm (wOutside x (stockInside inStock) j)
  rcases choice with redCase|greenCase
  · subst c
    apply finish allU (union_distinct frame.clean Us frame.distinct uND uSub) rData
      (by intro x hx;have member := rDataInside hx;cases rs <;> simp [BipartiteLayerTransport.pool,member])
      (fun x hx => List.mem_append_left _ hx) uInside uMany redCompatible (witnessOrder m-6) 3 (Or.inl rfl)
      (by unfold witnessOrder;omega)
    intro x hx
    rcases List.mem_append.mp hx with left|right
    · exact uDefects false x left
    · exact uDefects true x right
  · subst c
    apply finish allF (union_distinct frame.clean Fs frame.distinct fND fSub) gData
      (by intro x hx;have member := gDataInside hx;cases gs <;> simp [BipartiteLayerTransport.pool,member])
      (fun x hx => List.mem_append_right _ hx) fInside fMany greenCompatible (witnessOrder m-4) 2 (Or.inr rfl)
      (by unfold witnessOrder;omega)
    intro x hx
    rcases List.mem_append.mp hx with left|right
    · exact fDefects false x left
    · exact fDefects true x right


#check close_if_both_seeds
#print axioms close_if_both_seeds
end Erdos556External.ExtendedSeededJReturn1498
