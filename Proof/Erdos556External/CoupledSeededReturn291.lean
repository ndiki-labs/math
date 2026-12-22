module
import all Erdos556External.CoupledPackets291
import all Erdos556External.CoupledSeedProfile291
import all Erdos556External.CoupledSeededForest291

/-! Private R70 actual two-seed closure, Christian Hissibini. r85: recruit
packets after banning the union of the actual odd seeds, retain unequal
stocks, trim even prefixes, complete with actual compatible singletons
and recruit distinct seam witnesses. Source seeds are branch hypotheses;
other branches and the final actual-colouring root must discharge them.
-/
namespace Erdos556External.CoupledSeededReturn291
open Erdos556 Erdos556Splices FanPathReturns ActualFullClasses CoupledWindowRounds291
open DistinctRepresentatives DisjointEvenPaths291
open TailSixPathRecruitment (part preferred)
open CoupledRecruitmentProfiles291 (g)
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

theorem close_if_both_seeds {N m p : Nat} {colour : EdgeColouring N} {wanted other : Fin 3}
    {W : Fin (g m p) → Fin N} {supports : Bool → List (Fin N)}
    (C : Context m p colour wanted other W supports) (different : wanted≠other)
    (eight : 8≤g m p) (rounds : StageFamilies colour wanted other W supports 3)
    (guards : CoupledReturnProfiles291.PacketGuard m p)
    (redSeed : ∃ side,AbsentSeedStructure.Seed colour other
      (lowContacts colour wanted W 3 (supports side)) (supports side))
    (greenSeed : ∃ side,AbsentSeedStructure.Seed colour wanted
      (lowContacts colour other W 2 (supports side)) (supports side)) :
    MonochromaticCycle (2*m+1) colour := by
  classical
  let Fs := fun side => lowContacts colour other W 2 (supports side)
  let Us := fun side => lowContacts colour wanted W 3 (supports side)
  let allF := Fs false++Fs true
  let allU := Us false++Us true
  let colourPart := part colour other W supports
  let colourPreference := preferred other
  obtain ⟨stocks,fDefects,uDefects,classApart⟩ := CoupledFullClasses291.from_rounds C different (by omega) rounds
  have fSub : ∀ side,Fs side⊆supports side := by
    intro side x hx;exact ((mem_lowContacts colour other W 2 (supports side) x).mp hx).1
  have uSub : ∀ side,Us side⊆supports side := by
    intro side x hx;exact ((mem_lowContacts colour wanted W 3 (supports side) x).mp hx).1
  have eachDistinct : ∀ side,(supports side).Nodup := by
    intro side
    cases side
    · exact (List.nodup_append.mp C.distinct).1
    · exact (List.nodup_append.mp C.distinct).2.1
  have fND : ∀ side,(Fs side).Nodup := fun side => (eachDistinct side).filter _
  have uND : ∀ side,(Us side).Nodup := fun side => (eachDistinct side).filter _
  have fullApart : ∀ x∈allF,∀ y∈allU,x≠y := by
    intro x hx y hy
    rcases List.mem_append.mp hx with xf|xt <;> rcases List.mem_append.mp hy with yf|yt
    · exact classApart false false x xf y yf
    · exact classApart false true x xf y yt
    · exact classApart true false x xt y yf
    · exact classApart true true x xt y yt
  have unionIn (A : Bool → List (Fin N)) (subset : ∀ s,A s⊆supports s) :
      A false++A true⊆BipartiteLayerTransport.pool supports := by
    intro x hx
    rcases List.mem_append.mp hx with left|right
    · exact List.mem_append_left _ (subset false left)
    · exact List.mem_append_right _ (subset true right)
  have fInside : allF⊆BipartiteLayerTransport.pool supports := unionIn Fs fSub
  have uInside : allU⊆BipartiteLayerTransport.pool supports := unionIn Us uSub
  have fMany : CoupledReturnProfiles291.margin m p false+CoupledReturnProfiles291.margin m p true≤allF.length := by
    have l:=(stocks false).1;have r:=(stocks true).1
    change CoupledReturnProfiles291.margin m p false≤(Fs false).length at l
    change CoupledReturnProfiles291.margin m p true≤(Fs true).length at r
    simp only [allF,List.length_append];omega
  have uMany : CoupledReturnProfiles291.margin m p false+CoupledReturnProfiles291.margin m p true≤allU.length := by
    have l:=(stocks false).2;have r:=(stocks true).2
    change CoupledReturnProfiles291.margin m p false≤(Us false).length at l
    change CoupledReturnProfiles291.margin m p true≤(Us true).length at r
    simp only [allU,List.length_append];omega
  obtain ⟨rs,rSeed⟩ := redSeed
  obtain ⟨gs,gSeed⟩ := greenSeed
  obtain ⟨rData,rDataInside⟩ := NormalizedOddSeed.from_source_seed colour other
    (fun x => decide (x∈allU)) true (Us rs) (supports rs) (uSub rs)
    (fun x hx => by simpa only [decide_eq_true_eq] using side_union supports Us C.distinct uSub rs x hx) rSeed
  obtain ⟨gData,gDataInside⟩ := NormalizedOddSeed.from_source_seed colour wanted
    (fun x => decide (x∈allF)) true (Fs gs) (supports gs) (fSub gs)
    (fun x hx => by simpa only [decide_eq_true_eq] using side_union supports Fs C.distinct fSub gs x hx) gSeed
  let banned := rData.vertices++gData.vertices
  have banSize : banned.length≤8 := by
    have rSize := rData.size;have gSize := gData.size
    have rOdd := rData.odd;have gOdd := gData.odd
    simp only [banned,List.length_append]
    rcases rOdd with r1|r3 <;> rcases gOdd with g1|g3 <;> omega
  obtain ⟨c,choice,selected,selectedCount,selectedND,same,selectedInside⟩ :=
    CoupledPackets291.recruit C different (by omega) rounds guards banned banSize
  have packetInside : ∀ x∈(selected.map Packet.vertices).flatten,
      x∈BipartiteLayerTransport.pool supports ∧ x∉banned := by
    intro x hx
    obtain ⟨vs,hvs,hx⟩ := List.mem_flatten.mp hx
    obtain ⟨p,hp,equal⟩ := List.mem_map.mp hvs
    obtain ⟨notBanned,side,inF|inU⟩ := selectedInside p hp x (by simpa only [equal] using hx)
    · have member := fSub side inF
      exact ⟨by cases side <;> simp [BipartiteLayerTransport.pool,member],notBanned⟩
    · have member := uSub side inU
      exact ⟨by cases side <;> simp [BipartiteLayerTransport.pool,member],notBanned⟩
  have wOutside : ∀ x∈BipartiteLayerTransport.pool supports,∀ j,x≠W j := by
    intro x hx j
    rcases List.mem_append.mp hx with left|right
    · exact C.outside false x left j
    · exact C.outside true x right j
  have coloursDifferent : other≠wanted:=Ne.symm different
  have redCompatible : ∀ p∈selected,∀ x∈p.vertices,x∈allU ↔ colourPart x=colourPreference other := by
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
  have greenCompatible : ∀ p∈selected,∀ x∈p.vertices,x∈allF ↔ colourPart x=colourPreference wanted := by
    intro p hp x hx
    simp [colourPart,colourPreference,part,preferred,allF,Fs,Ne.symm coloursDifferent]
  have finish (stock : List (Fin N)) (sd : stock.Nodup)
      (seed : NormalizedOddSeed.Data colour c (fun x => decide (x∈stock)) true)
      (seedInside : seed.vertices⊆BipartiteLayerTransport.pool supports) (seedBanned : seed.vertices⊆banned)
      (stockInside : stock⊆BipartiteLayerTransport.pool supports) (stockSize : CoupledReturnProfiles291.margin m p false+CoupledReturnProfiles291.margin m p true≤stock.length)
      (compatible : ∀ p∈selected,∀ x∈p.vertices,x∈stock ↔ colourPart x=colourPreference c)
      (w defect : Nat) (window : w=g m p-6 ∨ w=g m p-4)
      (room : w+2*defect≤g m p)
      (bad : ∀ x∈stock,(missing colour c W x).length≤defect) : MonochromaticCycle (2*m+1) colour := by
    let h := (2*m+1-2*w-seed.edges)/2
    have numerical := CoupledSeedProfile291.exact_budget C.cap eight guards seed.odd window
    change seed.edges+2*h+2*w=2*m+1 ∧ h≤CoupledReturnProfiles291.halfPath m p*CoupledReturnProfiles291.commonPackets m p ∧
      (h+CoupledReturnProfiles291.halfPath m p-1)/CoupledReturnProfiles291.halfPath m p+1≤w ∧
      h+w+1≤CoupledReturnProfiles291.margin m p false+CoupledReturnProfiles291.margin m p true at numerical
    have fresh : ∀ x∈seed.vertices,x∉(selected.map Packet.vertices).flatten := by
      intro x hx inPaths
      exact (packetInside x inPaths).2 (seedBanned hx)
    apply CoupledSeededForest291.close colour C.symmetric c colourPart other wanted colourPreference stock sd seed
      selected same selectedND fresh guards.1 (by simpa only [selectedCount] using numerical.2.1)
      compatible numerical.2.2.1 (le_trans numerical.2.2.2 stockSize) W C.wi _ bad room numerical.1 (by omega)
    intro j x hx
    rcases List.mem_append.mp hx with prior|inStock
    · rcases List.mem_append.mp prior with inSeed|inPaths
      · exact Ne.symm (wOutside x (seedInside inSeed) j)
      · exact Ne.symm (wOutside x (packetInside x inPaths).1 j)
    · exact Ne.symm (wOutside x (stockInside inStock) j)
  rcases choice with redCase|greenCase
  · subst c
    apply finish allU (union_distinct supports Us C.distinct uND uSub) rData
      (by intro x hx;have member := rDataInside hx;cases rs <;> simp [BipartiteLayerTransport.pool,member])
      (fun x hx => List.mem_append_left _ hx) uInside uMany redCompatible (g m p-6) 3 (Or.inl rfl)
      (by omega)
    intro x hx
    rcases List.mem_append.mp hx with left|right
    · exact uDefects false x left
    · exact uDefects true x right
  · subst c
    apply finish allF (union_distinct supports Fs C.distinct fND fSub) gData
      (by intro x hx;have member := gDataInside hx;cases gs <;> simp [BipartiteLayerTransport.pool,member])
      (fun x hx => List.mem_append_right _ hx) fInside fMany greenCompatible (g m p-4) 2 (Or.inr rfl)
      (by omega)
    intro x hx
    rcases List.mem_append.mp hx with left|right
    · exact fDefects false x left
    · exact fDefects true x right


#print axioms close_if_both_seeds
end Erdos556External.CoupledSeededReturn291
