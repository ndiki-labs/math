module
import all C13Order45CrownLight
import all C13Order45CutBound
import all C13ExteriorFourPathBound
import all C13Order47Dense28
import all C13Order46ShortClean
import all C13Order46AnchorsByEnds

/-! Christian Hissibini, private. At a thirteen-edge return on a
five-clique, the marked path bound and the cap of four for light rows
give incompatible edge budgets on the actual exterior at order 47. -/
namespace Erdos556External.C13Order47FiveThirteen

open RamseyC12 C13PathsOnDisjointSets C13CliqueTenRowLedger
open C13ColourSmallCliqueReturns (Triangular)
open C13SmallCliquePhysicalCut (exterior marked light degree)
open C13SmallCliqueMarkedBlocks (clique)
open C13PartitionEdgeLedger (directed)
open C13Order44CrownEmbedding (embedding)
open C13Order49AnchorWindows (contacts)
open C13Order44CrownEmbedding (ModeOf)
open C13Order44CrownPaid (support contactCount)
open C13SmallCliqueChordCap (pathSet)
open C13CliqueNineShortBudget (cliqueSet)
open C13PartitionEdgeLedger (symmetric)
open C13Order45CrownLight (candidates)
open C13SmallCliqueDenseRows (fixed)
open C12ShortCircumference (relation)
open scoped Classical BigOperators
set_option autoImplicit false
set_option maxRecDepth 32768
set_option maxHeartbeats 0

private theorem noFiveLight : (candidates 1 5).isEmpty=true := by decide +kernel

private abbrev V := C13Order44CrownModel.V 1
private abbrev domain := (priorTuran% C13Order44CrownModel Erdos556External.C13Order44CrownModel.allowed) 1 7
private def hits (A B : List V) : Bool := A.any (fun a=>B.any (C13Order44CrownModel.connects 1 7 a))
private theorem checked : domain.all (fun A=>domain.all (hits A))=true := by decide +kernel

private theorem forbid {n : Nat} {G : Graph n} {T : Triangular G} (v : ModeOf T 1)
    (avoid : ¬G.ContainsCycle 13) {x y : Fin n} (hx : x∈exterior T) (hy : y∈exterior T)
    (fx : 7≤(support v x).length) (fy : 7≤(support v y).length)
    (P : On (relation G) 4 x y (↑(exterior T) : Set (Fin n))) : False := by
  let A := (support v x).take 7
  let B := (support v y).take 7
  have aSub : A.Sublist (support v x) := List.take_sublist _ _
  have bSub : B.Sublist (support v y) := List.take_sublist _ _
  have allowed {z : Fin n} (out : z∈exterior T) {F : List V}
      (sub : F.Sublist (support v z)) (len : F.length=7) : F∈domain :=
    (priorTuran% C13Order44CrownModel Erdos556External.C13Order44CrownModel.member)
      1 (sub.trans List.filter_sublist) len
      ((priorTuran% C13Order44CrownPaid Erdos556External.C13Order44CrownPaid.permitted) v out sub avoid)
  have aOkay := allowed hx aSub (by simp [A,fx])
  have bOkay := allowed hy bSub (by simp [B,fy])
  obtain ⟨a,ha,step⟩ := List.any_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp checked A aOkay) B bOkay)
  obtain ⟨b,hb,jump⟩ := List.any_eq_true.mp step
  exact (priorTuran% C13Order44CrownPaid Erdos556External.C13Order44CrownPaid.conflictOn)
    v P (by decide) (by decide) (by decide) avoid
    ((priorTuran% C13Order44CrownPaid Erdos556External.C13Order44CrownPaid.member) v aSub ha)
    ((priorTuran% C13Order44CrownPaid Erdos556External.C13Order44CrownPaid.member) v bSub hb) jump

private theorem coreLedger {n : Nat} {G : Graph n} (T : Triangular G)
    (five : T.a=2) (len : T.route.length=13) (v : ModeOf T 1) :
    G.edgeCount≤52+G.edgeCountIn (exterior T).toList+∑ z∈exterior T,(support v z).length := by
  classical
  let W := exterior T
  let K := cliqueSet T.vertices
  let P := pathSet T
  have dis : Disjoint K P := Finset.disjoint_left.mpr (by
    intro z hz hp
    obtain ⟨i,_,rfl⟩ := Finset.mem_map.mp hp
    exact T.route.route.exterior i ((C13CliqueNineShortBudget.in_clique T.vertices _).mp hz))
  have whole : K∪P∪W=Finset.univ := Finset.union_compl _
  have separate : Disjoint (K∪P) W := Finset.disjoint_left.mpr (fun _ a b=>(Finset.mem_compl.mp b) a)
  have count : G.edgeCountIn (Finset.univ : Finset (Fin n)).toList=G.edgeCount := by
    rw [←Graph.edgeCountIn_finRange]
    exact G.edgeCountIn_perm ((List.perm_ext_iff_of_nodup (Finset.nodup_toList _) (List.nodup_finRange _)).mpr (by simp))
  have split := (liveEdgeSplit%) G (K∪P) W separate
  have inner := (liveEdgeSplit%) G K P dis
  have across : directed G W (K∪P)=∑ z∈W,(support v z).length := by
    rw [directed_rows]
    exact Finset.sum_congr rfl (fun z _=>(contactCount v z).symm)
  rw [whole,count,inner,symmetric G K P,symmetric G (K∪P) W,across] at split
  have anchors : directed G P K≤20 := by
    have paid := C13Order46AnchorsByEnds.paid T
    apply paid.trans
    let positions : Fin 14 ≃ C13Order45AnchorProfile.Position T := finCongr (by rw [len])
    rw [←Equiv.sum_comp positions (fun i : C13Order45AnchorProfile.Position T=>
      C13Order46AnchorsByEnds.cost T.a T.route.length i.val)]
    change (∑ i : Fin 14,C13Order46AnchorsByEnds.cost T.a T.route.length i.val)≤20
    rw [len,five]
    decide +kernel
  have chords := C13SmallCliqueTightChords.paid T 2 len.symm
  rw [show C13SmallCliqueTightChords.cap T.a 2=9 by rw [five];decide,len] at chords
  have kSize : K.card=5 := by
    change (Finset.univ.map T.vertices).card=5
    rw [Finset.card_map,Finset.card_univ,Fintype.card_fin,five]
    decide
  have edges := C13CliqueNineShortBudget.edges_cap G K
  rw [kSize] at edges
  change G.edgeCountIn K.toList≤10 at edges
  change G.edgeCountIn P.toList≤22 at chords
  change G.edgeCount≤52+G.edgeCountIn W.toList+∑ z∈W,(support v z).length
  omega

private theorem numbers : ∀ m h : Fin 29,h.val≤m.val→
    let l := 28-m.val
    let r := 28-h.val
    52+min (min 183 (C13SmallCliqueExteriorCaps.cap r+3*h.val/2+h.val+2*r))
      (min (3*m.val) (SimpleGraph.turanNumber m.val 5)+
        min (m.val*l) (max 75 (72+l))+SimpleGraph.turanNumber l 5)+6*m.val+h.val+4*l<389 := by
  simp only [SimpleGraph.turanNumber_eq]
  decide +kernel

theorem excludes {n : Nat} {G : Graph n} (T : Triangular G) (five : T.a=2)
    (length : T.route.length=13) (width : (exterior T).card=28)
    (avoid : ¬G.ContainsCycle 13) (dense : 389≤G.edgeCount) : False := by
  classical
  let M := marked T
  let L := light T
  let W := exterior T
  let view : ModeOf T 1 := ⟨length.symm,by rw [five];decide⟩
  have wSize : W.card=28 := width
  have apart : Disjoint M L := Finset.disjoint_left.mpr (fun _ x y=>(Finset.mem_sdiff.mp y).2 x)
  have cover : M∪L=W := Finset.union_sdiff_of_subset (Finset.filter_subset _ _)
  have sizes := Finset.card_union_of_disjoint apart
  rw [cover,wSize] at sizes
  have ledger := coreLedger T five length view
  change G.edgeCount≤52+G.edgeCountIn W.toList+(∑ z∈W,(support view z).length) at ledger
  have add := Finset.sum_union (f:=fun z=>(support view z).length) apart
  rw [cover] at add
  let H := M.filter (fun z=>7≤(support view z).length)
  let R := W \ H
  let f (z : Fin n) := (support view z).length
  have mSub : M⊆W := Finset.filter_subset _ _
  have hm : H⊆M := Finset.filter_subset _ _
  have hw := hm.trans mSub
  have hSize := Finset.card_le_card hm
  have dis : Disjoint H R := Finset.disjoint_left.mpr (fun _ a b=>(Finset.mem_sdiff.mp b).2 a)
  have full : H∪R=W := Finset.union_sdiff_of_subset hw
  have rSize : R.card=28-H.card := by rw [show R.card=W.card-H.card from Finset.card_sdiff_of_subset hw,wSize]
  have high (z : Fin n) (hz : z∈M) : f z≤6+(if z∈H then 1 else 0) := by
    by_cases rich : z∈H
    · simpa only [f,rich,ite_true,show C13Order44CrownModel.cap 1=7 by decide] using
        C13Order44CrownPaid.row_le view (mSub hz) avoid
    simp only [rich,ite_false,Nat.add_zero]
    by_contra! top
    exact rich (Finset.mem_filter.mpr ⟨hz,top⟩)
  have noFour (x : Fin n) (hx : x∈H) (y : Fin n) (hy : y∈H) :
      ¬Nonempty (On (relation G) 4 x y (↑(H∪R) : Set (Fin n))) := by
    rintro ⟨P⟩
    rw [full] at P
    exact forbid view avoid (hw hx) (hw hy) (Finset.mem_filter.mp hx).2 (Finset.mem_filter.mp hy).2 P
  have crossing := (C13ExteriorFourPathBound.cuts G H R dis noFour).2
  have noPath : C13SmallCliqueMarkedPathBound.Free G H 4 := by
    rintro x y ⟨P⟩
    exact noFour x (head_mem P) y (tail_mem P) ⟨⟨P.path,fun i=>Finset.mem_union_left _ (P.contained i)⟩⟩
  have inside := C13SmallCliqueMarkedPathBound.paid G H (by decide : 1≤4) noPath
  have rCap := C13SmallCliqueExteriorCaps.paid G R (by omega) avoid
  have split := (liveEdgeSplit%) G H R dis
  rw [full] at split
  have wholeCap : G.edgeCountIn W.toList≤C13SmallCliqueExteriorCaps.cap (28-H.card)+3*H.card/2+H.card+2*(28-H.card) := by
    rw [←rSize,split]
    omega
  have low (z : Fin n) (hz : z∈L) : (support view z).length≤4 :=
    C13Order45CrownLight.cap view hz avoid noFiveLight
  have highSum := Finset.sum_le_sum high
  have lowSum := Finset.sum_le_sum low
  have highFilter : M.filter (·∈H)=H := by
    ext z
    exact ⟨fun hz=>(Finset.mem_filter.mp hz).2,fun hz=>Finset.mem_filter.mpr ⟨hm hz,hz⟩⟩
  have pay : (∑ z∈M, (6+(if z∈H then 1 else 0)))=6*M.card+H.card := by
    rw [Finset.sum_add_distrib,←Finset.sum_filter,highFilter,Finset.sum_const,Finset.sum_const,
      Nat.nsmul_eq_mul,Nat.nsmul_eq_mul,Nat.mul_one,Nat.mul_comm M.card 6]
  rw [pay] at highSum
  simp only [Finset.sum_const,Nat.nsmul_eq_mul] at lowSum
  have edges := (liveEdgeSplit%) G M L apart
  rw [cover] at edges
  have capW := C13SmallCliqueExteriorCaps.paid G W (by omega) avoid
  rw [wSize] at capW
  change G.edgeCountIn W.toList≤196 at capW
  have noSix := T.maximal
  rw [show clique T.a=5 by rw [five];decide] at noSix
  have capL := C13Order45TuranReturn.inducedCap (r:=5) G L noSix
  have capM := C13Order45TuranReturn.inducedCap (r:=5) G M noSix
  have free : C13SmallCliqueMarkedPathBound.Free G M 7 := by
    rintro u v ⟨P⟩
    exact C13Order45ReturnCounts.noMarkedReturn T avoid (by rw [five];decide) (by decide)
      (head_mem P) (tail_mem P) ⟨⟨P.path,fun i=>(Finset.mem_filter.mp (P.contained i)).1⟩⟩
  have paidM := C13SmallCliqueMarkedPathBound.paid G M (by decide : 1≤7) free
  have cut := C13Order45CutBound.actual T avoid (by rw [five];change 6≤M.card+L.card;omega)
  change directed G M L≤max ((degree T.a-1)*(M.card+L.card-2*(degree T.a-1))+
    (degree T.a-1)*(degree T.a-1)) ((degree T.a-1)*(M.card+L.card)+L.card-
    (degree T.a-1)*(degree T.a-1+1)) at cut
  rw [←sizes,five] at cut
  change directed G M L≤max 75 (84+L.card-12) at cut
  rw [show 84+L.card-12=72+L.card by omega] at cut
  have cutProduct : directed G M L≤M.card*L.card := by
    rw [directed_rows]
    have each (z : Fin n) (_ : z∈M) : (row G L z).card≤L.card :=
      Finset.card_le_card (Finset.filter_subset _ _)
    have sum := Finset.sum_le_sum each
    rwa [Finset.sum_const,Nat.nsmul_eq_mul] at sum
  have capM' : G.edgeCountIn M.toList≤min (3*M.card) (SimpleGraph.turanNumber M.card 5) :=
    le_min (by omega) capM
  have cut' := le_min cutProduct cut
  have exact : G.edgeCountIn W.toList≤min 196
    (min (3*M.card) (SimpleGraph.turanNumber M.card 5)+
      min (M.card*L.card) (max 75 (72+L.card))+SimpleGraph.turanNumber L.card 5) :=
    le_min capW (by omega)
  by_cases rich : 184≤G.edgeCountIn W.toList
  · obtain ⟨D⟩ := C13Order47Dense28.recruit G W width avoid noSix rich
    let C := C13Order44CleanFee.clean D
    have shoreSizes := Finset.card_union_of_disjoint D.apart
    rw [D.cover,wSize] at shoreSizes
    have tab : ∀ i : Fin 29,i.val*(28-i.val)≤196 := by decide +kernel
    have pair := tab ⟨D.A.card,by omega⟩
    change D.A.card*(28-D.A.card)≤196 at pair
    rw [show 28-D.A.card=D.B.card by omega] at pair
    have dirty := C13Order44CleanFee.dirtyCap D
    change (W\C).card≤2*((D.A.card*D.B.card-G.edgeCountIn W.toList)/2) at dirty
    have cleanMark := C13Order46ShortClean.cleanMark T D avoid
    change (M∩C).card≤1 at cleanMark
    have markDirty : M\C ⊆ W\C := fun _ hx =>
      Finset.mem_sdiff.mpr ⟨mSub (Finset.mem_sdiff.mp hx).1,(Finset.mem_sdiff.mp hx).2⟩
    have markLe := Finset.card_le_card markDirty
    have markSplit : (M∩C).card+(M\C).card=M.card := by
      have separate : Disjoint (M∩C) (M\C) := Finset.disjoint_left.mpr
        (fun _ hx hy=>(Finset.mem_sdiff.mp hy).2 (Finset.mem_inter.mp hx).2)
      have united : (M∩C)∪(M\C)=M := by
        ext z
        by_cases hz : z∈C <;> simp [hz]
      rw [←Finset.card_union_of_disjoint separate,united]
    have maxRow (z : Fin n) (hz : z∈M) : f z≤7 := by
      have top := C13Order44CrownPaid.row_le view (mSub hz) avoid
      exact top
    have marks := Finset.sum_le_sum maxRow
    simp only [Finset.sum_const,Nat.nsmul_eq_mul,Nat.mul_comm M.card] at marks
    change (∑ z∈M,f z)≤7*M.card at marks
    change (∑ z∈L,f z)≤L.card*4 at lowSum
    change (∑ z∈W,f z)=(∑ z∈M,f z)+(∑ z∈L,f z) at add
    change G.edgeCount≤52+G.edgeCountIn W.toList+(∑ z∈W,f z) at ledger
    have outside : (∑ z∈W,f z)≤112+3*(197-G.edgeCountIn W.toList) := by omega
    exact (by change 389≤G.edgeCount at dense; omega)
  have sparse : G.edgeCountIn W.toList≤183 := by omega
  have bad := numbers ⟨M.card,by omega⟩ ⟨H.card,by omega⟩ hSize
  change 52+min (min 183 (C13SmallCliqueExteriorCaps.cap (28-H.card)+3*H.card/2+H.card+2*(28-H.card)))
      (min (3*M.card) (SimpleGraph.turanNumber M.card 5)+
        min (M.card*(28-M.card)) (max 75 (72+(28-M.card)))+SimpleGraph.turanNumber (28-M.card) 5)+
      6*M.card+H.card+4*(28-M.card)<389 at bad
  rw [show 28-M.card=L.card by omega] at bad
  change (∑ z∈M,(support view z).length)≤6*M.card+H.card at highSum
  omega

#print axioms excludes
end Erdos556External.C13Order47FiveThirteen
