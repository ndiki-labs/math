module
import all C13Order45FiveFourteen
import all C13Order45MotifLight
import all C13Order46Dense26

/-! Christian Hissibini, private. The fourteen-edge return for a five-clique
has incompatible paid bounds. The few dense exterior rows are eliminated
using the same-shore four-edge paths in the actual dense bipartite cut. -/
namespace Erdos556External.C13Order46FiveFourteen

open RamseyC12 C13PathsOnDisjointSets C13CliqueTenRowLedger
open C13ColourSmallCliqueReturns (Triangular)
open C13SmallCliquePhysicalCut (exterior marked light degree)
open C13SmallCliqueMarkedBlocks (clique)
open C13Order43MotifEmbedding (ModeOf)
open C13Order43MotifPaid (support)
open C13PartitionEdgeLedger (directed symmetric)
open C13SmallCliqueDenseRows (fixed)
open C13SmallCliqueExteriorCaps (cap paid)
open C13SixGoodCut (kept)
open C12ShortCircumference (relation)
open scoped Classical BigOperators
set_option autoImplicit false
set_option maxRecDepth 32768
set_option maxHeartbeats 0

private theorem lightRows : (C13Order45MotifLight.candidates 5 6).isEmpty=true := by decide +kernel

private def edgeLimit (m h : Nat) : Nat :=
  let l := 26-m
  let r := 26-h
  min 169 (min (min (cap r) (SimpleGraph.turanNumber r 5)+min (cap h) (3*h/2)+min (h*r) (h+2*r))
    (min (3*m) (SimpleGraph.turanNumber m 5)+min (cap l) (SimpleGraph.turanNumber l 5)+
      min (m*l) (max 69 (66+l))))

private theorem sparseRows : ∀ m h : Fin 27,h.val≤m.val→
    65+min 167 (edgeLimit m.val h.val)+130+m.val+2*h.val<386 := by
  simp only [edgeLimit,SimpleGraph.turanNumber_eq]
  decide +kernel

private theorem denseRows : ∀ m h : Fin 27,h.val≤m.val→h.val≤2→
    65+edgeLimit m.val h.val+130+m.val+2*h.val<386 := by
  simp only [edgeLimit,SimpleGraph.turanNumber_eq]
  decide +kernel

theorem excludes {n : Nat} {G : Graph n} (T : Triangular G) (five : T.a=2)
    (length : T.route.length=14) (width : (exterior T).card=26)
    (avoid : ¬G.ContainsCycle 13) (dense : 386≤G.edgeCount) : False := by
  classical
  let W := exterior T
  let M := marked T
  let L := light T
  let v : ModeOf T 5 := ⟨length.symm,by rw [five];decide⟩
  let f (z : Fin n) := (support v z).length
  let H := W.filter (fun z=>7≤f z)
  let R := W \ H
  let e := G.edgeCountIn W.toList
  have wSize : W.card=26 := width
  have hW : H⊆W := Finset.filter_subset _ _
  have mW : M⊆W := Finset.filter_subset _ _
  have hCard := Finset.card_le_card hW
  rw [wSize] at hCard
  have hR : Disjoint H R := Finset.disjoint_left.mpr (fun _ hh hr=>(Finset.mem_sdiff.mp hr).2 hh)
  have mL : Disjoint M L := Finset.disjoint_left.mpr (fun _ hh hr=>(Finset.mem_sdiff.mp hr).2 hh)
  have full : H∪R=W := Finset.union_sdiff_of_subset hW
  have parts : M∪L=W := Finset.union_sdiff_of_subset mW
  have rSize : R.card=26-H.card := by rw [show R.card=W.card-H.card from Finset.card_sdiff_of_subset hW,wSize]
  have sizes := Finset.card_union_of_disjoint mL
  rw [parts,wSize] at sizes
  have hM : H⊆M := by
    intro x hx
    obtain ⟨out,hot⟩ := Finset.mem_filter.mp hx
    by_contra notMark
    have xL : x∈L := Finset.mem_sdiff.mpr ⟨out,notMark⟩
    have rate := C13Order45MotifLight.cap v xL avoid lightRows
    change 7≤f x at hot
    change f x≤5 at rate
    omega
  have noRoute (x : Fin n) (hx : x∈H) (y : Fin n) (hy : y∈H) :
      ¬Nonempty (On (relation G) 4 x y (↑W : Set (Fin n))) := by
    rintro ⟨P⟩
    exact (priorTuran% C13Order44Five14 Erdos556External.C13Order44Five14.noFour) v avoid
      (hW hx) (hW hy) (Finset.mem_filter.mp hx).2 (Finset.mem_filter.mp hy).2 P
  have noPath : C13SmallCliqueMarkedPathBound.Free G H 4 := by
    rintro x y ⟨P⟩
    exact noRoute x (head_mem P) y (tail_mem P) ⟨⟨P.path,fun i=>hW (P.contained i)⟩⟩
  have edgeH := C13SmallCliqueMarkedPathBound.paid G H (by decide : 1≤4) noPath
  have crossH := (C13ExteriorFourPathBound.cuts G H R hR (by simpa only [full] using noRoute)).2
  have splitH := (liveEdgeSplit%) G H R hR
  rw [full] at splitH
  have noSix : ¬∃ F : Fin 6 ↪ Fin n,∀ i j,i≠j→G.adj (F i) (F j)=true := by
    have no := T.maximal
    rw [show clique T.a=5 by rw [five];decide] at no
    exact no
  have pR := le_min (paid G R (by omega) avoid) (C13Order45TuranReturn.inducedCap (r:=5) G R noSix)
  have pH := le_min (paid G H (by omega) avoid) (show G.edgeCountIn H.toList≤3*H.card/2 by omega)
  have product {A B : Finset (Fin n)} : directed G A B≤A.card*B.card := by
    rw [directed_rows]
    have sum := Finset.sum_le_sum (s:=A) (fun z _=>Finset.card_le_card
      (Finset.filter_subset (fun y=>G.adj z y=true) B))
    simpa [row] using sum
  have byHigh := splitH.le.trans (Nat.add_le_add (Nat.add_le_add pH pR) (le_min product crossH))
  have limitH : e≤min (cap (26-H.card)) (SimpleGraph.turanNumber (26-H.card) 5)+
        min (cap H.card) (3*H.card/2)+min (H.card*(26-H.card)) (H.card+2*(26-H.card)) := by
    rw [←rSize]
    change G.edgeCountIn W.toList≤_
    omega
  have noM : C13SmallCliqueMarkedPathBound.Free G M 7 := by
    rintro x y ⟨P⟩
    exact C13Order45ReturnCounts.noMarkedReturn T avoid (by rw [five];decide) (by decide)
      (head_mem P) (tail_mem P) ⟨⟨P.path,fun i=>mW (P.contained i)⟩⟩
  have markEdges := C13SmallCliqueMarkedPathBound.paid G M (by decide : 1≤7) noM
  have splitM := (liveEdgeSplit%) G M L mL
  rw [parts] at splitM
  have cut := C13Order45CutBound.actual T avoid (by rw [five];change 6≤M.card+L.card;omega)
  change directed G M L≤max ((degree T.a-1)*(M.card+L.card-2*(degree T.a-1))+
    (degree T.a-1)*(degree T.a-1)) ((degree T.a-1)*(M.card+L.card)+L.card-
    (degree T.a-1)*(degree T.a-1+1)) at cut
  rw [←sizes,congrArg degree five] at cut
  change directed G M L≤max 69 (78+L.card-12) at cut
  rw [show 78+L.card-12=66+L.card by omega] at cut
  have pM := le_min (show G.edgeCountIn M.toList≤3*M.card by omega)
    (C13Order45TuranReturn.inducedCap (r:=5) G M noSix)
  have pL := le_min (paid G L (by omega) avoid) (C13Order45TuranReturn.inducedCap (r:=5) G L noSix)
  have byMarks := splitM.le.trans (Nat.add_le_add (Nat.add_le_add pM pL) (le_min product cut))
  have capW := paid G W (by omega) avoid
  rw [wSize] at capW
  change e≤169 at capW
  have total : e≤edgeLimit M.card H.card := by
    unfold edgeLimit
    rw [show 26-M.card=L.card by omega]
    have limitM : e≤min (3*M.card) (SimpleGraph.turanNumber M.card 5)+
        min (cap L.card) (SimpleGraph.turanNumber L.card 5)+min (M.card*L.card) (max 69 (66+L.card)) := by
      change G.edgeCountIn W.toList≤_
      omega
    exact le_min capW (le_min limitH limitM)
  have fee (z : Fin n) (hz : z∈W) : f z≤5+(if z∈M then 1 else 0)+(if z∈H then 2 else 0) := by
    by_cases rich : z∈H
    · simpa [f,rich,hM rich,show C13Order43MotifModel.cap 5=8 by decide] using
        C13Order43MotifPaid.row_le v hz avoid
    by_cases mark : z∈M
    · simp [rich,mark]
      by_contra! high
      exact rich (Finset.mem_filter.mpr ⟨hz,high⟩)
    have low : z∈L := Finset.mem_sdiff.mpr ⟨hz,mark⟩
    simpa [rich,mark] using C13Order45MotifLight.cap v low avoid lightRows
  have fees := Finset.sum_le_sum fee
  have filterEq {A : Finset (Fin n)} (sub : A⊆W) : W.filter (·∈A)=A := by
    ext z
    exact ⟨fun h=>(Finset.mem_filter.mp h).2,fun h=>Finset.mem_filter.mpr ⟨sub h,h⟩⟩
  simp only [Finset.sum_add_distrib,←Finset.sum_filter,filterEq mW,filterEq hW,
    Finset.sum_const,Nat.nsmul_eq_mul,Nat.mul_one,wSize] at fees
  have main := (priorTuran% C13Order43ExteriorLedger Erdos556External.C13Order43ExteriorLedger.exterior_pay)
    T 3 length.symm avoid v
  rw [show fixed T.a 3=65 by rw [five];decide] at main
  change G.edgeCount≤65+e+∑ z∈W,f z at main
  let m : Fin 27 := ⟨M.card,by omega⟩
  let h : Fin 27 := ⟨H.card,by omega⟩
  have sizeH := Finset.card_le_card hM
  by_cases high : 168≤e
  · obtain ⟨D⟩ := C13Order46Dense26.recruit G W width avoid noSix high
    let A := kept G D.A D.B 1
    let B := kept G D.B D.A 1
    let C := C13Order44CleanFee.clean D
    have aSub : A⊆D.A := Finset.filter_subset _ _
    have bSub : B⊆D.B := Finset.filter_subset _ _
    have facts := Finset.card_union_of_disjoint D.apart
    rw [D.cover,wSize] at facts
    have check : ∀ a : Fin 27,a.val*(26-a.val)≤169 := by decide +kernel
    have cost := check ⟨D.A.card,by omega⟩
    change D.A.card*(26-D.A.card)≤169 at cost
    rw [show 26-D.A.card=D.B.card by omega] at cost
    have dirt := C13Order44CleanFee.dirtyCap D
    change (W \ C).card≤2*((D.A.card*D.B.card-e)/2) at dirt
    have cSub : C⊆W := D.cover ▸ Finset.union_subset_union aSub bSub
    have coverC : A∪B=W := by
      have noDirt : (W \ C).card=0 := by omega
      have inclusion : W⊆C := Finset.sdiff_eq_empty_iff_subset.mp (Finset.card_eq_zero.mp noDirt)
      exact Finset.Subset.antisymm cSub inclusion
    have count {U V : Finset (Fin n)} (apart : Disjoint U V) (sides : U∪V=W)
        (room : 6≤(kept G U V 1).card) (balance : 11≤V.card) :
        (H∩kept G U V 1).card≤1 := by
      apply Finset.card_le_one.mpr
      intro x hx y hy
      obtain ⟨xH,xK⟩ := Finset.mem_inter.mp hx
      obtain ⟨yH,yK⟩ := Finset.mem_inter.mp hy
      by_contra ne
      obtain ⟨P⟩ := C13SixGoodCut.even G apart 1 (r:=2) (by decide)
        (by omega) (by omega) xK yK ne
      rw [sides] at P
      exact noRoute x xH y yH ⟨P⟩
    have one := count D.apart D.cover D.cleanA D.balanceB
    have two := count D.apart.symm (by rw [Finset.union_comm,D.cover]) D.cleanB D.balanceA
    have split : H=(H∩A)∪(H∩B) := by
      rw [←Finset.inter_union_distrib_left,coverC,Finset.inter_eq_left.mpr hW]
    have small : H.card≤2 := by rw [split];exact (Finset.card_union_le _ _).trans (Nat.add_le_add one two)
    have bad := denseRows m h sizeH small
    change 65+edgeLimit M.card H.card+130+M.card+2*H.card<386 at bad
    omega
  have bad := sparseRows m h sizeH
  change 65+min 167 (edgeLimit M.card H.card)+130+M.card+2*H.card<386 at bad
  omega

#print axioms excludes
end Erdos556External.C13Order46FiveFourteen
