module
import all C13Order45FiveFourteen
import all C13Order45MotifLight
import all C13Order42Dense27
import all C13Order46AnchorsByEnds

/-! Christian Hissibini, private. The fourteen-edge return for a five-clique
has incompatible paid bounds. The few dense exterior rows are eliminated
using the same-shore four-edge paths in the actual dense bipartite cut. -/
namespace Erdos556External.C13Order47FiveFourteen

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
  let l := 27-m
  let r := 27-h
  min 182 (min (min (cap r) (SimpleGraph.turanNumber r 5)+min (cap h) (3*h/2)+min (h*r) (h+2*r))
    (min (3*m) (SimpleGraph.turanNumber m 5)+min (cap l) (SimpleGraph.turanNumber l 5)+
      min (m*l) (max 72 (69+l))))

private theorem sparseRows : ∀ m h : Fin 28,h.val≤m.val→
    54+min 170 (edgeLimit m.val h.val)+135+m.val+2*h.val<389 := by
  simp only [edgeLimit,SimpleGraph.turanNumber_eq]
  decide +kernel

private theorem denseRows : ∀ m h : Fin 28,h.val≤m.val→
    54+min (184-m.val) (edgeLimit m.val h.val)+135+m.val+2*h.val<389 := by
  simp only [edgeLimit,SimpleGraph.turanNumber_eq]
  decide +kernel

theorem excludes {n : Nat} {G : Graph n} (T : Triangular G) (five : T.a=2)
    (length : T.route.length=14) (width : (exterior T).card=27)
    (avoid : ¬G.ContainsCycle 13) (dense : 389≤G.edgeCount) : False := by
  classical
  let W := exterior T
  let M := marked T
  let L := light T
  let v : ModeOf T 5 := ⟨length.symm,by rw [five];decide⟩
  let f (z : Fin n) := (support v z).length
  let H := W.filter (fun z=>7≤f z)
  let R := W \ H
  let e := G.edgeCountIn W.toList
  have wSize : W.card=27 := width
  have hW : H⊆W := Finset.filter_subset _ _
  have mW : M⊆W := Finset.filter_subset _ _
  have hCard := Finset.card_le_card hW
  rw [wSize] at hCard
  have hR : Disjoint H R := Finset.disjoint_left.mpr (fun _ hh hr=>(Finset.mem_sdiff.mp hr).2 hh)
  have mL : Disjoint M L := Finset.disjoint_left.mpr (fun _ hh hr=>(Finset.mem_sdiff.mp hr).2 hh)
  have full : H∪R=W := Finset.union_sdiff_of_subset hW
  have parts : M∪L=W := Finset.union_sdiff_of_subset mW
  have rSize : R.card=27-H.card := by rw [show R.card=W.card-H.card from Finset.card_sdiff_of_subset hW,wSize]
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
  have limitH : e≤min (cap (27-H.card)) (SimpleGraph.turanNumber (27-H.card) 5)+
        min (cap H.card) (3*H.card/2)+min (H.card*(27-H.card)) (H.card+2*(27-H.card)) := by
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
  change directed G M L≤max 72 (81+L.card-12) at cut
  rw [show 81+L.card-12=69+L.card by omega] at cut
  have pM := le_min (show G.edgeCountIn M.toList≤3*M.card by omega)
    (C13Order45TuranReturn.inducedCap (r:=5) G M noSix)
  have pL := le_min (paid G L (by omega) avoid) (C13Order45TuranReturn.inducedCap (r:=5) G L noSix)
  have byMarks := splitM.le.trans (Nat.add_le_add (Nat.add_le_add pM pL) (le_min product cut))
  have capW := paid G W (by omega) avoid
  rw [wSize] at capW
  change e≤182 at capW
  have total : e≤edgeLimit M.card H.card := by
    unfold edgeLimit
    rw [show 27-M.card=L.card by omega]
    have limitM : e≤min (3*M.card) (SimpleGraph.turanNumber M.card 5)+
        min (cap L.card) (SimpleGraph.turanNumber L.card 5)+min (M.card*L.card) (max 72 (69+L.card)) := by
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
  let K := C13CliqueNineShortBudget.cliqueSet T.vertices
  let P := C13SmallCliqueChordCap.pathSet T
  have kP : Disjoint K P := Finset.disjoint_left.mpr (by
    intro z hz hp
    obtain ⟨i,_,rfl⟩ := Finset.mem_map.mp hp
    exact T.route.route.exterior i ((C13CliqueNineShortBudget.in_clique T.vertices _).mp hz))
  have outer : Disjoint (K∪P) W := Finset.disjoint_left.mpr (fun _ a b=>(Finset.mem_compl.mp b) a)
  have cover : K∪P∪W=Finset.univ := Finset.union_compl _
  have all : G.edgeCountIn (Finset.univ : Finset (Fin n)).toList=G.edgeCount := by
    rw [←Graph.edgeCountIn_finRange]
    exact G.edgeCountIn_perm ((List.perm_ext_iff_of_nodup (Finset.nodup_toList _) (List.nodup_finRange _)).mpr (by simp))
  have ledger := (liveEdgeSplit%) G (K∪P) W outer
  have small := (liveEdgeSplit%) G K P kP
  rw [cover,all,small,symmetric G K P,symmetric G (K∪P) W] at ledger
  have contact : directed G W (K∪P)=∑ z∈W,f z := by
    rw [directed_rows]
    exact Finset.sum_congr rfl (fun z _=>(C13Order43MotifPaid.contactCount v z).symm)
  rw [contact] at ledger
  have key : K.card=5 := by
    change (Finset.univ.map T.vertices).card=5
    rw [Finset.card_map,Finset.card_univ,Fintype.card_fin,five]
    decide
  have clique := C13CliqueNineShortBudget.edges_cap G K
  rw [key] at clique
  have chord := C13SmallCliqueTightChords.paid T 3 length.symm
  rw [length,five] at chord
  have anchor : directed G P K≤21 := by
    apply (C13Order46AnchorsByEnds.paid T).trans
    let e : Fin 15 ≃ C13Order45AnchorProfile.Position T := finCongr (by rw [length])
    rw [←Equiv.sum_comp e (fun i : C13Order45AnchorProfile.Position T=>
      C13Order46AnchorsByEnds.cost T.a T.route.length i.val)]
    change (∑ i : Fin 15,C13Order46AnchorsByEnds.cost T.a T.route.length i.val)≤21
    rw [length,five]
    decide +kernel
  have main : G.edgeCount≤54+e+∑ z∈W,f z := by
    change G.edgeCountIn K.toList≤10 at clique
    change G.edgeCountIn P.toList≤23 at chord
    omega
  let m : Fin 28 := ⟨M.card,by omega⟩
  let h : Fin 28 := ⟨H.card,by omega⟩
  have sizeH := Finset.card_le_card hM
  by_cases high : 171≤e
  · have threshold : C13SixLightCircumference.cap W.card < e := by
      rw [wSize,show C13SixLightCircumference.cap 27=170 by decide +kernel]
      omega
    obtain ⟨a,b,ab,product,charged,other⟩ := C13Order42Dense27.paid T 3 length.symm
      (by omega) avoid noSix (by omega) (by omega) threshold
    have table : ∀ a : Fin 28,a.val*(27-a.val)≤182 := by decide +kernel
    have limit := table ⟨a,by change a+b=W.card at ab;omega⟩
    change a+b=W.card at ab
    rw [wSize] at ab
    change a*(27-a)≤182 at limit
    rw [show 27-a=b by omega] at limit
    change e≤a*b at product
    change M.card≤2+2*((a*b-e)/2) at charged
    have small : e≤184-M.card := by omega
    have bad := denseRows m h sizeH
    change 54+min (184-M.card) (edgeLimit M.card H.card)+135+M.card+2*H.card<389 at bad
    omega
  have bad := sparseRows m h sizeH
  change 54+min 170 (edgeLimit M.card H.card)+135+M.card+2*H.card<389 at bad
  omega

#print axioms excludes
end Erdos556External.C13Order47FiveFourteen
