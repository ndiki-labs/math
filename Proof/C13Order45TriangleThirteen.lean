module
import all C13Order45TriangleThirteenMotif
import all C13Order44CleanFee

/-! Christian Hissibini, private. The thirteen-edge triangular return
is excluded by the clean bipartite cut at high density and by the
contact-row and induced-shore bounds at lower density. -/
namespace Erdos556External.C13Order45TriangleThirteen

open RamseyC12 C13PathsOnDisjointSets C13CliqueTenRowLedger
open C13ColourSmallCliqueReturns (Triangular)
open C13SmallCliquePhysicalCut (marked light exterior degree)
open C13SmallCliqueMarkedBlocks (clique)
open C13Order44CrownEmbedding (ModeOf)
open C13Order44CrownPaid (support contactCount)
open C13PartitionEdgeLedger (directed symmetric diagonal)
open C12ShortCircumference (relation)
open C13SmallCliqueDenseRows (fixed)
open C13SmallCliqueExteriorCaps (cap paid)
open scoped Classical BigOperators
set_option autoImplicit false
set_option maxRecDepth 32768
set_option maxHeartbeats 0

private def bills (m h z : Nat) : Nat :=
  let l := 28-m
  let r := l-h
  let eM := min (cap m) (min (4*m) (SimpleGraph.turanNumber m 3))
  let eL := min (cap l) (min (SimpleGraph.turanNumber l 3) (SimpleGraph.turanNumber r 3+h*r))
  let cut := min (m*l) (max 96 (92+l))
  let e := min 183 (min (SimpleGraph.turanNumber (28-z) 3+(28-z)) (eM+eL+cut))
  48+e+5*m+4*r+5*h+z

private theorem numbers : ∀ m h z : Fin 29, h.val ≤ 28-m.val →
    z.val ≤ h.val → bills m.val h.val z.val<382 := by
  simp only [bills,SimpleGraph.turanNumber_eq]
  decide +kernel

theorem excludes {n : Nat} {G : Graph n} (T : Triangular G) (tri : T.a=0)
    (length : T.route.length=13) (width : (exterior T).card=28)
    (avoid : ¬G.ContainsCycle 13) (dense : 382≤G.edgeCount) : False := by
  classical
  let W := exterior T
  let M := marked T
  let L := light T
  let v : ModeOf T 2 := ⟨length.symm,by rw [tri];decide⟩
  let f (z : Fin n) := (support v z).length
  have wSize : W.card=28 := width
  have noFour := T.maximal
  rw [show clique T.a=3 by rw [tri];decide] at noFour
  have main := (priorTuran% C13Order44CrownLedger Erdos556External.C13Order44CrownLedger.coreLedger)
    T v 2 length.symm avoid
  rw [show fixed T.a 2=48 by rw [tri];decide] at main
  change G.edgeCount≤48+G.edgeCountIn W.toList+(∑ z∈W,f z) at main
  have room : T.route.length≤20 := by omega
  by_cases high : 184≤G.edgeCountIn W.toList
  · have noSix : ¬∃ f : Fin 6 ↪ Fin n,∀ i j,i≠j→G.adj (f i) (f j)=true := by
      rintro ⟨F,allEdges⟩
      let lift : Fin 4 ↪ Fin 6 := ⟨Fin.castLE (by decide),Fin.castLE_injective _⟩
      exact noFour ⟨lift.trans F,fun i j different=>allEdges _ _ (fun eq=>different (lift.injective eq))⟩
    obtain ⟨D⟩ := C13Order44DenseCut.recruit G W width avoid noSix high
    have fees := C13Order44CleanFee.paysRows T D avoid room 6 (by decide)
      (fun z hz=> (contactCount v z ▸ C13Order44CrownPaid.row_le v hz avoid))
    simp only [←contactCount v] at fees
    change (∑ z∈W,f z)≤4*W.card+2*(clique T.a-2)+6+(6-4)*(W \ C13Order44CleanFee.clean D).card at fees
    rw [wSize,show clique T.a=3 by rw [tri];decide] at fees
    have paid := C13Order44CleanFee.dirtyCap D
    have sizes := Finset.card_union_of_disjoint D.apart
    rw [D.cover,wSize] at sizes
    have product : D.A.card*D.B.card≤196 := by
      have check : ∀ a : Fin 29,a.val*(28-a.val)≤196 := by decide +kernel
      have h := check ⟨D.A.card,by omega⟩
      change D.A.card*(28-D.A.card)≤196 at h
      rwa [show 28-D.A.card=D.B.card by omega] at h
    have edges := D.product
    omega
  have sparse : G.edgeCountIn W.toList≤183 := by omega
  let H := L.filter (fun z=>5≤f z)
  let Z := H.filter (fun z=>6≤f z)
  let R := L \ H
  let S := W \ Z
  have mSub : M⊆W := Finset.filter_subset _ _
  have lSub : L⊆W := Finset.sdiff_subset
  have hSub : H⊆L := Finset.filter_subset _ _
  have zSub : Z⊆H := Finset.filter_subset _ _
  have hw := hSub.trans lSub
  have zw := zSub.trans hw
  have mL : Disjoint M L := Finset.disjoint_left.mpr (fun _ s t=>(Finset.mem_sdiff.mp t).2 s)
  have mCover : M∪L=W := Finset.union_sdiff_of_subset mSub
  have mSize := Finset.card_union_of_disjoint mL
  rw [mCover,wSize] at mSize
  have hR : Disjoint H R := Finset.disjoint_left.mpr (fun _ x y=>(Finset.mem_sdiff.mp y).2 x)
  have lCover : H∪R=L := Finset.union_sdiff_of_subset hSub
  have lSize := Finset.card_union_of_disjoint hR
  rw [lCover] at lSize
  have zS : Disjoint Z S := Finset.disjoint_left.mpr (fun _ x y=>(Finset.mem_sdiff.mp y).2 x)
  have wCover : Z∪S=W := Finset.union_sdiff_of_subset zw
  have sSize : S.card=28-Z.card := by
    rw [show S.card=W.card-Z.card from Finset.card_sdiff_of_subset zw,wSize]
  have live (z : Fin n) (hz : z∈W) : (row G Z z).card≤1 := by
    apply Finset.card_le_one.mpr
    intro x hx y hy
    by_contra different
    obtain ⟨xZ,zx⟩ := Finset.mem_filter.mp hx
    obtain ⟨yZ,zy⟩ := Finset.mem_filter.mp hy
    obtain ⟨xH,xFee⟩ := Finset.mem_filter.mp xZ
    obtain ⟨yH,yFee⟩ := Finset.mem_filter.mp yZ
    let P := (priorTuran% C13SixMarkedReturnDebits Erdos556External.C13SixMarkedReturnDebits.pathTwo)
      W (hw xH) hz (hw yH) different ((relation G).symmetric zx) zy
    exact C13Order45TriangleThirteenMotif.noSixTwo v avoid (hSub xH) (hSub yH) xFee yFee P
  have stable (A : Finset (Fin n)) (sub : A⊆H) : G.edgeCountIn A.toList=0 := by
    have zero : directed G A A=0 := by
      unfold directed
      apply Finset.sum_eq_zero
      intro x hx
      apply Finset.sum_eq_zero
      intro y hy
      obtain ⟨atX,lx⟩ := Finset.mem_filter.mp (sub hx)
      obtain ⟨atY,ly⟩ := Finset.mem_filter.mp (sub hy)
      exact ite_eq_right (C13Order45TriangleThirteenMotif.noFiveEdge v avoid atX atY lx ly)
    rw [diagonal] at zero
    omega
  have cutS : directed G Z S≤S.card := by
    rw [symmetric G Z S,directed_rows]
    have sum := Finset.sum_le_sum (s:=S) (fun z hz=>live z (Finset.sdiff_subset hz))
    rwa [Finset.sum_const,Nat.nsmul_eq_mul,Nat.mul_one] at sum
  have cutHL : directed G H R≤H.card*R.card := by
    rw [directed_rows]
    have each (z : Fin n) (_ : z∈H) : (row G R z).card≤R.card :=
      Finset.card_le_card (Finset.filter_subset _ _)
    have sum := Finset.sum_le_sum each
    rwa [Finset.sum_const,Nat.nsmul_eq_mul] at sum
  have eSplit := (liveEdgeSplit%) G Z S zS
  rw [wCover,stable Z zSub,Nat.zero_add] at eSplit
  have lSplit := (liveEdgeSplit%) G H R hR
  rw [lCover,stable H (fun _ h=>h),Nat.zero_add] at lSplit
  have mSplit := (liveEdgeSplit%) G M L mL
  rw [mCover] at mSplit
  have turan (X : Finset (Fin n)) := C13Order45TuranReturn.inducedCap (r:=3) G X noFour
  have free : C13SmallCliqueMarkedPathBound.Free G M 9 := by
    rintro x y ⟨P⟩
    exact C13Order45ReturnCounts.noMarkedReturn T avoid (by rw [tri];decide) (by decide)
      (head_mem P) (tail_mem P) ⟨⟨P.path,fun i=>mSub (P.contained i)⟩⟩
  have mkPath := C13SmallCliqueMarkedPathBound.paid G M (by decide : 1≤9) free
  have mCap := le_min (paid G M (by omega) avoid)
    (le_min (show G.edgeCountIn M.toList≤4*M.card from by omega) (turan M))
  have lCap := le_min (paid G L (by omega) avoid) (le_min (turan L)
    (show G.edgeCountIn L.toList≤SimpleGraph.turanNumber R.card 3+H.card*R.card from by
      rw [lSplit]
      exact Nat.add_le_add (turan R) cutHL))
  have cut := C13Order45CutBound.actual T avoid (by rw [tri];change 8≤M.card+L.card;omega)
  change directed G M L≤max ((degree T.a-1)*(M.card+L.card-2*(degree T.a-1))+
    (degree T.a-1)*(degree T.a-1)) ((degree T.a-1)*(M.card+L.card)+L.card-
    (degree T.a-1)*(degree T.a-1+1)) at cut
  rw [←mSize,tri] at cut
  change directed G M L≤max 96 (112+L.card-20) at cut
  rw [show 112+L.card-20=92+L.card by omega] at cut
  have product : directed G M L≤M.card*L.card := by
    rw [directed_rows]
    have each (z : Fin n) (_ : z∈M) : (row G L z).card≤L.card :=
      Finset.card_le_card (Finset.filter_subset _ _)
    have sum := Finset.sum_le_sum each
    rwa [Finset.sum_const,Nat.nsmul_eq_mul] at sum
  have b1 : G.edgeCountIn W.toList≤SimpleGraph.turanNumber (28-Z.card) 3+(28-Z.card) := by
    rw [←sSize,eSplit]
    exact Nat.add_le_add (turan S) cutS
  have b2 := mSplit.le.trans (Nat.add_le_add (Nat.add_le_add mCap lCap) (le_min product cut))
  have bill := le_min sparse (le_min b1 b2)
  have onMarks (z : Fin n) (hz : z∈M) : f z≤5 := C13Order45TriangleThirteenMotif.markFee v hz avoid
  have marks := Finset.sum_le_sum onMarks
  have tall (z : Fin n) (hz : z∈H) : f z≤5+(if z∈Z then 1 else 0) := by
    by_cases atZ : z∈Z
    · simpa [atZ,f,show C13Order44CrownModel.cap 2=6 by decide] using C13Order44CrownPaid.row_le v (hw hz) avoid
    · simp [atZ]
      by_contra! large
      exact atZ (Finset.mem_filter.mpr ⟨hz,large⟩)
  have short (z : Fin n) (hz : z∈R) : f z≤4 := by
    obtain ⟨atL,notH⟩ := Finset.mem_sdiff.mp hz
    by_contra! large
    exact notH (Finset.mem_filter.mpr ⟨atL,large⟩)
  have tallFee := Finset.sum_le_sum tall
  have zEq : H.filter (·∈Z)=Z := by
    ext z
    exact ⟨fun hz=>(Finset.mem_filter.mp hz).2,fun hz=>Finset.mem_filter.mpr ⟨zSub hz,hz⟩⟩
  rw [Finset.sum_add_distrib,←Finset.sum_filter,zEq] at tallFee
  have shortFee := Finset.sum_le_sum short
  simp only [Finset.sum_const,Nat.nsmul_eq_mul,Nat.mul_one] at marks tallFee shortFee
  have sumW := Finset.sum_union (f:=f) mL
  rw [mCover] at sumW
  have sumL := Finset.sum_union (f:=f) hR
  rw [lCover] at sumL
  have hL := Finset.card_le_card hSub
  have zH := Finset.card_le_card zSub
  have numerical := numbers ⟨M.card,by omega⟩ ⟨H.card,by omega⟩ ⟨Z.card,by omega⟩
    (by change H.card≤28-M.card;omega) zH
  change bills M.card H.card Z.card<382 at numerical
  dsimp [bills] at numerical
  rw [show 28-M.card=L.card by omega,show L.card-H.card=R.card by omega] at numerical
  omega

#print axioms excludes
end Erdos556External.C13Order45TriangleThirteen
