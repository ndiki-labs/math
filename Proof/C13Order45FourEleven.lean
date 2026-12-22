module
import all C13Order45FourElevenMotif
import all C13Order45Dense29
import all C13Order45CutBound

/-! Christian Hissibini, private. Separate the high light rows and count
the marked rows of the dense 29-vertex exterior. These are constraints
on the same induced graph and on its actual contacts. -/
namespace Erdos556External.C13Order45FourEleven

open RamseyC12 C13PathsOnDisjointSets C13CliqueTenRowLedger
open C13ColourSmallCliqueReturns (Triangular)
open C13SmallCliquePhysicalCut (marked light exterior degree)
open C13SmallCliqueMarkedBlocks (clique)
open C13Order43MotifEmbedding (ModeOf)
open C13Order43MotifPaid (support)
open C13PartitionEdgeLedger (directed symmetric diagonal)
open C12ShortCircumference (relation)
open C13SmallCliqueDenseRows (fixed)
open C13SmallCliqueExteriorCaps (cap paid)
open scoped Classical BigOperators
set_option autoImplicit false
set_option maxRecDepth 32768
set_option maxHeartbeats 0

private def bills (m h u : Nat) : Nat :=
  let l := 29-m
  let r := l-h
  let eM := min (cap m) (min (7*m/2) (SimpleGraph.turanNumber m 4))
  let eL := min (cap r) (SimpleGraph.turanNumber r 4)+u
  let cut := min (m*l) (max 78 (75+l))
  let e := min 210 (min (max 197 (212-m)) (min (cap (29-h)+m+u) (eM+eL+cut)))
  49+e+5*m+6*h+4*r

private theorem numbers : ∀ m h u : Fin 30, h.val ≤ 29-m.val →
    u.val ≤ 29-m.val-h.val → bills m.val h.val u.val<382+u.val := by
  simp only [bills,SimpleGraph.turanNumber_eq]
  decide +kernel

theorem excludes {n : Nat} {G : Graph n} (T : Triangular G) (four : T.a=1)
    (length : T.route.length=11) (width : (exterior T).card=29)
    (avoid : ¬G.ContainsCycle 13) (dense : 382≤G.edgeCount) : False := by
  classical
  let M := marked T
  let L := light T
  let W := exterior T
  let v : ModeOf T 2 := ⟨length.symm,by rw [four];decide⟩
  let f (z : Fin n) := (support v z).length
  let H := L.filter (fun z=>5≤f z)
  let R := L \ H
  let U := R.filter (fun z=>(row G H z).Nonempty)
  let E := W \ H
  have wSize : W.card=29 := width
  have mSub : M⊆W := Finset.filter_subset _ _
  have lSub : L⊆W := Finset.sdiff_subset
  have hSub : H⊆L := Finset.filter_subset _ _
  have rSub : R⊆L := Finset.sdiff_subset
  have uSub : U⊆R := Finset.filter_subset _ _
  have hw := hSub.trans lSub
  have mL : Disjoint M L := Finset.disjoint_left.mpr (fun _ s t=>(Finset.mem_sdiff.mp t).2 s)
  have mCover : M∪L=W := Finset.union_sdiff_of_subset mSub
  have mSize := Finset.card_union_of_disjoint mL
  rw [mCover,wSize] at mSize
  have hR : Disjoint H R := Finset.disjoint_left.mpr (fun _ x y=>(Finset.mem_sdiff.mp y).2 x)
  have lCover : H∪R=L := Finset.union_sdiff_of_subset hSub
  have lSize := Finset.card_union_of_disjoint hR
  rw [lCover] at lSize
  have hE : Disjoint H E := Finset.disjoint_left.mpr (fun _ x y=>(Finset.mem_sdiff.mp y).2 x)
  have wCover : H∪E=W := Finset.union_sdiff_of_subset hw
  have eSize : E.card=29-H.card := by
    rw [show E.card=W.card-H.card from Finset.card_sdiff_of_subset hw,wSize]
  have rest : E=M∪R := by
    show (W \ H)=M∪R
    rw [←mCover,Finset.union_sdiff_distrib]
    have mh : M \ H = M := by
      ext z
      exact ⟨fun hz=>Finset.sdiff_subset hz,fun hz=>Finset.mem_sdiff.mpr
        ⟨hz,fun hit=>Finset.disjoint_left.mp mL hz (hSub hit)⟩⟩
    rw [mh]
  have live (z : Fin n) (hz : z∈W) : (row G H z).card≤1 := by
    apply Finset.card_le_one.mpr
    intro x hx y hy
    by_contra different
    obtain ⟨xH,zx⟩ := Finset.mem_filter.mp hx
    obtain ⟨yH,zy⟩ := Finset.mem_filter.mp hy
    obtain ⟨xL,xFee⟩ := Finset.mem_filter.mp xH
    obtain ⟨yL,yFee⟩ := Finset.mem_filter.mp yH
    let P := (priorTuran% C13SixMarkedReturnDebits Erdos556External.C13SixMarkedReturnDebits.pathTwo)
      W (lSub xL) hz (lSub yL) different ((relation G).symmetric zx) zy
    exact C13Order45FourElevenMotif.noTwo v avoid xL yL xFee yFee P
  have stable : directed G H H=0 := by
    unfold directed
    apply Finset.sum_eq_zero
    intro x hx
    apply Finset.sum_eq_zero
    intro y hy
    obtain ⟨atX,lx⟩ := Finset.mem_filter.mp hx
    obtain ⟨atY,ly⟩ := Finset.mem_filter.mp hy
    exact ite_eq_right (C13Order45FourElevenMotif.noEdge v avoid atX atY lx (Nat.le_trans (by decide : 4≤5) ly))
  rw [diagonal] at stable
  have hrFee (z : Fin n) (hz : z∈U) : f z≤3 := by
    obtain ⟨atR,has⟩ := Finset.mem_filter.mp hz
    obtain ⟨x,near⟩ := has
    obtain ⟨xH,zx⟩ := Finset.mem_filter.mp near
    obtain ⟨xL,xFee⟩ := Finset.mem_filter.mp xH
    by_contra! upper
    exact C13Order45FourElevenMotif.noEdge v avoid xL (rSub atR) xFee upper ((relation G).symmetric zx)
  have hM : directed G H M≤M.card := by
    rw [symmetric G H M,directed_rows]
    have sum := Finset.sum_le_sum (s:=M) (fun z hz=>live z (mSub hz))
    rwa [Finset.sum_const,Nat.nsmul_eq_mul,Nat.mul_one] at sum
  have hCut : directed G H R≤U.card := by
    rw [symmetric G H R,directed_rows]
    have each (z : Fin n) (hz : z∈R) : (row G H z).card ≤ (if z∈U then 1 else 0) := by
      split
      · exact live z (lSub (rSub hz))
      rename_i no
      by_contra! pos
      exact no (Finset.mem_filter.mpr ⟨hz,Finset.card_pos.mp pos⟩)
    have sum := Finset.sum_le_sum each
    have uf : R.filter (·∈U)=U := by
      ext z
      exact ⟨fun hz=>(Finset.mem_filter.mp hz).2,fun hz=>Finset.mem_filter.mpr ⟨uSub hz,hz⟩⟩
    rwa [←Finset.sum_filter,uf,Finset.sum_const,Nat.nsmul_eq_mul,Nat.mul_one] at sum
  have hW : directed G H E≤M.card+U.card := by
    rw [rest,symmetric G H (M∪R),directed_rows,
      Finset.sum_union (mL.mono (fun _ a=>a) rSub),←directed_rows,←directed_rows,
      symmetric G M H,symmetric G R H]
    exact Nat.add_le_add hM hCut
  have eSplit := (liveEdgeSplit%) G H E hE
  rw [wCover] at eSplit
  have lSplit := (liveEdgeSplit%) G H R hR
  rw [lCover] at lSplit
  have mSplit := (liveEdgeSplit%) G M L mL
  rw [mCover] at mSplit
  have noFive := T.maximal
  rw [show clique T.a=4 by rw [four];decide] at noFive
  have rCap := le_min (paid G R (by omega) avoid) (C13Order45TuranReturn.inducedCap (r:=4) G R noFive)
  have free : C13SmallCliqueMarkedPathBound.Free G M 8 := by
    rintro x y ⟨P⟩
    exact C13Order45ReturnCounts.noMarkedReturn T avoid (by rw [four];decide) (by decide)
      (head_mem P) (tail_mem P) ⟨⟨P.path,fun i=>mSub (P.contained i)⟩⟩
  have mkPath := C13SmallCliqueMarkedPathBound.paid G M (by decide : 1≤8) free
  have mCap := le_min (paid G M (by omega) avoid)
    (le_min (show G.edgeCountIn M.toList≤7*M.card/2 from by omega)
      (C13Order45TuranReturn.inducedCap (r:=4) G M noFive))
  have eCap := paid G E (by omega) avoid
  rw [eSize] at eCap
  have allCap := paid G W (by omega) avoid
  rw [wSize] at allCap
  change G.edgeCountIn W.toList≤210 at allCap
  have cut := C13Order45CutBound.actual T avoid (by rw [four];change 6≤M.card+L.card;omega)
  change directed G M L≤max ((degree T.a-1)*(M.card+L.card-2*(degree T.a-1))+
    (degree T.a-1)*(degree T.a-1)) ((degree T.a-1)*(M.card+L.card)+L.card-
    (degree T.a-1)*(degree T.a-1+1)) at cut
  rw [←mSize,four] at cut
  change directed G M L≤max 78 (87+L.card-12) at cut
  rw [show 87+L.card-12=75+L.card by omega] at cut
  have product : directed G M L≤M.card*L.card := by
    rw [directed_rows]
    have each (z : Fin n) (_ : z∈M) : (row G L z).card≤L.card :=
      Finset.card_le_card (Finset.filter_subset _ _)
    have sum := Finset.sum_le_sum each
    rwa [Finset.sum_const,Nat.nsmul_eq_mul] at sum
  have cutBudget := le_min product cut
  have b1 : G.edgeCountIn W.toList≤cap (29-H.card)+M.card+U.card := by omega
  have b2 : G.edgeCountIn W.toList≤
      min (cap M.card) (min (7*M.card/2) (SimpleGraph.turanNumber M.card 4))+
      (min (cap R.card) (SimpleGraph.turanNumber R.card 4)+U.card)+
      min (M.card*L.card) (max 78 (75+L.card)) := by omega
  have b3 : G.edgeCountIn W.toList≤max 197 (212-M.card) := by
    by_cases high : 198≤G.edgeCountIn W.toList
    · have bound := C13Order45Dense29.markCost T width avoid high
      have entry : G.edgeCountIn W.toList≤212-M.card := by change G.edgeCountIn W.toList+M.card≤212 at bound;omega
      exact entry.trans (Nat.le_max_right _ _)
    exact (show G.edgeCountIn W.toList≤197 by omega).trans (Nat.le_max_left _ _)
  have bill := le_min allCap (le_min b3 (le_min b1 b2))
  have marks := Finset.sum_le_sum (fun z hz=>C13Order45FourElevenMotif.markFee v hz avoid)
  have hiFee := Finset.sum_le_sum (s:=H) (fun z hz=>C13Order43MotifPaid.row_le v (hw hz) avoid)
  change (∑ z∈M,f z)≤∑ _z∈M,5 at marks
  change (∑ z∈H,f z)≤∑ _z∈H,6 at hiFee
  have tar (z : Fin n) (hz : z∈R) : f z+(if z∈U then 1 else 0)≤4 := by
    by_cases low : z∈U
    · have fact := hrFee z low
      simp [low]
      omega
    obtain ⟨atL,notHigh⟩ := Finset.mem_sdiff.mp hz
    simp [low]
    by_contra! high
    exact notHigh (Finset.mem_filter.mpr ⟨atL,high⟩)
  have loFee := Finset.sum_le_sum tar
  have uf : R.filter (·∈U)=U := by
    ext z
    exact ⟨fun hz=>(Finset.mem_filter.mp hz).2,fun hz=>Finset.mem_filter.mpr ⟨uSub hz,hz⟩⟩
  rw [Finset.sum_add_distrib,←Finset.sum_filter,uf] at loFee
  simp only [Finset.sum_const,Nat.nsmul_eq_mul,Nat.mul_one] at marks hiFee loFee
  have fees := Finset.sum_union (f:=f) mL
  rw [mCover] at fees
  have lightFees := Finset.sum_union (f:=f) hR
  rw [lCover] at lightFees
  have parent := (priorTuran% C13Order43ExteriorLedger Erdos556External.C13Order43ExteriorLedger.exterior_pay)
    T 0 length.symm avoid v
  rw [show fixed T.a 0=49 by rw [four];decide] at parent
  change G.edgeCount≤49+G.edgeCountIn W.toList+(∑ z∈W,f z) at parent
  have hL := Finset.card_le_card hSub
  have uR := Finset.card_le_card uSub
  have numeric := numbers ⟨M.card,by omega⟩ ⟨H.card,by omega⟩ ⟨U.card,by omega⟩
    (by change H.card≤29-M.card;omega) (by change U.card≤29-M.card-H.card;omega)
  change bills M.card H.card U.card<382+U.card at numeric
  dsimp [bills] at numeric
  rw [show 29-M.card=L.card by omega,show L.card-H.card=R.card by omega] at numeric
  omega

#print axioms excludes
end Erdos556External.C13Order45FourEleven
