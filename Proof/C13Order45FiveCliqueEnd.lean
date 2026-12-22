module
import all C13Order45CutBound
import all C13Order45CrownLight

/-! Christian Hissibini, private. In the last five-clique profiles
the light rows with four or more contacts are pairwise nonadjacent. -/
namespace Erdos556External.C13Order45FiveCliqueEnd

open RamseyC12 C13PathsOnDisjointSets C12CliqueExteriorPaths C13CliqueTenRowLedger
open C13ColourSmallCliqueReturns (Triangular)
open C13SmallCliquePhysicalCut (exterior marked light degree)
open C13SmallCliqueMarkedBlocks (clique)
open C13PartitionEdgeLedger (directed symmetric diagonal)
open C13Order44CrownEmbedding (ModeOf embedding put crown imagesCrown cliqueMap)
open C13Order44CrownModel (V len connects)
open C13Order44CrownPaid (support)
open C13Order49AnchorWindows (contacts contact_iff)
open C12ShortCircumference (relation)
open C13SmallCliqueDenseRows (fixed)
open scoped Classical BigOperators
set_option autoImplicit false
set_option maxRecDepth 32768
set_option maxHeartbeats 0

open C13Order45CrownLight (candidates realizedRow)

private theorem noSixLight : (candidates 0 6).isEmpty=true := by decide +kernel
private theorem conflictFour : ∀ s : Fin 2,(candidates 0 4).all (fun A=>(candidates 0 4).all
    (fun B=>A.any (fun i=>B.any (connects 0 (10-s.val) i))))=true := by decide +kernel

private theorem noPath {n : Nat} {G : Graph n} {T : Triangular G} (view : ModeOf T 0)
    {x y : Fin n} (atX : x∈light T) (atY : y∈light T) (avoid : ¬G.ContainsCycle 13)
    (dX : 4≤(support view x).length) (dY : 4≤(support view y).length)
    (s : Fin 2) (P : On (relation G) (s.val+1) x y (↑(exterior T) : Set (Fin n))) : False := by
  let A := (support view x).take 4
  let B := (support view y).take 4
  have subA : A.Sublist (support view x) := List.take_sublist _ _
  have subB : B.Sublist (support view y) := List.take_sublist _ _
  have fitsA := realizedRow view atX subA avoid
  have fitsB := realizedRow view atY subB avoid
  rw [show A.length=4 by simp [A,dX]] at fitsA
  rw [show B.length=4 by simp [B,dY]] at fitsB
  obtain ⟨a,ha,found⟩ := List.any_eq_true.mp
    (List.all_eq_true.mp (List.all_eq_true.mp (conflictFour s) A fitsA) B fitsB)
  obtain ⟨b,hb,link⟩ := List.any_eq_true.mp found
  have hA : a∈contacts G (embedding view) x :=
    (contact_iff G _ _ _).mpr (List.mem_filter.mp (subA.subset ha)).2
  have hB : b∈contacts G (embedding view) y :=
    (contact_iff G _ _ _).mpr (List.mem_filter.mp (subB.subset hb)).2
  exact (priorTuran% C13Order44CrownPaid Erdos556External.C13Order44CrownPaid.conflictOn)
    view P (by have := s.isLt;omega) (by omega) (by have := s.isLt;omega) avoid hA hB link

private def rowScore (m l h : Nat) : Prop :=
  48+min 196 (3*m+max 75 (72+l)+SimpleGraph.turanNumber (l-h) 5+(l-h))+
    6*m+3*(l-h)+5*h<382

private theorem arithmetic : ∀ m h : Fin 29, h.val ≤ 28 - m.val → rowScore m.val (28 - m.val) h.val := by
  unfold rowScore
  simp only [SimpleGraph.turanNumber_eq]
  decide +kernel

theorem excludes {n : Nat} {G : Graph n} (T : Triangular G) (five : T.a=2)
    (length : T.route.length=11) (width : (exterior T).card=28)
    (avoid : ¬G.ContainsCycle 13) (dense : 382≤G.edgeCount) : False := by
  classical
  let M := marked T
  let L := light T
  let W := exterior T
  let view : ModeOf T 0 := ⟨length.symm,by rw [five];decide⟩
  let H := L.filter (fun z=>4≤(support view z).length)
  let R := L\H
  have hSub : H⊆L := Finset.filter_subset _ _
  have apart : Disjoint H R := Finset.disjoint_left.mpr (fun _ x y=>(Finset.mem_sdiff.mp y).2 x)
  have cover : H∪R=L := Finset.union_sdiff_of_subset hSub
  have hSize := Finset.card_union_of_disjoint apart
  rw [cover] at hSize
  have whole : M∪L=W := Finset.union_sdiff_of_subset (Finset.filter_subset _ _)
  have dis : Disjoint M L := Finset.disjoint_left.mpr (fun _ x y=>(Finset.mem_sdiff.mp y).2 x)
  have wSize := Finset.card_union_of_disjoint dis
  rw [whole,width] at wSize
  have free : C13SmallCliqueMarkedPathBound.Free G M 7 := by
    rintro u v ⟨P⟩
    exact C13Order45ReturnCounts.noMarkedReturn T avoid (by rw [five];decide) (by decide)
      (head_mem P) (tail_mem P) ⟨⟨P.path,fun i=>(Finset.mem_filter.mp (P.contained i)).1⟩⟩
  have markEdges := C13SmallCliqueMarkedPathBound.paid G M (by decide : 1≤7) free
  have noSix := T.maximal
  rw [show clique T.a=5 by rw [five];decide] at noSix
  have hZero : directed G H H=0 := by
    unfold directed
    apply Finset.sum_eq_zero
    intro x hx
    apply Finset.sum_eq_zero
    intro y hy
    obtain ⟨xL,xSize⟩ := Finset.mem_filter.mp hx
    obtain ⟨yL,ySize⟩ := Finset.mem_filter.mp hy
    apply ite_eq_right
    intro near
    let P := (priorTuran% C13Order43ExteriorLedger Erdos556External.C13Order43ExteriorLedger.edgePath)
      (Finset.sdiff_subset xL : x∈W) (Finset.sdiff_subset yL : y∈W) near
    exact noPath view xL yL avoid xSize ySize 0 P
  rw [diagonal] at hZero
  have cross : directed G H R≤R.card := by
    rw [symmetric G H R,directed_rows]
    have each (z : Fin n) (hz : z∈R) : (row G H z).card≤1 := by
      apply Finset.card_le_one.mpr
      intro x hx y hy
      by_contra different
      obtain ⟨xH,zx⟩ := Finset.mem_filter.mp hx
      obtain ⟨yH,zy⟩ := Finset.mem_filter.mp hy
      obtain ⟨xL,xSize⟩ := Finset.mem_filter.mp xH
      obtain ⟨yL,ySize⟩ := Finset.mem_filter.mp yH
      let P := (priorTuran% C13SixMarkedReturnDebits Erdos556External.C13SixMarkedReturnDebits.pathTwo)
        W (Finset.sdiff_subset xL) (Finset.sdiff_subset (Finset.sdiff_subset hz : z∈L))
        (Finset.sdiff_subset yL) different ((relation G).symmetric zx) zy
      exact noPath view xL yL avoid xSize ySize 1 P
    have sum := Finset.sum_le_sum each
    rwa [Finset.sum_const,Nat.nsmul_eq_mul,Nat.mul_one] at sum
  have splitL := (liveEdgeSplit%) G H R apart
  rw [cover] at splitL
  have right := C13Order45TuranReturn.inducedCap (r:=5) G R noSix
  have lightEdges : G.edgeCountIn L.toList≤SimpleGraph.turanNumber R.card 5+R.card := by omega
  have wCard : W.card = 28 := width
  have wholeCap := C13SmallCliqueExteriorCaps.paid G W (by omega) avoid
  rw [wCard] at wholeCap
  change G.edgeCountIn W.toList≤196 at wholeCap
  have cut := C13Order45CutBound.actual T avoid (by rw [five];change 6≤M.card+L.card;omega)
  change directed G M L≤max ((degree T.a-1)*(M.card+L.card-2*(degree T.a-1))+
    (degree T.a-1)*(degree T.a-1)) ((degree T.a-1)*(M.card+L.card)+L.card-
    (degree T.a-1)*(degree T.a-1+1)) at cut
  rw [←wSize,five] at cut
  change directed G M L ≤ max 75 (84 + L.card - 12) at cut
  rw [show 84 + L.card - 12 = 72 + L.card by omega] at cut
  have edges := (liveEdgeSplit%) G M L dis
  rw [whole] at edges
  have left (z : Fin n) (hz : z∈M) : (support view z).length≤6 :=
    C13Order44CrownPaid.row_le view (Finset.mem_filter.mp hz).1 avoid
  have strong (z : Fin n) (hz : z∈H) : (support view z).length≤5 := C13Order45CrownLight.cap view (hSub hz) avoid noSixLight
  have weak (z : Fin n) (hz : z∈R) : (support view z).length≤3 := by
    obtain ⟨atL,notStrong⟩ := Finset.mem_sdiff.mp hz
    by_contra! big
    exact notStrong (Finset.mem_filter.mpr ⟨atL,big⟩)
  have leftSum := Finset.sum_le_sum left
  have strongSum := Finset.sum_le_sum strong
  have weakSum := Finset.sum_le_sum weak
  simp only [Finset.sum_const,Nat.nsmul_eq_mul] at leftSum strongSum weakSum
  have paid := (priorTuran% C13Order44CrownLedger Erdos556External.C13Order44CrownLedger.coreLedger)
    T view 0 length.symm avoid
  change G.edgeCount≤fixed T.a 0+G.edgeCountIn W.toList+
    (∑ z∈W,(support view z).length) at paid
  have sumW : (∑ z∈W,(support view z).length) =
      (∑ z∈M,(support view z).length)+(∑ z∈H,(support view z).length)+(∑ z∈R,(support view z).length) := by
    rw [←whole,Finset.sum_union dis,←cover,Finset.sum_union apart,Nat.add_assoc]
  rw [show fixed T.a 0=48 by rw [five];decide,sumW] at paid
  have hFit : H.card≤L.card := Finset.card_le_card hSub
  have number := arithmetic ⟨M.card,by omega⟩ ⟨H.card,by omega⟩ (by change H.card≤28-M.card;omega)
  change rowScore M.card (28-M.card) H.card at number
  unfold rowScore at number
  rw [show 28-M.card=L.card by omega,show L.card-H.card=R.card by omega] at number
  have exactCap : G.edgeCountIn W.toList≤min 196 (3*M.card+max 75 (72+L.card)+SimpleGraph.turanNumber R.card 5+R.card) :=
    le_min wholeCap (by omega)
  change G.edgeCount≤48+G.edgeCountIn W.toList+
    ((∑ z∈M,(support view z).length)+(∑ z∈H,(support view z).length)+(∑ z∈R,(support view z).length)) at paid
  omega

#print axioms excludes
end Erdos556External.C13Order45FiveCliqueEnd
