module
import all C13Order45CutBound
import all C13Order45CrownLight
import all C13Order46CleanAtFour

/-! Christian Hissibini, private. In the last five-clique profiles
the light rows with four or more contacts are pairwise nonadjacent. -/
namespace Erdos556External.C13Order46FiveEleven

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

private abbrev fullRows := (priorTuran% C13Order44CrownModel Erdos556External.C13Order44CrownModel.allowed) 0 6

private theorem fiveEdges : fullRows.all (fun A=>fullRows.all (fun B=>
    A.any (fun a=>B.any (connects 0 6 a))))=true := by decide +kernel

private theorem noFive {n : Nat} {G : Graph n} {T : Triangular G} (v : ModeOf T 0)
    (avoid : ¬G.ContainsCycle 13) {x y : Fin n} (hx : x∈exterior T) (hy : y∈exterior T)
    (fx : 6≤(support v x).length) (fy : 6≤(support v y).length)
    (P : On (relation G) 5 x y (↑(exterior T) : Set (Fin n))) : False := by
  let A := (support v x).take 6
  let B := (support v y).take 6
  have aSub : A.Sublist (support v x) := List.take_sublist _ _
  have bSub : B.Sublist (support v y) := List.take_sublist _ _
  have allowed {z : Fin n} (out : z∈exterior T) {F : List (V 0)}
      (sub : F.Sublist (support v z)) (lenF : F.length=6) : F∈fullRows :=
    (priorTuran% C13Order44CrownModel Erdos556External.C13Order44CrownModel.member)
      0 (sub.trans List.filter_sublist) lenF
      ((priorTuran% C13Order44CrownPaid Erdos556External.C13Order44CrownPaid.permitted) v out sub avoid)
  have aOkay := allowed hx aSub (by simp [A,fx])
  have bOkay := allowed hy bSub (by simp [B,fy])
  obtain ⟨a,ha,step⟩ := List.any_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp fiveEdges A aOkay) B bOkay)
  obtain ⟨b,hb,link⟩ := List.any_eq_true.mp step
  exact (priorTuran% C13Order44CrownPaid Erdos556External.C13Order44CrownPaid.conflictOn)
    v P (by decide) (by decide) (by decide) avoid
    ((priorTuran% C13Order44CrownPaid Erdos556External.C13Order44CrownPaid.member) v aSub ha)
    ((priorTuran% C13Order44CrownPaid Erdos556External.C13Order44CrownPaid.member) v bSub hb) link

private theorem arithmetic : ∀ m h : Fin 30,h.val≤29-m.val→
    let l := 29-m.val
    let r := l-h.val
    let bound := min 197 (3*m.val+min (m.val*l) (max 78 (75+l))+SimpleGraph.turanNumber r 5+r)
    386≤48+bound+6*m.val+3*r+5*h.val→ m.val=18 ∧ h.val=0 := by
  simp only [SimpleGraph.turanNumber_eq]
  decide +kernel

theorem excludes {n : Nat} {G : Graph n} (T : Triangular G) (five : T.a=2)
    (length : T.route.length=11) (width : (exterior T).card=29)
    (avoid : ¬G.ContainsCycle 13) (dense : 386≤G.edgeCount) : False := by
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
  have wCard : W.card = 29 := width
  have cut := C13Order45CutBound.actual T avoid (by rw [five];change 6≤M.card+L.card;omega)
  change directed G M L≤max ((degree T.a-1)*(M.card+L.card-2*(degree T.a-1))+
    (degree T.a-1)*(degree T.a-1)) ((degree T.a-1)*(M.card+L.card)+L.card-
    (degree T.a-1)*(degree T.a-1+1)) at cut
  rw [←wSize,five] at cut
  change directed G M L ≤ max 78 (87 + L.card - 12) at cut
  rw [show 87 + L.card - 12 = 75 + L.card by omega] at cut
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
  have mSub : M⊆W := Finset.filter_subset _ _
  have lSub : L⊆W := Finset.sdiff_subset
  let e := G.edgeCountIn W.toList
  have eBound : G.edgeCountIn W.toList≤3*M.card+min (M.card*L.card) (max 78 (75+L.card))+
      SimpleGraph.turanNumber R.card 5+R.card := by
    have cross : directed G M L≤M.card*L.card := by
      rw [directed_rows]
      have sum := Finset.sum_le_sum (s:=M) (fun z _=>Finset.card_le_card
        (Finset.filter_subset (fun y=>G.adj z y=true) L))
      simpa [row] using sum
    have chosen := le_min cross cut
    omega
  by_cases high : 198≤e
  · obtain ⟨D⟩ := (priorTuran% C13Order45Dense29 Erdos556External.C13Order45Dense29.recruit)
      G W width avoid noSix high
    have fee := C13Order46CleanAtFour.paid (T:=T) D avoid (fun z=>(support view z).length)
      left (fun _ zL=>C13Order45CrownLight.cap view zL avoid noSixLight)
      (fun xL yL fx fy P=>noPath view xL yL avoid fx fy 1 P)
    rw [sumW,width] at fee
    have defect := C13Order44CleanFee.dirtyCap D
    change (W \ C13Order44CleanFee.clean D).card≤2*((D.A.card*D.B.card-e)/2) at defect
    have sizes := Finset.card_union_of_disjoint D.apart
    rw [D.cover,width] at sizes
    have table : ∀ k : Fin 30,k.val*(29-k.val)≤210 := by decide +kernel
    have product := table ⟨D.A.card,by omega⟩
    change D.A.card*(29-D.A.card)≤210 at product
    rw [show 29-D.A.card=D.B.card by omega] at product
    have bound := D.product
    change e≤D.A.card*D.B.card at bound
    change G.edgeCount≤48+e+_ at paid
    change (∑ z∈M,(support view z).length)+(∑ z∈H,(support view z).length)+
      (∑ z∈R,(support view z).length)≤3*29+3*(W \ C13Order44CleanFee.clean D).card+7 at fee
    omega
  let m : Fin 30 := ⟨M.card,by omega⟩
  let h : Fin 30 := ⟨H.card,by omega⟩
  have hOk : h.val≤29-m.val := by change H.card≤29-M.card;omega
  have eNum : e≤3*m.val+min (m.val*(29-m.val)) (max 78 (75+(29-m.val)))+
       SimpleGraph.turanNumber (29-m.val-h.val) 5+(29-m.val-h.val) := by
    change e≤3*M.card+min (M.card*(29-M.card)) (max 78 (75+(29-M.card)))+
      SimpleGraph.turanNumber (29-M.card-H.card) 5+(29-M.card-H.card)
    rw [show 29-M.card=L.card by omega,show L.card-H.card=R.card by omega]
    exact eBound
  have capFee : 386≤48+e+6*m.val+3*(29-m.val-h.val)+5*h.val := by
    change 386≤48+e+6*M.card+3*(29-M.card-H.card)+5*H.card
    rw [show 29-M.card=L.card by omega,show L.card-H.card=R.card by omega]
    change G.edgeCount≤48+e+_ at paid
    omega
  have rare : M.card=18 ∧ H.card=0 := by
    apply arithmetic m h hOk
    change 386≤48+min 197 _+6*M.card+3*(29-M.card-H.card)+5*H.card
    have limit := le_min (show e≤197 by omega) eNum
    omega
  have eSize : e=197 := by
    obtain ⟨mSize,hSize⟩ := rare
    change 386≤48+e+6*M.card+3*(29-M.card-H.card)+5*H.card at capFee
    rw [mSize,hSize] at capFee
    omega
  have allRich (z : Fin n) (hz : z∈M) : 6≤(support view z).length := by
    by_contra! small
    have estimate := Finset.sum_le_sum (s:=M.erase z) (fun x hx=>left x (Finset.mem_of_mem_erase hx))
    rw [Finset.sum_const,Nat.nsmul_eq_mul,Finset.card_erase_of_mem hz] at estimate
    have split := Finset.sum_erase_add (s:=M) (a:=z) (fun x=>(support view x).length) hz
    obtain ⟨mSize,hSize⟩ := rare
    change G.edgeCount≤48+e+_ at paid
    omega
  have freeM : C13SmallCliqueMarkedPathBound.Free G M 5 := by
    rintro x y ⟨P⟩
    have hx := (head_mem P : x∈M)
    have hy := (tail_mem P : y∈M)
    exact noFive view avoid (mSub hx) (mSub hy) (allRich x hx) (allRich y hy)
      ⟨P.path,fun i=>mSub (P.contained i)⟩
  have stronger := C13SmallCliqueMarkedPathBound.paid G M (by decide : 1≤5) freeM
  have crossing : directed G M L≤max 78 (75+L.card) := cut
  obtain ⟨mSize,hSize⟩ := rare
  have fixedCap : SimpleGraph.turanNumber R.card 5=48 := by rw [show R.card=11 by omega];decide +kernel
  change e=G.edgeCountIn M.toList+G.edgeCountIn L.toList+directed G M L at edges
  omega

#print axioms excludes
end Erdos556External.C13Order46FiveEleven
