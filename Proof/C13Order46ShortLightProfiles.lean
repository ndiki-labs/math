module
import all C13Order45LightSeparation
import all C13Order45CutBound
import all C13Order45CrownLight
import all C13Order45MotifLight
import all C13Order46ShortClean
import all C13Order46FiveTwelveLedger

/-! Christian Hissibini, private. Couple the actual light neighbourhoods
to Turán bounds and the marked path bound in three short-return profiles. -/
namespace Erdos556External.C13Order46ShortLightProfiles

open RamseyC12 C13PathsOnDisjointSets C13CliqueTenRowLedger
open C13ColourSmallCliqueReturns (Triangular)
open C13SmallCliquePhysicalCut (exterior marked light degree)
open C13SmallCliqueMarkedBlocks (clique threshold)
open C13PartitionEdgeLedger (directed)
open C13SmallCliqueDenseRows (fixed)
open C13SmallCliqueExteriorCaps (cap)
open C12ShortCircumference (relation)
open C13Order44DenseCut (DenseParts)
open scoped Classical BigOperators
set_option autoImplicit false
set_option maxRecDepth 32768
set_option maxHeartbeats 0

private def bill (a : Fin 3) (w limit fee m h topM topL first : Nat) : Nat :=
  let l := w-m
  let r := l-h
  let d := degree a-1
  let t := clique a
  let marks := min (cap m) (min ((threshold a-1)*m/2) (SimpleGraph.turanNumber m t))
  let lights := min (cap l) (min (SimpleGraph.turanNumber l t) (SimpleGraph.turanNumber r t+r))
  let cut := min (m*l) (max (d*(w-2*d)+d*d) (d*w+l-d*(d+1)))
  fee+min limit (marks+lights+cut)+topM*m+topL*h+(first-1)*r

private theorem close {n : Nat} {G : Graph n} (T : Triangular G) (a : Fin 3)
    (type : T.a=a) {w limit fee topM topL first : Nat}
    (width : (exterior T).card=w) (fit : w≤34) (room : 2*(degree a-1)≤w)
    (capW : G.edgeCountIn (exterior T).toList≤limit)
    (avoid : ¬G.ContainsCycle 13) (dense : 386≤G.edgeCount) (f : Fin n→Nat)
    (ledger : G.edgeCount≤fee+G.edgeCountIn (exterior T).toList+(∑ z∈exterior T,f z))
    (topMark : ∀ z∈marked T,f z≤topM) (topLight : ∀ z∈light T,f z≤topL)
    (separated : ∀ {x y}, x∈light T→y∈light T→first≤f x→first≤f y→∀ s : Fin 2,
      On (relation G) (s.val+1) x y (↑(exterior T) : Set (Fin n))→False)
    (checked : ∀ m h : Fin (w+1), h.val ≤ w-m.val → bill a w limit fee m.val h.val topM topL first<386) : False := by
  classical
  let M := marked T
  let L := light T
  let W := exterior T
  have wSize : W.card=w := width
  have mSub : M⊆W := Finset.filter_subset _ _
  have lSub : L⊆W := Finset.sdiff_subset
  have apart : Disjoint M L := Finset.disjoint_left.mpr (fun _ x y=>(Finset.mem_sdiff.mp y).2 x)
  have cover : M∪L=W := Finset.union_sdiff_of_subset mSub
  have sizes := Finset.card_union_of_disjoint apart
  rw [cover,wSize] at sizes
  have totalFee := Finset.sum_union (f:=f) apart
  rw [cover] at totalFee
  have markSum := Finset.sum_le_sum topMark
  rw [Finset.sum_const,Nat.nsmul_eq_mul,Nat.mul_comm] at markSum
  change (∑ z∈M,f z)≤topM*M.card at markSum
  have noClique := T.maximal
  rw [type] at noClique
  obtain ⟨h,hSmall,lightEdges,lightSum⟩ :=
    C13Order45LightSeparation.budget (r:=clique a) G W L lSub f topL first topLight noClique separated
  have capM := C13SmallCliqueExteriorCaps.paid G M (by omega) avoid
  have capL := C13SmallCliqueExteriorCaps.paid G L (by omega) avoid
  have turanM := C13Order45TuranReturn.inducedCap (r:=clique a) G M noClique
  have turanL := C13Order45TuranReturn.inducedCap (r:=clique a) G L noClique
  have len : ∀ a : Fin 3,1≤threshold a ∧ threshold a≤10 := by decide +kernel
  have free : C13SmallCliqueMarkedPathBound.Free G M (threshold a) := by
    rintro x y ⟨Q⟩
    exact C13Order45ReturnCounts.noMarkedReturn T avoid (by rw [type]) (len a).2
      (head_mem Q) (tail_mem Q) ⟨⟨Q.path,fun i=>mSub (Q.contained i)⟩⟩
  have markEdges := C13SmallCliqueMarkedPathBound.paid G M (len a).1 free
  have ledgerEdges := (liveEdgeSplit%) G M L apart
  rw [cover] at ledgerEdges
  have mEdges : G.edgeCountIn M.toList≤min (cap M.card)
      (min ((threshold a-1)*M.card/2) (SimpleGraph.turanNumber M.card (clique a))) :=
    le_min capM (le_min (by omega) turanM)
  have lEdges := le_min capL (le_min turanL lightEdges)
  let D := degree a-1
  have cut := C13Order45CutBound.actual T avoid (by rw [type,←sizes];exact room)
  change directed G M L≤max ((degree T.a-1)*(M.card+L.card-2*(degree T.a-1))+
    (degree T.a-1)*(degree T.a-1)) ((degree T.a-1)*(M.card+L.card)+L.card-
    (degree T.a-1)*(degree T.a-1+1)) at cut
  rw [←sizes,type] at cut
  have cutProduct : directed G M L≤M.card*L.card := by
    rw [directed_rows]
    exact (Finset.sum_le_sum (s:=M) (fun x _=>Finset.card_le_card
      (Finset.filter_subset (fun y=>G.adj x y=true) L))).trans_eq (by
        rw [Finset.sum_const,Nat.nsmul_eq_mul])
  have cutEdges := le_min cutProduct cut
  have eCap : G.edgeCountIn W.toList≤
      min limit (min (cap M.card)
        (min ((threshold a-1)*M.card/2) (SimpleGraph.turanNumber M.card (clique a)))+
      min (cap L.card) (min (SimpleGraph.turanNumber L.card (clique a))
        (SimpleGraph.turanNumber (L.card-h) (clique a)+(L.card-h)))+
      min (M.card*L.card) (max (D*(w-2*D)+D*D) (D*w+L.card-D*(D+1)))) :=
    le_min capW (Nat.le_of_eq ledgerEdges |>.trans (Nat.add_le_add (Nat.add_le_add mEdges lEdges) cutEdges))
  have number := checked ⟨M.card,by omega⟩ ⟨h,by omega⟩ (by change h≤w-M.card;omega)
  change bill a w limit fee M.card h topM topL first<386 at number
  dsimp [bill] at number
  rw [show w-M.card=L.card by omega] at number
  change G.edgeCount≤fee+G.edgeCountIn W.toList+(∑ z∈W,f z) at ledger
  dsimp [D] at eCap
  omega

private theorem noSix {n : Nat} {G : Graph n} (T : Triangular G) :
    ¬∃ F : Fin 6 ↪ Fin n,∀ i j,i≠j→G.adj (F i) (F j)=true := by
  rintro ⟨F,edges⟩
  have room : clique T.a+1≤6 := (by decide : ∀ a : Fin 3,clique a+1≤6) T.a
  let cast : Fin (clique T.a+1) ↪ Fin 6 := ⟨Fin.castLE room,Fin.castLE_injective room⟩
  exact T.maximal ⟨cast.trans F,fun i j ne=>edges _ _ (fun eq=>ne (cast.injective eq))⟩

private theorem denseClose {n : Nat} {G : Graph n} (T : Triangular G)
    {w fee top low upper : Nat} (width : (exterior T).card=w) (topLow : 4≤top)
    (avoid : ¬G.ContainsCycle 13) (dense : 386≤G.edgeCount) (f : Fin n→Nat)
    (ledger : G.edgeCount≤fee+G.edgeCountIn (exterior T).toList+(∑ z∈exterior T,f z))
    (topMark : ∀ z∈marked T,f z≤top) (topLight : ∀ z∈light T,f z≤5)
    (separated : ∀ {x y}, x∈light T→y∈light T→5≤f x→5≤f y→
      On (relation G) 2 x y (↑(exterior T) : Set (Fin n))→False)
    (high : low≤G.edgeCountIn (exterior T).toList) (D : DenseParts G (exterior T))
    (capacity : ∀ a : Nat,a≤w→a*(w-a)≤upper)
    (closed : ∀ e d : Nat,low≤e→e≤upper→d≤upper-e→fee+e+(4*w+max (top-4) 1*d+top-2)<386) : False := by
  have pay := C13Order46ShortClean.paid D avoid f top topLow topMark topLight
    (fun h1 h2 d1 d2 P=>separated h1 h2 d1 d2 P)
  let W := exterior T
  let R := W \ C13Order44CleanFee.clean D
  let e := G.edgeCountIn W.toList
  have sizes := Finset.card_union_of_disjoint D.apart
  rw [D.cover,width] at sizes
  have product := capacity D.A.card (by omega)
  rw [show w-D.A.card=D.B.card by omega] at product
  have bound := D.product
  change e≤D.A.card*D.B.card at bound
  have defects := C13Order44CleanFee.dirtyCap D
  change R.card≤2*((D.A.card*D.B.card-e)/2) at defects
  have stock := closed e R.card high (bound.trans product) (by omega)
  change (∑ z∈W,f z)≤4*W.card+max (top-4) 1*R.card+top-2 at pay
  rw [width] at pay
  change G.edgeCount≤fee+e+(∑ z∈W,f z) at ledger
  omega

theorem fourTwelve {n : Nat} {G : Graph n} (T : Triangular G) (type : T.a=1)
    (length : T.route.length=12) (width : (exterior T).card=29)
    (avoid : ¬G.ContainsCycle 13) (dense : 386≤G.edgeCount) : False := by
  let view : C13Order44CrownEmbedding.ModeOf T 3 := ⟨length.symm,by rw [type];decide⟩
  let f (z : Fin n) := (C13Order44CrownPaid.support view z).length
  have ledger := (priorTuran% C13Order44CrownLedger Erdos556External.C13Order44CrownLedger.coreLedger)
    T view 1 length.symm avoid
  rw [show fixed T.a 1=53 by rw [type];decide +kernel] at ledger
  have capL : (C13Order45CrownLight.candidates 3 6).isEmpty=true := by decide +kernel
  have coverage : ∀ s : Fin 2,(C13Order45CrownLight.candidates 3 5).all (fun A=>
      (C13Order45CrownLight.candidates 3 5).all (fun B=>
        A.any (fun i=>B.any (C13Order44CrownModel.connects 3 (10-s.val) i))))=true := by
    decide +kernel
  have topMark (z : Fin n) (hz : z∈marked T) : f z≤5 :=
    C13Order44CrownPaid.row_le view (Finset.mem_filter.mp hz).1 avoid
  have topLight (z : Fin n) (hz : z∈light T) : f z≤5 :=
    C13Order45CrownLight.cap view hz avoid capL
  have separated {x y : Fin n} (xL : x∈light T) (yL : y∈light T) (dx : 5≤f x) (dy : 5≤f y)
      (s : Fin 2) (P : On (relation G) (s.val+1) x y (↑(exterior T) : Set (Fin n))) : False :=
    C13Order45CrownLight.forbidden view avoid s (coverage s) xL yL dx dy P
  by_cases e : 198≤G.edgeCountIn (exterior T).toList
  · obtain ⟨D⟩ := (priorTuran% C13Order45Dense29 Erdos556External.C13Order45Dense29.recruit)
      G (exterior T) width avoid (noSix T) e
    apply denseClose T width (by decide) avoid dense f ledger topMark topLight
      (fun xL yL dx dy path=>separated xL yL dx dy 1 path) e D (upper:=210)
    · have table : ∀ a : Fin 30,a.val*(29-a.val)≤210 := by decide +kernel
      intro a fit
      exact table ⟨a,by omega⟩
    · intro edges dirt plenty fit miss
      change 53+edges+(4*29+max (5-4) 1*dirt+5-2)<386
      rw [show max (5-4 : Nat) 1=1 by decide]
      omega
  have sparse : G.edgeCountIn (exterior T).toList≤197 := by omega
  apply close T 1 type width (by decide : 29≤34) (by decide) sparse avoid dense f ledger
    (topM:=5) (topL:=5) (first:=5) topMark topLight
    (fun xL yL dx dy s path=>separated xL yL dx dy s path)
  unfold bill
  simp only [SimpleGraph.turanNumber_eq]
  decide +kernel

#print axioms fourTwelve

theorem fourThirteen {n : Nat} {G : Graph n} (T : Triangular G) (type : T.a=1)
    (length : T.route.length=13) (width : (exterior T).card=28)
    (avoid : ¬G.ContainsCycle 13) (dense : 386≤G.edgeCount) : False := by
  let view : C13Order43MotifEmbedding.ModeOf T 3 := ⟨length.symm,by rw [type];decide⟩
  let f (z : Fin n) := (C13Order43MotifPaid.support view z).length
  have ledger := (priorTuran% C13Order43ExteriorLedger Erdos556External.C13Order43ExteriorLedger.exterior_pay)
    T 2 length.symm avoid view
  rw [show fixed T.a 2=54 by rw [type];decide +kernel] at ledger
  have capL : (C13Order45MotifLight.candidates 3 6).isEmpty=true := by decide +kernel
  have topMark (z : Fin n) (hz : z∈marked T) : f z≤6 :=
    C13Order43MotifPaid.row_le view (Finset.mem_filter.mp hz).1 avoid
  have topLight (z : Fin n) (hz : z∈light T) : f z≤5 :=
    C13Order45MotifLight.cap view hz avoid capL
  have separated {x y : Fin n} (xL : x∈light T) (yL : y∈light T) (dx : 5≤f x) (dy : 5≤f y)
      (s : Fin 2) (P : On (relation G) (s.val+1) x y (↑(exterior T) : Set (Fin n))) : False :=
    C13Order45MotifLight.forbidden view (by decide) avoid s xL yL dx dy P
  by_cases e : 184≤G.edgeCountIn (exterior T).toList
  · obtain ⟨D⟩ := C13Order44DenseCut.recruit G (exterior T) width avoid (noSix T) e
    apply denseClose T width (by decide) avoid dense f ledger topMark topLight
      (fun xL yL dx dy path=>separated xL yL dx dy 1 path) e D (upper:=196)
    · have table : ∀ a : Fin 29,a.val*(28-a.val)≤196 := by decide +kernel
      intro a fit
      exact table ⟨a,by omega⟩
    · intro edges dirt plenty fit miss
      change 54+edges+(4*28+max (6-4) 1*dirt+6-2)<386
      rw [show max (6-4 : Nat) 1=2 by decide]
      omega
  have sparse : G.edgeCountIn (exterior T).toList≤183 := by omega
  apply close T 1 type width (by decide : 28≤34) (by decide) sparse avoid dense f ledger
    (topM:=6) (topL:=5) (first:=5) topMark topLight
    (fun xL yL dx dy s path=>separated xL yL dx dy s path)
  unfold bill
  simp only [SimpleGraph.turanNumber_eq]
  decide +kernel

#print axioms fourThirteen

theorem fiveTwelve {n : Nat} {G : Graph n} (T : Triangular G) (type : T.a=2)
    (length : T.route.length=12) (width : (exterior T).card=28)
    (avoid : ¬G.ContainsCycle 13) (dense : 386≤G.edgeCount) : False := by
  let view : C13Order43MotifEmbedding.ModeOf T 4 := ⟨length.symm,by rw [type];decide⟩
  let f (z : Fin n) := (C13Order43MotifPaid.support view z).length
  have ledger := C13Order46FiveTwelveLedger.paid T type length view
  have capL : (C13Order45MotifLight.candidates 4 6).isEmpty=true := by decide +kernel
  have topMark (z : Fin n) (hz : z∈marked T) : f z≤6 :=
    C13Order43MotifPaid.row_le view (Finset.mem_filter.mp hz).1 avoid
  have topLight (z : Fin n) (hz : z∈light T) : f z≤5 :=
    C13Order45MotifLight.cap view hz avoid capL
  have separated {x y : Fin n} (xL : x∈light T) (yL : y∈light T) (dx : 5≤f x) (dy : 5≤f y)
      (s : Fin 2) (P : On (relation G) (s.val+1) x y (↑(exterior T) : Set (Fin n))) : False :=
    C13Order45MotifLight.forbidden view (by decide) avoid s xL yL dx dy P
  by_cases e : 184≤G.edgeCountIn (exterior T).toList
  · obtain ⟨D⟩ := C13Order44DenseCut.recruit G (exterior T) width avoid (noSix T) e
    apply denseClose T width (by decide) avoid dense f ledger topMark topLight
      (fun xL yL dx dy path=>separated xL yL dx dy 1 path) e D (upper:=196)
    · have table : ∀ a : Fin 29,a.val*(28-a.val)≤196 := by decide +kernel
      intro a fit
      exact table ⟨a,by omega⟩
    · intro edges dirt plenty fit miss
      change 53+edges+(4*28+max (6-4) 1*dirt+6-2)<386
      rw [show max (6-4 : Nat) 1=2 by decide]
      omega
  have sparse : G.edgeCountIn (exterior T).toList≤183 := by omega
  apply close T 2 type width (by decide : 28≤34) (by decide) sparse avoid dense f ledger
    (topM:=6) (topL:=5) (first:=5) topMark topLight
    (fun xL yL dx dy s path=>separated xL yL dx dy s path)
  unfold bill
  simp only [SimpleGraph.turanNumber_eq]
  decide +kernel

#print axioms fiveTwelve

end Erdos556External.C13Order46ShortLightProfiles
