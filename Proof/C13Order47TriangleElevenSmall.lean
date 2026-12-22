module
import all C13Order47TriangleElevenLarge
import all C13Order46TriangleElevenSmallChord

/-! Under the short core bound, the dense block forces a genuinely
dense exterior and forbids six contacts at every exterior vertex. -/
namespace Erdos556External.C13Order47TriangleElevenSmall

open RamseyC12 C13PathsOnDisjointSets
open C13ColourSmallCliqueReturns (Triangular)
open C13SmallCliquePhysicalCut (exterior)
open C13Order43MotifEmbedding (ModeOf)
open C13Order43MotifPaid (support)
open C13CliqueTenRowLedger (row directed_rows)
open C13PartitionEdgeLedger (directed diagonal symmetric)
open C13SmallCliqueExteriorCaps (cap paid)
open C12ShortCircumference (relation)
open scoped Classical BigOperators
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 32768

private def lowCap (m : Nat) : Nat :=
  if 25≤m then min (cap m) (C13Order47TriangleElevenDense.threshold m-1) else cap m

private theorem numerical : ∀ h : Fin 33,
    389≤28+lowCap (32-h.val)+32+128+2*h.val→h.val≤3 := by
  decide +kernel

theorem structureOf {n : Nat} {G : Graph n} {T : Triangular G} (tri : T.a=0)
    (length : T.route.length=11) (width : (exterior T).card=32)
    (avoid : ¬G.ContainsCycle 13) (dense : 389≤G.edgeCount)
    (cash : G.edgeCount≤28+G.edgeCountIn (exterior T).toList+
      (∑ z∈exterior T,(support (⟨length.symm,by rw [tri];decide⟩ : ModeOf T 0) z).length)) :
    let v : ModeOf T 0 := ⟨length.symm,by rw [tri];decide⟩
    231≤G.edgeCountIn (exterior T).toList ∧
    ∀ z∈exterior T,(support v z).length≤5 := by
  classical
  let W := exterior T
  let v : ModeOf T 0 := ⟨length.symm,by rw [tri];decide⟩
  let old : C13Order41ContactEmbedding.ModeOf T 0 := ⟨v.length,v.clique⟩
  let f (x : Fin n) := (support v x).length
  let H := W.filter (fun x=>5≤f x)
  let L := W \ H
  let e := G.edgeCountIn W.toList
  let fee := ∑ z∈W,f z
  have wSize : W.card=32 := width
  let Z := W.filter (fun z=>6≤f z)
  have cashReal : G.edgeCount≤28+e+fee := cash
  have bounded (S : Finset (Fin n)) (inside : S⊆W) : G.edgeCountIn S.toList≤lowCap S.card := by
    have general := paid G S ((Finset.card_le_card inside).trans_eq width |>.trans (by decide : 32≤34)) avoid
    unfold lowCap
    split
    · rename_i size
      have strong := C13Order47TriangleElevenDense.hereditary tri length width avoid dense cash S inside size
      exact le_min general (by omega)
    exact general
  have hSub : H⊆W := Finset.filter_subset _ _
  have sep : Disjoint H L := Finset.disjoint_left.mpr (fun _ hx hl=>(Finset.mem_sdiff.mp hl).2 hx)
  have cover : H∪L=W := Finset.union_sdiff_of_subset hSub
  have sizes := Finset.card_union_of_disjoint sep
  rw [cover,wSize] at sizes
  have ledger := (liveEdgeSplit%) G H L sep
  rw [cover] at ledger
  have once (z : Fin n) (hz : z∈W) : (row G H z).card≤1 :=
    (priorTuran% C13Order43ExteriorLedger Erdos556External.C13Order43ExteriorLedger.once_by_two) T v avoid z hz
  have total := Finset.sum_le_sum once
  rw [←directed_rows,Finset.sum_const,Nat.nsmul_eq_mul,Nat.mul_one,wSize] at total
  have mixed : directed G W H=directed G H H+directed G L H := by
    rw [←cover,directed_rows,Finset.sum_union sep,←directed_rows,←directed_rows]
  rw [mixed,diagonal,symmetric G L H] at total
  have hDegree : (∑ z∈H,(row G W z).card)≤32 := by
    rw [←directed_rows,symmetric G H W]
    rw [mixed,diagonal,symmetric G L H]
    exact total
  have lCap := bounded L Finset.sdiff_subset
  have interior : e≤lowCap (32-H.card)+32 := by
    rw [show 32-H.card=L.card by omega]
    change e=G.edgeCountIn H.toList+G.edgeCountIn L.toList+directed G H L at ledger
    omega
  have lightFee (z : Fin n) (hz : z∈L) : f z≤4 := by
    obtain ⟨hz,notH⟩ := Finset.mem_sdiff.mp hz
    by_contra! hot
    exact notH (Finset.mem_filter.mpr ⟨hz,hot⟩)
  have fmax (z : Fin n) (hz : z∈W) : f z≤6 := C13Order43MotifPaid.row_le v hz avoid
  have highFee := Finset.sum_le_sum (s:=H) (fun z hz=>fmax z (hSub hz))
  have cheap := Finset.sum_le_sum lightFee
  simp only [Finset.sum_const,Nat.nsmul_eq_mul] at highFee cheap
  have feeSplit := Finset.sum_union (f:=f) sep
  rw [cover] at feeSplit
  change fee=(∑ z∈H,f z)+(∑ z∈L,f z) at feeSplit
  have loose : fee≤128+2*H.card := by
    have vCount := Finset.card_le_card hSub
    omega
  have hFit := Finset.card_le_card hSub
  have hCap : H.card≤3 := numerical ⟨H.card,by omega⟩ (by
    change 389≤28+lowCap (32-H.card)+32+128+2*H.card
    omega)
  have zSub : Z⊆W := Finset.filter_subset _ _
  have zH : Z⊆H := fun x hx=>by
    obtain ⟨atW,hot⟩ := Finset.mem_filter.mp hx
    exact Finset.mem_filter.mpr ⟨atW,by change 6≤f x at hot;change 5≤f x;omega⟩
  let R := W\Z
  let U := R.filter (fun z=>(row G Z z).Nonempty)
  have noEdge {x y : Fin n} (hx : x∈Z) (hy : y∈H) : ¬(relation G).Adj x y :=
    C13Order42TriangleWindows.no_high_neighbour old (zSub hx) (hSub hy) avoid
      (Finset.mem_filter.mp hx).2 (Finset.mem_filter.mp hy).2
  have stable : G.edgeCountIn Z.toList=0 := by
    have none : directed G Z Z=0 := by
      unfold directed
      apply Finset.sum_eq_zero
      intro x hx
      apply Finset.sum_eq_zero
      intro y hy
      exact ite_eq_right (noEdge hx (zH hy))
    rw [diagonal] at none
    omega
  have rowCap (x : Fin n) (hx : x∈R) : (row G Z x).card≤(if x∈U then 1 else 0) := by
    by_cases hit : x∈U
    · rw [if_pos hit]
      have sub : row G Z x⊆row G H x := Finset.filter_subset_filter (fun y=>G.adj x y=true) zH
      exact (Finset.card_le_card sub).trans (once x (Finset.sdiff_subset hx))
    have empty : row G Z x=∅ := Finset.not_nonempty_iff_eq_empty.mp
      (fun h=>hit (Finset.mem_filter.mpr ⟨hx,h⟩))
    simp [hit,empty]
  have cut : directed G Z R≤U.card := by
    rw [symmetric G Z R,directed_rows]
    have bound := Finset.sum_le_sum rowCap
    have filt : R.filter (·∈U)=U := Finset.filter_mem_eq_inter.trans
      (Finset.inter_eq_right.mpr (Finset.filter_subset _ _))
    rwa [←Finset.sum_filter,filt,Finset.sum_const,Nat.nsmul_eq_mul,Nat.mul_one] at bound
  have uLight : U⊆L := by
    intro x hx
    obtain ⟨inR,⟨y,near⟩⟩ := Finset.mem_filter.mp hx
    obtain ⟨yZ,xy⟩ := Finset.mem_filter.mp near
    exact Finset.mem_sdiff.mpr ⟨Finset.sdiff_subset inR,fun xH=>noEdge yZ xH ((relation G).symmetric xy)⟩
  let O := U.filter (fun x=>f x=4)
  have oSub : O⊆U := Finset.filter_subset _ _
  have countO : O.card≤Z.card := by
    have positive : O.card≤directed G O Z := by
      rw [directed_rows]
      have count := Finset.sum_le_sum (s:=O) (fun x hx=>
        (show 1≤(row G Z x).card from Finset.card_pos.mpr (Finset.mem_filter.mp (oSub hx)).2))
      simpa using count
    have more : directed G Z O≤Z.card := by
      rw [directed_rows]
      have count := Finset.sum_le_sum (s:=Z) (fun x hx=>show (row G O x).card≤1 from by
        have onceFour := (priorTuran% C13Order44Triangle11 Erdos556External.C13Order44Triangle11.atMostOne)
          v avoid (zSub hx) (Finset.mem_filter.mp hx).2
        apply (Finset.card_le_card (t:=((row G W x).filter (fun z=>f z=4))) ?_).trans onceFour
        intro y hy
        obtain ⟨yO,xy⟩ := Finset.mem_filter.mp hy
        exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
          ⟨Finset.sdiff_subset (uLight (oSub yO)),xy⟩,(Finset.mem_filter.mp yO).2⟩)
      simpa using count
    rw [symmetric G O Z] at positive
    exact positive.trans more
  have debit (x : Fin n) (hx : x∈L) :
      f x+(if x∈U then 1 else 0)≤4+(if x∈O then 1 else 0) := by
    by_cases y : x∈O
    · have yes := oSub y
      have four := (Finset.mem_filter.mp y).2
      change f x=4 at four
      simp [y,yes,four]
    by_cases seen : x∈U
    · have low := lightFee x hx
      have notFour : f x≠4 := fun four=>y (Finset.mem_filter.mpr ⟨seen,four⟩)
      simp only [seen,y,ite_true,ite_false,Nat.add_zero]
      omega
    simpa [seen,y] using lightFee x hx
  have debitSum := Finset.sum_le_sum debit
  have filt {S : Finset (Fin n)} (sub : S⊆L) : L.filter (·∈S)=S := by
    ext x
    exact ⟨fun h=>(Finset.mem_filter.mp h).2,fun h=>Finset.mem_filter.mpr ⟨sub h,h⟩⟩
  simp only [Finset.sum_add_distrib,←Finset.sum_filter,filt uLight,filt (oSub.trans uLight),
    Finset.sum_const,Nat.nsmul_eq_mul,Nat.mul_one] at debitSum
  have eachHot (x : Fin n) (hx : x∈H) : f x≤5+(if x∈Z then 1 else 0) := by
    by_cases yes : x∈Z
    · simpa [yes] using fmax x (hSub hx)
    simp only [yes,ite_false,Nat.add_zero]
    by_contra! many
    exact yes (Finset.mem_filter.mpr ⟨hSub hx,many⟩)
  have hot := Finset.sum_le_sum eachHot
  have hotZ : H.filter (·∈Z)=Z := Finset.filter_mem_eq_inter.trans (Finset.inter_eq_right.mpr zH)
  simp only [Finset.sum_add_distrib,←Finset.sum_filter,hotZ,Finset.sum_const,
    Nat.nsmul_eq_mul,Nat.mul_one] at hot
  have exactFee : fee+U.card≤128+H.card+2*Z.card := by omega
  have noSix : Z=∅ := by
    by_contra some
    have zPos : 0<Z.card := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr some)
    have zFit := Finset.card_le_card zH
    have parts := (liveEdgeSplit%) G Z R (Finset.disjoint_left.mpr
      (fun _ hz hr=>(Finset.mem_sdiff.mp hr).2 hz))
    rw [Finset.union_sdiff_of_subset zSub,stable,Nat.zero_add] at parts
    have bound := bounded R (Finset.sdiff_subset)
    have rSize : R.card=32-Z.card := (Finset.card_sdiff_of_subset zSub).trans (congrArg (·-Z.card) width)
    have number : ∀ z : Fin 4,0<z.val→lowCap (32-z.val)+2*z.val≤228 := by decide +kernel
    have capNumber := number ⟨Z.card,by omega⟩ zPos
    change lowCap (32-Z.card)+2*Z.card≤228 at capNumber
    change e=G.edgeCountIn R.toList+directed G Z R at parts
    rw [rSize] at bound
    clear * - cashReal dense parts bound cut exactFee capNumber hCap
    omega
  have pointwise (z : Fin n) (hz : z∈W) : f z≤5 := by
    by_contra! high
    have hit : z∈Z := Finset.mem_filter.mpr ⟨hz,high⟩
    rw [noSix] at hit
    exact Finset.notMem_empty _ hit
  have feesFive := Finset.sum_le_sum (s:=H) (fun x hx=>pointwise x (hSub hx))
  rw [Finset.sum_const,Nat.nsmul_eq_mul] at feesFive
  have sharp : fee≤128+H.card := by omega
  have smallH : H.card≤2 := by
    by_contra! three
    have exact : H.card=3 := by omega
    have edgeCap : e≤229 := by
      have pi := interior
      rw [exact,show lowCap (32-3)=197 by decide +kernel] at pi
      omega
    omega
  have floor : 231≤e := by
    clear * - smallH sharp cashReal dense
    omega
  exact ⟨floor,pointwise⟩

#print axioms structureOf
end Erdos556External.C13Order47TriangleElevenSmall
