module
import all C13Order45TriangleTwelveMotif
import all C13Order45TriangleClean
import all C13Order45Dense29

/-! Christian Hissibini, private. In the twelve-edge triangular return,
the highest-contact rows consume disjoint exterior neighbourhoods.
At high density the actual bipartite cut leaves at most one marked
vertex among the retained rows. -/
namespace Erdos556External.C13Order45TriangleTwelve

open RamseyC12 C13PathsOnDisjointSets C13CliqueTenRowLedger
open C13ColourSmallCliqueReturns (Triangular)
open C13SmallCliquePhysicalCut (exterior)
open C13SmallCliqueMarkedBlocks (clique)
open C13Order43MotifEmbedding (ModeOf)
open C13Order43MotifPaid (support contactCount)
open C13PartitionEdgeLedger (directed symmetric diagonal)
open C12ShortCircumference (relation)
open C13SmallCliqueDenseRows (fixed)
open C13SmallCliqueExteriorCaps (cap paid)
open scoped Classical BigOperators
set_option autoImplicit false
set_option maxRecDepth 32768
set_option maxHeartbeats 0

private def edgeCap (h z : Nat) : Nat :=
  let r := 29-h
  min (cap r) (SimpleGraph.turanNumber r 3)+max (h-z) 1*r

private def raw (h z : Nat) : Nat := 116+h+z

private theorem sparseNumber : ∀ h z : Fin 30, z.val ≤ h.val →
    48+min (min (edgeCap h.val z.val) 197) (cap (29-z.val))+raw h.val z.val<382 := by
  simp only [edgeCap,SimpleGraph.turanNumber_eq]
  decide +kernel

private theorem denseNumber : ∀ h z : Fin 30, z.val ≤ h.val →
    198≤edgeCap h.val z.val →
    48+min (edgeCap h.val z.val+raw h.val z.val)
      (min (123+210+z.val) (cap (29-z.val)+raw h.val z.val))<382 := by
  simp only [edgeCap,SimpleGraph.turanNumber_eq]
  decide +kernel

theorem excludes {n : Nat} {G : Graph n} (T : Triangular G) (tri : T.a=0)
    (length : T.route.length=12) (width : (exterior T).card=29)
    (avoid : ¬G.ContainsCycle 13) (dense : 382≤G.edgeCount) : False := by
  classical
  let W := exterior T
  let v : ModeOf T 1 := ⟨length.symm,by rw [tri];decide⟩
  let f (z : Fin n) := (support v z).length
  let H := W.filter (fun z=>5≤f z)
  let Z := W.filter (fun z=>6≤f z)
  let R := W \ H
  let S := W \ Z
  let U := S.filter (fun z=>(row G Z z).Nonempty)
  let e := G.edgeCountIn W.toList
  let fees := ∑ z∈W,f z
  have wSize : W.card=29 := width
  have hw : H⊆W := Finset.filter_subset _ _
  have zw : Z⊆W := Finset.filter_subset _ _
  have zh : Z⊆H := fun x hx => by
    have hxParts := Finset.mem_filter.mp hx
    exact Finset.mem_filter.mpr ⟨hxParts.1, Nat.le_trans (by decide : 5 ≤ 6) hxParts.2⟩
  have zH := Finset.card_le_card zh
  have hW := Finset.card_le_card hw
  have hR : Disjoint H R := Finset.disjoint_left.mpr (fun _ x y=>(Finset.mem_sdiff.mp y).2 x)
  have zS : Disjoint Z S := Finset.disjoint_left.mpr (fun _ x y=>(Finset.mem_sdiff.mp y).2 x)
  have coverR : H∪R=W := Finset.union_sdiff_of_subset hw
  have coverS : Z∪S=W := Finset.union_sdiff_of_subset zw
  have rSize : R.card=29-H.card := by rw [show R.card=W.card-H.card from Finset.card_sdiff_of_subset hw,wSize]
  have sSize : S.card=29-Z.card := by rw [show S.card=W.card-Z.card from Finset.card_sdiff_of_subset zw,wSize]
  have uSub : U⊆W := (Finset.filter_subset _ _ : U⊆S).trans Finset.sdiff_subset
  have noFour := T.maximal
  rw [show clique T.a=3 by rw [tri];decide] at noFour
  have adjacent {x y : Fin n} (hx : x∈H) (hy : y∈H) : ¬(relation G).Adj x y :=
    C13Order45TriangleTwelveMotif.noEdge v avoid (hw hx) (hw hy)
      (Finset.mem_filter.mp hx).2 (Finset.mem_filter.mp hy).2
  have pair {z x y : Fin n} (hz : z∈W) (hx : x∈Z) (hy : y∈H)
      (zx : (relation G).Adj z x) (zy : (relation G).Adj z y) : x=y := by
    by_contra different
    let P := (priorTuran% C13SixMarkedReturnDebits Erdos556External.C13SixMarkedReturnDebits.pathTwo)
      W (zw hx) hz (hw hy) different ((relation G).symmetric zx) zy
    exact C13Order45TriangleTwelveMotif.noTwo v avoid (zw hx) (hw hy)
      (Finset.mem_filter.mp hx).2 (Finset.mem_filter.mp hy).2 P
  have independent (A : Finset (Fin n)) (sub : A⊆H) : G.edgeCountIn A.toList=0 := by
    have zero : directed G A A=0 := by
      unfold directed
      apply Finset.sum_eq_zero
      intro x hx
      apply Finset.sum_eq_zero
      intro y hy
      exact ite_eq_right (adjacent (sub hx) (sub hy))
    rw [diagonal] at zero
    omega
  have live (z : Fin n) (hz : z∈W) : (row G Z z).card≤1 := by
    apply Finset.card_le_one.mpr
    intro x hx y hy
    obtain ⟨xZ,zx⟩ := Finset.mem_filter.mp hx
    obtain ⟨yZ,zy⟩ := Finset.mem_filter.mp hy
    exact pair hz xZ (zh yZ) zx zy
  have neighbours (z : Fin n) (hz : z∈W) :
      (row G H z).card≤max (H.card-Z.card) 1 := by
    by_cases near : (row G Z z).Nonempty
    · obtain ⟨x,inRow⟩ := near
      obtain ⟨hx,zx⟩ := Finset.mem_filter.mp inRow
      have each (y : Fin n) (hy : y∈row G H z) : y=x := by
        obtain ⟨yH,zy⟩ := Finset.mem_filter.mp hy
        exact (pair hz hx yH zx zy).symm
      have count : (row G H z).card≤1 := Finset.card_le_one.mpr (fun y hy u hu=>
        (each y hy).trans (each u hu).symm)
      exact count.trans (Nat.le_max_right _ _)
    · have out : row G H z⊆H \ Z := by
        intro y hy
        obtain ⟨yH,zy⟩ := Finset.mem_filter.mp hy
        exact Finset.mem_sdiff.mpr ⟨yH,fun hit=>near ⟨y,Finset.mem_filter.mpr ⟨hit,zy⟩⟩⟩
      have count := Finset.card_le_card out
      rw [Finset.card_sdiff_of_subset zh] at count
      exact count.trans (Nat.le_max_left _ _)
  have edgeR : directed G H R≤max (H.card-Z.card) 1*R.card := by
    rw [symmetric G H R,directed_rows,Nat.mul_comm]
    have estimate := Finset.sum_le_sum (s:=R) (fun z hz=>neighbours z (Finset.sdiff_subset hz))
    rwa [Finset.sum_const,Nat.nsmul_eq_mul] at estimate
  have edgeS : directed G Z S≤U.card := by
    rw [symmetric G Z S,directed_rows]
    have each (z : Fin n) (hz : z∈S) : (row G Z z).card ≤ (if z∈U then 1 else 0) := by
      by_cases yes : z∈U
      · simpa [yes] using live z (Finset.sdiff_subset hz)
      simp [yes]
      by_contra! more
      exact yes (Finset.mem_filter.mpr ⟨hz,more⟩)
    have sum := Finset.sum_le_sum each
    have eq : S.filter (·∈U)=U := by
      ext z
      exact ⟨fun hz=>(Finset.mem_filter.mp hz).2,fun hz=>Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hz).1,hz⟩⟩
    rwa [←Finset.sum_filter,eq,Finset.sum_const,Nat.nsmul_eq_mul,Nat.mul_one] at sum
  have smaller (z : Fin n) (hz : z∈U) : f z≤3 := by
    obtain ⟨atS,⟨x,near⟩⟩ := Finset.mem_filter.mp hz
    obtain ⟨xZ,zx⟩ := Finset.mem_filter.mp near
    by_contra! many
    exact C13Order45TriangleTwelveMotif.noEdgeWithFour v avoid (zw xZ) (Finset.sdiff_subset atS)
      (Finset.mem_filter.mp xZ).2 many ((relation G).symmetric zx)
  have tariff (z : Fin n) (hz : z∈W) :
      f z+(if z∈U then 1 else 0)≤4+(if z∈H then 1 else 0)+(if z∈Z then 1 else 0) := by
    by_cases atU : z∈U
    · have low := smaller z atU
      have notH : z∉H := fun mem=>by have := (Finset.mem_filter.mp mem).2;omega
      have notZ : z∉Z := fun mem=>notH (zh mem)
      simp [atU,notH,notZ]
      omega
    by_cases atZ : z∈Z
    · have top : f z≤6 := C13Order43MotifPaid.row_le v hz avoid
      simpa [atU,atZ,zh atZ] using top
    by_cases atH : z∈H
    · simp [atU,atZ,atH]
      by_contra! high
      exact atZ (Finset.mem_filter.mpr ⟨hz,high⟩)
    simp [atU,atZ,atH]
    by_contra! high
    exact atH (Finset.mem_filter.mpr ⟨hz,high⟩)
  have feeSum := Finset.sum_le_sum tariff
  have filt {A : Finset (Fin n)} (sub : A⊆W) : W.filter (·∈A)=A := by
    ext x
    exact ⟨fun h=>(Finset.mem_filter.mp h).2,fun h=>Finset.mem_filter.mpr ⟨sub h,h⟩⟩
  simp only [Finset.sum_add_distrib,←Finset.sum_filter,filt uSub,filt hw,filt zw,Finset.sum_const,
    Nat.nsmul_eq_mul,Nat.mul_one] at feeSum
  rw [Nat.mul_comm W.card 4] at feeSum
  change fees+U.card≤4*W.card+H.card+Z.card at feeSum
  rw [wSize] at feeSum
  have loose : fees≤raw H.card Z.card := by unfold raw;omega
  have ledgerR := (liveEdgeSplit%) G H R hR
  rw [coverR,independent H (fun _ h=>h),Nat.zero_add] at ledgerR
  have rBound := le_min (paid G R (by omega) avoid) (C13Order45TuranReturn.inducedCap (r:=3) G R noFour)
  have capE : e≤edgeCap H.card Z.card := by
    change G.edgeCountIn W.toList≤edgeCap H.card Z.card
    unfold edgeCap
    rw [←rSize,ledgerR]
    exact Nat.add_le_add rBound edgeR
  have ledgerS := (liveEdgeSplit%) G Z S zS
  rw [coverS,independent Z zh,Nat.zero_add] at ledgerS
  have outer := paid G S (by omega) avoid
  rw [sSize] at outer
  have joint : e+fees≤cap (29-Z.card)+raw H.card Z.card := by
    unfold raw
    change e=G.edgeCountIn S.toList+directed G Z S at ledgerS
    omega
  have main := (priorTuran% C13Order43ExteriorLedger Erdos556External.C13Order43ExteriorLedger.exterior_pay)
    T 1 length.symm avoid v
  rw [show fixed T.a 1=48 by rw [tri];decide] at main
  change G.edgeCount≤48+e+fees at main
  let h : Fin 30 := ⟨H.card,by omega⟩
  let z : Fin 30 := ⟨Z.card,by omega⟩
  by_cases high : 198≤e
  · have noSix : ¬∃ f : Fin 6 ↪ Fin n,∀ i j,i≠j→G.adj (f i) (f j)=true := by
      rintro ⟨F,edges⟩
      let lift : Fin 4 ↪ Fin 6 := ⟨Fin.castLE (by decide),Fin.castLE_injective _⟩
      exact noFour ⟨lift.trans F,fun i j ne=>edges _ _ (fun eq=>ne (lift.injective eq))⟩
    obtain ⟨D⟩ := (priorTuran% C13Order45Dense29 Erdos556External.C13Order45Dense29.recruit)
      G W width avoid noSix high
    have pays := C13Order45TriangleClean.pays T D tri avoid (by omega) (fun x hx=>
      contactCount v x ▸ C13Order43MotifPaid.row_le v hx avoid)
    simp only [←contactCount v] at pays
    change fees≤4*W.card+7+(W \ C13Order44CleanFee.clean D).card+Z.card at pays
    rw [wSize] at pays
    have dirt := C13Order44CleanFee.dirtyCap D
    change (W \ C13Order44CleanFee.clean D).card≤2*((D.A.card*D.B.card-e)/2) at dirt
    have sizes := Finset.card_union_of_disjoint D.apart
    rw [D.cover,wSize] at sizes
    have check : ∀ x : Fin 30,x.val*(29-x.val)≤210 := by decide +kernel
    have limit := check ⟨D.A.card,by omega⟩
    change D.A.card*(29-D.A.card)≤210 at limit
    rw [show 29-D.A.card=D.B.card by omega] at limit
    have dp := D.product
    change e≤D.A.card*D.B.card at dp
    have full : e+fees≤123+210+Z.card := by omega
    have bad := denseNumber h z zH (high.trans capE)
    change 48+min (edgeCap H.card Z.card+raw H.card Z.card)
      (min (123+210+Z.card) (cap (29-Z.card)+raw H.card Z.card))<382 at bad
    omega
  have bad := sparseNumber h z zH
  change 48+min (min (edgeCap H.card Z.card) 197) (cap (29-Z.card))+raw H.card Z.card<382 at bad
  omega

#print axioms excludes
end Erdos556External.C13Order45TriangleTwelve
