module
import all C13Order47TriangleTwelveCore
import all C13Order45TuranReturn
import all C13Order47TriangleTwelveDense
import all C13Order47TriangleTwelveExceptional
import all C13Order46TriangleTwelveIncidence

/-! At order 47, separate the paid core of a twelve-edge return
from the actual exterior, its high rows, and their incident edges. -/
namespace Erdos556External.C13Order47TriangleTwelve

open RamseyC12 C13PathsOnDisjointSets C13CliqueTenRowLedger
open C13ColourSmallCliqueReturns (Triangular)
open C13SmallCliquePhysicalCut (exterior)
open C13SmallCliqueMarkedBlocks (clique)
open C13SmallCliqueChordCap (pathSet)
open C13CliqueNineShortBudget (cliqueSet)
open C13Order43MotifEmbedding (ModeOf)
open C13Order43MotifPaid (support contactCount)
open C13PartitionEdgeLedger (directed symmetric diagonal)
open C12ShortCircumference (relation)
open C13SmallCliqueDenseRows (fixed)
open C13SmallCliqueExteriorCaps (cap paid)
open C13Order44DenseCut (DenseParts)
open C13SixGoodCut (kept)
open scoped Classical BigOperators
set_option autoImplicit false
set_option maxRecDepth 32768
set_option maxHeartbeats 0

private theorem ledger {n : Nat} {G : Graph n} {T : Triangular G} (v : ModeOf T 1) :
    G.edgeCount=G.edgeCountIn (pathSet T∪cliqueSet T.vertices).toList+
      G.edgeCountIn (exterior T).toList+(∑ z∈exterior T,(support v z).length) := by
  classical
  let K := pathSet T∪cliqueSet T.vertices
  let W := exterior T
  have complement : W=Kᶜ := by
    unfold W C13SmallCliquePhysicalCut.exterior K
    rw [Finset.union_comm]
    rfl
  have apart : Disjoint K W := Finset.disjoint_left.mpr
    (fun _ a b=>(Finset.mem_compl.mp (complement ▸ b)) a)
  have cover : K∪W=Finset.univ := by rw [complement,Finset.union_compl]
  have count := (liveEdgeSplit%) G W K apart.symm
  change G.edgeCountIn (W∪K).toList=G.edgeCountIn W.toList+G.edgeCountIn K.toList+directed G W K at count
  rw [Finset.union_comm W K,cover] at count
  have all : G.edgeCountIn (Finset.univ : Finset (Fin n)).toList=G.edgeCount := by
    rw [←Graph.edgeCountIn_finRange]
    apply G.edgeCountIn_perm
    exact (List.perm_ext_iff_of_nodup (Finset.nodup_toList _) (List.nodup_finRange _)).mpr
      (fun i=>by simp)
  have contacts : directed G W K=(∑ z∈W,(support v z).length) := by
    rw [directed_rows]
    apply Finset.sum_congr rfl
    intro z hz
    rw [contactCount]
    simp only [K,Finset.union_comm]
  rw [all,contacts] at count
  change G.edgeCount=G.edgeCountIn K.toList+G.edgeCountIn W.toList+(∑ z∈W,(support v z).length)
  rw [Nat.add_comm (G.edgeCountIn K.toList) (G.edgeCountIn W.toList)]
  exact count

private def smallerCap (s : Nat) :=
  if 24≤s then min (cap s) (C13Order47TriangleTwelveDense.threshold s-1) else cap s

private theorem smallerPaid {n : Nat} {G : Graph n} {T : Triangular G} (tri : T.a=0)
    (length : T.route.length=12) (width : (exterior T).card=31)
    (avoid : ¬G.ContainsCycle 13) (dense : 389≤G.edgeCount)
    (S : Finset (Fin n)) (inside : S⊆exterior T) :
    G.edgeCountIn S.toList≤smallerCap S.card := by
  have raw := paid G S ((Finset.card_le_card inside).trans_eq width |>.trans (by decide : 31≤34)) avoid
  unfold smallerCap
  split
  · rename_i hi
    have bound := C13Order47TriangleTwelveDense.hereditary T tri length width avoid dense S inside hi
    exact le_min raw (by omega)
  exact raw

private def raw (h z : Nat) : Nat := 124+h+z

private theorem sparseNumber : ∀ h z : Fin 32, z.val≤h.val →
    min (min (smallerCap (31-h.val)+h.val+2*(31-h.val)+raw h.val z.val)
      (226+raw h.val z.val)) (smallerCap (31-z.val)+raw h.val z.val)≤354 := by decide +kernel

theorem excludes {n : Nat} {G : Graph n} (T : Triangular G) (tri : T.a=0)
    (length : T.route.length=12) (width : (exterior T).card=31)
    (avoid : ¬G.ContainsCycle 13) (dense : 389≤G.edgeCount) : False := by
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
  have wSize : W.card=31 := width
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
  have rSize : R.card=31-H.card := by rw [show R.card=W.card-H.card from Finset.card_sdiff_of_subset hw,wSize]
  have sSize : S.card=31-Z.card := by rw [show S.card=W.card-Z.card from Finset.card_sdiff_of_subset zw,wSize]
  have uSub : U⊆W := (Finset.filter_subset _ _ : U⊆S).trans Finset.sdiff_subset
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
  have edgeR : directed G H R≤H.card+2*R.card :=
    C13Order46TriangleTwelveIncidence.edges_le v avoid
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
  have rBound := smallerPaid tri length width avoid dense R Finset.sdiff_subset
  have capE : e≤smallerCap (31-H.card)+H.card+2*(31-H.card) := by
    change G.edgeCountIn W.toList≤_
    rw [←rSize,ledgerR]
    omega
  have ledgerS := (liveEdgeSplit%) G Z S zS
  rw [coverS,independent Z zh,Nat.zero_add] at ledgerS
  have outer := smallerPaid tri length width avoid dense S Finset.sdiff_subset
  rw [sSize] at outer
  have joint : e+fees≤smallerCap (31-Z.card)+raw H.card Z.card := by
    unfold raw
    change e=G.edgeCountIn S.toList+directed G Z S at ledgerS
    omega
  have main := ledger v
  change G.edgeCount=G.edgeCountIn (pathSet T∪cliqueSet T.vertices).toList+e+fees at main
  have eBound : e≤226 := by
    by_contra! too
    have large : 227≤e := by omega
    exact C13Order47TriangleTwelveDense.excludes T tri length width avoid dense large
  rcases C13Order47TriangleTwelveCoreCheck.actualCap tri length avoid with core|⟨P,special,core⟩
  · let h : Fin 32 := ⟨H.card,by omega⟩
    let z : Fin 32 := ⟨Z.card,by omega⟩
    have result := sparseNumber h z zH
    change min (min (smallerCap (31-H.card)+H.card+2*(31-H.card)+raw H.card Z.card)
      (226+raw H.card Z.card)) (smallerCap (31-Z.card)+raw H.card Z.card)≤354 at result
    clear * - capE loose joint main dense eBound core result
    omega
  have each := Finset.sum_le_sum (s:=W) (fun z hz=>
    C13Order47TriangleTwelveExceptional.rows v P special avoid hz)
  rw [Finset.sum_const,Nat.nsmul_eq_mul,wSize] at each
  change fees≤31*4 at each
  omega

#print axioms excludes
end Erdos556External.C13Order47TriangleTwelve
