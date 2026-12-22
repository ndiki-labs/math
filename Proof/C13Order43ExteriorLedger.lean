module
import Mathlib.Data.Finset.Basic
import all C13Order43MotifPaid
import all C13ColourTerminalTwoOrMixed

/-! Christian Hissibini, private. Use the contact restrictions jointly
with the edge count of the actual exterior, including the equality row. -/
namespace Erdos556External.C13Order43ExteriorLedger

open RamseyC12 C12CliqueExteriorPaths C13CliqueRestrictedEar C13PathsOnDisjointSets
open C13ColourSmallCliqueReturns (Triangular)
open C13SmallCliquePhysicalCut (exterior)
open C13SmallCliqueChordCap (pathSet)
open C13CliqueNineShortBudget (cliqueSet)
open C13CliqueTenRowLedger (row directed_rows)
open C13PartitionEdgeLedger (directed diagonal symmetric)
open C12ShortCircumference (relation)
open C13SmallCliqueDenseRows (fixed)
open C13Order43MotifEmbedding (ModeOf)
open C13Order43MotifPaid (support contactCount row_le no_exterior_path)
open scoped Classical BigOperators
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 32768

private def onSet {n : Nat} {G : Graph n} (W : Finset (Fin n)) {s : Nat} {x y : Fin n}
    (P : On (relation G) s x y (↑W : Set (Fin n))) {z : Fin n} (fresh : ∀ i,P.path.vertex i≠z)
    (inside : z∈W) (edge : (relation G).Adj y z) :
    On (relation G) (s+1) x z (↑W : Set (Fin n)) := by
  refine ⟨P.path.snoc z fresh edge,?_⟩
  intro j
  induction j using Fin.lastCases with
  | last =>
    rw [(P.path.snoc z fresh edge).last]
    exact Finset.mem_coe.mpr inside
  | cast j => simpa [RamseyC9.Graph.SimplePath.snoc] using P.contained j

private def edgePath {n : Nat} {G : Graph n} {W : Finset (Fin n)} {x y : Fin n}
    (hx : x∈W) (hy : y∈W) (xy : (relation G).Adj x y) :
    On (relation G) 1 x y (↑W : Set (Fin n)) :=
  onSet W ⟨RamseyC9.Graph.SimplePath.single (relation G) x,fun _=>hx⟩
    (fun _=>fun eq=>(relation G).loopless y (eq ▸ xy)) hy xy

private theorem path_four {n : Nat} (G : Graph n) (W : Finset (Fin n))
    (dense : 3*W.card<G.edgeCountIn W.toList) :
    ∃ x y : Fin n,Nonempty (On (relation G) 4 x y (↑W : Set (Fin n))) := by
  classical
  let claim (S : Finset (Fin n)) := 3*S.card<G.edgeCountIn S.toList →
    ∃ x y : Fin n,Nonempty (On (relation G) 4 x y (↑S : Set (Fin n)))
  suffices claim W from this dense
  refine Finset.strongInductionOn (p:=claim) W ?_
  intro S ih enough
  change 3*S.card<G.edgeCountIn S.toList at enough
  by_cases low : ∃ z∈S,(row G S z).card≤3
  · obtain ⟨z,hz,bound⟩ := low
    let D := S.erase z
    have sep : Disjoint ({z} : Finset (Fin n)) D := Finset.disjoint_left.mpr (by
      intro x hx h
      obtain rfl := Finset.mem_singleton.mp hx
      exact (Finset.notMem_erase _ _) h)
    have cover : ({z} : Finset (Fin n))∪D=S := by rw [Finset.singleton_union];exact Finset.insert_erase hz
    have paid := (liveEdgeSplit%) G {z} D sep
    rw [cover,directed_rows,Finset.sum_singleton] at paid
    have empty : G.edgeCountIn ({z} : Finset (Fin n)).toList=0 := by simp [Graph.edgeCountIn,Graph.degreeIn]
    rw [empty,Nat.zero_add] at paid
    have count : D.card+1=S.card := Finset.card_erase_add_one hz
    have rowCap : (row G D z).card≤(row G S z).card :=
      Finset.card_le_card (Finset.filter_subset_filter _ (Finset.erase_subset _ _))
    have enoughD : 3*D.card<G.edgeCountIn D.toList := by omega
    obtain ⟨x,y,⟨P⟩⟩ := ih D (Finset.erase_ssubset hz) enoughD
    exact ⟨x,y,⟨⟨P.path,fun j=>Finset.erase_subset _ _ (P.contained j)⟩⟩⟩
  push Not at low
  have nonempty : S.Nonempty := by
    by_contra! eq
    rw [eq] at enough
    simp [Graph.edgeCountIn] at enough
  obtain ⟨x,hx⟩ := nonempty
  have walks (q : Nat) (fit : q≤4) : ∃ y,Nonempty (On (relation G) q x y (↑S : Set (Fin n))) := by
    induction q with
    | zero => exact ⟨x,⟨⟨RamseyC9.Graph.SimplePath.single (relation G) x,fun _=>hx⟩⟩⟩
    | succ q ih =>
      obtain ⟨y,⟨P⟩⟩ := ih (by omega)
      let seen := Finset.univ.image P.path.vertex
      have seenCap : seen.card≤q+1 := by
        unfold seen
        exact Finset.card_image_le.trans (by simp)
      have ySeen : y∈seen := Finset.mem_image.mpr ⟨Fin.last q,Finset.mem_univ _,P.path.last⟩
      have erased : (seen.erase y).card≤q := by
        rw [Finset.card_erase_of_mem ySeen]
        omega
      have big : 3<(row G S y).card := low y (tail_mem P)
      have outside : ¬row G S y⊆seen.erase y := fun sub=>by have := Finset.card_le_card sub;omega
      obtain ⟨z,atZ,fresh⟩ := Finset.not_subset.mp outside
      have ne : z≠y := fun eq=>(relation G).loopless y (eq ▸ (Finset.mem_filter.mp atZ).2)
      have zNew (j : Fin (q+1)) : P.path.vertex j≠z := fun eq=>
        fresh (Finset.mem_erase.mpr ⟨ne,Finset.mem_image.mpr ⟨j,Finset.mem_univ _,eq⟩⟩)
      exact ⟨z,⟨onSet S P zNew (Finset.mem_filter.mp atZ).1 (Finset.mem_filter.mp atZ).2⟩⟩
  obtain ⟨y,P⟩ := walks 4 (by decide)
  exact ⟨x,y,P⟩

private theorem exterior_pay {n : Nat} {G : Graph n} (T : Triangular G) (q : Fin 12)
    (len : q.val+11=T.route.length) (avoid : ¬G.ContainsCycle 13) {m : Fin 6} (h : ModeOf T m) :
    G.edgeCount≤fixed T.a q+G.edgeCountIn (exterior T).toList+
      (∑ z∈exterior T,(support h z).length) := by
  have base := (earOld% C13SmallCliqueDenseRows Erdos556External.C13SmallCliqueDenseRows.baseCount)
    T q len avoid
  let K := cliqueSet T.vertices
  let P := pathSet T
  let W := exterior T
  have apart : Disjoint K P := Finset.disjoint_left.mpr (by
    intro z hz hp
    obtain ⟨i,_,rfl⟩ := Finset.mem_map.mp hp
    exact T.route.route.exterior i ((C13CliqueNineShortBudget.in_clique T.vertices _).mp hz))
  have sum : directed G W K+directed G W P=(∑ z∈W,(support h z).length) := by
    rw [directed_rows,directed_rows,←Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro z _
    rw [contactCount]
    unfold row
    rw [Finset.filter_union,Finset.card_union_of_disjoint
      (apart.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _))]
  change G.edgeCount≤fixed T.a q+G.edgeCountIn W.toList+(directed G W K+directed G W P) at base
  rwa [sum] at base

private theorem once_by_two {n : Nat} {G : Graph n} (T : Triangular G)
    (h : ModeOf T 0) (avoid : ¬G.ContainsCycle 13) :
    let W := exterior T
    let M := W.filter (fun x=>5≤(support h x).length)
    ∀ z∈W,(row G M z).card≤1 := by
  classical
  intro W M z hz
  apply Finset.card_le_one.mpr
  intro x hx y hy
  by_contra ne
  obtain ⟨xM,zx⟩ := Finset.mem_filter.mp hx
  obtain ⟨yM,zy⟩ := Finset.mem_filter.mp hy
  obtain ⟨xW,xL⟩ := Finset.mem_filter.mp xM
  obtain ⟨yW,yL⟩ := Finset.mem_filter.mp yM
  have yz : z≠y := fun eq=>(relation G).loopless y (eq ▸ zy)
  let first := edgePath xW hz ((relation G).symmetric zx)
  have unseen (i : Fin 2) : first.path.vertex i≠y := by
    fin_cases i
    · exact ne
    exact yz
  let segment := onSet W first unseen yW zy
  exact no_exterior_path h .triangle11 xW yW avoid xL yL segment (by decide)

private theorem triangle11_count : ∀ h : Fin 29,
    48+min 196 (C13SmallCliqueExteriorCaps.cap (28-h.val)+28)+112+2*h.val<371 := by decide +kernel

theorem triangle11 {n : Nat} {G : Graph n} (T : Triangular G) (size : T.a=0)
    (length : T.route.length=11) (width : (exterior T).card=28)
    (avoid : ¬G.ContainsCycle 13) (dense : 371≤G.edgeCount) : False := by
  classical
  let W := exterior T
  let h : ModeOf T 0 := ⟨length.symm,by rw [size];decide⟩
  let M := W.filter (fun x=>5≤(support h x).length)
  let R := W\M
  let f (z : Fin n) := (support h z).length
  have sub : M⊆W := Finset.filter_subset _ _
  have apart : Disjoint M R := Finset.disjoint_left.mpr (fun _ hM hR=>(Finset.mem_sdiff.mp hR).2 hM)
  have whole : M∪R=W := Finset.union_sdiff_of_subset sub
  have sizes := Finset.card_union_of_disjoint apart
  rw [whole,width] at sizes
  have charge := (liveEdgeSplit%) G M R apart
  rw [whole] at charge
  have many := Finset.sum_le_sum (s:=W) (once_by_two T h avoid)
  rw [←directed_rows,Finset.sum_const,Nat.nsmul_eq_mul,Nat.mul_one,width] at many
  have mixed : directed G W M=directed G M M+directed G R M := by
    rw [←whole,directed_rows,Finset.sum_union apart,←directed_rows,←directed_rows]
  rw [mixed,diagonal,symmetric G R M] at many
  have rCap := C13SmallCliqueExteriorCaps.paid G R (by omega) avoid
  have wCap := C13SmallCliqueExteriorCaps.paid G W (by change (exterior T).card≤34;omega) avoid
  rw [width] at wCap
  change G.edgeCountIn W.toList≤196 at wCap
  have interior : G.edgeCountIn W.toList≤C13SmallCliqueExteriorCaps.cap (28-M.card)+28 := by
    rw [show 28-M.card=R.card by omega]
    omega
  have edges : G.edgeCountIn W.toList≤min 196 (C13SmallCliqueExteriorCaps.cap (28-M.card)+28) :=
    le_min wCap interior
  have rowM (z : Fin n) (hz : z∈M) : f z≤6 := row_le h (sub hz) avoid
  have rowR (z : Fin n) (hz : z∈R) : f z≤4 := by
    obtain ⟨inW,notM⟩ := Finset.mem_sdiff.mp hz
    by_contra! big
    exact notM (Finset.mem_filter.mpr ⟨inW,big⟩)
  have bill (z : Fin n) (hz : z∈W) : f z≤4+(if z∈M then 2 else 0) := by
    by_cases inM : z∈M
    · simpa [inM] using rowM z inM
    simpa [inM] using rowR z (Finset.mem_sdiff.mpr ⟨hz,inM⟩)
  have sum := Finset.sum_le_sum bill
  rw [Finset.sum_add_distrib,←Finset.sum_filter,Finset.sum_const,Finset.sum_const,
    Nat.nsmul_eq_mul,Nat.nsmul_eq_mul,width,
    show W.filter (·∈M)=M from by
      ext z
      exact ⟨fun hz=>(Finset.mem_filter.mp hz).2,fun hz=>Finset.mem_filter.mpr ⟨sub hz,hz⟩⟩] at sum
  have count := triangle11_count ⟨M.card,by omega⟩
  change 48+min 196 (C13SmallCliqueExteriorCaps.cap (28-M.card)+28)+112+2*M.card<371 at count
  have budget := exterior_pay T 0 length.symm avoid h
  have cost : fixed T.a 0=48 := by rw [size];decide
  rw [cost] at budget
  change G.edgeCount≤48+G.edgeCountIn W.toList+(∑ z∈W,(support h z).length) at budget
  change (∑ z∈W,(support h z).length)≤28*4+M.card*2 at sum
  omega

private theorem few_high_count : ∀ h b : Fin 28,h.val+b.val≤27 →
    49+min 170 (C13SmallCliqueExteriorCaps.cap (27-h.val)+h.val*b.val)+135+h.val <371+2*b.val := by
  decide +kernel

theorem sparse_high {n : Nat} {G : Graph n} (T : Triangular G) {m : Fin 6} (h : ModeOf T m)
    (window : C13Order43MotifModel.Window m 10 6 4) (mode : m=1 ∨ m=2)
    (q : Fin 12) (length : q.val+11=T.route.length) (fixedFee : fixed T.a q≤49)
    (width : (exterior T).card=27) (avoid : ¬G.ContainsCycle 13)
    (dense : 371≤G.edgeCount) (sparse : G.edgeCountIn (exterior T).toList≤170) : False := by
  classical
  let W := exterior T
  let f (z : Fin n) := (support h z).length
  let M := W.filter (fun z=>6≤f z)
  let L := W.filter (fun z=>f z≤3)
  let R := W\M
  have mSub : M⊆W := Finset.filter_subset _ _
  have lSub : L⊆R := by
    intro z hz
    obtain ⟨inW,little⟩ := Finset.mem_filter.mp hz
    exact Finset.mem_sdiff.mpr ⟨inW,fun hm=>by have := (Finset.mem_filter.mp hm).2;omega⟩
  have apart : Disjoint M R := Finset.disjoint_left.mpr (fun _ hM hR=>(Finset.mem_sdiff.mp hR).2 hM)
  have whole : M∪R=W := Finset.union_sdiff_of_subset mSub
  have sizes := Finset.card_union_of_disjoint apart
  rw [whole,width] at sizes
  have noBig (x : Fin n) (hx : x∈M) (y : Fin n) (hy : y∈W) (large : 4≤f y) :
      ¬(relation G).Adj x y := by
    intro xy
    exact no_exterior_path h window (mSub hx) hy avoid (Finset.mem_filter.mp hx).2 large
      (edgePath (mSub hx) hy xy) (by decide)
  have zero (x : Fin n) (hx : x∈M) : (row G M x).card=0 := by
    apply Finset.card_eq_zero.mpr
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro y hy
    obtain ⟨yM,adj⟩ := Finset.mem_filter.mp hy
    have yFee : 6≤f y := (Finset.mem_filter.mp yM).2
    exact noBig x hx y (mSub yM) (by omega) adj
  have zeroSum : directed G M M=0 := by
    rw [directed_rows]
    exact Finset.sum_eq_zero zero
  rw [diagonal] at zeroSum
  have cut : directed G M R≤M.card*L.card := by
    rw [directed_rows]
    have each (x : Fin n) (hx : x∈M) : (row G R x).card≤L.card := by
      apply Finset.card_le_card
      intro y hy
      obtain ⟨yR,xy⟩ := Finset.mem_filter.mp hy
      have yW := (Finset.mem_sdiff.mp yR).1
      apply Finset.mem_filter.mpr
      refine ⟨yW,?_⟩
      by_contra! large
      exact noBig x hx y yW large xy
    have count := Finset.sum_le_sum each
    rwa [Finset.sum_const,Nat.nsmul_eq_mul] at count
  have split := (liveEdgeSplit%) G M R apart
  rw [whole,show G.edgeCountIn M.toList=0 by omega,Nat.zero_add] at split
  have rest := C13SmallCliqueExteriorCaps.paid G R (by omega) avoid
  change G.edgeCountIn W.toList≤170 at sparse
  have exteriorCap : G.edgeCountIn W.toList≤ min 170 (C13SmallCliqueExteriorCaps.cap (27-M.card)+M.card*L.card) := by
    apply le_min sparse
    rw [show 27-M.card=R.card by omega]
    omega
  have mMax : C13Order43MotifModel.cap m=6 := mode.elim (fun eq=>eq.symm ▸ (by decide : C13Order43MotifModel.cap 1=6))
    (fun eq=>eq.symm ▸ (by decide : C13Order43MotifModel.cap 2=6))
  have pay (z : Fin n) (hz : z∈W) : f z+(if z∈L then 2 else 0)≤5+(if z∈M then 1 else 0) := by
    by_cases high : z∈M
    · have away : z∉L := fun atL=>Finset.disjoint_left.mp apart high (lSub atL)
      have top := row_le h hz avoid
      rw [mMax] at top
      simpa [high,away,f] using top
    by_cases low : z∈L
    · have fee : f z≤3 := (Finset.mem_filter.mp low).2
      simp [high,low]
      omega
    have fee : f z≤5 := by by_contra! big; exact high (Finset.mem_filter.mpr ⟨hz,big⟩)
    simpa [high,low] using fee
  have sum := Finset.sum_le_sum pay
  rw [Finset.sum_add_distrib,Finset.sum_add_distrib,←Finset.sum_filter,←Finset.sum_filter] at sum
  simp only [Finset.sum_const,Nat.nsmul_eq_mul,Nat.mul_one] at sum
  have eqL : W.filter (·∈L)=L := by
    ext z
    exact ⟨fun hz=>(Finset.mem_filter.mp hz).2,fun hz=>Finset.mem_filter.mpr ⟨Finset.sdiff_subset (lSub hz),hz⟩⟩
  have eqM : W.filter (·∈M)=M := by
    ext z
    exact ⟨fun hz=>(Finset.mem_filter.mp hz).2,fun hz=>Finset.mem_filter.mpr ⟨mSub hz,hz⟩⟩
  rw [eqL,eqM] at sum
  have cards := Finset.card_le_card lSub
  have count := few_high_count ⟨M.card,by omega⟩ ⟨L.card,by omega⟩ (by
    change M.card+L.card≤27
    omega)
  change 49+min 170 (C13SmallCliqueExteriorCaps.cap (27-M.card)+M.card*L.card)+135+M.card<371+2*L.card at count
  have main := exterior_pay T q length avoid h
  change G.edgeCount≤fixed T.a q+G.edgeCountIn W.toList+(∑ z∈W,(support h z).length) at main
  change (∑ z∈W,(support h z).length)+L.card*2≤W.card*5+M.card at sum
  rw [show W.card=27 from width] at sum
  omega

theorem five14 {n : Nat} {G : Graph n} (T : Triangular G) (size : T.a=2)
    (length : T.route.length=14) (width : (exterior T).card=23)
    (avoid : ¬G.ContainsCycle 13) (dense : 371≤G.edgeCount)
    (sparse : G.edgeCountIn (exterior T).toList≤122) : False := by
  classical
  let W := exterior T
  let h : ModeOf T 5 := ⟨length.symm,by rw [size];decide⟩
  let f (z : Fin n) := (support h z).length
  have fee (z : Fin n) (hz : z∈W) : f z≤8 := row_le h hz avoid
  have sum := Finset.sum_le_sum fee
  rw [Finset.sum_const,Nat.nsmul_eq_mul,width] at sum
  have main := exterior_pay T 3 length.symm avoid h
  have cost : fixed T.a 3=65 := by rw [size];decide
  rw [cost] at main
  change G.edgeCount≤65+G.edgeCountIn W.toList+(∑ z∈W,f z) at main
  change G.edgeCountIn W.toList≤122 at sparse
  have equal : G.edgeCountIn W.toList=122 := by
    change (∑ z∈W,f z)≤184 at sum
    omega
  have all (z : Fin n) (hz : z∈W) : 8≤f z := by
    have paid := Finset.sum_le_sum (s:=W.erase z) (fun y hy=>fee y (Finset.mem_of_mem_erase hy))
    rw [Finset.sum_const,Nat.nsmul_eq_mul,Finset.card_erase_of_mem hz,width] at paid
    have restore := Finset.sum_erase_add W f hz
    change G.edgeCount≤65+G.edgeCountIn W.toList+(∑ z∈W,f z) at main
    omega
  obtain ⟨x,y,⟨segment⟩⟩ := path_four G W (by change 3*(exterior T).card<_;omega)
  exact no_exterior_path h .five14 (head_mem segment) (tail_mem segment) avoid
    (all x (head_mem segment)) (all y (tail_mem segment)) segment (by decide)

#print axioms triangle11
#print axioms sparse_high
#print axioms five14
end Erdos556External.C13Order43ExteriorLedger
