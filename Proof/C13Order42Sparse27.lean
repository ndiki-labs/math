module
import all C13Order42TriangleWindows

/-! Christian Hissibini, private. Discharge the equality profile
of the 27-vertex sparse exterior at a triangle and an 11-edge return. -/
namespace Erdos556External.C13Order42Sparse27

open RamseyC12 C12CliqueExteriorPaths C13CliqueRestrictedEar
open C13ColourSmallCliqueReturns (Triangular)
open C13SmallCliquePhysicalCut (exterior marked)
open C13SmallCliqueMarkedBlocks (clique)
open C13SmallCliqueChordCap (pathSet)
open C13CliqueNineShortBudget (cliqueSet)
open C13CliqueTenRowLedger (row directed_rows)
open C13PartitionEdgeLedger (directed diagonal)
open C13BipartiteBlock (StableCap)
open C12ShortCircumference (relation)
open C13SmallCliqueDenseRows (fixed)
open C13Order41ContactPaid (support contactCount)
open scoped Classical BigOperators
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 16384

private theorem equality :
    ∀ h r : Fin 28,h.val≤20→h.val+r.val≤27→∀ e : Fin 171,
      e.val≤h.val*r.val+C13SmallCliqueExteriorCaps.cap (27-h.val)→
      364≤48+e.val+(135+h.val-r.val)→h.val=19 ∧ r.val=8 ∧ e.val=170 := by decide +kernel

private theorem maximum {n : Nat} {G : Graph n} (T : Triangular G) (size : T.a=0)
    (h : C13Order41ContactEmbedding.ModeOf T 0) {z : Fin n} (out : z∈exterior T) :
    (support h z).length≤6 := by
  rw [contactCount]
  let K := cliqueSet T.vertices
  let P := pathSet T
  have disjoint : Disjoint K P := Finset.disjoint_left.mpr (by
    intro x hx hy
    obtain ⟨i,_,rfl⟩ := Finset.mem_map.mp hy
    exact T.route.route.exterior i ((C13CliqueNineShortBudget.in_clique T.vertices _).mp hx))
  change (row G (K∪P) z).card≤6
  unfold row
  rw [Finset.filter_union,Finset.card_union_of_disjoint
    (disjoint.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _))]
  change (row G K z).card+(row G P z).card≤6
  rw [(earOld% C13SmallCliqueBudget Erdos556External.C13SmallCliqueBudget.anchorCount),
    (earOld% C13SmallCliqueBudget Erdos556External.C13SmallCliqueBudget.slotCount)]
  have k := (earOld% C13SmallCliqueLongReturns Erdos556External.C13SmallCliqueLongReturns.max_attachment)
    G T.vertices T.complete T.maximal
    ((earOld% C13SmallCliqueCoreDebits Erdos556External.C13SmallCliqueCoreDebits.out_clique) out)
  change (attachments G T.vertices z).card≤clique T.a-1 at k
  have c : clique T.a-1=2 := by rw [size];decide +kernel
  rw [c] at k
  have p : T.route.length≤22 := by have := h.length;change 11=T.route.length at this;omega
  by_cases many : 2≤(attachments G T.vertices z).card
  · have mark : z∈marked T := Finset.mem_filter.mpr ⟨out,many⟩
    have fee := C13SmallCliqueRowBounds.marked_row T p mark
    omega
  by_cases pos : 0<(attachments G T.vertices z).card
  · have fee := C13SmallCliqueRowBounds.attached_row T p out pos
    omega
  have fee := C13SmallCliqueRowBounds.any T p out
  omega

private theorem zero_edges {n : Nat} (G : Graph n) (S : Finset (Fin n))
    (free : ∀ x∈S,∀ y∈S, ¬(relation G).Adj x y) : G.edgeCountIn S.toList=0 := by
  have none : directed G S S=0 := by
    rw [directed_rows]
    apply Finset.sum_eq_zero
    intro x hx
    apply Finset.card_eq_zero.mpr
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro y hy
    obtain ⟨mem,adj⟩ := Finset.mem_filter.mp hy
    exact free x hx y mem adj
  rw [diagonal] at none
  omega

private theorem no_adjacent_same_arm {n : Nat} {G : Graph n} (T : Triangular G) (size : T.a=0)
    (h : C13Order41ContactEmbedding.ModeOf T 0) {x y z : Fin n}
    (hx : x∈exterior T) (hy : y∈exterior T) (hz : z∈exterior T)
    (avoid : ¬G.ContainsCycle 13) (high : 6≤(support h x).length)
    (left : (support h y).length=4) (right : (support h z).length=4)
    (xy : (relation G).Adj x y) (xz : (relation G).Adj x z) : ¬(relation G).Adj y z := by
  intro yz
  obtain ⟨a,ay,b,by',az,bz,ab⟩ :=
    C13Order42TriangleWindows.equal_supports h hx hy hz avoid high left right xy xz
  let v := C13Order41ContactEmbedding.embedding h
  have abr : G.adj (v a) (v b)=true := C13Order41ContactEmbedding.edges h ab
  have adjacency {t : Fin n} {i : C13Order41ContactModel.V 0} (mem : i∈support h t) :
      G.adj t (v i)=true := (List.mem_filter.mp mem).2
  have yFresh := (paid41% Erdos556External.C13Order41ContactPaid.fresh) h hy
  have zFresh := (paid41% Erdos556External.C13Order41ContactPaid.fresh) h hz
  have ya : y≠v a := fun eq=>yFresh ⟨a,eq.symm⟩
  have yb : y≠v b := fun eq=>yFresh ⟨b,eq.symm⟩
  have za : z≠v a := fun eq=>zFresh ⟨a,eq.symm⟩
  have zb : z≠v b := fun eq=>zFresh ⟨b,eq.symm⟩
  have ne : y≠z := fun eq=>(relation G).loopless z (eq ▸ yz)
  have two : v a≠v b := fun eq=>(relation G).loopless (v b) (eq ▸ abr)
  let f (i : Fin 4) : Fin n := ![y,z,v a,v b] i
  have injective : Function.Injective f := by
    intro i j e
    fin_cases i <;> fin_cases j <;>
      simp_all [f,ne,Ne.symm ne,ya,Ne.symm ya,yb,Ne.symm yb,za,Ne.symm za,zb,Ne.symm zb,two,Ne.symm two]
  have complete (i j : Fin 4) (different : i≠j) : G.adj (f i) (f j)=true := by
    have m1 := adjacency ay
    have m2 := adjacency by'
    have m3 := adjacency az
    have m4 := adjacency bz
    have zy : G.adj z y=true := (relation G).symmetric yz
    have ay' : G.adj (v a) y=true := (relation G).symmetric m1
    have by'' : G.adj (v b) y=true := (relation G).symmetric m2
    have az' : G.adj (v a) z=true := (relation G).symmetric m3
    have bz' : G.adj (v b) z=true := (relation G).symmetric m4
    have ba : G.adj (v b) (v a)=true := (relation G).symmetric abr
    change G.adj y z=true at yz
    fin_cases i <;> fin_cases j <;> simp_all [f]
  have width : clique T.a+1=4 := by rw [size];decide +kernel
  let g : Fin (clique T.a+1) ↪ Fin n := (finCongr width).toEmbedding.trans ⟨f,injective⟩
  exact T.maximal ⟨g,fun i j diff=>complete _ _ (fun eq=>diff ((finCongr width).injective eq))⟩

theorem excludes {n : Nat} {G : Graph n} (T : Triangular G) (size : T.a=0)
    (pathLen : T.route.length=11) (width : (exterior T).card=27) (avoid : ¬G.ContainsCycle 13)
    (stable : StableCap (relation G) 20) (dense : 364≤G.edgeCount)
    (notMany : G.edgeCountIn (exterior T).toList≤170) : False := by
  classical
  let W := exterior T
  let e := G.edgeCountIn W.toList
  let h : C13Order41ContactEmbedding.ModeOf T 0 := ⟨pathLen.symm,by rw [size];decide⟩
  let fee (z : Fin n) := (support h z).length
  let S := W.filter (fun z=>6≤fee z)
  let L := W.filter (fun z=>fee z≤4)
  let R := W\S
  have Wsize : W.card=27 := width
  have sSub : S⊆W := Finset.filter_subset _ _
  have lSub : L⊆R := fun z hz=>Finset.mem_sdiff.mpr
    ⟨(Finset.mem_filter.mp hz).1,fun hs=>by
      have lo := (Finset.mem_filter.mp hz).2
      have hi := (Finset.mem_filter.mp hs).2
      omega⟩
  have apart : Disjoint S R := Finset.disjoint_left.mpr (fun _ hs hr=>(Finset.mem_sdiff.mp hr).2 hs)
  have cover : S∪R=W := Finset.union_sdiff_of_subset sSub
  have sizes := Finset.card_union_of_disjoint apart
  rw [cover,Wsize] at sizes
  have independent (x : Fin n) (hx : x∈S) (y : Fin n) (hy : y∈S) : ¬(relation G).Adj x y := by
    obtain ⟨xW,gx⟩ := Finset.mem_filter.mp hx
    obtain ⟨yW,gy⟩ := Finset.mem_filter.mp hy
    exact C13Order41ContactPaid.independent_full h xW yW gx gy avoid
  have few : S.card≤20 := stable S independent
  have dead := zero_edges G S independent
  have split := (liveEdgeSplit%) G S R apart
  rw [cover,dead,Nat.zero_add] at split
  change e=G.edgeCountIn R.toList+directed G S R at split
  have rBudget := C13SmallCliqueExteriorCaps.paid G R (by omega) avoid
  have cut : directed G S R≤S.card*L.card := by
    rw [directed_rows]
    have row_max (x : Fin n) (hx : x∈S) : (row G R x).card≤L.card := by
      apply Finset.card_le_card
      intro y hy
      obtain ⟨yR,edge⟩ := Finset.mem_filter.mp hy
      have yW := (Finset.mem_sdiff.mp yR).1
      have xW := (Finset.mem_filter.mp hx).1
      apply Finset.mem_filter.mpr
      refine ⟨yW,?_⟩
      by_contra! big
      exact C13Order42TriangleWindows.no_high_neighbour h xW yW avoid
        (Finset.mem_filter.mp hx).2 big edge
    simpa [Nat.mul_comm] using Finset.sum_le_sum (s:=S) row_max
  have rowSum : (∑ x∈W,fee x)≤135+S.card-L.card := by
    have Ls : Disjoint S L := apart.mono_right lSub
    let M := W\(S∪L)
    have all : S∪L∪M=W := Finset.union_sdiff_of_subset
      (Finset.union_subset sSub (lSub.trans Finset.sdiff_subset))
    have away : Disjoint (S∪L) M := Finset.disjoint_left.mpr (fun _ hs hm=>(Finset.mem_sdiff.mp hm).2 hs)
    have sizes := Finset.card_union_of_disjoint away
    rw [all,Finset.card_union_of_disjoint Ls,Wsize] at sizes
    have a := Finset.sum_le_sum (s:=S) (fun z hz=>maximum T size h (sSub hz))
    have b := Finset.sum_le_sum (s:=L) (fun z hz=>(Finset.mem_filter.mp hz).2)
    have mMax (z : Fin n) (hz : z∈M) : fee z≤5 := by
      by_contra! big
      exact (Finset.mem_sdiff.mp hz).2 (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp hz).1,big⟩))
    have c := Finset.sum_le_sum (s:=M) mMax
    simp only [Finset.sum_const,Nat.nsmul_eq_mul] at a b c
    change (∑ z∈S,fee z)≤S.card*6 at a
    rw [←all,Finset.sum_union away,Finset.sum_union Ls]
    omega
  have input := (earOld% C13SmallCliqueDenseRows Erdos556External.C13SmallCliqueDenseRows.baseCount) T 0 pathLen.symm avoid
  have cost0 : fixed T.a 0=48 := by rw [size];decide +kernel
  rw [cost0] at input
  have union : Disjoint (cliqueSet T.vertices) (pathSet T) := Finset.disjoint_left.mpr (by
    intro x hx hy
    obtain ⟨i,_,rfl⟩ := Finset.mem_map.mp hy
    exact T.route.route.exterior i ((C13CliqueNineShortBudget.in_clique T.vertices _).mp hx))
  have sumFee : directed G W (cliqueSet T.vertices)+directed G W (pathSet T)=(∑ x∈W,fee x) := by
    rw [directed_rows,directed_rows,←Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro z hz
    rw [show fee z=(row G (cliqueSet T.vertices∪pathSet T) z).card from contactCount h z]
    unfold row
    rw [Finset.filter_union,Finset.card_union_of_disjoint
      (union.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _))]
  change G.edgeCount≤48+e+(directed G W (cliqueSet T.vertices)+directed G W (pathSet T)) at input
  rw [sumFee] at input
  have edgeFew : e≤170 := notMany
  have pairBudget : e≤S.card*L.card+C13SmallCliqueExteriorCaps.cap (27-S.card) := by
    have eq : 27-S.card=R.card := by omega
    rw [eq]
    exact (le_of_eq (split.trans (Nat.add_comm ..))).trans (Nat.add_le_add cut rBudget)
  have enough : 364≤48+e+(135+S.card-L.card) := by omega
  obtain ⟨hSize,lSize,eSize⟩ := equality ⟨S.card,by omega⟩
    ⟨L.card,by have := Finset.card_le_card lSub;omega⟩ few
    (by change S.card+L.card≤27;have := Finset.card_le_card lSub;omega) ⟨e,by omega⟩ pairBudget enough
  change S.card=19 at hSize
  change L.card=8 at lSize
  change e=170 at eSize
  have rSize : R.card=8 := by omega
  have same : L=R := Finset.eq_of_subset_of_card_le lSub (by omega)
  have rUpper : G.edgeCountIn R.toList≤28 := by
    have n := C13CliqueNineShortBudget.edges_cap G R
    rw [rSize] at n
    exact n
  have universal : ∃ x∈S,∀ y∈R,(relation G).Adj x y := by
    by_contra! absent
    have row7 (x : Fin n) (hx : x∈S) : (row G R x).card≤7 := by
      obtain ⟨y,hy,bad⟩ := absent x hx
      have bound : row G R x⊆R.erase y := fun z hz=>Finset.mem_erase.mpr
        ⟨fun eq=>bad (eq ▸ (Finset.mem_filter.mp hz).2), (Finset.mem_filter.mp hz).1⟩
      have up := Finset.card_le_card bound
      rwa [Finset.card_erase_of_mem hy,rSize] at up
    have count := Finset.sum_le_sum (s:=S) row7
    rw [Finset.sum_const,Nat.nsmul_eq_mul,hSize,←directed_rows] at count
    omega
  obtain ⟨x,hx,adjX⟩ := universal
  have each (y : Fin n) (hy : y∈R) : fee y=4 := by
    have xUpper := Finset.sum_le_sum (s:=S) (fun z hz=>maximum T size h (sSub hz))
    rw [Finset.sum_const,Nat.nsmul_eq_mul,hSize] at xUpper
    change (∑ z∈S,fee z)≤114 at xUpper
    have easy : ∀ z∈R,fee z≤4 := by rw [←same];exact fun z hz=>(Finset.mem_filter.mp hz).2
    have first := easy y hy
    have lower := Finset.sum_le_sum (s:=R.erase y) (fun z hz=>easy z (Finset.mem_erase.mp hz).2)
    rw [Finset.sum_const,Nat.nsmul_eq_mul,Finset.card_erase_of_mem hy,rSize] at lower
    have attain := Finset.sum_erase_add R fee hy
    have whole := Finset.sum_union (f:=fee) apart
    rw [cover] at whole
    change G.edgeCount≤48+e+(∑ z∈W,fee z) at input
    omega
  have rFree (y : Fin n) (hy : y∈R) (z : Fin n) (hz : z∈R) : ¬(relation G).Adj y z :=
    no_adjacent_same_arm T size h (sSub hx) (Finset.sdiff_subset hy) (Finset.sdiff_subset hz) avoid
      (Finset.mem_filter.mp hx).2 (each y hy) (each z hz) (adjX y hy) (adjX z hz)
  have zero := zero_edges G R rFree
  rw [same,hSize,rSize] at cut
  omega

#print axioms excludes
end Erdos556External.C13Order42Sparse27

