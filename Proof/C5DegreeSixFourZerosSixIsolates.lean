module
import all C5FourDenseShore

/-! The four-zero profile with an independent degree-six shore. -/
namespace Erdos556External.C5DegreeSixFourZerosSixIsolates

open RamseyC12 C12ShortCircumference C5NeighbourhoodExterior C5NeighbourhoodEdges
open C5NeighbourhoodReserve C5NeighbourhoodBudget C5ArrangeMatching C5ExteriorSideCounts
open C5IndependentNearMatching
open scoped BigOperators
set_option autoImplicit false

theorem excluded (G : Graph 17) (v : Fin 17)
    (avoid : ¬G.ContainsCycle 5) (dense : 46≤G.edgeCount)
    (noMatching : ∀ U : Finset (Fin 17), U.card=9 → ¬UniqueNeighbour (relation G) U)
    (maxDegree : ∀ x,G.degree x≤6) (degree : G.degree v=6)
    (four : (zeroRows G v).card=4) (allIsolated : (isolates G v).card=6) : False := by
  classical
  let H := relation G
  let N := near G v
  let B := insert v N
  let E := exterior G v
  let Z := zeroRows G v
  let P := E\Z
  let A := active G v
  change Z.card=4 at four
  have nearly := C5FourDenseShore.of_no_three_matching G Z
    (allZeroTriples G v noMatching degree allIsolated)
  have zIn : Z⊆E := zero_subset G v
  have pIn : P⊆E := Finset.sdiff_subset
  have zP : Disjoint Z P := Finset.disjoint_sdiff
  have zCover : Z∪P=E := Finset.union_sdiff_of_subset zIn
  have capP (x : Fin 17) (hx : x∈P) : G.degreeIn Z.toList x≤2 :=
    C5FourDenseShore.cap G Z four nearly avoid x (Finset.mem_sdiff.mp hx).2
  have noSingle : singleRows G v=∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro x hx
    have xP : x∈P := Finset.mem_sdiff.mpr
      ⟨(Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hx).1).1,(Finset.mem_sdiff.mp hx).2⟩
    have many := C5IndependentNearMatching.single G v noMatching degree allIsolated x hx
    change Z.card≤1+G.degreeIn Z.toList x at many
    have few := capP x xP
    omega
  have multipleP (x : Fin 17) (hx : x∈P) : x∈multiple G v := by
    by_contra notM
    have inL : x∈singleRows G v := Finset.mem_sdiff.mpr
      ⟨Finset.mem_sdiff.mpr ⟨pIn hx,notM⟩,(Finset.mem_sdiff.mp hx).2⟩
    simp [noSingle] at inL
  have pIndep {x y : Fin 17} (xP : x∈P) (yP : y∈P) : ¬H.Adj x y := by
    have positive : (row G v y).Nonempty :=
      Finset.card_pos.mp (by have := (Finset.mem_filter.mp (multipleP y yP)).2; omega)
    exact C5ExteriorSingles.nonlink_of_multiple G v avoid (multipleP x xP) (pIn yP) positive
  have eSize : E.card=10 := by
    obtain ⟨_,_,_,_,_,_,eSize,_⟩ := measured G v avoid noMatching
    change E.card=16-G.degree v at eSize
    rw [degree] at eSize
    exact eSize
  have pSize : P.card=6 := by
    have split := Finset.card_sdiff_add_card_eq_card zIn
    change P.card+Z.card=E.card at split
    omega
  have eA : G.edgeCountIn A.toList=0 := by
    apply no_edges
    intro x hx y hy
    apply Bool.eq_false_of_not_eq_true
    exact near_independent G v (allIsolated.trans degree.symm)
      (Finset.mem_sdiff.mp (Finset.mem_toList.mp hx)).1
      (Finset.mem_sdiff.mp (Finset.mem_toList.mp hy)).1
  have emptyP : G.edgeCountIn P.toList=0 := by
    change G.edgeCountIn (exterior G v \ zeroRows G v).toList=0
    rw [edges_positive G v avoid,noSingle]
    simp [Graph.edgeCountIn]
  have eExterior := edge_split G Z P zP
  rw [zCover,emptyP,Nat.add_zero,C5LargeAttachmentCapacity.cut_comm G Z P] at eExterior
  have ledger := C5ExteriorDegreeLedger.exact_counts G v
  change G.edgeCount=G.degree v+G.edgeCountIn A.toList+G.edgeCountIn E.toList+
    G.cutCount E.toList B.toList at ledger
  rw [eA,eExterior,degree,←zCover,cut_sum G (Z∪P) B,Finset.sum_union zP] at ledger
  have far (x : Fin 17) (hx : x∈E) : x≠v ∧ ¬H.Adj x v := by
    have out := (Finset.mem_sdiff.mp hx).2
    exact ⟨fun eq=>out (eq.symm ▸ Finset.mem_insert_self _ _),
      fun edge=>out (Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨Finset.mem_univ _,H.symmetric edge⟩))⟩
  have shore (x : Fin 17) (hx : x∈E) :
      B.filter (fun y=>G.adj x y=true)=row G v x := by
    have noV : G.adj x v≠true := (far x hx).2
    ext y
    by_cases eq : y=v
    · subst y
      simp [B,row,noV]
    simp [B,N,near,row,eq]
  have zCuts : (∑ x∈Z,G.degreeIn B.toList x)=0 := by
    apply Finset.sum_eq_zero
    intro x hx
    rw [degree_card,shore x (zIn hx)]
    exact (Finset.mem_filter.mp hx).2
  rw [zCuts,Nat.zero_add] at ledger
  have degreeSplit (x : Fin 17) (hx : x∈P) :
      G.degree x=(row G v x).card+G.degreeIn Z.toList x := by
    let NX := B.filter (fun y=>G.adj x y=true)
    let ZX := Z.filter (fun y=>G.adj x y=true)
    have apart : Disjoint NX ZX := Finset.disjoint_left.mpr (by
      intro y hy hZ
      exact (Finset.mem_sdiff.mp (zIn (Finset.mem_filter.mp hZ).1)).2 (Finset.mem_filter.mp hy).1)
    have cover : NX∪ZX=(Finset.univ : Finset (Fin 17)).filter (fun y=>G.adj x y=true) := by
      ext y
      constructor
      · intro hy
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Finset.mem_union.mp hy).elim
          (fun h=>(Finset.mem_filter.mp h).2) (fun h=>(Finset.mem_filter.mp h).2)⟩
      intro hy
      have edge := (Finset.mem_filter.mp hy).2
      by_cases yB : y∈B
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨yB,edge⟩)
      have yE : y∈E := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,yB⟩
      by_cases yZ : y∈Z
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨yZ,edge⟩)
      exact (pIndep hx (Finset.mem_sdiff.mpr ⟨yE,yZ⟩) edge).elim
    rw [←C12AnchorCutBudget.whole G x]
    change ((Finset.univ : Finset (Fin 17)).filter (fun y=>G.adj x y=true)).card=_
    rw [←cover,Finset.card_union_of_disjoint apart,degree_card]
    change (B.filter (fun y=>G.adj x y=true)).card+ZX.card=_
    rw [shore x (pIn hx)]
  have sums : (∑ x∈P,G.degree x) =
      (∑ x∈P,G.degreeIn B.toList x)+G.cutCount P.toList Z.toList := by
    rw [Finset.sum_congr rfl degreeSplit,Finset.sum_add_distrib,cut_sum]
    congr 1
    exact Finset.sum_congr rfl (fun x hx=>by rw [degree_card,shore x (pIn hx)])
  have lower : 40≤G.edgeCountIn Z.toList+∑ x∈P,G.degree x := by omega
  have eCap := G.edgeCountIn_le_pairBudget Z.toList
  rw [Finset.length_toList,four] at eCap
  change G.edgeCountIn Z.toList≤6 at eCap
  have share {x y : Fin 17} (xP : x∈P) (yP : y∈P) (xy : x≠y) :
      ∃ u∈row G v x,u∈row G v y := by
    let Rest := (P.erase y).erase x
    have xRest : x∈P.erase y := Finset.mem_erase.mpr ⟨xy,xP⟩
    have rSize : Rest.card=4 := by
      rw [show Rest=(P.erase y).erase x from rfl,
        Finset.card_erase_of_mem xRest,Finset.card_erase_of_mem yP,pSize]
    have rest := Finset.sum_le_card_nsmul Rest G.degree 6 (fun z _=>maxDegree z)
    rw [rSize] at rest
    change (∑ z∈Rest,G.degree z)≤24 at rest
    have sums' := (Finset.sum_erase_add (P.erase y) G.degree xRest)
    have totals := (Finset.sum_erase_add P G.degree yP)
    change (∑ z∈Rest,G.degree z)+G.degree x=∑ z∈P.erase y,G.degree z at sums'
    have subN (z : Fin 17) : row G v z ⊆ N := by
      intro u hu
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Finset.mem_filter.mp hu).2.1⟩
    apply C5ZeroEdgeAttachments.intersects N _ _ (subN _) (subN _)
    change (near G v).card<_
    rw [near_card,degree]
    have dx := degreeSplit x xP
    have dy := degreeSplit y yP
    by_cases six : G.edgeCountIn Z.toList=6
    · have cx := C5FourDenseShore.complete_cap G Z four six avoid x (Finset.mem_sdiff.mp xP).2
      have cy := C5FourDenseShore.complete_cap G Z four six avoid y (Finset.mem_sdiff.mp yP).2
      omega
    have cx := capP x xP
    have cy := capP y yP
    omega
  have noCross {a b x y : Fin 17} (aZ : a∈Z) (bZ : b∈Z) (xP : x∈P) (yP : y∈P)
      (different : x≠y) (ab : H.Adj a b) (ax : H.Adj a x) (byEdge : H.Adj b y) : False := by
    obtain ⟨u,ux,uy⟩ := share xP yP different
    exact different (C5ZeroEdgeAttachments.coincides_of_shared_anchor G v avoid aZ bZ ux uy ab ax byEdge)
  let W := Z.filter (fun a=>∃ x∈P,H.Adj a x)
  let R := Z\W
  have wCap : W.card≤2 := by
    by_cases dbl : ∃ x∈P, 1<G.degreeIn Z.toList x
    · obtain ⟨x,xP,dbl⟩ := dbl
      rw [degree_card] at dbl
      let K := Z.filter (fun a=>G.adj x a=true)
      obtain ⟨a,ha,b,hb,ab⟩ := Finset.one_lt_card.mp (show 1<K.card from dbl)
      have contains : W⊆K := by
        intro z hz
        have zZ : z∈Z := (Finset.mem_filter.mp hz).1
        obtain ⟨y,yP,zy⟩ := (Finset.mem_filter.mp hz).2
        by_contra notK
        have nzx : ¬H.Adj z x := fun edge=>notK (Finset.mem_filter.mpr ⟨zZ,H.symmetric edge⟩)
        have xy : x≠y := fun eq=>nzx (eq.symm ▸ zy)
        have za : z≠a := fun eq=>notK (eq.symm ▸ ha)
        have zb : z≠b := fun eq=>notK (eq.symm ▸ hb)
        have aZ : a∈Z := (Finset.mem_filter.mp ha).1
        have bZ : b∈Z := (Finset.mem_filter.mp hb).1
        have azx : H.Adj a x := H.symmetric (Finset.mem_filter.mp ha).2
        have bzx : H.Adj b x := H.symmetric (Finset.mem_filter.mp hb).2
        by_cases adj : H.Adj z a
        · exact noCross aZ zZ xP yP xy (H.symmetric adj) azx zy
        have adj' := nearly zZ aZ bZ za zb ab adj
        exact noCross bZ zZ xP yP xy (H.symmetric adj') bzx zy
      have bound := capP x xP
      rw [degree_card] at bound
      exact (Finset.card_le_card contains).trans bound
    push Not at dbl
    have noEdges {a b : Fin 17} (ha : a∈W) (hb : b∈W) (ab : H.Adj a b) : False := by
      obtain ⟨aZ,x,xP,ax⟩ := Finset.mem_filter.mp ha
      obtain ⟨bZ,y,yP,byEdge⟩ := Finset.mem_filter.mp hb
      by_cases eq : x=y
      · subst y
        have bound := dbl x xP
        rw [degree_card] at bound
        exact H.loopless b ((Finset.card_le_one.mp bound a
          (Finset.mem_filter.mpr ⟨aZ,H.symmetric ax⟩) b
          (Finset.mem_filter.mpr ⟨bZ,H.symmetric byEdge⟩)) ▸ ab)
      exact noCross aZ bZ xP yP eq ab ax byEdge
    by_contra! large
    obtain ⟨U,uIn,uSize⟩ := Finset.exists_subset_card_eq (by omega : 3≤W.card)
    apply allZeroTriples G v noMatching degree allIsolated U (uIn.trans (Finset.filter_subset _ _)) uSize
    intro a ha b hb c hc ab ac
    exact (noEdges (uIn ha) (uIn hb) ab).elim
  have split := Finset.card_sdiff_add_card_eq_card (Finset.filter_subset (fun a=>∃ x∈P,H.Adj a x) Z)
  change R.card+W.card=Z.card at split
  obtain ⟨a,ha,b,hb,ab⟩ := Finset.one_lt_card.mp (by omega : 1<R.card)
  let U : Finset (Fin 17) := {a,b}
  have uR : U⊆R := by simp [U,Finset.insert_subset_iff,ha,hb]
  have uZ : U⊆Z := uR.trans Finset.sdiff_subset
  have uSize : U.card=2 := by simp [U,ab]
  let S := insert v P
  have vOut : v∉P := fun hv=>(far v (pIn hv)).1 rfl
  have sSize : S.card=7 := by rw [Finset.card_insert_of_notMem vOut,pSize]
  have goodS : UniqueNeighbour H S := by
    intro a ha b hb c hc ab ac
    have independent {a b : Fin 17} (ha : a∈S) (hb : b∈S) : ¬H.Adj a b := by
      rcases Finset.mem_insert.mp ha with rfl|ha <;> rcases Finset.mem_insert.mp hb with rfl|hb
      · exact H.loopless _
      · exact fun edge=>(far _ (pIn hb)).2 (H.symmetric edge)
      · exact (far _ (pIn ha)).2
      exact pIndep ha hb
    exact (independent ha hb ab).elim
  have goodU := C5ZeroAttachmentReserve.two_vertices H U (Nat.le_of_eq uSize)
  have sU : Disjoint S U := Finset.disjoint_left.mpr (by
    intro x hS hU
    rcases Finset.mem_insert.mp hS with rfl|xP
    · exact (far _ (zIn (uZ hU))).1 rfl
    exact (Finset.mem_sdiff.mp xP).2 (uZ hU))
  have good := C5ZeroAttachmentReserve.union_matching H S U goodS goodU (by
    intro x hx z hz xz
    rcases Finset.mem_insert.mp hx with rfl|xP
    · exact (far _ (zIn (uZ hz))).2 (H.symmetric xz)
    exact (Finset.mem_sdiff.mp (uR hz)).2
      (Finset.mem_filter.mpr ⟨uZ hz,x,xP,H.symmetric xz⟩))
  apply noMatching (S∪U) _ good
  rw [Finset.card_union_of_disjoint sU,sSize,uSize]

#print axioms excluded
end Erdos556External.C5DegreeSixFourZerosSixIsolates
