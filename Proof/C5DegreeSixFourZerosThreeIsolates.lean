module
import all C5DegreeSixFinalProfile

/-! The four-zero, three-isolate degree-six profile. The degree sum on
the zero shore forces several contacts per vertex into the multiple
rows. Any pair of multiple rows shares a shore anchor, so adjoining two
zero vertices cannot support that many contacts. -/
namespace Erdos556External.C5DegreeSixFourZerosThreeIsolates

open RamseyC12 C12ShortCircumference C5NeighbourhoodExterior C5NeighbourhoodEdges
open C5NeighbourhoodReserve C5NeighbourhoodBudget C5ArrangeMatching C5ExteriorSideCounts
open C5IndependentNearMatching
open scoped BigOperators
set_option autoImplicit false

private theorem erase_edges {n : Nat} (G : Graph n) (Z : Finset (Fin n))
    (x : Fin n) (hx : x∈Z) :
    G.edgeCountIn Z.toList=G.edgeCountIn (Z.erase x).toList+G.degreeIn Z.toList x := by
  classical
  let X : Finset (Fin n) := {x}
  let R := Z.erase x
  have apart : Disjoint X R := Finset.disjoint_singleton_left.mpr (Finset.notMem_erase _ _)
  have cover : X∪R=Z := by
    ext y
    by_cases eq : y=x
    · subst y
      simp [X,R,hx]
    simp [X,R,eq]
  have eX : G.edgeCountIn X.toList=0 := by simp [X,Graph.edgeCountIn,Graph.degreeIn]
  have filterEq : R.filter (fun y=>G.adj x y=true)=Z.filter (fun y=>G.adj x y=true) := by
    ext y
    by_cases eq : y=x
    · subst y
      have none : G.adj x x≠true := (relation G).loopless x
      simp [R,none]
    simp [R,eq]
  have degreeEq : G.degreeIn R.toList x=G.degreeIn Z.toList x := by
    rw [degree_card,degree_card,filterEq]
  have bill := edge_split G X R apart
  rw [cover,eX,Nat.zero_add,cut_sum,show X={x} from rfl,Finset.sum_singleton,degreeEq] at bill
  exact bill

private theorem edge_lower {n : Nat} (G : Graph n) (S : Finset (Fin n))
    {a b : Fin n} (ha : a∈S) (hb : b∈S) (ab : (relation G).Adj a b) :
    1≤G.edgeCountIn S.toList := by
  classical
  let A : Finset (Fin n) := {a,b}
  let R := S\A
  have different : a≠b := fun eq=>(relation G).loopless b (eq ▸ ab)
  have inside : A⊆S := by simp [A,Finset.insert_subset_iff,ha,hb]
  have order : A.toList.Perm [a,b] := by
    apply (List.perm_ext_iff_of_nodup A.nodup_toList (by simp [different])).mpr
    intro x
    simp [A]
  have one : G.edgeCountIn A.toList=1 := by
    rw [G.edgeCountIn_perm order]
    simp [Graph.edgeCountIn,Graph.degreeIn,show G.adj a b=true from ab]
  have bill := edge_split G A R Finset.disjoint_sdiff
  rw [Finset.union_sdiff_of_subset inside,one] at bill
  omega

theorem excluded (G : Graph 17) (v : Fin 17)
    (avoid : ¬G.ContainsCycle 5) (dense : 46≤G.edgeCount)
    (noMatching : ∀ U : Finset (Fin 17), U.card=9 → ¬UniqueNeighbour (relation G) U)
    (maxDegree : ∀ x,G.degree x≤6) (degree : G.degree v=6)
    (four : (zeroRows G v).card=4) (iThree : (isolates G v).card=3) : False := by
  classical
  let H := relation G
  let N := near G v
  let I := isolates G v
  let A := active G v
  let B := insert v N
  let E := exterior G v
  let Z := zeroRows G v
  let P := E\Z
  let M := multiple G v
  let L := singleRows G v
  let Q := twice G v
  let T := largeRows G v
  change Z.card=4 at four
  change I.card=3 at iThree
  have zIn : Z⊆E := zero_subset G v
  have zP : Disjoint Z P := Finset.disjoint_sdiff
  have pIn : P⊆E := Finset.sdiff_subset
  have noGood : ¬UniqueNeighbour H Z := by
    intro good
    have bound := C5ZeroAttachmentReserve.budget_of_matching G v avoid noMatching Z
      ((near_disjoint_ext G v).mono_right zIn) (fun a ha b hb=>zero_far G v ha hb) good
    change 2*G.degree v+I.card+3*Z.card≤24 at bound
    omega
  simp only [UniqueNeighbour,not_forall] at noGood
  obtain ⟨b,bZ,a,aZ,c,cZ,ba,bc,ac⟩ := noGood
  have ab : H.Adj a b := H.symmetric ba
  have abNe : a≠b := fun eq=>H.loopless b (eq ▸ ab)
  have bRest : b∈Z.erase a := Finset.mem_erase.mpr ⟨abNe.symm,bZ⟩
  have cRest : c∈Z.erase a := Finset.mem_erase.mpr ⟨fun eq=>ac eq.symm,cZ⟩
  have eRest := edge_lower G (Z.erase a) bRest cRest bc
  have aLedger := erase_edges G Z a aZ
  have aPositive : 1≤G.degreeIn Z.toList a := by
    rw [degree_card]
    exact Finset.card_pos.mpr ⟨b,Finset.mem_filter.mpr ⟨bZ,ab⟩⟩
  have eZLow : 2≤G.edgeCountIn Z.toList := by omega
  obtain ⟨fits,_,total,_,_,aSize,eSize,lSize⟩ := measured G v avoid noMatching
  change C5HighDegreeBudget.fits (G.degree v) Z.card I.card Q.card T.card at fits
  change G.edgeCount≤G.degree v+G.edgeCountIn A.toList+G.edgeCountIn E.toList+
    L.card+2*Q.card+I.card*T.card at total
  change A.card=G.degree v-I.card at aSize
  change E.card=16-G.degree v at eSize
  change L.card=16-G.degree v-Z.card-Q.card-T.card at lSize
  rw [degree,iThree] at total aSize
  rw [degree] at fits eSize lSize
  change A.card=3 at aSize
  change E.card=10 at eSize
  have room := fits.2.1
  change Z.card+Q.card+T.card≤16-6 at room
  have available : L.card+Q.card+T.card=6 := by omega
  have mRow (x : Fin 17) (xM : x∈M) : row G v x ⊆ I := by
    intro u hu
    by_contra noI
    have uv := (Finset.mem_filter.mp hu).2.1
    have xu := (Finset.mem_filter.mp hu).2.2
    have uA : u∈A := Finset.mem_sdiff.mpr
      ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,uv⟩,noI⟩
    exact C5ExteriorSingles.multi_avoids_active_three G v avoid aSize xM uA (H.symmetric xu)
  have eA := G.edgeCountIn_le_pairBudget A.toList
  rw [Finset.length_toList,aSize] at eA
  change G.edgeCountIn A.toList≤3 at eA
  have tBound := C5LargeAttachmentCapacity.count_cap G v avoid 6 maxDegree
  change 3*T.card+I.card≤I.card*6 at tBound
  rw [iThree] at tBound
  have lCap := C5ExteriorSingles.single_edge_cap G v avoid
  change G.edgeCountIn L.toList≤L.card at lCap
  have lPair := G.edgeCountIn_le_pairBudget L.toList
  rw [Finset.length_toList] at lPair
  have lSmall (h : L.card≤2) : G.edgeCountIn L.toList≤1 := by
    have cases' : L.card=0 ∨ L.card=1 ∨ L.card=2 := by omega
    rcases cases' with hL|hL|hL <;> rw [hL] at lPair <;> exact lPair.trans (by decide)
  have lTiny (h : L.card≤1) : G.edgeCountIn L.toList=0 := by
    have cases' : L.card=0 ∨ L.card=1 := by omega
    rcases cases' with hL|hL <;> rw [hL] at lPair <;> exact Nat.eq_zero_of_le_zero lPair
  have zSplit := edge_split G Z P zP
  rw [Finset.union_sdiff_of_subset zIn,edges_positive G v avoid] at zSplit
  change G.edgeCountIn E.toList=G.edgeCountIn Z.toList+G.edgeCountIn L.toList+
    G.cutCount Z.toList P.toList at zSplit
  have incident := C5ExteriorIncidentBudget.incident_le G Z P zP 6 (fun x _=>maxDegree x)
  rw [four] at incident
  have qNone (tFive : T.card=5) : Q.card=0 := by
    apply Finset.card_eq_zero.mpr
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro x xQ
    have xM : x∈M := (Finset.mem_sdiff.mp xQ).1
    have xE : x∈E := (Finset.mem_filter.mp xM).1
    have xNotT : x∉T := (Finset.mem_sdiff.mp xQ).2
    have notV : x≠v := fun eq=>(Finset.mem_sdiff.mp xE).2 (eq.symm ▸ Finset.mem_insert_self _ _)
    have tNotV : v∉T := fun hv=>(Finset.mem_sdiff.mp (pIn (large_subset G v hv))).2
      (Finset.mem_insert_self _ _)
    have mMany := (Finset.mem_filter.mp xM).2
    obtain ⟨u,ux⟩ := Finset.card_pos.mp (by omega : 0<(row G v x).card)
    have uI := mRow x xM ux
    have vu : H.Adj v u := (Finset.mem_filter.mp (Finset.mem_filter.mp uI).1).2
    let S := insert v (insert x T)
    have full : S.card=7 := by
      have none : v∉insert x T := fun h=>(Finset.mem_insert.mp h).elim
        (fun eq=>notV eq.symm) tNotV
      rw [show S=insert v (insert x T) from rfl,
        Finset.card_insert_of_notMem none,Finset.card_insert_of_notMem xNotT,tFive]
    have all : S ⊆ (Finset.univ : Finset (Fin 17)).filter (fun z=>G.adj u z=true) := by
      intro z hz
      have edge : H.Adj u z := by
        rcases Finset.mem_insert.mp hz with rfl|hz'
        · exact H.symmetric vu
        rcases Finset.mem_insert.mp hz' with rfl|zT
        · exact H.symmetric (Finset.mem_filter.mp ux).2.2
        have zm := (Finset.mem_filter.mp zT).2
        have equal : row G v z=I := Finset.eq_of_subset_of_card_le
          (C5ZeroEdgeAttachments.row_inside G v z avoid zT) (by omega)
        exact H.symmetric (Finset.mem_filter.mp (equal.symm ▸ uI)).2.2
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,edge⟩
    have bound := (Finset.card_le_card all).trans
      ((C12AnchorCutBudget.whole G u).trans_le (maxDegree u))
    omega
  let pay := L.card+2*Q.card+3*T.card+G.edgeCountIn L.toList
  have pay16 : pay≤16 := by
    by_cases tFive : T.card=5
    · have small := lTiny (by omega)
      have none := qNone tFive
      dsimp only [pay]
      omega
    dsimp only [pay]
    omega
  have pay15 (atLeast : 2≤L.card) : pay≤15 := by
    by_cases lTwo : L.card=2
    · have small := lSmall lTwo.le
      dsimp only [pay]
      omega
    dsimp only [pay]
    omega
  have denseCombined : 37≤G.edgeCountIn Z.toList+G.cutCount Z.toList P.toList+pay := by
    dsimp only [pay]
    omega
  have eZHigh : G.edgeCountIn Z.toList≤3 := by omega
  have payLower : 13+G.edgeCountIn Z.toList≤pay := by omega
  have lThree : L.card≤3 := by
    dsimp only [pay] at payLower
    omega
  let localDegree := fun x : Fin 17=>G.degreeIn Z.toList x+G.degreeIn P.toList x
  have localUpper (x : Fin 17) : localDegree x≤6 := by
    change G.degreeIn Z.toList x+G.degreeIn P.toList x≤6
    rw [degree_card,degree_card]
    have sep : Disjoint (Z.filter (fun y=>G.adj x y=true)) (P.filter (fun y=>G.adj x y=true)) :=
      zP.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _)
    rw [←Finset.card_union_of_disjoint sep]
    have cover : (Z.filter (fun y=>G.adj x y=true))∪(P.filter (fun y=>G.adj x y=true)) ⊆
        (Finset.univ : Finset (Fin 17)).filter (fun y=>G.adj x y=true) := by
      intro y hy
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Finset.mem_union.mp hy).elim
        (fun h=>(Finset.mem_filter.mp h).2) (fun h=>(Finset.mem_filter.mp h).2)⟩
    exact (Finset.card_le_card cover).trans ((C12AnchorCutBudget.whole G x).trans_le (maxDegree x))
  have localSum : (∑ x∈Z,localDegree x)=
      2*G.edgeCountIn Z.toList+G.cutCount Z.toList P.toList := by
    have handshake := G.degree_sum Z.toList
    change (Z.toList.map (G.degreeIn Z.toList)).sum=2*G.edgeCountIn Z.toList at handshake
    rw [←List.sum_toFinset (G.degreeIn Z.toList) Z.nodup_toList] at handshake
    simp at handshake
    simp only [localDegree,Finset.sum_add_distrib,handshake,←cut_sum]
  have localLower (x : Fin 17) (hx : x∈Z) :
      2*G.edgeCountIn Z.toList+G.cutCount Z.toList P.toList ≤18+localDegree x := by
    have rest := Finset.sum_le_card_nsmul (Z.erase x) localDegree 6 (fun y _=>localUpper y)
    rw [Finset.card_erase_of_mem hx,four] at rest
    change (∑ y∈Z.erase x,localDegree y)≤18 at rest
    have bill := Finset.sum_erase_add Z localDegree hx
    rw [localSum] at bill
    omega
  have mInside : M⊆E := Finset.filter_subset _ _
  have lInside (x : Fin 17) (hx : x∈L) : x∈E :=
    (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hx).1).1
  have pCover : M∪L=P := by
    ext x
    constructor
    · intro h
      rcases Finset.mem_union.mp h with hx|hx
      · exact Finset.mem_sdiff.mpr ⟨mInside hx,fun hz=>
          (Finset.mem_sdiff.mp (Finset.mem_filter.mp hz).1).2 hx⟩
      exact Finset.mem_sdiff.mpr ⟨lInside x hx,(Finset.mem_sdiff.mp hx).2⟩
    intro h
    obtain ⟨inE,out⟩ := Finset.mem_sdiff.mp h
    by_cases hm : x∈M
    · exact Finset.mem_union_left _ hm
    exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨Finset.mem_sdiff.mpr ⟨inE,hm⟩,out⟩)
  have sepML : Disjoint M L := Finset.disjoint_left.mpr (fun x hx hy=>
    (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hy).1).2 hx)
  have viaMultiple (x : Fin 17) :
      localDegree x≤G.degreeIn Z.toList x+G.degreeIn M.toList x+L.card := by
    dsimp only [localDegree]
    rw [←pCover,degree_card G (M∪L),Finset.filter_union,
      Finset.card_union_of_disjoint (sepML.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _)),
      ←degree_card]
    have capL : (L.filter (fun y=>G.adj x y=true)).card≤L.card :=
      Finset.card_le_card (Finset.filter_subset _ _)
    omega
  have zDegree (x : Fin 17) (_ : x∈Z) : G.degreeIn Z.toList x≤3 := by
    rw [degree_card]
    have h : Z.filter (fun y=>G.adj x y=true) ⊆ Z.erase x := by
      intro y hy
      exact Finset.mem_erase.mpr ⟨fun eq=>H.loopless x (eq ▸ (Finset.mem_filter.mp hy).2),
        (Finset.mem_filter.mp hy).1⟩
    have cap' := Finset.card_le_card h
    by_cases inside : x∈Z
    · rw [Finset.card_erase_of_mem inside,four] at cap'
      exact cap'
    contradiction
  have aMany : 2≤G.degreeIn M.toList a := by
    have upper := viaMultiple a
    have lower := localLower a aZ
    by_cases zThree : G.edgeCountIn Z.toList=3
    · have cap := zDegree a aZ
      by_cases lBig : 2≤L.card
      · have strict := pay15 lBig
        omega
      omega
    have two : G.edgeCountIn Z.toList=2 := by omega
    have aSmall : G.degreeIn Z.toList a≤1 := by omega
    by_cases lBig : 2≤L.card
    · have strict := pay15 lBig
      omega
    omega
  have bSome : 1≤G.degreeIn M.toList b := by
    have upper := viaMultiple b
    have lower := localLower b bZ
    by_cases zThree : G.edgeCountIn Z.toList=3
    · have cap := zDegree b bZ
      by_cases lBig : 2≤L.card
      · have strict := pay15 lBig
        omega
      omega
    have two : G.edgeCountIn Z.toList=2 := by omega
    have bLedger := erase_edges G Z b bZ
    by_cases lBig : 2≤L.card
    · have strict := pay15 lBig
      omega
    omega
  rw [degree_card] at aMany bSome
  let AP := M.filter (fun x=>G.adj a x=true)
  let BP := M.filter (fun x=>G.adj b x=true)
  obtain ⟨x,hx,y,hy,xy⟩ := Finset.one_lt_card.mp (show 1<AP.card from aMany)
  obtain ⟨w,hw⟩ := Finset.card_pos.mp (show 0<BP.card from bSome)
  have same (x : Fin 17) (hx : x∈AP) : x=w := by
    have xM : x∈M := (Finset.mem_filter.mp hx).1
    have wM : w∈M := (Finset.mem_filter.mp hw).1
    have xr := (Finset.mem_filter.mp xM).2
    have wr := (Finset.mem_filter.mp wM).2
    obtain ⟨u,ux,uw⟩ := C5ZeroEdgeAttachments.intersects I _ _ (mRow x xM) (mRow w wM) (by omega)
    exact C5ZeroEdgeAttachments.coincides_of_shared_anchor G v avoid aZ bZ ux uw ab
      (Finset.mem_filter.mp hx).2 (Finset.mem_filter.mp hw).2
  exact xy ((same x hx).trans (same y hy).symm)

#print axioms excluded
end Erdos556External.C5DegreeSixFourZerosThreeIsolates
