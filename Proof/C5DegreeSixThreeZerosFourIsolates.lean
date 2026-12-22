module
import all C5DegreeSixThreeZeros
import all C5LargeAttachmentCapacity
import all C5ZeroEdgeAttachments

/-! The (three zero rows, four isolated shore vertices) profile.
The exterior and shore budgets force five large rows. The three zero
rows contain a two-edge path. Charging the real zero-to-large cut
gives a loss whether its middle row meets a large row or not. -/
namespace Erdos556External.C5DegreeSixThreeZerosFourIsolates

open RamseyC12 C12ShortCircumference C5NeighbourhoodExterior C5NeighbourhoodEdges
open C5NeighbourhoodReserve C5NeighbourhoodBudget C5ArrangeMatching C5ExteriorSideCounts
open scoped BigOperators
set_option autoImplicit false

private theorem degree_add_vertex {n : Nat} (G : Graph n) (P : Finset (Fin n))
    (x b : Fin n) (out : b∉P) (edge : (relation G).Adj x b) :
    G.degreeIn (insert b P).toList x=1+G.degreeIn P.toList x := by
  classical
  simp only [degree_card,Finset.filter_insert,show G.adj x b=true from edge,ite_eq_left]
  rw [Finset.card_insert_of_notMem (fun hh=>out (Finset.mem_filter.mp hh).1)]
  omega

private theorem path_middle_bound {n : Nat} (G : Graph n) (v : Fin n) (avoid : ¬G.ContainsCycle 5)
    {a b c : Fin n} (aZ : a∈zeroRows G v) (bZ : b∈zeroRows G v)
    (cZ : c∈zeroRows G v) (ab : (relation G).Adj a b) (bc : (relation G).Adj b c)
    (smallI : (isolates G v).card≤5) (tFive : (largeRows G v).card=5)
    (middle : 0<G.degreeIn (largeRows G v).toList b) :
    G.degreeIn (largeRows G v).toList a + G.degreeIn (largeRows G v).toList b +
      G.degreeIn (largeRows G v).toList c ≤5 := by
  classical
  let H := relation G
  let T := largeRows G v
  let S₁ := T.filter (fun x=>G.adj a x=true)
  let S₂ := T.filter (fun x=>G.adj b x=true)
  let S₃ := T.filter (fun x=>G.adj c x=true)
  rw [degree_card,degree_card,degree_card]
  change S₁.card+S₂.card+S₃.card≤5
  rw [degree_card] at middle
  obtain ⟨y,hy⟩ := Finset.card_pos.mp (show 0<S₂.card from middle)
  have left (x : Fin n) (hx : x∈S₁) (w : Fin n) (hw : w∈S₂) : x=w :=
    C5ZeroEdgeAttachments.coincides G v avoid aZ bZ
      (Finset.mem_filter.mp hx).1 (Finset.mem_filter.mp hw).1
      ab (Finset.mem_filter.mp hx).2 (Finset.mem_filter.mp hw).2 smallI
  have right (x : Fin n) (hx : x∈S₂) (w : Fin n) (hw : w∈S₃) : x=w :=
    C5ZeroEdgeAttachments.coincides G v avoid bZ cZ
      (Finset.mem_filter.mp hx).1 (Finset.mem_filter.mp hw).1
      bc (Finset.mem_filter.mp hx).2 (Finset.mem_filter.mp hw).2 smallI
  have leftCap : S₁.card≤1 :=
    Finset.card_le_one.mpr (fun x hx w hw=>(left x hx y hy).trans (left w hw y hy).symm)
  have rightCap : S₃.card≤1 :=
    Finset.card_le_one.mpr (fun x hx w hw=>(right y hy x hx).symm.trans (right y hy w hw))
  by_cases empty₁ : S₁=∅
  · by_cases empty₃ : S₃=∅
    · have middleCap : S₂.card≤T.card := Finset.card_le_card (Finset.filter_subset _ _)
      change T.card=5 at tFive
      simpa [empty₁,empty₃,tFive] using middleCap
    obtain ⟨x,hx⟩ := Finset.nonempty_iff_ne_empty.mpr empty₃
    have middleCap : S₂.card≤1 :=
      Finset.card_le_one.mpr (fun p hp q hq=>(right p hp x hx).trans (right q hq x hx).symm)
    omega
  obtain ⟨x,hx⟩ := Finset.nonempty_iff_ne_empty.mpr empty₁
  have middleCap : S₂.card≤1 :=
    Finset.card_le_one.mpr (fun p hp q hq=>(left x hx p hp).symm.trans (left x hx q hq))
  omega

theorem excluded (G : Graph 17) (v : Fin 17)
    (avoid : ¬ G.ContainsCycle 5) (dense : 46≤G.edgeCount)
    (noMatching : ∀ U : Finset (Fin 17), U.card=9 → ¬ UniqueNeighbour (relation G) U)
    (maxDegree : ∀ x,G.degree x≤6) (degree : G.degree v=6)
    (threeZeros : (zeroRows G v).card=3) (fourIsolates : (isolates G v).card=4) : False := by
  classical
  let H := relation G
  let N := near G v
  let I := isolates G v
  let A := active G v
  let E := exterior G v
  let Z := zeroRows G v
  let Q := twice G v
  let T := largeRows G v
  let L := singleRows G v
  let P := E\Z
  change Z.card=3 at threeZeros
  change I.card=4 at fourIsolates
  obtain ⟨fits,_,total,_,_,aSize,eSize,lSize⟩ := measured G v avoid noMatching
  change C5HighDegreeBudget.fits (G.degree v) Z.card I.card Q.card T.card at fits
  change G.edgeCount≤G.degree v+G.edgeCountIn A.toList+G.edgeCountIn E.toList+
    L.card+2*Q.card+I.card*T.card at total
  change A.card=G.degree v-I.card at aSize
  change E.card=16-G.degree v at eSize
  change L.card=16-G.degree v-Z.card-Q.card-T.card at lSize
  rw [degree,fourIsolates] at total aSize
  rw [degree] at fits eSize lSize
  change A.card=2 at aSize
  change E.card=10 at eSize
  rw [threeZeros] at lSize
  have room := fits.2.1
  change Z.card+Q.card+T.card≤16-6 at room
  have available : L.card+Q.card+T.card=7 := by omega
  have eA := G.edgeCountIn_le_pairBudget A.toList
  rw [Finset.length_toList,aSize] at eA
  change G.edgeCountIn A.toList≤1 at eA
  have tBound := C5LargeAttachmentCapacity.count_cap G v avoid 6 maxDegree
  change 3*T.card+I.card≤I.card*6 at tBound
  rw [fourIsolates] at tBound
  have zIn : Z⊆E := zero_subset G v
  have zNear (a : Fin 17) (ha : a∈N) (b : Fin 17) (hb : b∈Z) : ¬H.Adj a b := by
    intro edge
    have empty := (Finset.mem_filter.mp hb).2
    have inRow : a∈row G v b := Finset.mem_filter.mpr
      ⟨Finset.mem_univ _,(Finset.mem_filter.mp ha).2,H.symmetric edge⟩
    exact (Finset.not_nonempty_iff_eq_empty.mpr (Finset.card_eq_zero.mp empty)) ⟨a,inRow⟩
  have sepNZ : Disjoint N Z := Finset.disjoint_left.mpr (fun a ha hZ=>
    (Finset.mem_sdiff.mp (zIn hZ)).2 (Finset.mem_insert_of_mem ha))
  have notGood : ¬UniqueNeighbour H Z := by
    intro good
    have failed := C5ZeroAttachmentReserve.budget_of_matching G v avoid noMatching Z sepNZ zNear good
    change 2*G.degree v+I.card+3*Z.card≤24 at failed
    omega
  simp only [UniqueNeighbour,not_forall] at notGood
  obtain ⟨b,bZ,a,aZ,c,cZ,ba,bc,acNe⟩ := notGood
  have ab : H.Adj a b := H.symmetric ba
  have abNe : a≠b := fun eq=>H.loopless b (eq ▸ ab)
  have bcNe : b≠c := fun eq=>H.loopless c (eq ▸ bc)
  let S : Finset (Fin 17) := {a,b,c}
  have sIn : S⊆Z := by simp [S,Finset.insert_subset_iff,aZ,bZ,cZ]
  have sThree : S.card=3 := by simp [S,abNe,acNe,bcNe]
  have sEq : S=Z := Finset.eq_of_subset_of_card_le sIn (by omega)
  have labelOrder : Z.toList.Perm [a,b,c] := by
    apply (List.perm_ext_iff_of_nodup Z.nodup_toList (by simp [abNe,acNe,bcNe])).mpr
    intro x
    rw [←sEq]
    simp [S]
  have zBill : G.edgeCountIn Z.toList=2+(if G.adj a c then 1 else 0) := by
    rw [G.edgeCountIn_perm labelOrder]
    have ab' : G.adj a b=true := ab
    have bc' : G.adj b c=true := bc
    simp [Graph.edgeCountIn,Graph.degreeIn,List.countP_cons,ab',bc'] <;> omega
  have eZlower : 2≤G.edgeCountIn Z.toList := by omega
  have pApart : Disjoint Z P := Finset.disjoint_sdiff
  have point := C5ExteriorIncidentBudget.incident_le G Z P pApart 6 (fun x _=>maxDegree x)
  rw [threeZeros] at point
  have eSplit := edge_split G Z P pApart
  rw [Finset.union_sdiff_of_subset zIn,edges_positive G v avoid] at eSplit
  change G.edgeCountIn E.toList =
    G.edgeCountIn Z.toList+G.edgeCountIn L.toList+G.cutCount Z.toList P.toList at eSplit
  have lCap := C5ExteriorSingles.single_edge_cap G v avoid
  change G.edgeCountIn L.toList≤L.card at lCap
  have eUpper : G.edgeCountIn E.toList≤16+L.card := by omega
  have eZupper : G.edgeCountIn Z.toList≤3 := by
    split at zBill <;> omega
  let B := insert v N
  have exactLedger := C5ExteriorDegreeLedger.exact_counts G v
  change G.edgeCount=G.degree v+G.edgeCountIn A.toList+G.edgeCountIn E.toList+
    G.cutCount E.toList B.toList at exactLedger
  rw [degree] at exactLedger
  have boundCut := C5LargeAttachmentCapacity.cut_le G v
  have tExact := C5LargeAttachmentCapacity.cap G v avoid 6 maxDegree
  change G.cutCount E.toList B.toList≤L.card+2*Q.card+∑ x∈T,(row G v x).card at boundCut
  change (∑ x∈T,(row G v x).card)+I.card≤I.card*6 at tExact
  rw [fourIsolates] at tExact
  have tFive : T.card=5 := by omega
  have budget (cap : G.edgeCountIn E.toList≤14+L.card) : False := by omega
  have degreeZsum (U : Finset (Fin 17)) :
      (∑ x∈Z,G.degreeIn U.toList x)=
      G.degreeIn U.toList a+G.degreeIn U.toList b+G.degreeIn U.toList c := by
    rw [←sEq]
    have aOut : a∉({b,c}:Finset (Fin 17)) := by simp [abNe,acNe]
    have bOut : b∉({c}:Finset (Fin 17)) := by simp [bcNe]
    change (∑ x∈({a,b,c}:Finset (Fin 17)),G.degreeIn U.toList x)=_
    rw [Finset.sum_insert aOut,Finset.sum_insert bOut,Finset.sum_singleton]
    omega
  have real := real_cut G v avoid
  change G.edgeCountIn E.toList ≤ G.edgeCountIn Z.toList+G.edgeCountIn L.toList+
    (∑ x∈Z,G.degreeIn T.toList x)+Z.card*(E.card-Z.card-T.card) at real
  rw [threeZeros,eSize,tFive,degreeZsum] at real
  by_cases mid : 0<G.degreeIn T.toList b
  · have cap := path_middle_bound G v avoid aZ bZ cZ ab bc (by
      change I.card≤5
      omega) tFive mid
    change G.degreeIn T.toList a+G.degreeIn T.toList b+G.degreeIn T.toList c≤5 at cap
    exact budget (by omega)
  have bZero : G.degreeIn T.toList b=0 := by omega
  by_cases ac : H.Adj a c
  · have cap := C5ZeroEdgeAttachments.adjacent_pair_cap G v avoid aZ cZ ac (by
      change I.card≤5
      omega) (by change 2≤T.card;omega)
    change G.degreeIn T.toList a+G.degreeIn T.toList c≤T.card at cap
    exact budget (by omega)
  have zTwo : G.edgeCountIn Z.toList=2 := by simpa [show G.adj a c≠true from ac] using zBill
  have tIn : T⊆P := large_subset G v
  let R := P\T
  have rTwo : R.card=2 := by
    have split := Finset.card_sdiff_add_card_eq_card tIn
    change R.card+T.card=P.card at split
    have all := Finset.card_sdiff_add_card_eq_card zIn
    change P.card+Z.card=E.card at all
    omega
  have bToP : G.degreeIn P.toList b≤2 := by
    rw [←Finset.union_sdiff_of_subset tIn,degree_card,Finset.filter_union,
      Finset.card_union_of_disjoint
        ((Finset.disjoint_sdiff (s:=T) (t:=P)).mono
          (Finset.filter_subset _ _) (Finset.filter_subset _ _))]
    rw [←degree_card G T b,bZero,Nat.zero_add]
    exact (Finset.card_le_card (Finset.filter_subset _ _)).trans (Nat.le_of_eq rTwo)
  have leafCap (x : Fin 17) (edge : H.Adj x b) (outside : x∉P) : G.degreeIn P.toList x≤5 := by
    have sep : Disjoint ({x}:Finset (Fin 17)) (insert b P) := by
      apply Finset.disjoint_singleton_left.mpr
      intro hx
      rcases Finset.mem_insert.mp hx with eq|inP
      · exact H.loopless b (eq ▸ edge)
      exact outside inP
    have pay := C5ExteriorIncidentBudget.incident_le G {x} (insert b P) sep 6
      (fun u _=>maxDegree u)
    rw [cut_sum,Finset.sum_singleton,Finset.card_singleton,degree_add_vertex G P x b
      (fun h=>(Finset.mem_sdiff.mp h).2 bZ) edge] at pay
    omega
  rw [cut_sum,degreeZsum,zTwo] at eSplit
  have left := leafCap a ab (fun ha=>(Finset.mem_sdiff.mp ha).2 aZ)
  have right := leafCap c (H.symmetric bc) (fun hc=>(Finset.mem_sdiff.mp hc).2 cZ)
  exact budget (by omega)

#print axioms excluded
end Erdos556External.C5DegreeSixThreeZerosFourIsolates
