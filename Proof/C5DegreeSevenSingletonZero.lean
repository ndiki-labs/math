module
public meta import Lean.PrivateName
import all C5IndependentShoreReserve
import all C5EdgeEquality
import all C5LowDegreeExteriorProfiles

/-! The degree-seven anchor cannot have exactly one exterior vertex with
no contact to its neighbourhood. Counting leaves the independent shore
or a shore with one edge. The second case forces a clique on the three
single rows and at least two contacts to the zero row. -/
namespace Erdos556External.C5DegreeSevenSingletonZero

open RamseyC12 C12ShortCircumference C5NeighbourhoodExterior C5NeighbourhoodReserve
open C5NeighbourhoodBudget C5NeighbourhoodEdges C5ArrangeMatching
open scoped BigOperators
set_option autoImplicit false

macro "singletonPentagon%" name:ident : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `C5NeighbourhoodExterior name.getId))
macro "activeNeighbour%" name:ident : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `C5ExteriorSingles name.getId))

theorem excluded (G : Graph 17) (v : Fin 17)
    (avoid : ¬ G.ContainsCycle 5) (dense : 46 ≤ G.edgeCount)
    (noMatching : ∀ U : Finset (Fin 17), U.card=9 → ¬ UniqueNeighbour (relation G) U)
    (maxDegree : ∀ x, G.degree x≤7) (degree : G.degree v=7)
    (oneZero : (zeroRows G v).card=1) : False := by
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
  let M := multiple G v
  let P := E \ Z
  change Z.card=1 at oneZero
  obtain ⟨z, isZ⟩ := Finset.card_eq_one.mp oneZero
  have zZ : z∈Z := by rw [isZ]; simp
  obtain ⟨fits,_,total,iCap,_,aSize,eSize,lSize⟩ := measured G v avoid noMatching
  change C5HighDegreeBudget.fits (G.degree v) Z.card I.card Q.card T.card at fits
  change G.edgeCount≤G.degree v+G.edgeCountIn A.toList+G.edgeCountIn E.toList+
    L.card+2*Q.card+I.card*T.card at total
  change G.edgeCountIn A.toList≤G.degree v-I.card at iCap
  change A.card=G.degree v-I.card at aSize
  change E.card=16-G.degree v at eSize
  change L.card=16-G.degree v-Z.card-Q.card-T.card at lSize
  rw [degree, oneZero] at lSize
  rw [degree] at fits total iCap aSize eSize
  change E.card=9 at eSize
  have shape : E = (Finset.univ.erase v) \ N := by
    ext x
    simp [E, exterior, N, Finset.mem_sdiff, Finset.mem_erase, not_or]
  have outerCap := C5ExteriorSingles.exterior_cap G v avoid
  change G.edgeCountIn E.toList≤(E.card-Z.card)*Z.card+
    L.card+Z.card*(Z.card-1)/2 at outerCap
  rw [eSize, oneZero] at outerCap
  simp only [Nat.reduceSub, Nat.mul_one, Nat.mul_zero, Nat.zero_div, Nat.add_zero] at outerCap
  have tIn : T⊆M := by
    intro x hx
    unfold T largeRows at hx
    rw [←shape] at hx
    obtain ⟨inE,count⟩ := Finset.mem_filter.mp hx
    exact Finset.mem_filter.mpr ⟨inE, by omega⟩
  have mSize := Finset.card_sdiff_add_card_eq_card tIn
  change Q.card+T.card=M.card at mSize
  have matched := C5ExteriorDissociation.exterior_matching_budget G v avoid noMatching
  change 3*M.card+2*L.card≤21 at matched
  have mBound : M.card≤5 := by
    have sum := fits.2.1
    rw [oneZero] at sum
    omega
  have tBound : T.card≤5 := (Finset.card_le_card tIn).trans mBound
  have combined : G.edgeCount+I.card+2*T.card≤38+I.card*T.card := by
    have sum := fits.2.1
    rw [oneZero] at sum
    omega
  have iFive : 5≤I.card := by
    by_contra! small
    by_cases hi : I.card≤2
    · have times := Nat.mul_le_mul_right T.card hi
      omega
    have times := Nat.mul_le_mul_right T.card (by omega : I.card≤4)
    omega
  have iUpper := fits.1
  have nCount : N.card=7 := (C12AnchorCutBudget.whole G v).trans degree
  have iN : I⊆N := Finset.filter_subset _ _
  by_cases allI : I.card=7
  · have equal := Finset.eq_of_subset_of_card_le iN (by omega : N.card≤I.card)
    have quiet (x : Fin 17) (hx : x∈N) (y : Fin 17) (hy : y∈N) : ¬H.Adj x y :=
      fun edge => Bool.false_ne_true (((Finset.mem_filter.mp (equal.symm ▸ hx)).2 y hy).symm.trans edge)
    have few : (zeroRows G v).card≤2 := by
      change Z.card≤2
      omega
    exact C5IndependentShoreReserve.excluded G v avoid noMatching quiet few (by
      change G.degree v+Z.card=8
      omega)
  have iNotSix : I.card≠6 := by
    intro six
    have one : A.card=1 := by omega
    obtain ⟨a,ha⟩ := Finset.card_pos.mp (by omega : 0<A.card)
    obtain ⟨b,hb,edge⟩ := (activeNeighbour% Erdos556External.C5ExteriorSingles.active_neighbour) G v a ha
    have same := Finset.card_le_one.mp (by omega : A.card≤1) a ha b hb
    exact H.loopless b (same ▸ edge)
  have iExact : I.card=5 := by omega
  have aTwo : A.card=2 := by omega
  have aBound := G.edgeCountIn_le_pairBudget A.toList
  rw [Finset.length_toList, aTwo] at aBound
  change G.edgeCountIn A.toList≤1 at aBound
  have outM : M⊆E := Finset.filter_subset _ _
  have outL (x : Fin 17) (hx : x∈L) : x∈E :=
    (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hx).1).1
  have outZ : Z⊆E := (Finset.filter_subset _ _).trans Finset.sdiff_subset
  have pSet : M∪L=P := by
    ext x
    constructor
    · intro h
      rcases Finset.mem_union.mp h with hx|hx
      · exact Finset.mem_sdiff.mpr ⟨outM hx, fun hz=>
          (Finset.mem_sdiff.mp (Finset.mem_filter.mp hz).1).2 hx⟩
      exact Finset.mem_sdiff.mpr ⟨outL x hx,(Finset.mem_sdiff.mp hx).2⟩
    intro h
    obtain ⟨inE,out⟩ := Finset.mem_sdiff.mp h
    by_cases hm : x∈M
    · exact Finset.mem_union_left _ hm
    exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨Finset.mem_sdiff.mpr ⟨inE,hm⟩,out⟩)
  have sepML : Disjoint M L :=
    Finset.disjoint_left.mpr (fun _ hm hl=>(Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hl).1).2 hm)
  have positiveM (x : Fin 17) (hx : x∈M) : (row G v x).Nonempty :=
    Finset.card_pos.mp (by have count := (Finset.mem_filter.mp hx).2; omega)
  have positiveL (x : Fin 17) (hx : x∈L) : (row G v x).Nonempty :=
    Finset.card_pos.mp (by rw [C5ExteriorSingles.single_size G v x hx]; decide)
  have emptyM : G.edgeCountIn M.toList=0 := by
    apply no_edges G M.toList
    intro a ha b hb
    have bM := Finset.mem_toList.mp hb
    exact Bool.eq_false_of_not_eq_true (C5ExteriorSingles.nonlink_of_multiple G v avoid
      (Finset.mem_toList.mp ha) (outM bM) (positiveM b bM))
  have emptyML : G.cutCount M.toList L.toList=0 := by
    apply G.cutCount_zero
    intro a ha b hb
    have bL := Finset.mem_toList.mp hb
    exact Bool.eq_false_of_not_eq_true (C5ExteriorSingles.nonlink_of_multiple G v avoid
      (Finset.mem_toList.mp ha) (outL b bL) (positiveL b bL))
  have eqP := edge_split G M L sepML
  rw [pSet, emptyM, emptyML, Nat.zero_add, Nat.add_zero] at eqP
  have sepZP : Disjoint Z P :=
    Finset.disjoint_left.mpr (fun _ hz hp => (Finset.mem_sdiff.mp hp).2 hz)
  have covers : Z∪P=E := by
    ext x
    by_cases hx : x∈Z
    · simp [hx,outZ hx]
    simp [P,hx]
  have eqE := edge_split G Z P sepZP
  rw [covers, eqP, isZ] at eqE
  simp only [Finset.toList_singleton, Graph.edgeCountIn, List.map_nil, List.sum_nil,
    Graph.cutCount, List.map_cons, List.sum_cons, Nat.add_zero] at eqE
  have emptyDegree : G.degreeIn [] z=0 := rfl
  rw [emptyDegree, Nat.zero_add] at eqE
  change G.edgeCountIn E.toList = G.edgeCountIn L.toList + G.degreeIn P.toList z at eqE
  have lBound := C5ExteriorSingles.single_edge_cap G v avoid
  change G.edgeCountIn L.toList≤L.card at lBound
  have zBound : G.degreeIn P.toList z≤7 := by
    rw [degree_card]
    have main := C12AnchorCutBudget.whole G z
    exact (Finset.card_le_card (Finset.filter_subset_filter _ (Finset.subset_univ P))).trans
      (main.trans_le (maxDegree z))
  rw [eqE, iExact] at total
  have tFive : T.card=5 := by
    have sum := fits.2.1
    rw [oneZero] at sum
    omega
  have mFive : M.card=5 := by omega
  have lThree : L.card=3 := by
    have sum := fits.2.1
    rw [oneZero] at sum
    omega
  have zCount : G.degreeIn P.toList z=7 := by omega
  have triangleL : ∀ a∈L,∀ b∈L,a≠b → H.Adj a b :=
    C5EdgeEquality.complete G L (.inl lThree) (by
      rw [lThree]
      change 3≤G.edgeCountIn L.toList
      omega)
  let attached := L.filter (fun a=>G.adj z a=true)
  have two : 2≤attached.card := by
    rw [degree_card] at zCount
    have same : (M∪L).filter (fun a=>G.adj z a=true)=
        M.filter (fun a=>G.adj z a=true) ∪ attached := Finset.filter_union ..
    rw [←pSet, same, Finset.card_union_of_disjoint
      (sepML.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _))] at zCount
    have cap := Finset.card_le_card (Finset.filter_subset (s:=M) (fun a=>G.adj z a=true))
    change 2≤(L.filter (fun a=>G.adj z a=true)).card
    omega
  obtain ⟨a,ha,b,hb,ab⟩ := Finset.one_lt_card.mp two
  have aL : a∈L := (Finset.mem_filter.mp ha).1
  have bL : b∈L := (Finset.mem_filter.mp hb).1
  obtain ⟨c,hc,cb⟩ := Finset.exists_mem_ne
    (by rw [Finset.card_erase_of_mem aL];omega : 1<(L.erase a).card) b
  have cL := (Finset.mem_erase.mp hc).2
  have ca := (Finset.mem_erase.mp hc).1
  have az : H.Adj z a := (Finset.mem_filter.mp ha).2
  have bz : H.Adj z b := (Finset.mem_filter.mp hb).2
  obtain ⟨i,ai⟩ := positiveL a aL
  obtain ⟨j,bj⟩ := positiveL b bL
  obtain ⟨k,ck⟩ := positiveL c cL
  have ij := C5ExteriorSingles.same_anchor G v avoid (outL a aL) (outL b bL) ai bj (triangleL a aL b bL ab)
  have ik := C5ExteriorSingles.same_anchor G v avoid (outL a aL) (outL c cL) ai ck (triangleL a aL c cL ca.symm)
  have iN : i∈N := Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Finset.mem_filter.mp ai).2.1⟩
  have iApart (x : Fin 17) (hx : x∈E) : i≠x := fun eq =>
    (Finset.mem_sdiff.mp hx).2 (Finset.mem_insert_of_mem (eq ▸ iN))
  have apartZ (x : Fin 17) (hx : x∈L) : x≠z := fun eq =>
    (Finset.mem_sdiff.mp hx).2 (eq.symm ▸ zZ)
  have ib : H.Adj b i := (Finset.mem_filter.mp (ij.symm ▸ bj : i∈row G v b)).2.2
  have ic : H.Adj i c := H.symmetric (Finset.mem_filter.mp (ik.symm ▸ ck : i∈row G v c)).2.2
  exact avoid ((singletonPentagon% Erdos556External.C5NeighbourhoodExterior.cycle)
    G i c a z b ic (triangleL c cL a aL ca) (H.symmetric az) bz ib
    (iApart a (outL a aL)) (iApart z (outZ zZ)) (apartZ c cL) cb ab)

theorem two_zero_rows (G : Graph 17) (v : Fin 17)
    (avoid : ¬ G.ContainsCycle 5) (dense : 46 ≤ G.edgeCount)
    (noMatching : ∀ U : Finset (Fin 17), U.card=9 → ¬ UniqueNeighbour (relation G) U)
    (maxDegree : ∀ x, G.degree x≤7) (degreeLower : 6≤G.degree v) :
    2≤(zeroRows G v).card := by
  by_cases six : G.degree v=6
  · exact C5LowDegreeExteriorProfiles.degree_six_has_two_zero_rows G v avoid dense noMatching six
  have atMost := maxDegree v
  have seven : G.degree v=7 := by omega
  have atLeastOne :=
    C5LowDegreeExteriorProfiles.degree_seven_has_a_zero_row G v avoid dense noMatching seven
  by_contra! few
  exact excluded G v avoid dense noMatching maxDegree seven (by omega)

#print axioms excluded
#print axioms two_zero_rows
end Erdos556External.C5DegreeSevenSingletonZero
