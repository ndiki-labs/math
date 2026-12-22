module
public meta import Lean.PrivateName
import all C5DegreeNine
import all C5ExteriorSingles
import all C5ThreeAttachmentReserve
import all C5DegreeEightNumbers

/-! Christian Hissibini, private. Exclude degree eight by applying the
reflected profiles to the actual neighbour and contact sets. -/
namespace Erdos556External.C5DegreeEight

open RamseyC12 C12ShortCircumference
open C5NeighbourhoodExterior C5NeighbourhoodReserve C5NeighbourhoodBudget C5ArrangeMatching
open scoped BigOperators
set_option autoImplicit false
set_option maxRecDepth 16384

macro "degreeEightActive%" name:ident : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `C5ExteriorSingles name.getId))

private theorem matching_positive {n : Nat} (G : Graph n) (v : Fin n) (avoid : ¬G.ContainsCycle 5)
    (few : (singleRows G v).card≤2) :
    UniqueNeighbour (relation G) (exterior G v\zeroRows G v) := by
  let E := exterior G v
  let M := multiple G v
  let Z := zeroRows G v
  let L := singleRows G v
  let H := relation G
  have mNo (x : Fin n) (hx : x∈M) (y : Fin n) (hy : y∈M) : ¬H.Adj x y := by
    obtain ⟨inE,wide⟩ := Finset.mem_filter.mp hy
    exact C5ExteriorSingles.nonlink_of_multiple G v avoid hx inE (Finset.card_pos.mp (by omega))
  have bridge (x : Fin n) (hx : x∈M) (y : Fin n) (hy : y∈L) : ¬H.Adj x y := by
    have inE : y∈E := (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hy).1).1
    have one := C5ExteriorSingles.single_size G v y hy
    exact C5ExteriorSingles.nonlink_of_multiple G v avoid hx inE (Finset.card_pos.mp (by omega))
  have sets : M∪L=E\Z := by
    ext x
    constructor
    · intro h
      rcases Finset.mem_union.mp h with hx | hx
      · exact Finset.mem_sdiff.mpr ⟨(Finset.mem_filter.mp hx).1,
          fun atZ=>(Finset.mem_sdiff.mp (Finset.mem_filter.mp atZ).1).2 hx⟩
      obtain ⟨inR,outZ⟩ := Finset.mem_sdiff.mp hx
      exact Finset.mem_sdiff.mpr ⟨(Finset.mem_sdiff.mp inR).1,outZ⟩
    intro h
    obtain ⟨inE,outZ⟩ := Finset.mem_sdiff.mp h
    by_cases inM : x∈M
    · exact Finset.mem_union_left _ inM
    exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨Finset.mem_sdiff.mpr ⟨inE,inM⟩,outZ⟩)
  rw [←sets]
  exact C5ZeroAttachmentReserve.union_matching H M L
    (fun x hx y hy z hz xy=>(mNo x hx y hy xy).elim)
    (C5ZeroAttachmentReserve.two_vertices H L few) bridge

theorem excluded (G : Graph 17) (avoid : ¬G.ContainsCycle 5) (dense : 46≤G.edgeCount)
    (noMatching : ∀ U : Finset (Fin 17),U.card=9 → ¬UniqueNeighbour (relation G) U)
    (v : Fin 17) (degree : G.degree v=8) : False := by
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
  let R := lowerRows G v
  let P := E\Z
  obtain ⟨fits,_,total,aCap,eCap,aCount,eCount,lCount⟩ := measured G v avoid noMatching
  change C5HighDegreeBudget.fits (G.degree v) Z.card I.card Q.card T.card at fits
  change G.edgeCount≤G.degree v+G.edgeCountIn A.toList+G.edgeCountIn E.toList+
    L.card+2*Q.card+I.card*T.card at total
  change G.edgeCountIn A.toList≤G.degree v-I.card at aCap
  change G.edgeCountIn E.toList≤(Q.card+T.card)*Z.card+
    (16-G.degree v-Q.card-T.card)*(16-G.degree v-Q.card-T.card-1)/2 at eCap
  change A.card=G.degree v-I.card at aCount
  change E.card=16-G.degree v at eCount
  change L.card=16-G.degree v-Z.card-Q.card-T.card at lCount
  rw [degree] at fits total aCap eCap aCount eCount lCount
  have eEight : E.card=8 := eCount
  have aSide : A⊆N := Finset.sdiff_subset
  have iSide : I⊆N := Finset.filter_subset _ _
  have zSide : Z⊆E := (Finset.filter_subset _ _).trans Finset.sdiff_subset
  have away (x : Fin 17) (hx : x∈E) : v≠x ∧ ¬H.Adj v x := by
    have notIn := (Finset.mem_sdiff.mp hx).2
    exact ⟨fun eq=>notIn (eq ▸ Finset.mem_insert_self _ _),
      fun link=>notIn (Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨Finset.mem_univ _,link⟩))⟩
  have zeroOutside : Disjoint N Z := by
    apply Finset.disjoint_left.mpr
    intro x xNear xZero
    exact (away x (zSide xZero)).2 (Finset.mem_filter.mp xNear).2
  have zeroContact (a : Fin 17) (ha : a∈N) (x : Fin 17) (hx : x∈Z) : ¬H.Adj a x := by
    intro edge
    have none := (Finset.mem_filter.mp hx).2
    have yes : a∈row G v x := Finset.mem_filter.mpr
      ⟨Finset.mem_univ _,(Finset.mem_filter.mp ha).2,H.symmetric edge⟩
    have positive := Finset.card_pos.mpr ⟨a,yes⟩
    omega
  have zeroCap : Z.card≤4 := by
    by_contra! large
    obtain ⟨S,inside,three,good⟩ := C5ThreeAttachmentReserve.recruit G avoid Z (by omega)
    have pay := C5ZeroAttachmentReserve.budget_of_matching G v avoid noMatching S
      (zeroOutside.mono_right inside) (fun x hx y hy=>zeroContact x hx y (inside hy)) good
    rw [three,degree] at pay
    omega
  have reserve := C5ZeroAttachmentReserve.budget G v avoid noMatching Z zeroOutside zeroContact
  change 2*G.degree v+I.card+3*min Z.card 2≤24 at reserve
  rw [degree] at reserve
  have shape : Z.card=0 → 3≤8-Z.card-Q.card-T.card := by
    intro empty
    by_contra! small
    have few : L.card≤2 := by omega
    have eq : P=E := by
      have zEmpty : Z=∅ := Finset.card_eq_zero.mp empty
      unfold P
      rw [zEmpty,Finset.sdiff_empty]
    have goodP : UniqueNeighbour H P := matching_positive G v avoid few
    let S : Finset (Fin 17) := {v}
    have apart : Disjoint S P := by
      apply Finset.disjoint_left.mpr
      intro x hx hp
      have same : x=v := Finset.mem_singleton.mp hx
      exact (away x (eq ▸ hp)).1 same.symm
    have size : (S∪P).card=9 := by rw [Finset.card_union_of_disjoint apart,eq,eEight];simp [S]
    have goodS : UniqueNeighbour H S := C5ZeroAttachmentReserve.two_vertices H S (by simp [S])
    apply noMatching (S∪P) size
    exact C5ZeroAttachmentReserve.union_matching H S P goodS goodP (fun x hx y hy=>by
      have eqX : x=v := Finset.mem_singleton.mp hx
      rw [eqX]
      exact (away y (eq ▸ hy)).2)
  have otherCap := C5ExteriorSingles.exterior_cap G v avoid
  change G.edgeCountIn E.toList≤(E.card-Z.card)*Z.card+L.card+Z.card*(Z.card-1)/2 at otherCap
  rw [eEight,lCount] at otherCap
  have best : G.edgeCountIn E.toList≤C5DegreeEightNumbers.exteriorCap Z.card Q.card T.card :=
    le_min eCap otherCap
  have pay : G.edgeCount≤C5DegreeEightNumbers.ceiling Z.card I.card Q.card T.card := by
    unfold C5DegreeEightNumbers.ceiling
    omega
  have cases := C5DegreeEightNumbers.classify Z.card I.card Q.card T.card fits zeroCap reserve shape
    (dense.trans pay)
  have strict (tight : C5DegreeEightNumbers.ceiling Z.card I.card Q.card T.card≤46)
      (better : G.edgeCountIn A.toList+1≤8-I.card) : False := by
    unfold C5DegreeEightNumbers.ceiling at tight
    omega
  rcases cases with ⟨zZero,iso⟩|⟨zOne,iFive,lSmall⟩|⟨zFour,iZero,tight⟩
  · rcases iso with allI | seven | ⟨six,tight⟩
    · have nSize : N.card=8 := (C12AnchorCutBudget.whole G v).trans degree
      have eq : I=N := Finset.eq_of_subset_of_card_le iSide (by omega)
      have quiet (a : Fin 17) (ha : a∈N) (b : Fin 17) (hb : b∈N) : ¬H.Adj a b :=
        fun e=>Bool.false_ne_true (((Finset.mem_filter.mp (eq.symm ▸ ha)).2 b hb).symm.trans e)
      have many : 3≤L.card := (lCount.symm ▸ shape zZero)
      obtain ⟨x,xL⟩ := Finset.card_pos.mp (by omega : 0<L.card)
      have xE := (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp xL).1).1
      have xOff : x∉N := fun hx=>(away x xE).2 (Finset.mem_filter.mp hx).2
      have count : (insert x N).card=9 := by rw [Finset.card_insert_of_notMem xOff,nSize]
      apply noMatching _ count
      intro a ha b hb c hc ab ac
      rcases Finset.mem_insert.mp ha with atX|atN
      · have inRow (z : Fin 17) (hz : z∈insert x N) (edge : H.Adj a z) : z∈row G v x := by
          rcases Finset.mem_insert.mp hz with rz | rz
          · rw [atX,rz] at edge
            exact (H.loopless x edge).elim
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Finset.mem_filter.mp rz).2,atX ▸ edge⟩
        have one := C5ExteriorSingles.single_size G v x xL
        exact Finset.card_le_one.mp (by omega : (row G v x).card≤1) b (inRow b hb ab) c (inRow c hc ac)
      have only (y : Fin 17) (hy : y∈insert x N) (edge : H.Adj a y) : y=x := by
        rcases Finset.mem_insert.mp hy with same | inN
        · exact same
        exact (quiet a atN y inN edge).elim
      exact (only b hb ab).trans (only c hc ac).symm
    · have aOne : A.card=1 := by omega
      obtain ⟨a,ha⟩ := Finset.card_pos.mp (by omega : 0<A.card)
      obtain ⟨b,hb,edge⟩ := (degreeEightActive% Erdos556External.C5ExteriorSingles.active_neighbour) G v a ha
      have same := Finset.card_le_one.mp (by omega : A.card≤1) a ha b hb
      exact H.loopless b (same ▸ edge)
    have aTwo : A.card=2 := by omega
    have cap := G.edgeCountIn_le_pairBudget A.toList
    rw [Finset.length_toList,aTwo] at cap
    have two : pairBudget 2=1 := by decide +kernel
    rw [two] at cap
    exact strict tight (by omega)
  · have few : L.card≤2 := by omega
    have actualP : P.card=7 := by
      have eq := Finset.card_sdiff_add_card_eq_card zSide
      change P.card+Z.card=E.card at eq
      omega
    have aThree : A.card=3 := by omega
    let used := L.biUnion (row G v)
    have support : used.card≤L.card := by
      have estimate := Finset.card_biUnion_le (s:=L) (t:=row G v)
      have each := Finset.sum_le_sum (s:=L) (fun x hx=>
        (C5ExteriorSingles.single_size G v x hx).le)
      simp at each
      exact estimate.trans each
    obtain ⟨a,ha,free⟩ : ∃ a∈A,a∉used := by
      by_contra! all
      have cap := Finset.card_le_card all
      omega
    have noA (x : Fin 17) (hx : x∈P) : ¬H.Adj a x := by
      have nearA : a∈N := aSide ha
      obtain ⟨outer,notZero⟩ := Finset.mem_sdiff.mp hx
      by_cases inM : x∈M
      · exact C5ExteriorSingles.multi_avoids_active_three G v avoid aThree inM ha
      intro edge
      have small : x∈L := Finset.mem_sdiff.mpr ⟨Finset.mem_sdiff.mpr ⟨outer,inM⟩,notZero⟩
      exact free (Finset.mem_biUnion.mpr ⟨x,small,Finset.mem_filter.mpr
        ⟨Finset.mem_univ _,(Finset.mem_filter.mp nearA).2,H.symmetric edge⟩⟩)
    let S : Finset (Fin 17) := {v,a}
    have va : v≠a := fun eq=>H.loopless a (eq ▸ (Finset.mem_filter.mp (aSide ha)).2)
    have sTwo : S.card=2 := by simp [S,va]
    have disjoint : Disjoint S P := by
      apply Finset.disjoint_left.mpr
      intro x hx hy
      have one : x=v ∨ x=a := by simpa [S] using hx
      have out := (Finset.mem_sdiff.mp hy).1
      rcases one with h|h
      · exact (away v (h ▸ out)).1 rfl
      exact (away a (h ▸ out)).2 (Finset.mem_filter.mp (aSide ha)).2
    have between (x : Fin 17) (hx : x∈S) (y : Fin 17) (hy : y∈P) : ¬H.Adj x y := by
      have one : x=v ∨ x=a := by simpa [S] using hx
      rcases one with rfl|rfl
      · exact (away y (Finset.mem_sdiff.mp hy).1).2
      exact noA y hy
    have nine : (S∪P).card=9 := by rw [Finset.card_union_of_disjoint disjoint,sTwo,actualP]
    exact noMatching _ nine (C5ZeroAttachmentReserve.union_matching H S P
      (C5ZeroAttachmentReserve.two_vertices H S (by omega)) (matching_positive G v avoid few) between)
  have aEight : A.card=8 := by omega
  have p4 := C5NeighbourhoodDegree.no_three G v A (fun x hx=>(Finset.mem_filter.mp (aSide hx)).2) avoid
  have equality := C5NeighbourhoodEdges.at_most_vertices_and_equality G A p4
  have less : G.edgeCountIn A.toList<8 := by
    by_contra! enough
    have eq : G.edgeCountIn A.toList=A.card := by have bound := equality.1;omega
    have mod := equality.2 eq
    omega
  exact strict tight (by omega)

theorem degree_cap (G : Graph 17) (avoid : ¬G.ContainsCycle 5) (dense : 46≤G.edgeCount)
    (noMatching : ∀ U : Finset (Fin 17),U.card=9 → ¬UniqueNeighbour (relation G) U) :
    ∀ v,G.degree v≤7 := by
  intro v
  by_contra! high
  have upper := C5DegreeNine.degree_cap G avoid dense noMatching v
  exact excluded G avoid dense noMatching v (by omega)

set_option pp.fullNames true in
#check @degree_cap
#print axioms degree_cap

end Erdos556External.C5DegreeEight
