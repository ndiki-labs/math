module
public meta import Lean.PrivateName
import all C5NeighbourhoodBudget
import all C5ZeroAttachmentReserve
import all C5DegreeNineNumbers
import all C5EdgeEquality

/-! Christian Hissibini, private. The four surviving degree-nine
profiles force the forbidden induced reserve or an actual pentagon. -/
namespace Erdos556External.C5DegreeNine

open RamseyC12 C12RimSplice C12ShortCircumference
open C5NeighbourhoodExterior C5NeighbourhoodReserve C5NeighbourhoodBudget C5ArrangeMatching
open scoped BigOperators
set_option autoImplicit false
set_option maxRecDepth 16384

macro "degreeNinePentagon%" name:ident : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `C5NeighbourhoodExterior name.getId))

theorem excluded (G : Graph 17) (avoid : ¬G.ContainsCycle 5) (dense : 46≤G.edgeCount)
    (noMatching : ∀ U : Finset (Fin 17),U.card=9 → ¬UniqueNeighbour (relation G) U)
    (v : Fin 17) (degree : G.degree v=9) : False := by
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
  obtain ⟨fits,edgeCap,total,aCap,eCap,aCount,eCount,lCount⟩ := measured G v avoid noMatching
  change C5HighDegreeBudget.fits (G.degree v) Z.card I.card Q.card T.card at fits
  change G.edgeCount≤C5HighDegreeBudget.cap (G.degree v) Z.card I.card Q.card T.card at edgeCap
  rw [degree] at fits edgeCap
  change G.edgeCount≤G.degree v+G.edgeCountIn A.toList+G.edgeCountIn E.toList+
    L.card+2*Q.card+I.card*T.card at total
  rw [degree] at total
  change G.edgeCountIn A.toList≤G.degree v-I.card at aCap
  rw [degree] at aCap
  change G.edgeCountIn E.toList≤(Q.card+T.card)*Z.card+
    (16-G.degree v-Q.card-T.card)*(16-G.degree v-Q.card-T.card-1)/2 at eCap
  rw [degree] at eCap
  change A.card=G.degree v-I.card at aCount
  change E.card=16-G.degree v at eCount
  change L.card=16-G.degree v-Z.card-Q.card-T.card at lCount
  rw [degree] at aCount eCount lCount
  have eSeven : E.card=7 := eCount
  have aSide : A⊆N := Finset.sdiff_subset
  have outsideCentre (x : Fin 17) (hx : x∈E) : v≠x ∧ ¬H.Adj v x := by
    have notIn := (Finset.mem_sdiff.mp hx).2
    exact ⟨fun eq=>notIn (eq ▸ Finset.mem_insert_self _ _),
      fun link=>notIn (Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨Finset.mem_univ _,link⟩))⟩
  have zeroOutside : Disjoint N Z := by
    apply Finset.disjoint_left.mpr
    intro x xNear xZero
    have xE := (Finset.mem_sdiff.mp (Finset.mem_filter.mp xZero).1).1
    exact (outsideCentre x xE).2 (Finset.mem_filter.mp xNear).2
  have zeroContact (a : Fin 17) (ha : a∈N) (x : Fin 17) (hx : x∈Z) : ¬H.Adj a x := by
    intro edge
    have none := (Finset.mem_filter.mp hx).2
    have yes : a∈row G v x := Finset.mem_filter.mpr
      ⟨Finset.mem_univ _,(Finset.mem_filter.mp ha).2,H.symmetric edge⟩
    have positive := Finset.card_pos.mpr ⟨a,yes⟩
    omega
  have reserve := C5ZeroAttachmentReserve.budget G v avoid noMatching Z zeroOutside zeroContact
  rw [degree] at reserve
  obtain ⟨zero,profiles⟩ := C5DegreeNineNumbers.classify Z.card I.card Q.card T.card fits reserve (dense.trans edgeCap)
  have allPositive (x : Fin 17) (hx : x∈E) : (row G v x).Nonempty := by
    by_contra! none
    have size := Finset.card_eq_zero.mpr none
    have low : x∉M := fun hit=>by have bound := (Finset.mem_filter.mp hit).2;omega
    have impossible : x∈Z := Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨hx,low⟩,size⟩
    have vanish : Z=∅ := Finset.card_eq_zero.mp zero
    rw [vanish] at impossible
    exact (Finset.notMem_empty x impossible).elim
  have tSpec (x : Fin 17) : x∈T ↔ x∈E ∧ 3≤(row G v x).card := by
    have shape : E=(Finset.univ.erase v)\N := by ext z; simp [E,exterior,N,not_or]
    unfold T largeRows
    rw [←shape]
    exact Finset.mem_filter
  have tNoA (x : Fin 17) (hx : x∈T) (a : Fin 17) (ha : a∈A) : ¬H.Adj a x := by
    intro edge
    obtain ⟨xE,many⟩ := (tSpec x).mp hx
    obtain ⟨notCentre,far⟩ := outsideCentre x xE
    have aNear := (Finset.mem_filter.mp (aSide ha)).2
    have hits : a∈row G v x := Finset.mem_filter.mpr ⟨Finset.mem_univ _,aNear,H.symmetric edge⟩
    have none := isolate_neighbours G v avoid far notCentre many hits
    have isolate : a∈I := Finset.mem_filter.mpr ⟨aSide ha,
      fun b hb=>Bool.eq_false_of_not_eq_true (none b (Finset.mem_filter.mp hb).2)⟩
    exact (Finset.mem_sdiff.mp ha).2 isolate
  have smallOutside (x : Fin 17) (hx : x∈Q∪L) : (row G v x).card≤2 := by
    rcases Finset.mem_union.mp hx with inQ|inL
    · obtain ⟨inM,notT⟩ := Finset.mem_sdiff.mp inQ
      by_contra! more
      exact notT ((tSpec x).mpr ⟨(Finset.mem_filter.mp inM).1,by omega⟩)
    obtain ⟨inR,_⟩ := Finset.mem_sdiff.mp inL
    obtain ⟨inE,notM⟩ := Finset.mem_sdiff.mp inR
    by_contra! more
    exact notM (Finset.mem_filter.mpr ⟨inE,by omega⟩)
  have exteriorPartition (x : Fin 17) (hx : x∈E) : x∈T ∨ x∈Q∪L := by
    by_cases isT : x∈T
    · exact .inl isT
    right
    by_cases isM : x∈M
    · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨isM,isT⟩)
    refine Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨Finset.mem_sdiff.mpr ⟨hx,isM⟩,?_⟩)
    intro inZ
    have none := (Finset.mem_filter.mp inZ).2
    have pos := Finset.card_pos.mpr (allPositive x hx)
    omega
  have independentExterior (lSmall : L.card≤1) : ∀ x∈E,∀ y∈E,¬H.Adj x y := by
    intro x hx y hy edge
    by_cases atX : x∈M
    · exact no_edge G v avoid (outsideCentre x hx).2 (outsideCentre y hy).2
        (outsideCentre x hx).1 (outsideCentre y hy).1 (Finset.mem_filter.mp atX).2 (allPositive y hy) edge
    by_cases atY : y∈M
    · exact no_edge G v avoid (outsideCentre y hy).2 (outsideCentre x hx).2
        (outsideCentre y hy).1 (outsideCentre x hx).1 (Finset.mem_filter.mp atY).2 (allPositive x hx)
        (H.symmetric edge)
    have inL (z : Fin 17) (hz : z∈E) (hzM : z∉M) : z∈L := by
      have inR : z∈R := Finset.mem_sdiff.mpr ⟨hz,hzM⟩
      refine Finset.mem_sdiff.mpr ⟨inR,?_⟩
      change z∉Z
      rw [Finset.card_eq_zero.mp zero]
      exact Finset.notMem_empty _
    have eq := Finset.card_le_one.mp lSmall x (inL x hx atX) y (inL y hy atY)
    exact H.loopless y (eq ▸ edge)
  have contradiction (a : Fin 17) (ha : a∈A) (lSmall : L.card≤1)
      (noAttach : ∀ x∈E,¬H.Adj a x) : False := by
    let U : Finset (Fin 17) := {v,a}
    have av : a≠v := (fun eq=>H.loopless v (eq ▸ (Finset.mem_filter.mp (aSide ha)).2))
    have count : U.card=2 := by simp [U,av,Ne.symm av]
    have goodU : UniqueNeighbour H U := C5ZeroAttachmentReserve.two_vertices H U (by omega)
    have goodE : UniqueNeighbour H E := fun x hx y hy z hz xy=>(independentExterior lSmall x hx y hy xy).elim
    have cross (x : Fin 17) (hx : x∈U) (y : Fin 17) (hy : y∈E) : ¬H.Adj x y := by
      have one : x=v ∨ x=a := by simpa [U] using hx
      rcases one with rfl|rfl
      · exact (outsideCentre y hy).2
      exact noAttach y hy
    have noMeet : Disjoint U E := by
      apply Finset.disjoint_left.mpr
      intro x hx hy
      have one : x=v ∨ x=a := by simpa [U] using hx
      rcases one with h|h
      · exact (outsideCentre v (h ▸ hy)).1 rfl
      exact (outsideCentre a (h ▸ hy)).2 (Finset.mem_filter.mp (aSide ha)).2
    have nine : (U∪E).card=9 := by rw [Finset.card_union_of_disjoint noMeet,count,eSeven]
    exact noMatching (U∪E) nine (C5ZeroAttachmentReserve.union_matching H U E goodU goodE cross)
  have ifOne (aThree : A.card=3) (atMostOne : Q.card+L.card≤1) : False := by
    have lSmall : L.card≤1 := by omega
    let P := Q∪L
    have pSmall : P.card≤1 := (Finset.card_union_le Q L).trans atMostOne
    by_cases nonempty : P.Nonempty
    · obtain ⟨x,hx⟩ := nonempty
      have existsA : ∃ a∈A,a∉row G v x := by
        by_contra! covered
        have bound := Finset.card_le_card covered
        have rowCap := smallOutside x hx
        omega
      obtain ⟨a,ha,free⟩ := existsA
      apply contradiction a ha lSmall
      intro y hy edge
      rcases exteriorPartition y hy with hyT|hyP
      · exact tNoA y hyT a ha edge
      have eq := Finset.card_le_one.mp pSmall y hyP x hx
      subst y
      exact free (Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Finset.mem_filter.mp (aSide ha)).2,H.symmetric edge⟩)
    obtain ⟨a,ha⟩ := Finset.card_pos.mp (by omega : 0<A.card)
    apply contradiction a ha lSmall
    intro y hy edge
    rcases exteriorPartition y hy with hyT|hyP
    · exact tNoA y hyT a ha edge
    exact nonempty ⟨y,hyP⟩
  rcases profiles with ⟨iso,twos,threes⟩|⟨iso,twos,threes⟩|⟨iso,twos,threes⟩|⟨iso,twos,threes⟩
  · exact ifOne (by omega) (by omega)
  · exact ifOne (by omega) (by omega)
  · have aThree : A.card=3 := by omega
    have lZero : L.card=0 := by omega
    rw [twos,threes,zero] at eCap
    have extZero : G.edgeCountIn E.toList=0 := by omega
    have tri : ∀ a∈A,∀ b∈A,a≠b → H.Adj a b := by
      apply C5EdgeEquality.complete G A (.inl aThree)
      have cap : pairBudget A.card=3 := by rw [aThree];decide +kernel
      rw [cap]
      rw [iso,twos,threes,lZero,extZero] at total
      omega
    obtain ⟨a,ha⟩ := Finset.card_pos.mp (by omega : 0<A.card)
    apply contradiction a ha (by omega)
    intro x xE edge
    rcases exteriorPartition x xE with xT|xMaybe
    · exact tNoA x xT a ha edge
    have xQ : x∈Q := by simpa [Finset.card_eq_zero.mp lZero] using xMaybe
    let S := row G v x
    have exactly : S.card=2 := by
      have low := smallOutside x (Finset.mem_union_left L xQ)
      have high := (Finset.mem_filter.mp (Finset.mem_sdiff.mp xQ).1).2
      change 2≤S.card at high
      change S.card≤2 at low
      omega
    have aContact : a∈S := Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Finset.mem_filter.mp (aSide ha)).2,H.symmetric edge⟩
    have outsideRow : ∃ b∈A,b∉S := by
      by_contra! all
      have impossible := Finset.card_le_card all
      omega
    obtain ⟨b,hb,bFree⟩ := outsideRow
    have ab : a≠b := fun eq=>bFree (eq ▸ aContact)
    obtain ⟨c,hc,ca⟩ := Finset.exists_mem_ne (by omega : 1<S.card) a
    have cb : c≠b := fun eq=>bFree (eq ▸ hc)
    have vc : H.Adj v c := (Finset.mem_filter.mp hc).2.1
    have xc : H.Adj x c := (Finset.mem_filter.mp hc).2.2
    have va : H.Adj v a := (Finset.mem_filter.mp (aSide ha)).2
    have vb : H.Adj v b := (Finset.mem_filter.mp (aSide hb)).2
    obtain ⟨vx,vxN⟩ := outsideCentre x xE
    have vA : v≠a := fun eq=>H.loopless a (eq ▸ va)
    have cX : c≠x := fun eq=>vxN (eq ▸ vc)
    have xB : x≠b := fun eq=>vxN (eq.symm ▸ vb)
    exact avoid ((degreeNinePentagon% Erdos556External.C5NeighbourhoodExterior.cycle)
      G v c x a b vc (H.symmetric xc) (H.symmetric edge) (tri a ha b hb ab) (H.symmetric vb)
      vx vA ca cb xB)
  have lSeven : L.card=7 := by omega
  have extHigh : 21≤G.edgeCountIn E.toList := by
    rw [iso,twos,threes,lSeven] at total
    omega
  exact avoid (C5EdgeEquality.seven_pentagon G E eSeven extHigh)

theorem degree_cap (G : Graph 17) (avoid : ¬G.ContainsCycle 5) (dense : 46≤G.edgeCount)
    (noMatching : ∀ U : Finset (Fin 17),U.card=9 → ¬UniqueNeighbour (relation G) U) :
    ∀ v,G.degree v≤8 := by
  intro v
  by_contra! high
  have upper := excludes_high_degree G avoid dense noMatching v
  exact excluded G avoid dense noMatching v (by omega)

set_option pp.fullNames true in
#check @degree_cap
#print axioms excluded
#print axioms degree_cap

end Erdos556External.C5DegreeNine
