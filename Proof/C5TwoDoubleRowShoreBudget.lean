module
public meta import Lean.PrivateName
import all C5DoubleRowShoreBudget

/-! With at most one isolated shore vertex, every double row attaches
to a complete two-vertex component of the shore. At degree maximum
six, five double rows require at least two distinct such components. -/
namespace Erdos556External.C5TwoDoubleRowShoreBudget
open RamseyC12 C12ShortCircumference C5NeighbourhoodExterior C5NeighbourhoodReserve
open C5NeighbourhoodBudget C5NeighbourhoodEdges
set_option autoImplicit false

macro "twoDoublePrivate%" name:ident : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `C5NeighbourhoodBudget name.getId))
macro "twoDoubleActive%" name:ident : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `C5ExteriorSingles name.getId))

theorem cap (G : Graph 17) (v : Fin 17) (avoid : ¬ G.ContainsCycle 5)
    (maxDegree : ∀ x,G.degree x≤6) (degree : G.degree v=6)
    (fewIsolated : (isolates G v).card≤1) (manyDoubles : 5≤(twice G v).card) :
    G.edgeCountIn (near G v).toList≤3 := by
  classical
  let H := relation G
  let N := near G v
  let A := active G v
  let I := isolates G v
  let E := exterior G v
  let Q := twice G v
  let M := multiple G v
  let T := largeRows G v
  change I.card≤1 at fewIsolated
  change 5≤Q.card at manyDoubles
  have shape : E=(Finset.univ.erase v)\N := by
    ext x
    simp [E,exterior,N,Finset.mem_erase,Finset.mem_sdiff,not_or]
  have xE (x : Fin 17) (hx : x∈Q) : x∈E :=
    (Finset.mem_filter.mp (Finset.mem_sdiff.mp hx).1).1
  have many (x : Fin 17) (hx : x∈Q) : 2≤(row G v x).card :=
    (Finset.mem_filter.mp (Finset.mem_sdiff.mp hx).1).2
  have rTwo (x : Fin 17) (hx : x∈Q) : (row G v x).card=2 := by
    have small := (Finset.mem_sdiff.mp hx).2
    by_contra! notTwo
    apply small
    change x∈T
    unfold T largeRows
    rw [←shape]
    exact Finset.mem_filter.mpr ⟨xE x hx,by have bound:=many x hx;omega⟩
  have rN (x : Fin 17) : row G v x⊆N := fun a ha=>
    Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Finset.mem_filter.mp ha).2.1⟩
  have pairs (x : Fin 17) (hx : x∈Q) :
      ∃ a b : Fin 17, H.Adj a b ∧ row G v x={a,b} := by
    obtain ⟨a,ha,notI⟩ : ∃ a∈row G v x,a∉I := by
      by_contra! h
      have cap := Finset.card_le_card h
      have count := rTwo x hx
      omega
    have aA : a∈A := Finset.mem_sdiff.mpr ⟨rN x ha,notI⟩
    obtain ⟨b,hb,edge⟩ := (twoDoubleActive% Erdos556External.C5ExteriorSingles.active_neighbour)
      G v a aA
    have bN := (Finset.mem_sdiff.mp (show b∈N\I from hb)).1
    have bR := C5ExteriorSingles.row_closed G v avoid (xE x hx) (many x hx) ha bN edge
    have neq : a≠b := fun eq=>H.loopless b (eq ▸ edge)
    have sub : ({a,b}:Finset (Fin 17))⊆row G v x := by simp [Finset.insert_subset_iff,ha,bR]
    exact ⟨a,b,edge,(Finset.eq_of_subset_of_card_le sub (by rw [rTwo x hx];simp [neq])).symm⟩
  obtain ⟨x,hx⟩ := Finset.card_pos.mp (by omega : 0<Q.card)
  let R := row G v x
  obtain ⟨a,b,ab,rPair⟩ := pairs x hx
  change R={a,b} at rPair
  have aR : a∈R := by rw [rPair];simp
  have bR : b∈R := by rw [rPair];simp
  have aN := rN x aR
  have bN := rN x bR
  have ya (y : Fin 17) (hy : y∈Q) (yEq : row G v y=R) : H.Adj a y :=
    H.symmetric (Finset.mem_filter.mp (yEq.symm ▸ aR)).2.2
  obtain ⟨y,hy,differ⟩ : ∃ y∈Q,row G v y≠R := by
    by_contra! all
    let C : Finset (Fin 17) := {v,b}
    have vb : v≠b := fun eq=>H.loopless b (eq ▸ (Finset.mem_filter.mp bN).2)
    have cTwo : C.card=2 := by simp [C,vb]
    have sep : Disjoint C Q := by
      apply Finset.disjoint_left.mpr
      intro y hc hQ
      have outside := (Finset.mem_sdiff.mp (show y∈E from xE y hQ)).2
      rcases (show y=v ∨ y=b from by simpa [C] using hc) with rfl|rfl
      · exact outside (Finset.mem_insert_self _ _)
      exact outside (Finset.mem_insert_of_mem bN)
    have sub : C∪Q⊆near G a := by
      intro y hy
      apply Finset.mem_filter.mpr
      refine ⟨Finset.mem_univ _,?_⟩
      rcases Finset.mem_union.mp hy with inC|inQ
      · rcases (show y=v ∨ y=b from by simpa [C] using inC) with rfl|rfl
        · exact H.symmetric (Finset.mem_filter.mp aN).2
        exact ab
      exact ya y inQ (all y inQ)
    have count := Finset.card_le_card sub
    have aCount : (near G a).card=G.degree a := C12AnchorCutBudget.whole G a
    rw [Finset.card_union_of_disjoint sep,cTwo,aCount] at count
    have bound := maxDegree a
    omega
  let S := row G v y
  have sepRS : Disjoint R S := by
    apply Finset.disjoint_left.mpr
    intro p hp inS
    have h : p=a ∨ p=b := by simpa [rPair] using hp
    have both : a∈S ∧ b∈S := by
      rcases h with rfl|rfl
      · exact ⟨inS,C5ExteriorSingles.row_closed G v avoid (xE y hy) (many y hy) inS bN ab⟩
      exact ⟨C5ExteriorSingles.row_closed G v avoid (xE y hy) (many y hy) inS aN (H.symmetric ab),inS⟩
    have sub : R⊆S := by rw [rPair];simp [Finset.insert_subset_iff,both.1,both.2]
    exact differ (Finset.eq_of_subset_of_card_le sub (by
      change (row G v y).card≤(row G v x).card
      rw [rTwo y hy,rTwo x hx])).symm
  have unionN : R∪S⊆N := Finset.union_subset (rN x) (rN y)
  let U := N\(R∪S)
  obtain ⟨cover,apart,count⟩ :=
    (twoDoublePrivate% Erdos556External.C5NeighbourhoodBudget.partition) N (R∪S) unionN
  change (R∪S)∪U=N at cover
  change Disjoint (R∪S) U at apart
  change (R∪S).card+U.card=N.card at count
  have nCount : N.card=G.degree v := C12AnchorCutBudget.whole G v
  rw [Finset.card_union_of_disjoint sepRS,rTwo x hx,rTwo y hy,nCount,degree] at count
  have uTwo : U.card=2 := by omega
  have acrossRow (p : Fin 17) (hp : p∈Q) (D : Finset (Fin 17))
      (dIn : D⊆N) (disjoint : Disjoint (row G v p) D) :
      G.cutCount (row G v p).toList D.toList=0 := by
    apply G.cutCount_zero
    intro z hz w hw
    exact Bool.eq_false_of_not_eq_true (fun edge=>
      Finset.disjoint_left.mp disjoint
        (C5ExteriorSingles.row_closed G v avoid (xE p hp) (many p hp)
          (Finset.mem_toList.mp hz) (dIn (Finset.mem_toList.mp hw)) edge)
        (Finset.mem_toList.mp hw))
  have crossRS := acrossRow x hx S (rN y) sepRS
  have crossRU := acrossRow x hx U Finset.sdiff_subset (apart.mono_left Finset.subset_union_left)
  have crossSU := acrossRow y hy U Finset.sdiff_subset (apart.mono_left Finset.subset_union_right)
  have crossU := (twoDoublePrivate% Erdos556External.C5NeighbourhoodBudget.across) G (R∪S) U
  have noU : G.cutCount (R∪S).toList U.toList=0 := by
    rw [crossU,Finset.sum_union sepRS,
      ←(twoDoublePrivate% Erdos556External.C5NeighbourhoodBudget.across),
      ←(twoDoublePrivate% Erdos556External.C5NeighbourhoodBudget.across),crossRU,crossSU]
  have rCap := G.edgeCountIn_le_pairBudget R.toList
  have sCap := G.edgeCountIn_le_pairBudget S.toList
  have uCap := G.edgeCountIn_le_pairBudget U.toList
  rw [Finset.length_toList, rTwo x hx] at rCap
  rw [Finset.length_toList, rTwo y hy] at sCap
  rw [Finset.length_toList, uTwo] at uCap
  change G.edgeCountIn R.toList≤1 at rCap
  change G.edgeCountIn S.toList≤1 at sCap
  change G.edgeCountIn U.toList≤1 at uCap
  have rsEdges := edge_split G R S sepRS
  have all := edge_split G (R∪S) U apart
  rw [cover,noU,rsEdges] at all
  change G.cutCount R.toList S.toList=0 at crossRS
  change G.edgeCountIn N.toList≤3
  omega

#print axioms cap
end Erdos556External.C5TwoDoubleRowShoreBudget
