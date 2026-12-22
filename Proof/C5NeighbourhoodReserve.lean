module
import all C5NeighbourhoodExterior
import all C12AnchorCutBudget

/-! Christian Hissibini, private. Reserve nine vertices of colour
degree at most one in the induced graph. The reserve constraints
limit isolates and the exterior rows with at least three attachments. -/
namespace Erdos556External.C5NeighbourhoodReserve

open RamseyC12 C12ShortCircumference C12RimSplice
open C5NeighbourhoodDissociation C5ArrangeMatching C5NeighbourhoodExterior
set_option autoImplicit false

def near {n : Nat} (G : Graph n) (v : Fin n) : Finset (Fin n) :=
  Finset.univ.filter (fun x=>G.adj v x=true)

def isolates {n : Nat} (G : Graph n) (v : Fin n) : Finset (Fin n) :=
  (near G v).filter (fun x=>∀ y∈near G v,G.adj x y=false)

def active {n : Nat} (G : Graph n) (v : Fin n) : Finset (Fin n) :=
  near G v \ isolates G v

def largeRows {n : Nat} (G : Graph n) (v : Fin n) : Finset (Fin n) :=
  ((Finset.univ.erase v) \ near G v).filter (fun x=>3≤(row G v x).card)

private theorem extend {n : Nat} (H : RamseyC9.Graph n) (W T : Finset (Fin n))
    (safe : UniqueNeighbour H W)
    (stays : ∀ x∈T,∀ y∈W∪T,¬H.Adj x y) : UniqueNeighbour H (W∪T) := by
  intro x hx y hy z hz xy xz
  rcases Finset.mem_union.mp hx with xW | xT
  · rcases Finset.mem_union.mp hy with yW | yT
    · rcases Finset.mem_union.mp hz with zW | zT
      · exact safe x xW y yW z zW xy xz
      exact (stays z zT x hx (H.symmetric xz)).elim
    exact (stays y yT x hx (H.symmetric xy)).elim
  exact (stays x xT y hy xy).elim

theorem limits {n : Nat} (G : Graph n) (v : Fin n) (avoid : ¬G.ContainsCycle 5)
    (noMatching : ∀ U : Finset (Fin n),U.card=9 → ¬UniqueNeighbour (relation G) U) :
    let d := G.degree v
    let z := (isolates G v).card
    let h := (largeRows G v).card
    2*d+z≤24 ∧ 2*(d-z)+3*h≤24 ∧ (h=0 ∨ 3≤z) := by
  classical
  intro d z h
  let N := near G v
  let I := isolates G v
  let A := active G v
  let B := largeRows G v
  have decomp : A.card+I.card=d := by
    have part := Finset.card_sdiff_add_card_eq_card (Finset.filter_subset
      (fun x=>∀ y∈N,G.adj x y=false) N)
    have exactCount : N.card=d := C12AnchorCutBudget.whole G v
    rw [exactCount] at part
    exact part
  have inActive : A⊆N := Finset.sdiff_subset
  have adjCentre (x : Fin n) (hx : x∈N) : (relation G).Adj v x :=
    (Finset.mem_filter.mp hx).2
  have p4 := C5NeighbourhoodDegree.no_three G v A (fun x hx=>adjCentre x (inActive hx)) avoid
  obtain ⟨W,inA,safe,count⟩ := select (relation G) A p4
  have bound (T : Finset (Fin n)) (good : UniqueNeighbour (relation G) T) : T.card≤8 := by
    by_contra! too
    obtain ⟨Y,within,exactly⟩ := Finset.exists_subset_card_eq (by omega : 9≤T.card)
    exact noMatching Y exactly (fun x hx y hy z hz=>good x (within hx) y (within hy) z (within hz))
  have iApart : Disjoint W I := Finset.disjoint_left.mpr
    (fun x hx hi=>(Finset.mem_sdiff.mp (inA hx)).2 hi)
  have lonely (x : Fin n) (hx : x∈I) : ∀ y∈W∪I,¬(relation G).Adj x y := by
    intro y hy edge
    have yNear : y∈N := Finset.union_subset (inA.trans inActive) (Finset.filter_subset _ _) hy
    have no := (Finset.mem_filter.mp hx).2 y yNear
    exact Bool.false_ne_true (no.symm.trans edge)
  have iPay := bound _ (extend (relation G) W I safe lonely)
  rw [Finset.card_union_of_disjoint iApart] at iPay
  have exterior (x : Fin n) (hx : x∈B) :
      v≠x ∧ ¬(relation G).Adj v x ∧ 3≤(row G v x).card := by
    obtain ⟨outside,many⟩ := Finset.mem_filter.mp hx
    obtain ⟨notCentre,far⟩ := Finset.mem_sdiff.mp outside
    refine ⟨(Finset.mem_erase.mp notCentre).1.symm,?_,many⟩
    exact fun adjacent=>far (Finset.mem_filter.mpr ⟨Finset.mem_univ _,adjacent⟩)
  have isolatedRow (x : Fin n) (hx : x∈B) : row G v x⊆I := by
    intro a ha
    refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Finset.mem_filter.mp ha).2.1⟩,?_⟩
    intro y hy
    have no := isolate_neighbours G v avoid (exterior x hx).2.1 (exterior x hx).1 (exterior x hx).2.2 ha
      y (adjCentre y hy)
    exact Bool.eq_false_of_not_eq_true no
  have bApart : Disjoint W B := Finset.disjoint_left.mpr
    (fun x hx hb=>(exterior x hb).2.1 (adjCentre x (inActive (inA hx))))
  have bClean (x : Fin n) (hx : x∈B) : ∀ y∈W∪B,¬(relation G).Adj x y := by
    intro y hy edge
    obtain ⟨notX,outX,many⟩ := exterior x hx
    rcases Finset.mem_union.mp hy with fromW | fromB
    · have yA := inA fromW
      have toY := adjCentre y (inActive yA)
      exact (Finset.mem_sdiff.mp yA).2
        (isolatedRow x hx (Finset.mem_filter.mpr ⟨Finset.mem_univ _,toY,edge⟩))
    obtain ⟨notY,outY,yMany⟩ := exterior y fromB
    exact no_edge G v avoid outX outY notX notY (by omega)
      (Finset.card_pos.mp (by omega)) edge
  have bPay := bound _ (extend (relation G) W B safe bClean)
  rw [Finset.card_union_of_disjoint bApart] at bPay
  change 2*d+I.card≤24 ∧ 2*(d-I.card)+3*B.card≤24 ∧ (B.card=0 ∨ 3≤I.card)
  refine ⟨by omega,by omega,?_⟩
  by_cases empty : B.card=0
  · exact Or.inl empty
  obtain ⟨x,inB⟩ := Finset.card_pos.mp (by omega : 0<B.card)
  exact Or.inr ((exterior x inB).2.2.trans (Finset.card_le_card (isolatedRow x inB)))

set_option pp.fullNames true in
#check @limits
#print axioms limits

end Erdos556External.C5NeighbourhoodReserve
