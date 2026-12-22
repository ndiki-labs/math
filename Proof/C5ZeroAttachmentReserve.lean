module
import all C5NeighbourhoodReserve

/-! Christian Hissibini, private. Two vertices with no attachment to
the actual neighbourhood may augment its matching reserve. -/
namespace Erdos556External.C5ZeroAttachmentReserve

open RamseyC12 C12ShortCircumference C5NeighbourhoodDissociation
open C5ArrangeMatching C5NeighbourhoodReserve
set_option autoImplicit false

theorem union_matching {n : Nat} (H : RamseyC9.Graph n) (A B : Finset (Fin n))
    (insideA : UniqueNeighbour H A) (insideB : UniqueNeighbour H B)
    (apart : ∀ x∈A,∀ y∈B,¬H.Adj x y) : UniqueNeighbour H (A∪B) := by
  intro x hx y hy z hz xy xz
  rcases Finset.mem_union.mp hx with xA | xB
  · rcases Finset.mem_union.mp hy with yA | yB
    · rcases Finset.mem_union.mp hz with zA | zB
      · exact insideA x xA y yA z zA xy xz
      exact (apart x xA z zB xz).elim
    exact (apart x xA y yB xy).elim
  rcases Finset.mem_union.mp hy with yA | yB
  · exact (apart y yA x xB (H.symmetric xy)).elim
  rcases Finset.mem_union.mp hz with zA | zB
  · exact (apart z zA x xB (H.symmetric xz)).elim
  exact insideB x xB y yB z zB xy xz

theorem two_vertices {n : Nat} (H : RamseyC9.Graph n) (A : Finset (Fin n)) (size : A.card≤2) :
    UniqueNeighbour H A := by
  intro x hx y hy z hz xy xz
  by_contra neq
  have first : x≠y := fun eq=>H.loopless y (eq ▸ xy)
  have second : x≠z := fun eq=>H.loopless z (eq ▸ xz)
  have subset : ({x,y,z} : Finset (Fin n))⊆A := by simp [Finset.insert_subset_iff,hx,hy,hz]
  have card : ({x,y,z} : Finset (Fin n)).card=3 := by simp [first,second,neq]
  have width := Finset.card_le_card subset
  omega

theorem budget_of_matching {n : Nat} (G : Graph n) (v : Fin n) (avoid : ¬G.ContainsCycle 5)
    (noMatching : ∀ U : Finset (Fin n),U.card=9 → ¬UniqueNeighbour (relation G) U)
    (Z : Finset (Fin n)) (outside : Disjoint (near G v) Z)
    (noCross : ∀ x∈near G v,∀ y∈Z,¬(relation G).Adj x y)
    (goodZ : UniqueNeighbour (relation G) Z) :
    2*G.degree v+(isolates G v).card+3*Z.card≤24 := by
  classical
  let N := near G v
  let I := isolates G v
  let A := active G v
  let H := relation G
  have aInside : A⊆N := Finset.sdiff_subset
  have iInside : I⊆N := Finset.filter_subset _ _
  have total := Finset.card_sdiff_add_card_eq_card iInside
  change A.card+I.card=N.card at total
  have nSize : N.card=G.degree v := C12AnchorCutBudget.whole G v
  have p4 := C5NeighbourhoodDegree.no_three G v A (fun _ hx=>(Finset.mem_filter.mp (aInside hx)).2) avoid
  obtain ⟨W,wInside,wGood,count⟩ := select H A p4
  have iGood : UniqueNeighbour H I := by
    intro x hx y hy z hz xy
    exact (Bool.false_ne_true (((Finset.mem_filter.mp hx).2 y (iInside hy)).symm.trans xy)).elim
  have iApart : Disjoint W I := Finset.disjoint_left.mpr (fun x hx hi=>(Finset.mem_sdiff.mp (wInside hx)).2 hi)
  have iCross (x : Fin n) (hx : x∈W) (y : Fin n) (hy : y∈I) : ¬H.Adj x y := by
    intro edge
    have absent := (Finset.mem_filter.mp hy).2 x (aInside (wInside hx))
    exact Bool.false_ne_true (absent.symm.trans (H.symmetric edge))
  have good := union_matching H W I wGood iGood iCross
  have uInside : W∪I⊆N := Finset.union_subset (wInside.trans aInside) iInside
  have apartZ : Disjoint (W∪I) Z := outside.mono_left uInside
  have chosen := union_matching H (W∪I) Z good goodZ
    (fun x hx y hy=>noCross x (uInside hx) y hy)
  have small : ((W∪I)∪Z).card≤8 := by
    by_contra! large
    obtain ⟨S,subset,exactCount⟩ := Finset.exists_subset_card_eq (by omega : 9≤((W∪I)∪Z).card)
    exact noMatching S exactCount (fun a ha b hb c hc=>chosen a (subset ha) b (subset hb) c (subset hc))
  rw [Finset.card_union_of_disjoint apartZ,Finset.card_union_of_disjoint iApart] at small
  change 2*G.degree v+I.card+3*Z.card≤24
  omega


theorem budget {n : Nat} (G : Graph n) (v : Fin n) (avoid : ¬G.ContainsCycle 5)
    (noMatching : ∀ U : Finset (Fin n),U.card=9 → ¬UniqueNeighbour (relation G) U)
    (Z : Finset (Fin n)) (outside : Disjoint (near G v) Z)
    (noCross : ∀ x∈near G v,∀ y∈Z,¬(relation G).Adj x y) :
    2*G.degree v+(isolates G v).card+3*min Z.card 2≤24 := by
  classical
  obtain ⟨J,jInside,jSize⟩ := Finset.exists_subset_card_eq (Nat.min_le_left Z.card 2)
  have bound := budget_of_matching G v avoid noMatching J (outside.mono_right jInside)
    (fun x hx y hy=>noCross x hx y (jInside hy))
    (two_vertices (relation G) J (by rw [jSize];exact Nat.min_le_right Z.card 2))
  rwa [jSize] at bound

set_option pp.fullNames true in
#check @budget
#print axioms budget

end Erdos556External.C5ZeroAttachmentReserve
