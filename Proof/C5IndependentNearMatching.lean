module
import all C5DegreeSixNarrowedProfile

/-! Matching witnesses built from an independent neighbourhood. -/
namespace Erdos556External.C5IndependentNearMatching

open RamseyC12 C12ShortCircumference C5NeighbourhoodExterior C5NeighbourhoodEdges
open C5NeighbourhoodReserve C5NeighbourhoodBudget C5ArrangeMatching C5ExteriorSideCounts
open scoped BigOperators
set_option autoImplicit false

theorem near_card {n : Nat} (G : Graph n) (v : Fin n) : (near G v).card=G.degree v :=
  C12AnchorCutBudget.whole G v

theorem near_independent {n : Nat} (G : Graph n) (v : Fin n)
    (allIsolated : (isolates G v).card=G.degree v)
    {a b : Fin n} (aNear : a∈near G v) (bNear : b∈near G v) : ¬(relation G).Adj a b := by
  have same : isolates G v=near G v :=
    Finset.eq_of_subset_of_card_le (Finset.filter_subset _ _) (by rw [allIsolated,near_card])
  have aIsolated := same.symm ▸ aNear
  intro edge
  have absent := (Finset.mem_filter.mp aIsolated).2 b bNear
  cases absent.symm.trans (show G.adj a b=true from edge)

theorem zero_exterior {n : Nat} (G : Graph n) (v : Fin n) :
    zeroRows G v ⊆ exterior G v := zero_subset G v

theorem zero_far {n : Nat} (G : Graph n) (v : Fin n)
    {a b : Fin n} (aNear : a∈near G v) (bZero : b∈zeroRows G v) : ¬(relation G).Adj a b := by
  intro edge
  have empty := Finset.card_eq_zero.mp (Finset.mem_filter.mp bZero).2
  have member : a∈row G v b := Finset.mem_filter.mpr
    ⟨Finset.mem_univ _,(Finset.mem_filter.mp aNear).2,(relation G).symmetric edge⟩
  simp [empty] at member

theorem near_disjoint_ext {n : Nat} (G : Graph n) (v : Fin n) :
    Disjoint (near G v) (exterior G v) := Finset.disjoint_left.mpr (by
  intro a aNear aExt
  exact (Finset.mem_sdiff.mp aExt).2 (Finset.mem_insert_of_mem aNear))

theorem allZeroTriples {n : Nat} (G : Graph n) (v : Fin n)
    (noMatching : ∀ U : Finset (Fin n), U.card=9 → ¬ UniqueNeighbour (relation G) U)
    (degree : G.degree v=6) (allIsolated : (isolates G v).card=6)
    (U : Finset (Fin n)) (inside : U⊆zeroRows G v) (three : U.card=3) :
    ¬UniqueNeighbour (relation G) U := by
  intro goodU
  let N := near G v
  have sep : Disjoint N U := (near_disjoint_ext G v).mono_right (inside.trans (zero_exterior G v))
  have goodN : UniqueNeighbour (relation G) N := by
    intro a ha b hb c hc ab ac
    exact (near_independent G v (allIsolated.trans degree.symm) ha hb ab).elim
  have good := C5ZeroAttachmentReserve.union_matching (relation G) N U goodN goodU
    (fun a ha b hb=>zero_far G v ha (inside hb))
  apply noMatching (N∪U) _ good
  rw [Finset.card_union_of_disjoint sep,three]
  change (near G v).card+3=9
  rw [near_card,degree]

theorem single {n : Nat} (G : Graph n) (v : Fin n)
    (noMatching : ∀ U : Finset (Fin n), U.card=9 → ¬ UniqueNeighbour (relation G) U)
    (degree : G.degree v=6) (allIsolated : (isolates G v).card=6)
    (x : Fin n) (xSingle : x∈singleRows G v) :
    (zeroRows G v).card ≤ 1+G.degreeIn (zeroRows G v).toList x := by
  classical
  let H := relation G
  let N := near G v
  let E := exterior G v
  let Z := zeroRows G v
  let K := Z.filter (fun a=>G.adj x a=true)
  let M := Z\K
  rw [degree_card]
  change Z.card≤1+K.card
  have split := Finset.card_sdiff_add_card_eq_card (Finset.filter_subset (fun a=>G.adj x a=true) Z)
  change M.card+K.card=Z.card at split
  by_contra! large
  obtain ⟨a,ha,b,hb,ab⟩ := Finset.one_lt_card.mp (by omega : 1<M.card)
  let U : Finset (Fin n) := {a,b}
  have uSize : U.card=2 := by simp [U,ab]
  have uM : U⊆M := by simp [U,Finset.insert_subset_iff,ha,hb]
  have uZ : U⊆Z := uM.trans Finset.sdiff_subset
  have uGood := C5ZeroAttachmentReserve.two_vertices H U (by omega)
  have xExt : x∈E := (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp xSingle).1).1
  have xNotN : x∉N := fun h=>Finset.disjoint_left.mp (near_disjoint_ext G v) h xExt
  have xNotZ : x∉Z := (Finset.mem_sdiff.mp xSingle).2
  let V := insert x N
  have vSize : V.card=7 := by
    change (insert x (near G v)).card=7
    rw [Finset.card_insert_of_notMem xNotN,near_card,degree]
  have valence : (row G v x).card=1 := C5ExteriorSingles.single_size G v x xSingle
  have goodV : UniqueNeighbour H V := by
    intro y hy p hp q hq yp yq
    rcases Finset.mem_insert.mp hy with rfl|yNear
    · have belongs (z : Fin n) (hz : z∈V) (xz : H.Adj y z) : z∈row G v y := by
        rcases Finset.mem_insert.mp hz with same|zNear
        · exact (H.loopless y (same ▸ xz)).elim
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Finset.mem_filter.mp zNear).2,xz⟩
      exact Finset.card_le_one.mp (Nat.le_of_eq valence) p (belongs p hp yp) q (belongs q hq yq)
    have onlyX (p : Fin n) (hp : p∈V) (edge : H.Adj y p) : p=x :=
      (Finset.mem_insert.mp hp).resolve_right (fun pNear=>
        near_independent G v (allIsolated.trans degree.symm) yNear pNear edge)
    exact (onlyX p hp yp).trans (onlyX q hq yq).symm
  have apart : Disjoint V U := Finset.disjoint_left.mpr (by
    intro p hp pu
    rcases Finset.mem_insert.mp hp with same|pN
    · exact xNotZ (same ▸ uZ pu)
    exact Finset.disjoint_left.mp (near_disjoint_ext G v) pN (zero_exterior G v (uZ pu)))
  have good := C5ZeroAttachmentReserve.union_matching H V U goodV uGood (by
    intro p hp q hq edge
    rcases Finset.mem_insert.mp hp with same|pN
    · exact (Finset.mem_sdiff.mp (uM hq)).2 (Finset.mem_filter.mpr ⟨uZ hq,same ▸ edge⟩)
    exact zero_far G v pN (uZ hq) edge)
  apply noMatching (V∪U) _ good
  rw [Finset.card_union_of_disjoint apart,vSize,uSize]

#print axioms allZeroTriples
#print axioms single
end Erdos556External.C5IndependentNearMatching
