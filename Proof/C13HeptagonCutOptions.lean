module
import all C13RimAnchoredEars
import Mathlib.Data.Fintype.Powerset

/-! Christian Hissibini, private. A cut between two shortest heptagons
with at least eleven edges provides a three-edge and a five-edge ear on
the same rim edge. At twelve edges there are three usable rim edges. -/
namespace Erdos556External.C13HeptagonCutOptions

open RamseyC12 C12RostaFrame C12RostaRed C13ShortestOddRim
open C12ShortCircumference (relation)
open RamseyC9 (cycleStep)
open scoped BigOperators
set_option autoImplicit false
set_option maxRecDepth 16384

def anchors (a : Fin 7) : Finset (Fin 7) := {a,cycleStep a 2}
abbrev Arc (l : Nat) (a b : Fin 7) : Prop := cycleStep a l=b ∨ cycleStep b l=a

private theorem label_pair {n : Nat} (G : Graph n) (S : Rim G 7) (x : Fin n)
    (short : MissingShorterOdd G 7) (fresh : outside S x) (double : (touches S x).card=2) :
    ∃ a,anchors a=touches S x := by
  obtain ⟨a,atA,b,atB,apart⟩ := Finset.one_lt_card.mp (by omega : 1<(touches S x).card)
  obtain ⟨g,turn⟩ := (C12SpokeNormalization.idx_bijection a).2 b
  change cycleStep a g.val=b at turn
  have gap := spoke_gap G S (by decide) (by decide) short x fresh a g.isLt atA (turn.symm ▸ atB)
  have zero : ∀ t : Fin 7,cycleStep t 0=t := by decide +kernel
  have reverse : ∀ t : Fin 7,cycleStep (cycleStep t 5) 2=t := by decide +kernel
  have different : ∀ t : Fin 7,t≠cycleStep t 2 := by decide +kernel
  have subset (t : Fin 7) (left : t∈touches S x) (right : cycleStep t 2∈touches S x) :
      anchors t=touches S x := by
    apply Finset.eq_of_subset_of_card_le
    · intro y hy
      rcases (by simpa [anchors] using hy : y=t ∨ y=cycleStep t 2) with eq|eq
      · exact eq.symm ▸ left
      · exact eq.symm ▸ right
    rw [double]
    simp [anchors,different]
  rcases gap with eq|eq|eq
  · rw [eq,zero] at turn
    exact (apart turn).elim
  · rw [eq] at turn
    exact ⟨a,subset a atA (turn.symm ▸ atB)⟩
  change g.val=5 at eq
  rw [eq] at turn
  have endAt : cycleStep b 2=a := by rw [←turn,reverse]
  exact ⟨b,subset b atB (endAt.symm ▸ atA)⟩

private theorem available : ∀ a b : Fin 7,
    (∀ x∈anchors a,∀ y∈anchors b,x≠y ∧ ¬Arc 2 x y) →
    (∃ x∈anchors a,∃ y∈anchors b,Arc 1 x y) ∧
    (∃ x∈anchors a,∃ y∈anchors b,Arc 3 x y) := by decide +kernel

private def adjacent (D : Finset (Fin 7)) : Finset (Fin 7) :=
  Finset.univ.filter (fun i=>i∈D ∧ cycleStep i 1∈D)

private theorem adjacency : ∀ D : Finset (Fin 7),
    (4≤D.card → 1≤(adjacent D).card) ∧ (5≤D.card → 3≤(adjacent D).card) := by decide +kernel

def count {n : Nat} {G : Graph n} (R S : Rim G 7) : Nat :=
  ∑ i : Fin 7,(touches S (R.vertices i)).card

theorem recruit {n : Nat} (G : Graph n) (R S : Rim G 7)
    (short : MissingShorterOdd G 7) (apart : Disjoint (Set.range R.vertices) (Set.range S.vertices)) :
    ∃ I : Finset (Fin 7),
      (11≤count R S → 1≤I.card) ∧ (12≤count R S → 3≤I.card) ∧
      ∀ i∈I,∃ A : C13HeptagonTwoEars.Ear R i 1,∃ B : C13HeptagonTwoEars.Ear R i 3,
        Set.range A.inside⊆Set.range S.vertices ∧ Set.range B.inside⊆Set.range S.vertices := by
  classical
  let T (i : Fin 7) := touches S (R.vertices i)
  let D := Finset.univ.filter (fun i=>(T i).card=2)
  have fresh (i : Fin 7) : outside S (R.vertices i) := fun j h=>
    Set.disjoint_left.mp apart ⟨i,rfl⟩ ⟨j,h⟩
  have cap (i : Fin 7) : (T i).card≤2 := at_most_two_contacts G S (by decide) (by decide) short _ (fresh i)
  have edgeBudget : count R S≤7+D.card := by
    unfold count
    calc
      ∑ i : Fin 7,(T i).card ≤ ∑ i : Fin 7,(1+(if i∈D then 1 else 0)) := by
        apply Finset.sum_le_sum
        intro i _
        have two := cap i
        by_cases h : (T i).card=2
        · simp [D,h]
        · simp [D,h];omega
      _ = 7+D.card := by
        rw [Finset.sum_add_distrib,←Finset.sum_filter,←Finset.card_eq_sum_ones]
        simp [D,Finset.filter_filter]
  have h := adjacency D
  refine ⟨adjacent D,fun dense=>h.1 (by omega),fun dense=>h.2 (by omega),?_⟩
  intro i hi
  let j := cycleStep i 1
  obtain ⟨one,two⟩ := (Finset.mem_filter.mp hi).2
  have iDouble : (T i).card=2 := (Finset.mem_filter.mp one).2
  have jDouble : (T j).card=2 := (Finset.mem_filter.mp two).2
  obtain ⟨a,left⟩ := label_pair G S (R.vertices i) short (fresh i) iDouble
  obtain ⟨b,right⟩ := label_pair G S (R.vertices j) short (fresh j) jDouble
  have rimEdge : (relation G).Adj (R.vertices i) (R.vertices j) := R.follows _ _ rfl
  have accepted (x : Fin 7) (hx : x∈anchors a) (y : Fin 7) (hy : y∈anchors b) :
      x≠y ∧ ¬Arc 2 x y := by
    rw [left] at hx
    rw [right] at hy
    refine ⟨?_,?_⟩
    · intro equal
      have zero : ∀ t : Fin 7,cycleStep t 0=t := by decide +kernel
      have triangle := C13RimAnchoredEars.closes_over_edge G S (l:=0) (by decide) (fresh i) (fresh j)
        rimEdge hx hy (.inl ((zero x).trans equal))
      exact short 3 (by decide) (by decide) triangle
    · intro turn
      have pentagon := C13RimAnchoredEars.closes_over_edge G S (l:=2) (by decide) (fresh i) (fresh j)
        rimEdge hx hy turn
      exact short 5 (by decide) (by decide) pentagon
  obtain ⟨⟨u,hu,v,hv,arc1⟩,⟨w,hw,z,hz,arc3⟩⟩ := available a b accepted
  rw [left] at hu hw
  rw [right] at hv hz
  obtain ⟨A,hA⟩ := C13RimAnchoredEars.on_heptagon G R S (by decide) i hu hv arc1
  obtain ⟨B,hB⟩ := C13RimAnchoredEars.on_heptagon G R S (by decide) i hw hz arc3
  exact ⟨A,B,hA,hB⟩

#print axioms recruit
end Erdos556External.C13HeptagonCutOptions
