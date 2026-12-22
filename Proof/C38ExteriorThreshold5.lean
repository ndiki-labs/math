module
import all Erdos556External.EvenExteriorThreshold
import all C38CommonNeighborParity
/-! Christian Hissibini, private candidate. Parametrize the end-block
degree argument from r85 threshold38, section 3. The threshold is
chosen from the required number of disjoint arrivals. -/
namespace Erdos556External.C38ExteriorThreshold5

open SimpleGraph Erdos556.OddWindows PathExtension TwoPathExtension
open EvenHighExterior26
open scoped Classical
universe u
set_option autoImplicit false

open EvenExteriorThreshold (High)

private theorem neighbors_unique {V : Type u} [Fintype V] {p δ threshold : Nat}
    (G : SimpleGraph V) (minimum : ∀ v, δ≤degree G.Adj v)
    (P : Path G.Adj (p+1)) (margin : p+5≤4*(δ-(threshold-1))) (absent : ¬Extends P)
    (z x y : Outside P) (xz : G.Adj x.val z.val) (zy : G.Adj z.val y.val)
    (lowX : outsideContacts P x.val<threshold) (lowY : outsideContacts P y.val<threshold) :
    x=y := by
  by_contra different
  have distinct : x.val≠y.val := fun same => different (Subtype.ext same)
  have dx := minimum x.val
  have dy := minimum y.val
  have splitX := degree_split P x.val
  have splitY := degree_split P y.val
  by_cases strict : p+6≤4*(δ-(threshold-1))
  · exact absent (CommonNeighborExtension.extend_through_common (fun _ _ edge => edge.symm)
      (fun _ edge => G.irrefl edge) P x.val y.val z.val distinct x.property y.property z.property
      xz zy (by omega))
  exact absent (C38CommonNeighborParity.extend (fun _ _ edge => edge.symm)
    (fun _ edge => G.irrefl edge) P x.val y.val z.val distinct x.property y.property z.property
    xz zy (by omega) (by omega))

private theorem high_minimum {V : Type u} [Fintype V] {p δ threshold : Nat}
    (G : SimpleGraph V) (minimum : ∀ v, δ≤degree G.Adj v)
    (P : Path G.Adj (p+1)) (margin : p+5≤4*(δ-(threshold-1))) (absent : ¬Extends P) :
    ∀ x : High P threshold,
      threshold-1≤degree ((GraphPathComponents.outsideGraph G P).induce (High P threshold)).Adj x := by
  classical
  intro x
  let OutsideNeighbors := {y : Outside P // G.Adj x.val.val y.val}
  let HighNeighbors := {y : High P threshold // G.Adj x.val.val y.val.val}
  let retain (y : OutsideNeighbors) : Option HighNeighbors :=
    if h : y.val∈High P threshold then some ⟨⟨y.val,h⟩,y.property⟩ else none
  have injective : Function.Injective retain := by
    intro y z same
    by_cases hy : y.val∈High P threshold
    · by_cases hz : z.val∈High P threshold
      · have sameNeighbor : y.val=z.val := congrArg (fun t : HighNeighbors => t.val.val)
          (Option.some.inj (by simpa only [retain, dif_pos hy, dif_pos hz] using same))
        exact Subtype.ext sameNeighbor
      · simp only [retain, dif_pos hy, dif_neg hz, reduceCtorEq] at same
    · by_cases hz : z.val∈High P threshold
      · simp only [retain, dif_neg hy, dif_pos hz, reduceCtorEq] at same
      · have lowY : outsideContacts P y.val.val<threshold := Nat.lt_of_not_ge hy
        have lowZ : outsideContacts P z.val.val<threshold := Nat.lt_of_not_ge hz
        exact Subtype.ext (neighbors_unique G minimum P margin absent x.val y.val z.val
          y.property.symm z.property lowY lowZ)
  have budget := Fintype.card_le_of_injective retain injective
  simp only [Fintype.card_option] at budget
  have many : threshold≤Fintype.card OutsideNeighbors := x.property
  change threshold-1≤Fintype.card HighNeighbors
  omega

theorem high_core_or_small_components {V : Type u} [Fintype V] {p δ threshold : Nat}
    (G : SimpleGraph V) (minimum : ∀ v, δ≤degree G.Adj v)
    (P : Path G.Adj (p+1)) (margin : p+5≤4*(δ-(threshold-1))) (absent : ¬Extends P) :
    (Nonempty (High P threshold) ∧ ∀ x : High P threshold,
      threshold-1≤degree ((GraphPathComponents.outsideGraph G P).induce (High P threshold)).Adj x) ∨
    (∀ v : Outside P, Nat.card {w : Outside P //
      (GraphPathComponents.outsideGraph G P).Reachable v w}≤2) := by
  classical
  by_cases present : Nonempty (High P threshold)
  · exact Or.inl ⟨present, high_minimum G minimum P margin absent⟩
  · right
    apply (exteriorComponentFact% Erdos556External.GraphPathComponents.matching_components)
      (GraphPathComponents.outsideGraph G P)
    intro z x y zx zy
    have low (v : Outside P) : outsideContacts P v.val<threshold := by
      apply Nat.lt_of_not_ge
      intro enough
      exact present ⟨⟨v,enough⟩⟩
    exact neighbors_unique G minimum P margin absent z x y zx.symm zy (low x) (low y)

#print axioms high_core_or_small_components

end Erdos556External.C38ExteriorThreshold5
