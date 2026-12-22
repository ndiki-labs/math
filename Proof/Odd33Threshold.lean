module
import all Erdos556External.EvenExteriorBlock

namespace Erdos556External.Odd33Threshold

open SimpleGraph Erdos556.OddWindows PathExtension TwoPathExtension
open EvenExteriorThreshold (High)
open scoped Classical
universe u
set_option autoImplicit false

private theorem high_minimum {V : Type u} [Fintype V] {p threshold : Nat}
    (G : SimpleGraph V) (P : Path G.Adj (p+1))
    (uniqueLow : ∀ z x y : Outside P, G.Adj x.val z.val → G.Adj z.val y.val →
      outsideContacts P x.val < threshold → outsideContacts P y.val < threshold → x=y) :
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
        exact Subtype.ext (uniqueLow x.val y.val z.val
          y.property.symm z.property lowY lowZ)
  have budget := Fintype.card_le_of_injective retain injective
  simp only [Fintype.card_option] at budget
  have many : threshold≤Fintype.card OutsideNeighbors := x.property
  change threshold-1≤Fintype.card HighNeighbors
  omega

theorem high_core_or_small_components {V : Type u} [Fintype V] {p threshold : Nat}
    (G : SimpleGraph V) (P : Path G.Adj (p+1))
    (uniqueLow : ∀ z x y : Outside P, G.Adj x.val z.val → G.Adj z.val y.val →
      outsideContacts P x.val < threshold → outsideContacts P y.val < threshold → x=y) :
    (Nonempty (High P threshold) ∧ ∀ x : High P threshold,
      threshold-1≤degree ((GraphPathComponents.outsideGraph G P).induce (High P threshold)).Adj x) ∨
    (∀ v : Outside P, Nat.card {w : Outside P //
      (GraphPathComponents.outsideGraph G P).Reachable v w}≤2) := by
  classical
  by_cases present : Nonempty (High P threshold)
  · exact Or.inl ⟨present, high_minimum G P uniqueLow⟩
  · right
    apply (exteriorComponentFact% Erdos556External.GraphPathComponents.matching_components)
      (GraphPathComponents.outsideGraph G P)
    intro z x y zx zy
    have low (v : Outside P) : outsideContacts P v.val<threshold := by
      apply Nat.lt_of_not_ge
      intro enough
      exact present ⟨⟨v,enough⟩⟩
    exact uniqueLow z x y zx.symm zy (low x) (low y)


theorem recruit {V : Type u} [Fintype V] {p threshold : Nat} (G : SimpleGraph V)
    (thresholdLarge : 3≤threshold) (P : Path G.Adj (p+1))
    (uniqueLow : ∀ z x y : Outside P, G.Adj x.val z.val → G.Adj z.val y.val →
      outsideContacts P x.val < threshold → outsideContacts P y.val < threshold → x=y) :
    Nonempty (EvenExteriorBlock.Block G P threshold) ∨
    (∀ v : Outside P, Nat.card {w : Outside P //
      (GraphPathComponents.outsideGraph G P).Reachable v w}≤2) := by
  classical
  rcases high_core_or_small_components G P uniqueLow with
    ⟨present, minimumHigh⟩ | components
  · let X := EvenExteriorThreshold.High P threshold
    let H := (GraphPathComponents.outsideGraph G P).induce X
    let index := Fintype.equivFin X
    let K := ActualOddBase.labelled H
    have positive : 1≤Fintype.card X := Nat.succ_le_iff.mpr (Fintype.card_pos_iff.mpr present)
    have minimumK (v : Fin (Fintype.card X)) :
        threshold-1≤K.degreeIn (List.finRange (Fintype.card X)) v := by
      change threshold-1≤(ActualOddBase.labelled H).degreeIn (List.finRange (Fintype.card X)) v
      rw [ActualOddBase.labelled_degree]
      exact minimumHigh _
    obtain ⟨b,large,connected,dense⟩ :=
      DenseExteriorBlockThreshold.recruit_from_minimum positive K thresholdLarge minimumK
    let labels (i : Fin b.order) : Outside P := (index.symm (b.vertex i)).val
    have injective : Function.Injective labels := by
      intro i j same
      apply b.injective
      apply index.symm.injective
      exact Subtype.ext same
    exact Or.inl ⟨⟨b.order,large,labels,injective,K.induced b.vertex,
      fun _ _ => Iff.rfl,connected,dense⟩⟩
  · exact Or.inr components

#print axioms recruit

end Erdos556External.Odd33Threshold
