module
import all Erdos556External.EvenExteriorThreshold
import all Erdos556External.DenseExteriorBlockThreshold
import all Erdos556External.ActualOddBase

/-! Christian Hissibini, private candidate. Recruit a block in the
actual exterior at the selected degree threshold, or classify all
exterior components by size. -/
namespace Erdos556External.EvenExteriorBlock

open SimpleGraph Erdos556.OddWindows PathExtension TwoPathExtension
open scoped Classical
universe u
set_option autoImplicit false

structure Block {V : Type u} [Fintype V] {p : Nat} (G : SimpleGraph V)
    (P : Path G.Adj (p+1)) (threshold : Nat) where
  order : Nat
  large : threshold≤order
  labels : Fin order → Outside P
  injective : Function.Injective labels
  graph : RamseyC9.Graph order
  edges : ∀ i j, graph.Adj i j ↔ G.Adj (labels i).val (labels j).val
  connected : graph.IsTwoConnected
  dense : (threshold-1)*(order-1)<2*graph.edgeCount

theorem recruit {V : Type u} [Fintype V] {p δ threshold : Nat} (G : SimpleGraph V)
    (minimum : ∀ v, δ≤degree G.Adj v) (thresholdLarge : 3≤threshold)
    (P : Path G.Adj (p+1)) (margin : p+6≤4*(δ-(threshold-1))) (absent : ¬Extends P) :
    Nonempty (Block G P threshold) ∨
    (∀ v : Outside P, Nat.card {w : Outside P //
      (GraphPathComponents.outsideGraph G P).Reachable v w}≤2) := by
  classical
  rcases EvenExteriorThreshold.high_core_or_small_components (threshold := threshold)
      G minimum P margin absent with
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

end Erdos556External.EvenExteriorBlock
