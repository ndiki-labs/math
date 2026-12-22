module
import all Erdos556External.EvenExteriorBlock
import all C38ExteriorThreshold5
/-! Christian Hissibini, private candidate. Recruit a block in the
actual exterior at the selected degree threshold. Retain the high
exterior degree of every label for the small-order augmentation. -/
namespace Erdos556External.C30ExteriorRecruit

open SimpleGraph Erdos556.OddWindows PathExtension TwoPathExtension
open scoped Classical
universe u
set_option autoImplicit false

open EvenExteriorBlock (Block)

theorem recruit {V : Type u} [Fintype V] {p δ threshold : Nat} (G : SimpleGraph V)
    (minimum : ∀ v, δ≤degree G.Adj v) (thresholdLarge : 3≤threshold)
    (P : Path G.Adj (p+1)) (margin : p+5≤4*(δ-(threshold-1))) (absent : ¬Extends P) :
    (∃ D : Block G P threshold, ∀ i,threshold≤outsideContacts P (D.labels i).val) ∨
    (∀ v : Outside P, Nat.card {w : Outside P //
      (GraphPathComponents.outsideGraph G P).Reachable v w}≤2) := by
  classical
  rcases C38ExteriorThreshold5.high_core_or_small_components (threshold := threshold)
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
    let D : Block G P threshold :=
      ⟨b.order,large,labels,injective,K.induced b.vertex,fun _ _ => Iff.rfl,connected,dense⟩
    exact Or.inl ⟨D,fun i=>(index.symm (b.vertex i)).property⟩
  · exact Or.inr components

#print axioms recruit

end Erdos556External.C30ExteriorRecruit
