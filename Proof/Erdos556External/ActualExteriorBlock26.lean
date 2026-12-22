module
import all Erdos556External.EvenHighExterior26
import all Erdos556External.DenseExteriorBlock26
import all Erdos556External.ActualOddBase

/-! Private selected actual high-subtype/labelled-block transport.
Christian Hissibini. Every label belongs to the SAME full exterior of P.
The actual high graph and induced block are recruited, not supplied.
DRAFT until the composite component root is independently checked/admitted. -/
namespace Erdos556External.ActualExteriorBlock26
open SimpleGraph Erdos556.OddWindows PathExtension TwoPathExtension
open scoped Classical
universe u
set_option autoImplicit false

structure Block {V : Type u} [Fintype V] {p : Nat} (G : SimpleGraph V)
    (P : Path G.Adj (p+1)) where
  order : Nat
  large : 26≤order
  labels : Fin order → Outside P
  injective : Function.Injective labels
  high : ∀ i,26≤outsideContacts P (labels i).val
  graph : RamseyC9.Graph order
  edges : ∀ i j,graph.Adj i j ↔ G.Adj (labels i).val (labels j).val
  connected : graph.IsTwoConnected
  dense : 25*(order-1)<2*graph.edgeCount

theorem recruit {V : Type u} [Fintype V] {p δ : Nat}
    (G : SimpleGraph V) (minimum : ∀ v,δ≤degree G.Adj v)
    (P : Path G.Adj (p+1)) (margin : p+106≤4*δ) (absent : ¬Extends P) :
    Nonempty (Block G P) ∨
    (∀ v : Outside P,Nat.card {w : Outside P //
      (GraphPathComponents.outsideGraph G P).Reachable v w}≤2) := by
  classical
  rcases EvenHighExterior26.high_core_or_small_components G minimum P margin absent with
    ⟨present,minimumHigh⟩|small
  · let X:=EvenHighExterior26.High P
    let H:=(GraphPathComponents.outsideGraph G P).induce X
    let e:=Fintype.equivFin X
    let K:=ActualOddBase.labelled H
    have positive : 1≤Fintype.card X:=by
      exact Nat.succ_le_iff.mpr (Fintype.card_pos_iff.mpr present)
    have minimumK (v : Fin (Fintype.card X)) : 25≤K.degreeIn (List.finRange (Fintype.card X)) v := by
      change 25≤(ActualOddBase.labelled H).degreeIn (List.finRange (Fintype.card X)) v
      rw [ActualOddBase.labelled_degree]
      exact minimumHigh _
    obtain ⟨b,large,connected,dense⟩:=DenseExteriorBlock26.recruit_from_minimum positive K minimumK
    let labels : Fin b.order → Outside P:=fun i=>(e.symm (b.vertex i)).val
    have injective : Function.Injective labels := by
      intro i j same
      apply b.injective
      apply e.symm.injective
      exact Subtype.ext same
    refine Or.inl ⟨{
      order:=b.order
      large:=large
      labels:=labels
      injective:=injective
      high:=fun i=>(e.symm (b.vertex i)).property
      graph:=K.induced b.vertex
      edges:=fun i j=>Iff.rfl
      connected:=connected
      dense:=dense }⟩
  · exact Or.inr small

#check recruit
#print axioms recruit
end Erdos556External.ActualExteriorBlock26
