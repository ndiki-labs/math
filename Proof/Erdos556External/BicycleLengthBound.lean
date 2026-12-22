module
public meta import Lean.PrivateName
import all Erdos556External.GraphBicycles
import Lean

/-! Private necessary bound for the actual highly connected core.
Christian Hissibini. Reuse the already checked sparse-contact proof;
prove only the bound needed by the target length, not all BFG3.7.
The reference macro constructs an existing identifier, no proof rule.
-/
namespace Erdos556External.BicycleLengthBound
open SimpleGraph Erdos556.OddWindows
open Erdos556External.GraphBicycles Erdos556External.ActualCoreComponents
open TwoPathExtension (Outside outsideContacts degree)
open scoped Classical
universe u
set_option autoImplicit false

macro "pathFact%" name:ident : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `Erdos556External.GraphPathComponents name.getId))

theorem contacts_sparse {V:Type u} [Fintype V] {p:Nat} (G:SimpleGraph V)
    (P:Path G.Adj (p+1)) (absent:¬PathExtension.Extends P) (x:V)
    (fresh:∀i,P.vertex i≠x):2*PathDoubleSweep.contacts P x ≤ p+2 :=
  (pathFact% Erdos556External.GraphPathComponents.sparse_contacts) G P absent x fresh

theorem degree_le_one_of_components {V:Type u} [Fintype V] (G:SimpleGraph V)
    (components:∀v:V,Nat.card {w:V // G.Reachable v w} ≤ 2) (v:V):
    degree G.Adj v ≤ 1 := by
  classical
  let N:={z:V // G.Adj v z}
  let C:={w:V // G.Reachable v w}
  let f:Option N → C
    | none=>⟨v,Reachable.refl v⟩
    | some z=>⟨z.val,z.property.reachable⟩
  have injective:Function.Injective f := by
    intro a b same
    cases a with
    | none =>
      cases b with
      | none => rfl
      | some b =>
        have values:=congrArg Subtype.val same
        change v=b.val at values
        exact False.elim (b.property.ne values)
    | some a =>
      cases b with
      | none =>
        have values:=congrArg Subtype.val same
        change a.val=v at values
        exact False.elim (a.property.ne values.symm)
      | some b =>
        have values:=congrArg Subtype.val same
        change a.val=b.val at values
        exact congrArg Option.some (Subtype.ext values)
  have bound:=Fintype.card_le_of_injective f injective
  rw [Fintype.card_option] at bound
  have actual:Fintype.card N=degree G.Adj v:=Fintype.card_congr (Equiv.refl _)
  rw [actual] at bound
  have cap:=components v
  rw [Nat.card_eq_fintype_card] at cap
  change Fintype.card C ≤ 2 at cap
  omega

theorem path_length_cases {V:Type u} [Fintype V] {p δ:Nat}
    (G:SimpleGraph V) (minimum:∀v,δ ≤ degree G.Adj v)
    (P:Path G.Adj (p+1)) (absent:¬PathExtension.Extends P)
    (components:∀v:Outside P,Nat.card {w:Outside P //
      (GraphPathComponents.outsideGraph G P).Reachable v w} ≤ 2):
    Fintype.card V ≤ p+1 ∨ 2*δ ≤ p+4 := by
  classical
  by_cases nonempty:Nonempty (Outside P)
  · obtain ⟨v⟩:=nonempty
    have exterior:=degree_le_one_of_components (GraphPathComponents.outsideGraph G P) components v
    have same:outsideContacts P v.val=
        degree (GraphPathComponents.outsideGraph G P).Adj v:=Fintype.card_congr (Equiv.refl _)
    have sparse:=contacts_sparse G P absent v.val v.property
    have split:=TwoPathExtension.degree_split P v.val
    have min:=minimum v.val
    rw [←same] at exterior
    right
    omega
  · letI:IsEmpty (Outside P):=⟨fun v=>nonempty ⟨v⟩⟩
    have order:=TwoPathExtension.card_outside P
    simp only [Fintype.card_of_isEmpty,Nat.add_zero] at order
    exact Or.inl (by omega)

/-- This sufficient lower bound uses the actual81-connected core domain.
It neither assumes the existence of a maximum nor changes bicycle length
into the order of its vertex union. -/
theorem maximal_lower {V:Type u} [Fintype V] {δ t p:Nat}
    (G:SimpleGraph V) (minimum:∀v,δ ≤ degree G.Adj v)
    (dense:Fintype.card V+1000 ≤ 4*δ)
    (connected:∀S:Set V,S.ncard < 81 → (G.induce Sᶜ).Connected)
    (T:OddBase G t) (B:Bicycle T p) (maximal:GraphBicycles.Maximal B):
    min (Fintype.card V-4) (2*δ-12) ≤ p+t+1 := by
  classical
  let D:=T.deleted
  have few:D.ncard ≤ 5:=T.deleted_few
  have minimum':∀z:↥(Dᶜ),δ-D.ncard ≤ degree (G.induce Dᶜ).Adj z := by
    intro z
    have old:=minimum z.val
    have lost:=degree_after_deletion G D z
    omega
  have absent:=B.nonextendible maximal
  have components:=deleted_components G minimum dense connected D few B.standardDeleted B.long absent
  have alternatives:=path_length_cases (G.induce Dᶜ) minimum' B.standardDeleted absent components
  have order:=complement_order D
  have positive:=T.positive
  rcases alternatives with all|many
  · have bound:Fintype.card V-4 ≤ p+t+1:=by omega
    exact (min_le_left _ _).trans bound
  · have restore:δ-D.ncard+D.ncard=δ:=by omega
    have bound:2*δ-12 ≤ p+t+1:=by omega
    exact (min_le_right _ _).trans bound

#check contacts_sparse
#print axioms contacts_sparse
#check maximal_lower
#print axioms maximal_lower
end Erdos556External.BicycleLengthBound
