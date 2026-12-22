module
import all Erdos556External.PrescribedBipartitePaths

/-! Private candidate support for r85 coupled orders, Christian Hissibini.
A proper Boolean bipartition improves the component order bound after a
deletion. This is a supplier for prescribed paths at the weaker ramp;
no nonbipartite reduction or universal coupled-order conclusion is claimed.
Not checked until its local run completes. -/
namespace Erdos556External.BipartiteConnectivity
open SimpleGraph Erdos556.OddWindows
open TwoPathExtension (degree)
open scoped Classical
universe u
set_option autoImplicit false

private theorem bool_two_steps {a b c:Bool} (first:a≠b) (last:b≠c):a=c := by
  cases a <;> cases b <;> cases c <;> simp_all

theorem component_lower {V:Type u} [Fintype V] {δ:Nat} (G:SimpleGraph V)
    (minimum:∀v,δ ≤ degree G.Adj v) (part:V → Bool)
    (proper:∀a b,G.Adj a b → part a≠part b)
    (S:Set V) (a b:↥(Sᶜ)) (adjacent:(G.induce Sᶜ).Adj a b):
    2*δ ≤ Nat.card {z:↥(Sᶜ) // (G.induce Sᶜ).Reachable a z}+S.ncard := by
  classical
  let X:={z:V // G.Adj a.val z}
  let Y:={z:V // G.Adj b.val z}
  let C:={z:↥(Sᶜ) // (G.induce Sᶜ).Reachable a z}
  let physical:Sum X Y → V:=Sum.elim Subtype.val Subtype.val
  have reach (z:Sum X Y) (outside:physical z∉S):
      (G.induce Sᶜ).Reachable a ⟨physical z,outside⟩ := by
    cases z with
    | inl z =>
      have edge:(G.induce Sᶜ).Adj a ⟨z.val,outside⟩:=z.property
      exact edge.reachable
    | inr z =>
      have edge:(G.induce Sᶜ).Adj b ⟨z.val,outside⟩:=z.property
      exact adjacent.reachable.trans edge.reachable
  let f:Sum X Y → Sum C S:=fun z=>
    if inside:physical z∈S then .inr ⟨physical z,inside⟩
    else .inl ⟨⟨physical z,inside⟩,reach z inside⟩
  let value:Sum C S → V:=Sum.elim (fun z=>z.val.val) Subtype.val
  have retained (z:Sum X Y):value (f z)=physical z := by
    dsimp only [f]
    split_ifs <;> rfl
  have injective:Function.Injective f := by
    intro x y same
    have equal:physical x=physical y:=
      (retained x).symm.trans ((congrArg value same).trans (retained y))
    cases x with
    | inl x =>
      cases y with
      | inl y => exact congrArg Sum.inl (Subtype.ext equal)
      | inr y =>
        change x.val=y.val at equal
        have last:G.Adj b.val x.val:=by rw [equal];exact y.property
        exact False.elim (proper _ _ adjacent (bool_two_steps
          (proper _ _ x.property) (Ne.symm (proper _ _ last))))
    | inr x =>
      cases y with
      | inl y =>
        change x.val=y.val at equal
        have last:G.Adj a.val x.val:=by rw [equal];exact y.property
        exact False.elim (proper _ _ adjacent (bool_two_steps
          (proper _ _ last) (Ne.symm (proper _ _ x.property))))
      | inr y => exact congrArg Sum.inr (Subtype.ext equal)
  have bound:=Fintype.card_le_of_injective f injective
  rw [Fintype.card_sum,Fintype.card_sum] at bound
  have first:Fintype.card X=degree G.Adj a.val:=Fintype.card_congr (Equiv.refl _)
  have last:Fintype.card Y=degree G.Adj b.val:=Fintype.card_congr (Equiv.refl _)
  rw [first,last,Set.fintypeCard_eq_ncard] at bound
  have minA:=minimum a.val
  have minB:=minimum b.val
  have actualA:degree G.Adj a.val=Nat.card X:=
    (Fintype.card_congr (Equiv.refl _)).trans (Nat.card_eq_fintype_card.symm)
  have actualB:degree G.Adj b.val=Nat.card Y:=
    (Fintype.card_congr (Equiv.refl _)).trans (Nat.card_eq_fintype_card.symm)
  simp only [actualA,actualB] at bound minA minB
  rw [←Nat.card_eq_fintype_card] at bound
  change 2*δ ≤ Nat.card C+S.ncard
  omega

/-- Survives every deletion smaller than the strict quarter-degree margin.
The margin is bounded by the minimum degree and the actual vertex count;
nonemptiness and an actual edge in each component are recruited. -/
theorem connected_after_deletion {V:Type u} [Fintype V] {δ margin:Nat}
    (G:SimpleGraph V) (minimum:∀v,δ ≤ degree G.Adj v)
    (part:V → Bool) (proper:∀a b,G.Adj a b → part a≠part b)
    (degreeRoom:margin ≤ δ) (orderRoom:margin ≤ Fintype.card V)
    (dense:Fintype.card V+margin ≤ 4*δ):
    ∀S:Set V,S.ncard < margin → (G.induce Sᶜ).Connected := by
  classical
  intro S few
  have order:=ActualCoreComponents.complement_order S
  have nonempty:Nonempty ↥(Sᶜ):=Fintype.card_pos_iff.mp (by omega)
  have neighbour:∀a:↥(Sᶜ),∃b:↥(Sᶜ),(G.induce Sᶜ).Adj a b := by
    intro a
    have old:=minimum a.val
    have lost:=ActualCoreComponents.degree_after_deletion G S a
    have positive:0 < degree (G.induce Sᶜ).Adj a:=by omega
    obtain ⟨b⟩:=Fintype.card_pos_iff.mp positive
    exact ⟨b.val,b.property⟩
  refine {preconnected:=?_,nonempty:=nonempty}
  intro a b
  by_contra absent
  obtain ⟨a',edgeA⟩:=neighbour a
  obtain ⟨b',edgeB⟩:=neighbour b
  have lowerA:=component_lower G minimum part proper S a a' edgeA
  have lowerB:=component_lower G minimum part proper S b b' edgeB
  let A:={z:↥(Sᶜ) // (G.induce Sᶜ).Reachable a z}
  let B:={z:↥(Sᶜ) // (G.induce Sᶜ).Reachable b z}
  let f:Sum A B → ↥(Sᶜ):=Sum.elim Subtype.val Subtype.val
  have injective:Function.Injective f := by
    intro x y same
    cases x with
    | inl x =>
      cases y with
      | inl y => exact congrArg Sum.inl (Subtype.ext same)
      | inr y =>
        change x.val=y.val at same
        have link:(G.induce Sᶜ).Reachable a b:=
          x.property.trans (by rw [same];exact y.property.symm)
        exact False.elim (absent link)
    | inr x =>
      cases y with
      | inl y =>
        change x.val=y.val at same
        have link:(G.induce Sᶜ).Reachable a b:=
          y.property.trans (by rw [←same];exact x.property.symm)
        exact False.elim (absent link)
      | inr y => exact congrArg Sum.inr (Subtype.ext same)
  have upper:=Fintype.card_le_of_injective f injective
  rw [Fintype.card_sum,←Nat.card_eq_fintype_card,←Nat.card_eq_fintype_card] at upper
  change Nat.card A+Nat.card B ≤ Fintype.card ↥(Sᶜ) at upper
  change 2*δ ≤ Nat.card A+S.ncard at lowerA
  change 2*δ ≤ Nat.card B+S.ncard at lowerB
  omega

#check connected_after_deletion
#print axioms connected_after_deletion
end Erdos556External.BipartiteConnectivity
