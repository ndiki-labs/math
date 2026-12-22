module
import all ShortExteriorSplice

namespace Erdos556External.ShortExteriorConnectivity
open SimpleGraph Erdos556.OddWindows TwoPathExtension PathExtension
open ShortExteriorSplice (ExtendsBy)
universe u
set_option autoImplicit false

private theorem consecutive_contact {V : Type u} [Fintype V] {p links : Nat}
    (G : SimpleGraph V) (P : Path G.Adj (p+1))
    (network : ∀ D : Set V,D.ncard<links → (G.induce Dᶜ).Connected)
    (enough : (p+2)/2<links) (root other : Outside P)
    (apart : ¬(GraphPathComponents.outsideGraph G P).Reachable root other) :
    ∃ (i : Fin p) (x y : Outside P), (GraphPathComponents.outsideGraph G P).Reachable root x ∧
      (GraphPathComponents.outsideGraph G P).Reachable root y ∧
      G.Adj (P.vertex i.castSucc) x.val ∧ G.Adj y.val (P.vertex i.succ) := by
  classical
  let H := GraphPathComponents.outsideGraph G P
  let attached (i : Fin (p+1)) := ∃ x : Outside P,H.Reachable root x ∧ G.Adj (P.vertex i) x.val
  let S : Set V := Set.range (fun i : {i // attached i}=>P.vertex i.val)
  have placed : ∀ w : Outside P,w.val∈Sᶜ := by
    intro w h
    obtain ⟨i,eq⟩ := h
    exact w.property i.val eq
  by_contra! noPair
  have disjoint (i : Fin p) (a : attached i.castSucc) (b : attached i.succ) : False := by
    obtain ⟨x,rx,hx⟩ := a
    obtain ⟨y,ry,hy⟩ := b
    exact noPair i x y rx ry hx hy.symm
  let divide (i : {i // attached i}) : Fin ((p+2)/2) :=
    ⟨i.val.val/2,by have bound := i.val.isLt;omega⟩
  have inj : Function.Injective divide := by
    intro a b eq
    have half := congrArg Fin.val eq
    change a.val.val/2=b.val.val/2 at half
    have aBound := a.val.isLt
    have bBound := b.val.isLt
    by_cases same : a.val.val=b.val.val
    · exact Subtype.ext (Fin.ext same)
    exfalso
    by_cases order : a.val.val<b.val.val
    · let i : Fin p := ⟨a.val.val,by omega⟩
      have endEq : i.succ=b.val := Fin.ext (by change a.val.val+1=b.val.val;omega)
      exact disjoint i a.property (endEq ▸ b.property)
    let i : Fin p := ⟨b.val.val,by omega⟩
    have endEq : i.succ=a.val := Fin.ext (by change b.val.val+1=a.val.val;omega)
    exact disjoint i b.property (endEq ▸ a.property)
  have card := Fintype.card_le_of_injective divide inj
  rw [Fintype.card_fin] at card
  have Ssize : S.ncard=Fintype.card {i // attached i} := by
    change (Set.range (P.vertex ∘ (Subtype.val : {i // attached i}→Fin (p+1)))).ncard=_
    rw [Set.ncard_range_of_injective (P.injective.comp Subtype.val_injective),Nat.card_eq_fintype_card]
  let J := G.induce Sᶜ
  have connected : J.Connected := network S (by omega)
  let initial : ↥(Sᶜ) := ⟨root.val,placed root⟩
  let final : ↥(Sᶜ) := ⟨other.val,placed other⟩
  let reachable (v : ↥(Sᶜ)) := ∃ h : ∀ j,P.vertex j≠v.val,H.Reachable root ⟨v.val,h⟩
  have stable (u v : ↥(Sᶜ)) (known : reachable u) (adj : J.Adj u v) : reachable v := by
    obtain ⟨uFresh,reach⟩ := known
    have edge : G.Adj u.val v.val := adj
    have vFresh (j : Fin (p+1)) (hit : P.vertex j=v.val) : False :=
      v.property ⟨⟨j,⟨⟨u.val,uFresh⟩,reach,hit ▸ edge.symm⟩⟩,hit⟩
    exact ⟨vFresh,reach.trans (show H.Adj ⟨u.val,uFresh⟩ ⟨v.val,vFresh⟩ from edge).reachable⟩
  have follow {u v : ↥(Sᶜ)} (W : J.Walk u v) (start : reachable u) : reachable v := by
    induction W with
    | nil => exact start
    | cons adj _ ih => exact ih (stable _ _ start adj)
  obtain ⟨W⟩ := connected.preconnected initial final
  obtain ⟨_,finish⟩ := follow W (show reachable initial from ⟨root.property,Reachable.refl root⟩)
  exact apart finish

theorem extend_or_preconnected {V : Type u} [Fintype V] {p links δ : Nat}
    (G : SimpleGraph V) (P : Path G.Adj (p+1))
    (network : ∀ D : Set V,D.ncard<links → (G.induce Dᶜ).Connected)
    (enough : (p+2)/2<links) (minimum : ∀ x,δ≤degree G.Adj x)
    (below : Nat.card (Outside P)<6*(δ-(p+2)/2+1)) :
    ExtendsBy P 6 ∨ (GraphPathComponents.outsideGraph G P).Preconnected := by
  classical
  by_cases growth : ExtendsBy P 6
  · exact Or.inl growth
  apply Or.inr
  intro x y
  by_contra apart
  let H := GraphPathComponents.outsideGraph G P
  have absent : ¬Extends P := by
    rintro ⟨d,positive,small,R,first,last⟩
    exact growth ⟨d,positive,by omega,R,first,last⟩
  have outsideMin (v : Outside P) : δ-(p+2)/2≤degree H.Adj v := by
    have count := BicycleLengthBound.contacts_sparse G P absent v.val v.property
    have total := degree_split P v.val
    have large := minimum v.val
    change δ-(p+2)/2≤outsideContacts P v.val
    omega
  have largeComponent (a b : Outside P) (separated : ¬H.Reachable a b) :
      3*(δ-(p+2)/2+1)≤Nat.card {v // H.Reachable a v} := by
    obtain ⟨i,u,v,first,last,enter,leave⟩ :=
      consecutive_contact G P network enough a b separated
    let reaches : H.Reachable u v := first.symm.trans last
    have far : 6≤H.dist u v := by
      by_contra! small
      obtain ⟨W,hW⟩ := reaches.exists_walk_length_eq_dist
      exact growth (ShortExteriorSplice.insert G P i W (by omega)
        (W.isPath_of_length_eq_dist hW) enter leave)
    have component := ShortOutsidePacking.component_bound H outsideMin reaches far
    let lift (w : {v // H.Reachable u v}) : {v // H.Reachable a v} :=
      ⟨w.val,first.trans w.property⟩
    have bound := Fintype.card_le_of_injective lift
      (fun _ _ eq=>Subtype.ext (congrArg (fun w : {v // H.Reachable a v}=>w.val) eq))
    rw [←Nat.card_eq_fintype_card,←Nat.card_eq_fintype_card] at bound
    exact component.trans bound
  have left := largeComponent x y apart
  have right := largeComponent y x (fun h=>apart h.symm)
  rw [Nat.card_eq_fintype_card] at left right
  let send : {v // H.Reachable x v} ⊕ {v // H.Reachable y v} → Outside P :=
    Sum.elim Subtype.val Subtype.val
  have one : Function.Injective send := by
    rintro (a|a) (b|b) same
    · exact congrArg Sum.inl (Subtype.ext same)
    · have eq : a.val=b.val := same
      exact (apart (a.property.trans (eq ▸ b.property).symm)).elim
    · have eq : a.val=b.val := same
      exact (apart (b.property.trans (eq.symm ▸ a.property).symm)).elim
    exact congrArg Sum.inr (Subtype.ext same)
  have volume := Fintype.card_le_of_injective send one
  rw [Fintype.card_sum] at volume
  rw [Nat.card_eq_fintype_card] at below
  omega

#print axioms extend_or_preconnected
end Erdos556External.ShortExteriorConnectivity
