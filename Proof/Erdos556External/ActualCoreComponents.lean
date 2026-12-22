module
import all Erdos556External.GraphPathComponents
import all Erdos556External.InitialCoreConnectivity
import Mathlib.Data.Set.Card
import Mathlib.SetTheory.Cardinal.Finite

/-! Private candidate, Christian Hissibini. Selected consumer: r85 initial
core and BFG Proposition3.6, path-component adaptation after deletion<=5.
The native induced graphs retain every remaining vertex. The final root
must recruit the core and derive its deleted graph parameters, rather than
assume them. Bicycles and their maximality bridge remain separate. -/
namespace Erdos556External.ActualCoreComponents
open SimpleGraph Erdos556.OddWindows
open PathExtension (Extends)
open TwoPathExtension (Outside degree)
open scoped Classical
universe u
set_option autoImplicit false

theorem degree_after_deletion {V:Type u} [Fintype V]
    (G:SimpleGraph V) (D:Set V) (x:↥(Dᶜ)) :
    degree G.Adj x.val ≤ degree (G.induce Dᶜ).Adj x + D.ncard := by
  classical
  let old:={y:V // G.Adj x.val y}
  let remaining:={y:↥(Dᶜ) // (G.induce Dᶜ).Adj x y}
  let f:old → Sum remaining D := fun y =>
    if h:y.val∈D then .inr ⟨y.val,h⟩ else .inl ⟨⟨y.val,h⟩,y.property⟩
  let value:Sum remaining D → V := Sum.elim (fun y=>y.val.val) Subtype.val
  have physical (y:old):value (f y)=y.val := by
    dsimp only [f]
    split_ifs <;> rfl
  have injective:Function.Injective f := by
    intro a b equal
    apply Subtype.ext
    exact (physical a).symm.trans ((congrArg value equal).trans (physical b))
  have bound:=Fintype.card_le_of_injective f injective
  rw [Fintype.card_sum] at bound
  have first:degree G.Adj x.val=Fintype.card old:=Fintype.card_congr (Equiv.refl _)
  have last:degree (G.induce Dᶜ).Adj x=Fintype.card remaining:=Fintype.card_congr (Equiv.refl _)
  calc
    _ = Fintype.card old:=first
    _ ≤ Fintype.card remaining+Fintype.card D:=bound
    _ = _:=by rw [←last,Set.fintypeCard_eq_ncard]

theorem complement_order {V:Type u} [Fintype V] (D:Set V):
    Fintype.card ↥(Dᶜ)+D.ncard=Fintype.card V := by
  classical
  simpa only [Set.fintypeCard_eq_ncard,Nat.card_eq_fintype_card] using
    Set.ncard_compl_add_ncard D

theorem connected_after_deletion {V:Type u} [Fintype V]
    (G:SimpleGraph V)
    (connected:∀S:Set V,S.ncard < 81 → (G.induce Sᶜ).Connected)
    (D:Set V) (few:D.ncard ≤ 5):
    ∀S:Set ↥(Dᶜ),S.ncard < 76 → ((G.induce Dᶜ).induce Sᶜ).Connected := by
  classical
  intro S small
  let U:Set V:=D ∪ Subtype.val '' S
  have imageSize:(Subtype.val '' S).ncard=S.ncard :=
    Set.ncard_image_of_injective S Subtype.coe_injective
  have total:=Set.ncard_union_le D (Subtype.val '' S)
  have bounded:U.ncard < 81 := by dsimp only [U];omega
  have base: (G.induce Uᶜ).Connected:=connected U bounded
  let f:(G.induce Uᶜ) →g ((G.induce Dᶜ).induce Sᶜ) :=
    { toFun:=fun x =>
        ⟨⟨x.val,fun h=>x.property (Or.inl h)⟩,by
          intro h
          exact x.property (Or.inr ⟨⟨x.val,fun h=>x.property (Or.inl h)⟩,h,rfl⟩)⟩
      map_rel':=by intro a b adjacent;exact adjacent }
  have onto:Function.Surjective f := by
    intro y
    have outside:y.val.val∉U := by
      rintro (removed|⟨z,hz,equal⟩)
      · exact y.val.property removed
      · have same:z=y.val:=Subtype.ext equal
        exact y.property (same ▸ hz)
    refine ⟨⟨y.val.val,outside⟩,?_⟩
    apply Subtype.ext
    apply Subtype.ext
    rfl
  exact base.map f onto

theorem deleted_components {V:Type u} [Fintype V] {δ:Nat}
    (G:SimpleGraph V) (minimum:∀v,δ ≤ degree G.Adj v)
    (dense:Fintype.card V+1000 ≤ 4*δ)
    (connected:∀S:Set V,S.ncard < 81 → (G.induce Sᶜ).Connected)
    (D:Set V) (few:D.ncard ≤ 5) {p:Nat}
    (P:Path (G.induce Dᶜ).Adj (p+1)) (long:3 ≤ p) (absent:¬Extends P):
    ∀v:Outside P,Nat.card {w:Outside P //
      (GraphPathComponents.outsideGraph (G.induce Dᶜ) P).Reachable v w} ≤ 2 := by
  classical
  have minimum':∀x:↥(Dᶜ),δ-D.ncard ≤ degree (G.induce Dᶜ).Adj x := by
    intro x
    have old:=minimum x.val
    have lost:=degree_after_deletion G D x
    omega
  have count:=complement_order D
  have margin:Fintype.card ↥(Dᶜ)+985 ≤ 4*(δ-D.ncard) := by omega
  exact GraphPathComponents.strong_margin_components_le_two (G.induce Dᶜ)
    minimum' (by omega) (connected_after_deletion G connected D few) P long absent

theorem family_order {N:Nat} (xs:List (Fin N)) (distinct:xs.Nodup):
    Fintype.card {v:Fin N // v∈xs}=xs.length := by
  classical
  have card:=Fintype.card_of_subtype xs.toFinset (fun x=>List.mem_toFinset)
  exact card.trans (List.toFinset_card_of_nodup distinct)

theorem family_degree {N:Nat} (G:RamseyC9.Graph N)
    (xs:List (Fin N)) (distinct:xs.Nodup) (x:{v:Fin N // v∈xs}):
    degree ((InitialCoreConnectivity.actualGraph G).induce {v|v∈xs}).Adj x=
      G.degreeIn xs x.val := by
  classical
  let E:{y:{v:Fin N // v∈xs} // G.Adj x.val y.val} ≃
      {y:Fin N // y∈xs ∧ G.Adj x.val y} :=
    { toFun:=fun y=>⟨y.val.val,y.val.property,y.property⟩
      invFun:=fun y=>⟨⟨y.val,y.property.1⟩,y.property.2⟩
      left_inv:=by intro y;rfl
      right_inv:=by intro y;rfl }
  have first:=Fintype.card_congr E
  have second:=Fintype.card_of_subtype (p:=fun y=>y∈xs ∧ G.Adj x.val y) (xs.toFinset.filter (fun y=>G.Adj x.val y))
    (by intro y;simp only [Finset.mem_filter,List.mem_toFinset])
  have last:=distinct.card_eq_countP (P:=fun y=>G.Adj x.val y)
  have same:degree ((InitialCoreConnectivity.actualGraph G).induce {v|v∈xs}).Adj x=
      Fintype.card {y:{v:Fin N // v∈xs} // G.Adj x.val y.val}:=
    Fintype.card_congr (Equiv.refl _)
  exact same.trans (first.trans (second.trans last))

def coreGraph {m N:Nat} {colour:Erdos556.EdgeColouring N}
    {symmetric:∀x y,colour x y=colour y x} {blue:Fin 3}
    (H:InitialHereditaryCore.Core m colour symmetric blue):
    SimpleGraph {v:Fin N // v∈H.vertices}:=
  (InitialCoreConnectivity.actualGraph (RamseyC9.colourGraph colour symmetric blue)).induce
    {v|v∈H.vertices}

/-- One selected consumer: the real recruited core supplies all deletion
parameters. The standard path and its non-extension remain explicit until
the shortest-odd-cycle/bicycle/maximality construction is proved. -/
theorem recruit {m:Nat} (tail:1499 ≤ m)
    (colour:Erdos556.EdgeColouring (8*m+1)) (symmetric:∀x y,colour x y=colour y x)
    (cycleFree:¬Erdos556.MonochromaticCycle (2*m+1) colour):
    ∃blue:Fin 3,CoreBudgetTail.dominantFloor m ≤
      (RamseyC9.colourGraph colour symmetric blue).edgeCount ∧
    ∃H:InitialHereditaryCore.Core m colour symmetric blue,
      ∀D:Set {v:Fin (8*m+1) // v∈H.vertices},D.ncard ≤ 5 →
      ∀p:Nat,∀P:Path ((coreGraph H).induce Dᶜ).Adj (p+1),3 ≤ p → ¬Extends P →
      ∀v:Outside P,Nat.card {w:Outside P //
        (GraphPathComponents.outsideGraph ((coreGraph H).induce Dᶜ) P).Reachable v w} ≤ 2 := by
  classical
  obtain ⟨blue,density,H,connected⟩:=InitialCoreConnectivity.recruit tail colour symmetric cycleFree
  refine ⟨blue,density,H,?_⟩
  have order:=family_order H.vertices H.distinct
  have minimum:∀x, (H.vertices.length+3)/4+250 ≤ degree (coreGraph H).Adj x := by
    intro x
    rw [show degree (coreGraph H).Adj x=
      (RamseyC9.colourGraph colour symmetric blue).degreeIn H.vertices x.val from
      by
        have same:degree (coreGraph H).Adj x=
            degree ((InitialCoreConnectivity.actualGraph (RamseyC9.colourGraph colour symmetric blue)).induce
              {v|v∈H.vertices}).Adj x:=Fintype.card_congr (Equiv.refl _)
        exact same.trans (family_degree (RamseyC9.colourGraph colour symmetric blue) H.vertices H.distinct x)]
    exact H.minimum x.val x.property
  have dense:Fintype.card {v:Fin (8*m+1) // v∈H.vertices}+1000 ≤
      4*((H.vertices.length+3)/4+250) := by rw [order];omega
  intro D few p P long absent
  exact deleted_components (coreGraph H) minimum dense connected D few P long absent

#check recruit
#print axioms recruit
end Erdos556External.ActualCoreComponents
