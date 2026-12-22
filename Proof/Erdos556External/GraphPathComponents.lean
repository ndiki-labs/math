module
import all Erdos556External.RoutePathTransport
import all Erdos556External.RoutePositionSelection
import all Erdos556External.CompatibleExteriorRoute
import all Erdos556External.OutsidePathGrowth
import all Erdos556External.LongestOutsidePath
import all Erdos556External.PathMaximality
import Mathlib.SetTheory.Cardinal.Finite

/-! Private selected structural target, Christian Hissibini.
The actual terminal sets, longest exterior path, route family, positions
and physical route are recruited before the component conclusion.
This does not yet construct a shortest-odd-cycle bicycle. -/
namespace Erdos556External.GraphPathComponents
open Erdos556.OddWindows
open Erdos556External.PathExtension
open Erdos556External.TwoPathExtension
open scoped Classical
universe u
set_option autoImplicit false

private theorem two_long_paths_extension {V:Type u} [Fintype V] {p q δ:Nat}
    (G:SimpleGraph V) (minimum:∀v,δ ≤ degree G.Adj v) (dense:Fintype.card V+32 ≤ 4*δ)
    (connected:∀S:Set V,S.ncard < 76 → (G.induce Sᶜ).Connected)
    (P:Path G.Adj (p+1)) (Q:Path G.Adj (q+1)) (apart:∀i j,P.vertex i≠Q.vertex j)
    (longP:75 ≤ p) (longQ:75 ≤ q):Extends P := by
  classical
  let A:Finset V:=Finset.univ.image P.vertex
  let B:Finset V:=Finset.univ.image Q.vertex
  have sizeA:A.card=p+1 := by
    simp only [A,Finset.card_image_of_injective _ P.injective,Finset.card_univ,Fintype.card_fin]
  have sizeB:B.card=q+1 := by
    simp only [B,Finset.card_image_of_injective _ Q.injective,Finset.card_univ,Fintype.card_fin]
  obtain ⟨a,b,injectA,injectB,length,paths,valid,disjoint⟩:=
    RoutePathTransport.recruit_indexed G 76 connected A B (by omega) (by omega)
  have onP (r:Fin 76):∃i:Fin (p+1),P.vertex i=a r := by
    obtain ⟨i,_,same⟩:=Finset.mem_image.mp (valid r).1
    exact ⟨i,same⟩
  have onQ (r:Fin 76):∃i:Fin (q+1),Q.vertex i=b r := by
    obtain ⟨i,_,same⟩:=Finset.mem_image.mp (valid r).2.1
    exact ⟨i,same⟩
  let f:Fin 76 → Fin (p+1):=fun r=>Classical.choose (onP r)
  let g:Fin 76 → Fin (q+1):=fun r=>Classical.choose (onQ r)
  have realizesP (r:Fin 76):P.vertex (f r)=a r:=Classical.choose_spec (onP r)
  have realizesQ (r:Fin 76):Q.vertex (g r)=b r:=Classical.choose_spec (onQ r)
  have injF:Function.Injective f := by
    intro r s same
    apply injectA
    exact (realizesP r).symm.trans ((congrArg P.vertex same).trans (realizesP s))
  have injG:Function.Injective g := by
    intro r s same
    apply injectB
    exact (realizesQ r).symm.trans ((congrArg Q.vertex same).trans (realizesQ s))
  have start (r:Fin 76):(paths r).vertex ⟨0,by omega⟩=P.vertex (f r):=
    (valid r).2.2.1.trans (realizesP r).symm
  have finish (r:Fin 76):(paths r).vertex ⟨length r,by omega⟩=Q.vertex (g r):=
    (valid r).2.2.2.1.trans (realizesQ r).symm
  have cleanP (r:Fin 76):∀t s,(paths r).vertex t=P.vertex s → (paths r).vertex t=P.vertex (f r) := by
    intro t s same
    have member:(paths r).vertex t∈A := by
      rw [same]
      exact Finset.mem_image.mpr ⟨s,Finset.mem_univ _,rfl⟩
    exact ((valid r).2.2.2.2.1 t member).trans (realizesP r).symm
  have cleanQ (r:Fin 76):∀t s,(paths r).vertex t=Q.vertex s → (paths r).vertex t=Q.vertex (g r) := by
    intro t s same
    have member:(paths r).vertex t∈B := by
      rw [same]
      exact Finset.mem_image.mpr ⟨s,Finset.mem_univ _,rfl⟩
    exact ((valid r).2.2.2.2.2 t member).trans (realizesQ r).symm
  obtain ⟨i,j,separated,close,far⟩:=RoutePositionSelection.select_two f g injF injG
  have different:i≠j := by
    intro same
    subst j
    omega
  obtain ⟨n,long,R,outside,enter,leave⟩:=CompatibleExteriorRoute.from_two_routes
    (fun _ _ e=>e.symm) P Q apart (f i) (f j) (g i) (g j) (paths i) (paths j)
    (start i) (finish i) (start j) (finish j) (cleanP i) (cleanP j) (cleanQ i) (cleanQ j)
    (disjoint i j different) far
  exact OutsidePathGrowth.extend_from_any_exterior_route
    (fun _ _ e=>e.symm) (fun _ e=>G.irrefl e) minimum dense P R outside (f i) (f j)
    long separated (by omega) enter leave

/-- A real two-edge exterior path forces extension of a sufficiently
long P. Its globally longest replacement and all76 routes are recruited. -/
private theorem extension_from_two_edges {V:Type u} [Fintype V] {p δ:Nat}
    (G:SimpleGraph V) (minimum:∀v,δ ≤ degree G.Adj v) (dense:Fintype.card V+32 ≤ 4*δ)
    (connected:∀S:Set V,S.ncard < 76 → (G.induce Sᶜ).Connected)
    (P:Path G.Adj (p+1)) (long:495 ≤ p) (initial:Path G.Adj 3)
    (apartInitial:∀i j,P.vertex i≠initial.vertex j):Extends P := by
  by_cases ready:Extends P
  · exact ready
  · obtain ⟨q,two,Q,apart,maximal⟩:=LongestOutsidePath.exists_longest P initial apartInitial
    have lower:=PathMaximality.longest_lower_bound (fun _ _ e=>e.symm) (fun _ e=>G.irrefl e)
      minimum dense P Q apart maximal two ready
    have longQ:75 ≤ q:=by omega
    exact two_long_paths_extension G minimum dense connected P Q apart (by omega) longQ

/-- The actual induced graph on the full complement of P. -/
def outsideGraph {V:Type u} (G:SimpleGraph V) {p:Nat} (P:Path G.Adj (p+1)):
    SimpleGraph (Outside P) where
  Adj a b:=G.Adj a.val b.val
  symm:=⟨fun _ _ e=>e.symm⟩
  loopless:=⟨fun _ e=>G.irrefl e⟩

theorem outsideGraph_eq_induce {V:Type u} (G:SimpleGraph V) {p:Nat} (P:Path G.Adj (p+1)):
    outsideGraph G P=G.induce {v|∀i,P.vertex i≠v} := by
  apply SimpleGraph.ext
  rfl

private theorem matching_components {W:Type u} [Fintype W] (H:SimpleGraph W)
    (unique:∀v a b,H.Adj v a → H.Adj v b → a=b) (v:W):
    Nat.card {w:W // H.Reachable v w} ≤ 2 := by
  classical
  have walkEnds (a b:W) (walk:H.Walk a b):a=b ∨ H.Adj a b := by
    induction walk with
    | nil => exact Or.inl rfl
    | @cons a b c ab walk ih =>
      rcases ih with same|bc
      · exact Or.inr (by simpa only [same] using ab)
      · exact Or.inl (unique b a c ab.symm bc)
  have reachEnds (a b:W) (reach:H.Reachable a b):a=b ∨ H.Adj a b := by
    obtain ⟨walk⟩:=reach
    exact walkEnds a b walk
  let C:={w:W // H.Reachable v w}
  let code:C → Fin 2:=fun w=>if w.val=v then 0 else 1
  have injective:Function.Injective code := by
    intro a b same
    by_cases av:a.val=v <;> by_cases bv:b.val=v
    · exact Subtype.ext (av.trans bv.symm)
    · have impossible:(0:Fin 2)=1:=by simpa only [code,ite_eq_left av,ite_eq_right bv] using same
      have values:=congrArg Fin.val impossible
      change (0:Nat)=1 at values
      omega
    · have impossible:(1:Fin 2)=0:=by simpa only [code,ite_eq_right av,ite_eq_left bv] using same
      have values:=congrArg Fin.val impossible
      change (1:Nat)=0 at values
      omega
    · have va:H.Adj v a.val := by
        rcases reachEnds v a.val a.property with equal|adjacent
        · exact False.elim (av equal.symm)
        · exact adjacent
      have vb:H.Adj v b.val := by
        rcases reachEnds v b.val b.property with equal|adjacent
        · exact False.elim (bv equal.symm)
        · exact adjacent
      exact Subtype.ext (unique v a.val b.val va vb)
  have count:=Fintype.card_le_of_injective code injective
  change Nat.card C ≤ 2
  rw [Nat.card_eq_fintype_card]
  simpa only [Fintype.card_fin] using count

/-- Selected structural graph conclusion. Every real exterior component
has order one or two; these small components are retained in the bound.
The bicycle, its short standard path branch and initial cycles remain
separate obligations. -/
theorem outside_components_le_two {V:Type u} [Fintype V] {p δ:Nat}
    (G:SimpleGraph V) (minimum:∀v,δ ≤ degree G.Adj v) (dense:Fintype.card V+32 ≤ 4*δ)
    (connected:∀S:Set V,S.ncard < 76 → (G.induce Sᶜ).Connected)
    (P:Path G.Adj (p+1)) (long:495 ≤ p) (absent:¬Extends P):
    ∀v:Outside P,Nat.card {w:Outside P // (outsideGraph G P).Reachable v w} ≤ 2 := by
  classical
  apply matching_components (outsideGraph G P)
  intro center left right first last
  by_contra different
  have e1:G.Adj center.val left.val:=first
  have e2:G.Adj center.val right.val:=last
  have values:left.val≠right.val:=fun same=>different (Subtype.ext same)
  let initial:Path G.Adj 3:=Erdos556.IndexedPaths.ofList [left.val,center.val,right.val]
    ⟨by simp [List.nodup_cons,e1.ne',values,e2.ne],.cons e1.symm (.cons e2 (.single _))⟩ rfl
  have apartInitial:∀i j,P.vertex i≠initial.vertex j := by
    intro i j
    fin_cases j
    · exact left.property i
    · exact center.property i
    · exact right.property i
  exact absent (extension_from_two_edges G minimum dense connected P long initial apartInitial)

/-- A fresh vertex cannot see two consecutive positions of P when P
has no one/two-edge extension. The doubled incidence code is injective. -/
private theorem sparse_contacts {V:Type u} {p:Nat} (G:SimpleGraph V)
    (P:Path G.Adj (p+1)) (absent:¬Extends P) (x:V) (fresh:∀i,P.vertex i≠x):
    2*PathDoubleSweep.contacts P x ≤ p+2 := by
  classical
  let N:={i:Fin (p+1) // G.Adj x (P.vertex i)}
  let code:Fin 2×N → Fin (p+2):=fun a=>⟨a.2.val.val+a.1.val,by have:=a.2.val.isLt;have:=a.1.isLt;omega⟩
  have injective:Function.Injective code := by
    intro a b same
    have values:=congrArg Fin.val same
    change a.2.val.val+a.1.val=b.2.val.val+b.1.val at values
    have ab:=a.1.isLt
    have bb:=b.1.isLt
    have equal:a.2.val.val=b.2.val.val := by
      by_contra different
      by_cases before:a.2.val.val < b.2.val.val
      · exact absent (CommonNeighborExtension.consecutive (fun _ _ e=>e.symm) P x fresh
          a.2.val b.2.val (by omega) a.2.property b.2.property)
      · exact absent (CommonNeighborExtension.consecutive (fun _ _ e=>e.symm) P x fresh
          b.2.val a.2.val (by omega) b.2.property a.2.property)
    exact Prod.ext (Fin.ext (by omega)) (Subtype.ext (Fin.ext equal))
  have count:=Fintype.card_le_of_injective code injective
  simpa only [Fintype.card_fin,Fintype.card_prod,PathDoubleSweep.contacts,N] using count

private theorem exists_value_ne {A V:Type u} [Fintype A] (value:A → V)
    (injective:Function.Injective value) (large:2 ≤ Fintype.card A) (x:V):
    ∃a:A,value a≠x := by
  classical
  by_contra absent
  have equal (a:A):value a=x := by
    by_contra different
    exact absent ⟨a,different⟩
  let code:A → Fin 1:=fun _=>0
  have inj:Function.Injective code:=fun a b _=>injective ((equal a).trans (equal b).symm)
  have count:=Fintype.card_le_of_injective code inj
  simp only [Fintype.card_fin] at count
  omega

/-- The stronger degree margin available in the intended core also
covers ALL short standard paths. Both outside balises are recruited. -/
private theorem short_path_extension {V:Type u} [Fintype V] {p δ:Nat}
    (G:SimpleGraph V) (minimum:∀v,δ ≤ degree G.Adj v) (dense:Fintype.card V+980 ≤ 4*δ)
    (P:Path G.Adj (p+1)) (long:3 ≤ p) (short:p < 75):Extends P := by
  classical
  have m0:=minimum (P.vertex ⟨0,by omega⟩)
  have m3:=minimum (P.vertex ⟨3,by omega⟩)
  have d0:=degree_split P (P.vertex ⟨0,by omega⟩)
  have d3:=degree_split P (P.vertex ⟨3,by omega⟩)
  have c0:=contacts_bound P (P.vertex ⟨0,by omega⟩)
  have c3:=contacts_bound P (P.vertex ⟨3,by omega⟩)
  have many0:2 ≤ outsideContacts P (P.vertex ⟨0,by omega⟩):=by omega
  have many3:2 ≤ outsideContacts P (P.vertex ⟨3,by omega⟩):=by omega
  let X:={x:Outside P // G.Adj (P.vertex ⟨0,by omega⟩) x.val}
  let Y:={y:Outside P // G.Adj (P.vertex ⟨3,by omega⟩) y.val}
  obtain ⟨x⟩:Nonempty X:=Fintype.card_pos_iff.mp (by change 0 < outsideContacts P (P.vertex ⟨0,by omega⟩);omega)
  obtain ⟨y,different⟩:=exists_value_ne (fun y:Y=>y.val.val)
    (by intro a b same;exact Subtype.ext (Subtype.ext same)) (by exact many3) x.val.val
  have dx:=minimum x.val.val
  have dy:=minimum y.val.val
  have d1:=minimum (P.vertex ⟨1,by omega⟩)
  have d2:=minimum (P.vertex ⟨2,by omega⟩)
  apply PathExtension.extend_from_four_degrees (edge:=G.Adj) (fun _ _ e=>e.symm) (fun _ e=>G.irrefl e)
    P 0 (by omega) x.val.val y.val.val (Ne.symm different) x.val.property y.val.property x.property y.property.symm
  change Fintype.card V+p+5 ≤ degree G.Adj x.val.val+degree G.Adj (P.vertex ⟨1,by omega⟩)+
    degree G.Adj (P.vertex ⟨2,by omega⟩)+degree G.Adj y.val.val
  omega

private theorem extension_strong {V:Type u} [Fintype V] {p δ:Nat}
    (G:SimpleGraph V) (minimum:∀v,δ ≤ degree G.Adj v) (dense:Fintype.card V+980 ≤ 4*δ)
    (connected:∀S:Set V,S.ncard < 76 → (G.induce Sᶜ).Connected)
    (P:Path G.Adj (p+1)) (long:3 ≤ p) (initial:Path G.Adj 3)
    (apartInitial:∀i j,P.vertex i≠initial.vertex j):Extends P := by
  by_cases big:495 ≤ p
  · exact extension_from_two_edges G minimum (by omega) connected P big initial apartInitial
  · by_cases enough:75 ≤ p
    · by_cases ready:Extends P
      · exact ready
      · obtain ⟨q,two,Q,apart,maximal⟩:=LongestOutsidePath.exists_longest P initial apartInitial
        let x:=Q.vertex ⟨0,by omega⟩
        have sparse:=sparse_contacts G P ready x (fun i=>apart i ⟨0,by omega⟩)
        have exterior:=PathMaximality.outside_endpoint_bound (fun _ _ e=>e.symm) P Q apart maximal
        change outsideContacts P x ≤ q+1 at exterior
        have split:=degree_split P x
        have lower:=minimum x
        have size:=Fintype.card_le_of_injective P.vertex P.injective
        simp only [Fintype.card_fin] at size
        have longQ:75 ≤ q:=by omega
        exact two_long_paths_extension G minimum (by omega) connected P Q apart enough longQ
    · exact short_path_extension G minimum dense P long (by omega)

/-- One selected component conclusion on the full graph domain needed
by the intended deleted core. The large-path margin+8 theorem above is
a support, not a second scientific progress unit. -/
theorem strong_margin_components_le_two {V:Type u} [Fintype V] {p δ:Nat}
    (G:SimpleGraph V) (minimum:∀v,δ ≤ degree G.Adj v) (dense:Fintype.card V+980 ≤ 4*δ)
    (connected:∀S:Set V,S.ncard < 76 → (G.induce Sᶜ).Connected)
    (P:Path G.Adj (p+1)) (long:3 ≤ p) (absent:¬Extends P):
    ∀v:Outside P,Nat.card {w:Outside P // (outsideGraph G P).Reachable v w} ≤ 2 := by
  classical
  apply matching_components (outsideGraph G P)
  intro center left right first last
  by_contra different
  have e1:G.Adj center.val left.val:=first
  have e2:G.Adj center.val right.val:=last
  have values:left.val≠right.val:=fun same=>different (Subtype.ext same)
  let initial:Path G.Adj 3:=Erdos556.IndexedPaths.ofList [left.val,center.val,right.val]
    ⟨by simp [List.nodup_cons,e1.ne',values,e2.ne],.cons e1.symm (.cons e2 (.single _))⟩ rfl
  have apartInitial:∀i j,P.vertex i≠initial.vertex j := by
    intro i j
    fin_cases j
    · exact left.property i
    · exact center.property i
    · exact right.property i
  exact absent (extension_strong G minimum dense connected P long initial apartInitial)

#check strong_margin_components_le_two
#print axioms strong_margin_components_le_two
#check outside_components_le_two
#print axioms outside_components_le_two
end Erdos556External.GraphPathComponents
