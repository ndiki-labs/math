module
import all Erdos556External.CoupledRoutePositions
import all Erdos556External.ThreeSegmentRoute
import all Erdos556External.ModeratePathComponents

/-! Private candidate, Christian Hissibini. Selected consumer: actual
variable-core nonbipartite exclusion. The full exterior is kept, including
isolated vertices and two-vertex components. Actual longest outside paths
and34 compatible physical linkages are recruited, never assumed. -/
namespace Erdos556External.CoupledPathComponents
open SimpleGraph Erdos556.OddWindows PathExtension TwoPathExtension
open scoped Classical
universe u
set_option autoImplicit false

private theorem two_long_paths_extension {V:Type u} [Fintype V] {p q δ b m:Nat}
    (G:SimpleGraph V) (minimum:∀v,δ ≤ degree G.Adj v)
    (margin:Fintype.card V+4*b ≤ 4*δ+15) (bLong:24 ≤ b)
    (order:4*m ≤ Fintype.card V+6) (pCap:p ≤ 2*m+1) (mCap:m ≤ 6*b+4)
    (connected:∀S:Set V,S.ncard < 34 → (G.induce Sᶜ).Connected)
    (P:Path G.Adj (p+1)) (Q:Path G.Adj (q+1)) (apart:∀i j,P.vertex i≠Q.vertex j)
    (longP:61 ≤ p) (longQ:33 ≤ q):Extends P := by
  classical
  let A:Finset V:=Finset.univ.image P.vertex
  let B:Finset V:=Finset.univ.image Q.vertex
  have sizeA:A.card=p+1 := by
    simp only [A,Finset.card_image_of_injective _ P.injective,Finset.card_univ,Fintype.card_fin]
  have sizeB:B.card=q+1 := by
    simp only [B,Finset.card_image_of_injective _ Q.injective,Finset.card_univ,Fintype.card_fin]
  obtain ⟨a,b,injectA,injectB,length,paths,valid,disjoint⟩:=
    RoutePathTransport.recruit_indexed G 34 connected A B (by omega) (by omega)
  have onP (r:Fin 34):∃i:Fin (p+1),P.vertex i=a r := by
    obtain ⟨i,_,same⟩:=Finset.mem_image.mp (valid r).1
    exact ⟨i,same⟩
  have onQ (r:Fin 34):∃i:Fin (q+1),Q.vertex i=b r := by
    obtain ⟨i,_,same⟩:=Finset.mem_image.mp (valid r).2.1
    exact ⟨i,same⟩
  let f:Fin 34 → Fin (p+1):=fun r=>Classical.choose (onP r)
  let g:Fin 34 → Fin (q+1):=fun r=>Classical.choose (onQ r)
  have realizesP (r:Fin 34):P.vertex (f r)=a r:=Classical.choose_spec (onP r)
  have realizesQ (r:Fin 34):Q.vertex (g r)=b r:=Classical.choose_spec (onQ r)
  have injF:Function.Injective f := by
    intro r s same
    apply injectA
    exact (realizesP r).symm.trans ((congrArg P.vertex same).trans (realizesP s))
  have injG:Function.Injective g := by
    intro r s same
    apply injectB
    exact (realizesQ r).symm.trans ((congrArg Q.vertex same).trans (realizesQ s))
  have start (r:Fin 34):(paths r).vertex ⟨0,by omega⟩=P.vertex (f r):=
    (valid r).2.2.1.trans (realizesP r).symm
  have finish (r:Fin 34):(paths r).vertex ⟨length r,by omega⟩=Q.vertex (g r):=
    (valid r).2.2.2.1.trans (realizesQ r).symm
  have cleanP (r:Fin 34):∀t s,(paths r).vertex t=P.vertex s → (paths r).vertex t=P.vertex (f r) := by
    intro t s same
    have member:(paths r).vertex t∈A := by
      rw [same]
      exact Finset.mem_image.mpr ⟨s,Finset.mem_univ _,rfl⟩
    exact ((valid r).2.2.2.2.1 t member).trans (realizesP r).symm
  have cleanQ (r:Fin 34):∀t s,(paths r).vertex t=Q.vertex s → (paths r).vertex t=Q.vertex (g r) := by
    intro t s same
    have member:(paths r).vertex t∈B := by
      rw [same]
      exact Finset.mem_image.mpr ⟨s,Finset.mem_univ _,rfl⟩
    exact ((valid r).2.2.2.2.2 t member).trans (realizesQ r).symm
  obtain ⟨i,j,separated,close,far⟩:=CoupledRoutePositions.select_two f g injF injG
  have different:i≠j := by
    intro same
    subst j
    omega
  obtain ⟨n,long,R,outside,enter,leave⟩:=CompatibleExteriorRoute.from_two_routes
    (fun _ _ e=>e.symm) P Q apart (f i) (f j) (g i) (g j) (paths i) (paths j)
    (start i) (finish i) (start j) (finish j) (cleanP i) (cleanP j) (cleanQ i) (cleanQ j)
    (disjoint i j different) far
  exact ThreeSegmentRoute.extend_from_any_exterior_route G minimum margin (by omega) order pCap mCap
    P R outside (f i) (f j) longP long separated close enter leave

theorem connected_after_deletion {V:Type u} [Fintype V] {k allowance:Nat}
    (G:SimpleGraph V)
    (connected:∀S:Set V,S.ncard < k+allowance → (G.induce Sᶜ).Connected)
    (D:Set V) (few:D.ncard ≤ allowance):
    ∀S:Set ↥(Dᶜ),S.ncard < k → ((G.induce Dᶜ).induce Sᶜ).Connected := by
  classical
  intro S small
  let U:Set V:=D ∪ Subtype.val '' S
  have imageSize:(Subtype.val '' S).ncard=S.ncard :=
    Set.ncard_image_of_injective S Subtype.coe_injective
  have total:=Set.ncard_union_le D (Subtype.val '' S)
  have bounded:U.ncard < k+allowance := by dsimp only [U];omega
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

/-- The stated quantitative range is recruited after deletion from the
actual variable core. Every exterior component is considered. -/
theorem components_le_two {V:Type u} [Fintype V] {p δ b m:Nat} (G:SimpleGraph V)
    (minimum:∀v,δ ≤ degree G.Adj v) (large:291 ≤ m) (degreeFloor:m+44 ≤ δ)
    (margin:Fintype.card V+4*b ≤ 4*δ+15) (bLong:24 ≤ b)
    (order:4*m ≤ Fintype.card V+6) (pCap:p ≤ 2*m+1) (mCap:m ≤ 6*b+4)
    (connected:∀S:Set V,S.ncard < 34 → (G.induce Sᶜ).Connected)
    (P:Path G.Adj (p+1)) (long:3 ≤ p) (absent:¬Extends P):
    ∀v:Outside P,Nat.card {w:Outside P//(GraphPathComponents.outsideGraph G P).Reachable v w} ≤ 2 := by
  classical
  by_cases small:p < 75
  · exact False.elim (absent (ModeratePathComponents.short_path_extension G minimum (by omega)
      (by omega) P long small))
  apply (componentFact% Erdos556External.GraphPathComponents.matching_components)
    (GraphPathComponents.outsideGraph G P)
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
  obtain ⟨q,two,Q,apart,maximal⟩:=LongestOutsidePath.exists_longest P initial apartInitial
  let x:=Q.vertex ⟨0,by omega⟩
  have sparse:=BicycleLengthBound.contacts_sparse G P absent x (fun i=>apart i ⟨0,by omega⟩)
  have exterior:=PathMaximality.outside_endpoint_bound (fun _ _ e=>e.symm) P Q apart maximal
  change outsideContacts P x ≤ q+1 at exterior
  have split:=degree_split P x
  have lower:=minimum x
  have longQ:33 ≤ q:=by omega
  exact absent (two_long_paths_extension G minimum margin bLong order pCap mCap connected
    P Q apart (by omega) longQ)

#check connected_after_deletion
#print axioms connected_after_deletion
#check components_le_two
#print axioms components_le_two
end Erdos556External.CoupledPathComponents

