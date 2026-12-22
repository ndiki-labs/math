module
public meta import Lean.PrivateName
import all Erdos556External.ThreeSegmentBalancedGrowth
import all Erdos556External.ActualExteriorComponents26
import Lean

/-! Christian Hissibini, private. Recruit the same actual exterior block,
its rooted paths and all twenty-five disjoint linkages. The only modified
coefficient is the second three-segment comparison. -/
namespace Erdos556External.ActualExteriorBalancedRoutes

open SimpleGraph Erdos556.OddWindows PathExtension TwoPathExtension
open scoped Classical
universe u
set_option autoImplicit false

macro "fixedRouteFact%" name:ident : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `Erdos556External.ThreeSegmentBlock26 name.getId))

/-- Physical linkage is recruited from deletion-connectivity. The block's
rooted paths are an explicit upstream graph premise, not a supplied return. -/
theorem extend_from_block {V : Type u} [Fintype V] {p δ b : Nat}
    (G : SimpleGraph V) (minimum : ∀ v,δ≤degree G.Adj v)
    (margin : Fintype.card V+4*b≤4*δ+15) (bLong : 20≤b)
    (balance : 7*p+180<3*Fintype.card V+36*b)
    (connected : ∀ S : Set V,S.ncard<25 → (G.induce Sᶜ).Connected)
    (P : Path G.Adj (p+1)) (pLong : 61≤p)
    (B : Finset V) (blockSize : 25≤B.card)
    (outside : ∀ i,P.vertex i∉B)
    (rooted : ∀ x∈B,∀ y∈B,x≠y →
      ∃ q : Nat,3≤q ∧ ∃ Q : Path G.Adj (q+1),
        Q.vertex ⟨0,by omega⟩=x ∧ Q.vertex ⟨q,by omega⟩=y ∧ ∀ t,Q.vertex t∈B) :
    Extends P := by
  classical
  let A : Finset V:=Finset.univ.image P.vertex
  have sizeA : A.card=p+1 := by
    simp only [A,Finset.card_image_of_injective _ P.injective,Finset.card_univ,Fintype.card_fin]
  obtain ⟨a,b,injectA,injectB,length,paths,valid,disjoint⟩:=
    RoutePathTransport.recruit_indexed G 25 connected A B (by omega) blockSize
  have onP (r : Fin 25) : ∃ i : Fin (p+1),P.vertex i=a r := by
    obtain ⟨i,_,same⟩:=Finset.mem_image.mp (valid r).1
    exact ⟨i,same⟩
  let f : Fin 25 → Fin (p+1):=fun r=>Classical.choose (onP r)
  have realizes (r : Fin 25) : P.vertex (f r)=a r:=Classical.choose_spec (onP r)
  have injF : Function.Injective f := by
    intro r s same
    apply injectA
    exact (realizes r).symm.trans ((congrArg P.vertex same).trans (realizes s))
  obtain ⟨i,j,separated,close⟩:=(fixedRouteFact% Erdos556External.ThreeSegmentBlock26.select_departures) f injF
  have different : i≠j := by intro same;subst j;omega
  obtain ⟨q,long,Q,first,last,inside⟩:=rooted (b i) (valid i).2.1 (b j) (valid j).2.1
    (fun same=>different (injectB same))
  have apart : ∀ i j,P.vertex i≠Q.vertex j := by
    intro i j same
    apply outside i
    rw [same]
    exact inside j
  have start (r : Fin 25) : (paths r).vertex ⟨0,by omega⟩=P.vertex (f r) :=
    (valid r).2.2.1.trans (realizes r).symm
  have cleanP (r : Fin 25) : ∀ t s,(paths r).vertex t=P.vertex s →
      (paths r).vertex t=P.vertex (f r) := by
    intro t s same
    have member : (paths r).vertex t∈A := by
      rw [same]
      exact Finset.mem_image.mpr ⟨s,Finset.mem_univ _,rfl⟩
    exact ((valid r).2.2.2.2.1 t member).trans (realizes r).symm
  have cleanQA : ∀ t s,(paths i).vertex t=Q.vertex s → (paths i).vertex t=Q.vertex ⟨0,by omega⟩ := by
    intro t s same
    have member : (paths i).vertex t∈B := by rw [same];exact inside s
    exact ((valid i).2.2.2.2.2 t member).trans first.symm
  have cleanQB : ∀ t s,(paths j).vertex t=Q.vertex s → (paths j).vertex t=Q.vertex ⟨q,by omega⟩ := by
    intro t s same
    have member : (paths j).vertex t∈B := by rw [same];exact inside s
    exact ((valid j).2.2.2.2.2 t member).trans last.symm
  obtain ⟨n,longR,R,rapart,enter,leave⟩:=CompatibleExteriorRoute.from_two_routes
    (fun _ _ e=>e.symm) P Q apart (f i) (f j) ⟨0,by omega⟩ ⟨q,by omega⟩
    (paths i) (paths j) (start i) ((valid i).2.2.2.1.trans first.symm)
    (start j) ((valid j).2.2.2.1.trans last.symm) (cleanP i) (cleanP j)
    cleanQA cleanQB (disjoint i j different) (Or.inl (by simpa using long))
  exact ThreeSegmentBalancedGrowth.extend_from_any_exterior_route G minimum margin bLong balance
    P R rapart (f i) (f j) pLong longR separated close enter leave


theorem components_le_two {V : Type u} [Fintype V] {p δ b : Nat}
    (G : SimpleGraph V) (minimum : ∀ v,δ≤degree G.Adj v)
    (margin : Fintype.card V+4*b≤4*δ+15) (bLong : 20≤b)
    (balance : 7*p+180<3*Fintype.card V+36*b)
    (connected : ∀ S : Set V,S.ncard<25 → (G.induce Sᶜ).Connected)
    (P : Path G.Adj (p+1)) (pLong : 61≤p)
    (contactMargin : p+106≤4*δ) (absent : ¬Extends P) :
    ∀ v : Outside P,Nat.card {w : Outside P //
      (GraphPathComponents.outsideGraph G P).Reachable v w}≤2 := by
  classical
  rcases ActualExteriorBlock26.recruit G minimum P contactMargin absent with present|small
  · obtain ⟨D⟩:=present
    let labels : Fin D.order → V:=fun i=>(D.labels i).val
    have injective : Function.Injective labels := by
      intro i j same
      exact D.injective (Subtype.ext same)
    let B : Finset V:=Finset.univ.image labels
    have size : B.card=D.order := by
      simp only [B,Finset.card_image_of_injective _ injective,Finset.card_univ,Fintype.card_fin]
    have outside : ∀ k,P.vertex k∉B := by
      intro k member
      obtain ⟨i,_,same⟩:=Finset.mem_image.mp member
      exact (D.labels i).property k same.symm
    have rooted : ∀ x∈B,∀ y∈B,x≠y →
        ∃ q : Nat,3≤q ∧ ∃ Q : Path G.Adj (q+1),
          Q.vertex ⟨0,by omega⟩=x ∧ Q.vertex ⟨q,by omega⟩=y ∧ ∀ t,Q.vertex t∈B := by
      intro x hx y hy different
      obtain ⟨i,_,rfl⟩:=Finset.mem_image.mp hx
      obtain ⟨j,_,rfl⟩:=Finset.mem_image.mp hy
      have indices : i≠j:=fun same=>different (congrArg labels same)
      obtain ⟨q,long,Q,first,last⟩:=RootedThreePaths26.rooted_in_dense_block D.large
        D.graph D.connected D.dense i j indices
      let R : Path G.Adj (q+1):={
        vertex:=labels ∘ Q.vertex
        injective:=injective.comp Q.injective
        step:=fun t=>(D.edges _ _).mp (Q.step t) }
      refine ⟨q,long,R,congrArg labels first,congrArg labels last,?_⟩
      intro t
      exact Finset.mem_image.mpr ⟨Q.vertex t,Finset.mem_univ _,rfl⟩
    have blockSize : 25≤B.card:=by rw [size];have large:=D.large;omega
    exact False.elim (absent (extend_from_block G minimum margin bLong
      balance connected P pLong B blockSize outside rooted))
  · exact small


#print axioms components_le_two

end Erdos556External.ActualExteriorBalancedRoutes
