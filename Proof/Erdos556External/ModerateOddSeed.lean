module
public meta import Lean.PrivateName
import all Erdos556External.InitialShortBicycle
import all Erdos556External.LayerRoutes

/-! Private candidate, Christian Hissibini. Necessary upstream use of
BFG3.1/short initial bicycle for the variable odd ramp. Reuse accepted
general C9 shortest-cycle lemmas and the actual short native path. The
used margins are +8 (base) and +40 (seed); deletion connectivity through
seven vertices remains explicit, rather than silently assumed recruited.
The path framing reuses Route.prepend/append, without copying join proofs. -/
namespace Erdos556External.ModerateOddSeed
open SimpleGraph Erdos556.OddWindows
open GraphBicycles ActualOddBase ActualCoreComponents
open TwoPathExtension (Outside degree outsideContacts)
open scoped Classical
universe u
set_option autoImplicit false

macro "seedFact%" name:ident : term =>
 pure (Lean.mkIdent (Lean.mkPrivateNameCore `Erdos556External.InitialShortBicycle name.getId))

theorem shortest_candidates {n δ g:Nat} (G:RamseyC9.Graph n)
    (minimum:∀v,δ ≤ G.degreeIn (List.finRange n) v) (dense:n+8 ≤ 4*δ)
    (C:ShortestCycle G g):g=3 ∨ g=5 ∨ g=7 := by
  have lower:=((c9General% RamseyC9.Graph.ShortestOddCycle.lengthGe) C)
  have odd:=((c9General% RamseyC9.Graph.ShortestOddCycle.odd) C)
  have small:g ≤ 7 := by
    by_contra large
    have nine:9 ≤ g:=by omega
    have bound:((δ-2)+2)*g ≤ 2*n:=
      (c9General% RamseyC9.Graph.ShortestOddCycle.degree_le_twice_order) C
        (by omega) (by intro v;have h:=minimum v;omega)
    have restore:δ-2+2=δ:=by omega
    rw [restore] at bound
    have many:=Nat.mul_le_mul_left δ nine
    omega
  omega

theorem base_or_bipartite {V:Type u} [Fintype V] {δ:Nat} (G:SimpleGraph V)
    (minimum:∀v,δ ≤ degree G.Adj v) (dense:Fintype.card V+8 ≤ 4*δ):
    (∃part:V → Bool,∀x y,G.Adj x y → part x≠part y) ∨
      ∃t:Nat,Nonempty (OddBase G t) := by
  classical
  let e:=Fintype.equivFin V
  by_cases bipartite:(labelled G).Bipartite
  · obtain ⟨part,proper⟩:=bipartite
    left
    refine ⟨fun v=>part (e v),?_⟩
    intro x y edge
    apply proper (e x) (e y)
    simpa only [labelled,e,Equiv.symm_apply_apply] using edge
  · obtain ⟨g,⟨C⟩⟩:=
      (c9General% RamseyC9.Graph.shortestOddCycle_of_nonbipartite) bipartite
    have actualDegree:∀v,δ ≤ (labelled G).degreeIn (List.finRange (Fintype.card V)) v:=by
      intro v
      rw [labelled_degree]
      exact minimum _
    have choices:=shortest_candidates (labelled G) actualDegree dense C
    right
    rcases choices with rfl|rfl|rfl
    · exact ⟨1,⟨of_shortest G 1 (by decide) (by decide) C⟩⟩
    · exact ⟨2,⟨of_shortest G 2 (by decide) (by decide) C⟩⟩
    · exact ⟨3,⟨of_shortest G 3 (by decide) (by decide) C⟩⟩

theorem short_bicycle {V:Type u} [Fintype V] {δ t:Nat} (G:SimpleGraph V)
    (minimum:∀v,δ ≤ degree G.Adj v) (dense:Fintype.card V+40 ≤ 4*δ)
    (connected:∀S:Set V,S.ncard < 8 → (G.induce Sᶜ).Connected)
    (T:OddBase G t):∃p:Nat,p ≤ 10 ∧ Nonempty (Bicycle T p) := by
  classical
  let D:=InitialShortBicycle.baseVertices T
  have count:D.ncard=2*t+1:=InitialShortBicycle.baseVertices_card T
  have seven:D.ncard ≤ 7:=by have h:=T.small;omega
  have minimum':∀z:↥(Dᶜ),δ-D.ncard ≤ degree (G.induce Dᶜ).Adj z := by
    intro z
    have old:=minimum z.val
    have lost:=degree_after_deletion G D z
    omega
  have order:=complement_order D
  have dense':Fintype.card ↥(Dᶜ) < 4*(δ-D.ncard):=by omega
  have connected':(G.induce Dᶜ).Connected:=connected D (by omega)
  let u:=T.path.vertex ⟨0,by omega⟩
  let v:=T.path.vertex ⟨t,by omega⟩
  have uv:u≠v := by
    intro same
    have indices:=congrArg Fin.val (T.path.injective same)
    change 0=t at indices
    have h:=T.positive
    omega
  have many (a:V):2 ≤ outsideContacts T.path a := by
    have split:=TwoPathExtension.degree_split T.path a
    have contact:=TwoPathExtension.contacts_bound T.path a
    have min:=minimum a
    have cap:=T.small
    omega
  let X:={x:Outside T.path // G.Adj u x.val}
  let Y:={y:Outside T.path // G.Adj v y.val}
  obtain ⟨x⟩:Nonempty X:=Fintype.card_pos_iff.mp (by exact lt_of_lt_of_le (by decide:0<2) (many u))
  obtain ⟨y,different⟩:=(seedFact% Erdos556External.InitialShortBicycle.exists_value_ne)
    (fun y:Y=>y.val.val) (by intro a b same;exact Subtype.ext (Subtype.ext same)) (many v) x.val.val
  let xD:↥(Dᶜ):=⟨x.val.val,by rintro ⟨i,same⟩;exact x.val.property i same⟩
  let yD:↥(Dᶜ):=⟨y.val.val,by rintro ⟨i,same⟩;exact y.val.property i same⟩
  have differentD:xD≠yD:=by intro same;exact different (congrArg Subtype.val same).symm
  obtain ⟨q,bound,Q,firstQ,lastQ⟩:=ShortNativePaths.between (G.induce Dᶜ) minimum' dense' connected' xD yD
  have positive:1 ≤ q := by
    by_contra absent
    have index:(⟨0,by omega⟩:Fin (q+1))=⟨q,by omega⟩:=Fin.ext (by omega)
    exact differentD (firstQ.symm.trans ((congrArg Q.vertex index).trans lastQ))
  let pool:List V:=(Finset.univ:Finset ↥(Dᶜ)).toList.map Subtype.val
  have outside:∀z∈pool,z∉D := by
    intro z member
    obtain ⟨w,_,same⟩:=List.mem_map.mp member
    exact same ▸ w.property
  let route:LayerRoutes.Route G.Adj pool q x.val.val y.val.val :=
    { path:={
        vertex:=fun i=>(Q.vertex i).val
        injective:=by intro i j same;exact Q.injective (Subtype.ext same)
        step:=by intro i;exact Q.step i }
      starts:=congrArg Subtype.val firstQ
      ends:=congrArg Subtype.val lastQ
      inside:=by intro i;exact List.mem_map.mpr ⟨Q.vertex i,by simp,rfl⟩ }
  have uIn:u∈D:=⟨⟨0,by omega⟩,rfl⟩
  have vIn:v∈D:=⟨⟨t,by omega⟩,rfl⟩
  have uFresh:u∉pool:=fun member=>outside u member uIn
  have vFresh:v∉u::pool := by
    intro member
    rcases List.mem_cons.mp member with same|old
    · exact uv same.symm
    · exact outside v old vIn
  let framed:=(route.prepend u uFresh x.property).append v vFresh y.property.symm
  let B:Bicycle T (q+1+1):=
    { long:=by omega
      standard:=framed.path
      first:=framed.starts
      last:=framed.ends
      clean:=by
        intro i j same
        have member:=framed.inside i
        rw [same] at member
        rcases List.mem_cons.mp member with atV|rest
        · right
          have equal:=T.path.injective atV
          exact congrArg Fin.val equal
        · rcases List.mem_cons.mp rest with atU|old
          · left
            have equal:=T.path.injective atU
            exact congrArg Fin.val equal
          · exact False.elim (outside _ old ⟨j,rfl⟩) }
  exact ⟨q+1+1,by omega,⟨B⟩⟩

#check base_or_bipartite
#print axioms base_or_bipartite
#check short_bicycle
#print axioms short_bicycle
end Erdos556External.ModerateOddSeed
