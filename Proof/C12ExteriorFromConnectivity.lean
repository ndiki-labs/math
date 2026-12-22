module
import all C12ExteriorRecruitment

/-! Christian Hissibini, private. Recruit a shortest exterior connection
from connectivity after the specified vertex deletions. -/
namespace Erdos556External.C12ExteriorFromConnectivity

open RamseyC12 SimpleGraph C12ExteriorGeodesic C12ExteriorRecruitment
set_option autoImplicit false

theorem minimum_connection_from_edge {n r : Nat} (G : Graph n) (order : 2≤r)
    (label : Fin r→Fin n) (once : Function.Injective label)
    (I : Set (Fin n)) (reserved : Set (Fin r))
    (labelClean : ∀ a,label a∉I) (available : ∃ a,a∉reserved)
    (afterReserved : ((physicalGraph G).induce (I∪label '' reserved)ᶜ).Connected)
    (afterOne : ∀ v : Fin n,((physicalGraph G).induce (I∪{v})ᶜ).Connected)
    (exteriorEdge : ∃ x y : ↥((I∪Set.range label)ᶜ),
      ((physicalGraph G).induce (I∪Set.range label)ᶜ).Adj x y) :
    Nonempty (MinimumConnection ((physicalGraph G).induce (I∪Set.range label)ᶜ)
      (fun u j=>G.adj u.val (label j)=true) (·∉reserved)) := by
  classical
  let H := physicalGraph G
  let T := (I∪Set.range label)ᶜ
  let F := H.induce T
  obtain ⟨x,y,edge⟩ := exteriorEdge
  let J := F.connectedComponentMk x
  let S : Set (Fin n) := Subtype.val '' J.supp
  have xIn : x.val∈S := ⟨x,rfl,rfl⟩
  have yIn : y.val∈S := ⟨y,(ConnectedComponent.connectedComponentMk_eq_of_adj edge).symm,rfl⟩
  have two : ∃ u∈S,∃ v∈S,u≠v :=
    ⟨x.val,xIn,y.val,yIn,fun same=>edge.ne (Subtype.ext same)⟩
  have clean (u : Fin n) (hu : u∈S) : u∉I ∧ u∉Set.range label := by
    obtain ⟨z,_,rfl⟩ := hu
    exact ⟨fun h=>z.property (Or.inl h),fun h=>z.property (Or.inr h)⟩
  have exterior (u : Fin n) (hu : u∈S) (v : Fin n) (hv : v∉S) (offI : v∉I)
      (offQ : v∉Set.range label) : ¬H.Adj u v := by
    intro chord
    obtain ⟨z,hz,rfl⟩ := hu
    let w : T := ⟨v,fun any=>any.elim offI offQ⟩
    have crossing : F.Adj z w := chord
    have wIn : w∈J.supp := (ConnectedComponent.connectedComponentMk_eq_of_adj crossing).symm.trans hz
    exact hv ⟨w,wIn,rfl⟩
  let includeBlock : J.toSimpleGraph →g H.induce S := {
    toFun := fun v => ⟨v.val.val,⟨v.val,v.property,rfl⟩⟩
    map_rel' := fun edge=>edge }
  have inner : (H.induce S).Connected := by
    refine { preconnected := ?_, nonempty := ⟨⟨x.val,xIn⟩⟩ }
    intro u v
    obtain ⟨uT,uJ,ue⟩ := u.property
    obtain ⟨vT,vJ,ve⟩ := v.property
    have reach := (J.connected_toSimpleGraph ⟨uT,uJ⟩ ⟨vT,vJ⟩).map includeBlock
    have sameU : includeBlock ⟨uT,uJ⟩=u := Subtype.ext ue
    have sameV : includeBlock ⟨vT,vJ⟩=v := Subtype.ext ve
    rwa [sameU,sameV] at reach
  have twoLabels (a : Fin r) : ∃ b,b≠a := by
    by_cases zero : a.val=0
    · exact ⟨⟨1,by omega⟩,fun eq=>by have n:=congrArg Fin.val eq;change 1=a.val at n;omega⟩
    exact ⟨⟨0,by omega⟩,fun eq=>zero (congrArg Fin.val eq).symm⟩
  exact recruit_minimum H label once I S reserved labelClean clean exterior two twoLabels
    available afterReserved afterOne inner

#print axioms minimum_connection_from_edge

end Erdos556External.C12ExteriorFromConnectivity
