module
import all C12ExteriorRecruitment
import all C12MinimalConnectivity

/-! Christian Hissibini, private. Pass from the actual minimal-graph
separator certificate and one exterior edge to an admissible shortest
connection in the deleted graph used by the clique argument. -/
namespace Erdos556External.C12MinimalExterior

open RamseyC12 SimpleGraph C12ExteriorGeodesic C12ExteriorRecruitment
set_option autoImplicit false

theorem minimum_connection_from_edge {n r : Nat} (G : Graph n) (minimal : MinimalAbove ceiling G)
    (lower : 36≤n) (upper : n≤45) (order : 2≤r)
    (label : Fin r→Fin n) (once : Function.Injective label)
    (I : Set (Fin n)) (reserved : Set (Fin r))
    (insideSize : I.ncard≤3) (reserveSize : reserved.ncard≤2)
    (labelClean : ∀ a,label a∉I) (available : ∃ a,a∉reserved)
    (reserveEdge : (I∪label '' reserved).ncard=5 →
      ∃ x∈I∪label '' reserved, ∃ y∈I∪label '' reserved,G.adj x y=true)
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
  have joinSize : (I∪label '' reserved).ncard≤5 := by
    have union := Set.ncard_union_le I (label '' reserved)
    have image : (label '' reserved).ncard≤reserved.ncard := Set.ncard_image_le
    omega
  have afterReserved := C12MinimalConnectivity.after_deleting G minimal lower upper _ joinSize reserveEdge
  have afterOne (v : Fin n) : (H.induce (I∪{v})ᶜ).Connected := by
    apply C12MinimalConnectivity.after_four G minimal lower upper
    have union := Set.ncard_union_le I ({v} : Set (Fin n))
    rw [Set.ncard_singleton] at union
    omega
  exact recruit_minimum H label once I S reserved labelClean clean exterior two twoLabels
    available afterReserved afterOne inner

#print axioms minimum_connection_from_edge

end Erdos556External.C12MinimalExterior
