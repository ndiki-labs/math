module
import all C13PentagonOppositeRoutes
import all C12ShortCircumference

/-! Christian Hissibini, private. Project two selected shores of an
actual bipartite cut and lift every prescribed path back. Degrees of
the projected graph count exactly the neighbours in the selected
opposite shore of the original graph. -/
namespace Erdos556External.C13ProjectedCut

open RamseyC12 C12RimSplice C13BipartiteDefects C13BipartiteThreePath
open C12ShortCircumference (relation)
set_option autoImplicit false

noncomputable def label {n : Nat} (S : Finset (Fin n)) : Fin S.card ↪ Fin n where
  toFun i := (S.equivFin.symm i).val
  inj' := fun _ _ eq=>S.equivFin.symm.injective (Subtype.ext eq)

theorem belongs {n : Nat} (S : Finset (Fin n)) (i : Fin S.card) : label S i∈S :=
  (S.equivFin.symm i).property

theorem locate {n : Nat} (S : Finset (Fin n)) {x : Fin n} (hx : x∈S) :
    ∃ i,label S i=x :=
  ⟨S.equivFin ⟨x,hx⟩,congrArg Subtype.val (S.equivFin.symm_apply_apply ⟨x,hx⟩)⟩

theorem exact_side {n : Nat} (part : Fin n→Bool) (c : Bool) (U V : Finset (Fin n))
    (uSide : U⊆side part c) (vSide : V⊆side part (!c)) :
    let embed := label (U∪V)
    let view := part ∘ embed
    (side view c).map embed=U ∧ (side view (!c)).map embed=V := by
  intro embed view
  have exact (d : Bool) (A B : Finset (Fin n))
      (aSide : A⊆side part d) (bSide : B⊆side part (!d)) (all : U∪V=A∪B) :
      (side view d).map embed=A := by
    ext x
    constructor
    · intro hx
      obtain ⟨i,inside,rfl⟩ := Finset.mem_map.mp hx
      have found : embed i∈A∪B := Eq.mp (congrArg (fun S=>embed i∈S) all) (belongs (U∪V) i)
      rcases Finset.mem_union.mp found with fromA | fromB
      · exact fromA
      have one := (member view d i).mp inside
      have other := (member part (!d) (embed i)).mp (bSide fromB)
      change part (embed i)=d at one
      cases d <;> cases one.symm.trans other
    intro hx
    have included : x∈U∪V := all.symm ▸ Finset.mem_union_left B hx
    obtain ⟨i,atX⟩ := locate (U∪V) included
    refine Finset.mem_map.mpr ⟨i,(member view d i).mpr ?_,atX⟩
    change part (label (U∪V) i)=d
    rw [atX]
    exact (member part d x).mp (aSide hx)
  exact ⟨exact c U V uSide vSide rfl,
    exact (!c) V U vSide (by simpa only [Bool.not_not] using uSide) (Finset.union_comm U V)⟩

private theorem exact_degree {n m : Nat} (G : Graph n) (embed : Fin m ↪ Fin n)
    (part : Fin m→Bool) (c : Bool) (i : Fin m) (V : Finset (Fin n))
    (chosen : (side part (!c)).map embed=V) :
    (relation (G.induced embed embed.injective)).degreeIn (sideList part (!c)) i=
      (V.filter (fun y=>G.adj (embed i) y=true)).card := by
  let H := relation (G.induced embed embed.injective)
  let N := neighbors H part c i
  have edges : N.map embed=V.filter (fun y=>G.adj (embed i) y=true) := by
    ext y
    constructor
    · intro hy
      obtain ⟨j,hj,rfl⟩ := Finset.mem_map.mp hy
      obtain ⟨sideJ,link⟩ := neighbors_spec.mp hj
      rw [←chosen]
      exact Finset.mem_filter.mpr ⟨Finset.mem_map.mpr ⟨j,sideJ,rfl⟩,link⟩
    intro hy
    obtain ⟨inV,link⟩ := Finset.mem_filter.mp hy
    rw [←chosen] at inV
    obtain ⟨j,sideJ,rfl⟩ := Finset.mem_map.mp inV
    exact Finset.mem_map.mpr ⟨j,neighbors_spec.mpr ⟨sideJ,link⟩,rfl⟩
  rw [←edges,Finset.card_map,neighbors_card]

theorem paths {n : Nat} (G : Graph n) (part : Fin n→Bool) (c : Bool)
    (proper : ∀ i j,(relation G).Adj i j→part i≠part j)
    (U V : Finset (Fin n)) (uSide : U⊆side part c) (vSide : V⊆side part (!c))
    (largeU : 17≤U.card) (largeV : 17≤V.card)
    (density : U.card*V.card≤(G.induced (label (U∪V)) (label (U∪V)).injective).edgeCount+10)
    {x y : Fin n} (inX : x∈U) (inY : y∈V)
    (degX : 4≤(V.filter (fun z=>G.adj x z=true)).card)
    (degY : 5≤(U.filter (fun z=>G.adj y z=true)).card) :
    ∀ l : Nat,7≤l → l≤11 → l%2=1 → Nonempty ((relation G).SimplePath l x y) := by
  let embed := label (U∪V)
  let view := part ∘ embed
  let H := relation (G.induced embed embed.injective)
  obtain ⟨left,right⟩ := exact_side part c U V uSide vSide
  have leftCount := congrArg Finset.card left
  have rightCount := congrArg Finset.card right
  rw [Finset.card_map] at leftCount rightCount
  change (side view c).card=U.card at leftCount
  change (side view (!c)).card=V.card at rightCount
  obtain ⟨i,atX⟩ := locate (U∪V) (Finset.mem_union_left V inX)
  obtain ⟨j,atY⟩ := locate (U∪V) (Finset.mem_union_right U inY)
  change embed i=x at atX
  change embed j=y at atY
  have iSide : i∈side view c := (member view c i).mpr (by
    change part (embed i)=c
    rw [atX]
    exact (member part c x).mp (uSide inX))
  have jSide : j∈side view (!c) := (member view (!c) j).mpr (by
    change part (embed j)=!c
    rw [atY]
    exact (member part (!c) y).mp (vSide inY))
  have iDegree := exact_degree G embed view c i V right
  have jDegree := exact_degree G embed view (!c) j U (by simpa only [Bool.not_not] using left)
  rw [atX] at iDegree
  rw [Bool.not_not,atY] at jDegree
  have lower : (side view c).card*(side view (!c)).card≤H.edgeCount+10 := by
    rw [leftCount,rightCount]
    exact (C12ShortCircumference.edge_count (G.induced embed embed.injective)) ▸ density
  intro l lo hi odd
  obtain ⟨P⟩ := C13PentagonOppositeRoutes.paths H view c (fun a b ab=>proper _ _ ab)
    (by rwa [leftCount]) (by rwa [rightCount]) lower i j iSide jSide
    (by rwa [iDegree]) (by rwa [jDegree]) l lo hi odd
  have trace : (relation G).SimplePath l (embed i) (embed j) :=
    RamseyC9.Graph.SimplePath.liftInduced embed embed.injective P
  exact ⟨atX ▸ atY ▸ trace⟩

set_option pp.fullNames true in
#check @paths
#print axioms paths

end Erdos556External.C13ProjectedCut
