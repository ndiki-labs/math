module
public meta import Lean.PrivateName
import all C13ProjectedCut
import all C13NearCompleteShore

/-! Christian Hissibini, private. Lift the paths obtained from nearly complete rows to the original exterior graph. -/
namespace Erdos556External.C13ProjectedShore

open RamseyC12 C13BipartiteDefects C13ProjectedCut
open C12ShortCircumference (relation)
set_option autoImplicit false

macro "projectionExact%" name:ident : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `C13ProjectedCut name.getId))

theorem paths {n : Nat} (G : Graph n) (part : Fin n→Bool) (c : Bool)
    (U V : Finset (Fin n)) (uSide : U⊆side part c) (vSide : V⊆side part (!c))
    (largeU : 17≤U.card) (largeV : 17≤V.card)
    (rows : ∀ u∈U,V.card≤(V.filter (fun z=>G.adj u z=true)).card+2)
    {x y : Fin n} (inX : x∈U) (inY : y∈V)
    (degY : 2≤(U.filter (fun z=>G.adj y z=true)).card) :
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
  have jDegree := (projectionExact% Erdos556External.C13ProjectedCut.exact_degree)
    G embed view (!c) j U (by simpa only [Bool.not_not] using left)
  rw [Bool.not_not,atY] at jDegree
  have denseRows (t : Fin (U∪V).card) (ht : t∈side view c) :
      (side view (!c)).card≤H.degreeIn (sideList view (!c)) t+2 := by
    have memberMap : embed t∈(side view c).map embed := Finset.mem_map.mpr ⟨t,ht,rfl⟩
    have atU : embed t∈U := Eq.mp (congrArg (fun S : Finset (Fin n)=>embed t∈S) left) memberMap
    have same := (projectionExact% Erdos556External.C13ProjectedCut.exact_degree) G embed view c t V right
    rw [rightCount]
    change V.card≤(relation (G.induced embed embed.injective)).degreeIn (sideList view (!c)) t+2
    rw [same]
    exact rows (embed t) atU
  intro l lo hi odd
  obtain ⟨P⟩ := C13NearCompleteShore.routes H view c
    (by rwa [leftCount]) (by rwa [rightCount]) denseRows i j iSide jSide
    (by rwa [jDegree]) l lo hi odd
  have trace : (relation G).SimplePath l (embed i) (embed j) :=
    RamseyC9.Graph.SimplePath.liftInduced embed embed.injective P
  exact ⟨atX ▸ atY ▸ trace⟩

set_option pp.fullNames true in
#check @paths
#print axioms paths

end Erdos556External.C13ProjectedShore
