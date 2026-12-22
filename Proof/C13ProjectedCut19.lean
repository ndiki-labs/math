module
public meta import Lean.PrivateName
import all C13ProjectedCut
import all C13PentagonOpposite19

/-! Christian Hissibini, private. Lift the paths obtained in the full retained cut with
nineteen missing edges to the original exterior graph. -/
namespace Erdos556External.C13ProjectedCut19

open RamseyC12 C13BipartiteDefects C13ProjectedCut
open C12ShortCircumference (relation)
set_option autoImplicit false

macro "projectionExact%" name:ident : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `C13ProjectedCut name.getId))

theorem paths {n : Nat} (G : Graph n) (part : Fin n→Bool) (c : Bool)
    (proper : ∀ i j,(relation G).Adj i j→part i≠part j)
    (U V : Finset (Fin n)) (uSide : U⊆side part c) (vSide : V⊆side part (!c))
    (largeU : 17≤U.card) (largeV : 17≤V.card)
    (density : U.card*V.card≤(G.induced (label (U∪V)) (label (U∪V)).injective).edgeCount+19)
    {x y : Fin n} (inX : x∈U) (inY : y∈V)
    (degX : 5≤(V.filter (fun z=>G.adj x z=true)).card)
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
  have iDegree := (projectionExact% Erdos556External.C13ProjectedCut.exact_degree) G embed view c i V right
  have jDegree := (projectionExact% Erdos556External.C13ProjectedCut.exact_degree) G embed view (!c) j U (by simpa only [Bool.not_not] using left)
  rw [atX] at iDegree
  rw [Bool.not_not,atY] at jDegree
  have lower : (side view c).card*(side view (!c)).card≤H.edgeCount+19 := by
    rw [leftCount,rightCount]
    exact (C12ShortCircumference.edge_count (G.induced embed embed.injective)) ▸ density
  intro l lo hi odd
  obtain ⟨P⟩ := C13PentagonOpposite19.paths H view c (fun a b ab=>proper _ _ ab)
    (by rwa [leftCount]) (by rwa [rightCount]) lower i j iSide jSide
    (by rwa [iDegree]) (by rwa [jDegree]) l lo hi odd
  have trace : (relation G).SimplePath l (embed i) (embed j) :=
    RamseyC9.Graph.SimplePath.liftInduced embed embed.injective P
  exact ⟨atX ▸ atY ▸ trace⟩

set_option pp.fullNames true in
#check @paths
#print axioms paths

end Erdos556External.C13ProjectedCut19
