module
public meta import Lean.PrivateName
import all C13LateTwoWindowLedger
import all C13Order48RemovedClosure

/-! Christian Hissibini, private. At deficit at most 28, route through the bipartite
remainder of the actual two-pentagon cut, including a low-degree exception. -/
namespace Erdos556External.C13Order48PairLow

open RamseyC12 C12RostaFrame C12RostaRed C13ShortestOddRim
open C12ShortCircumference (relation edge_count)
open C13BipartiteDefects (side sideList size_sum oriented defects)
open C13RimCutContacts (count)
open C13PentagonPartitionBudget (image block)
open C13PartitionEdgeLedger (directed)
open C13Order47AttachmentSums (charge cap)
open C13Order48ShortSplice (SameSix Across)
open scoped BigOperators
set_option autoImplicit false
set_option maxRecDepth 16384

macro "terminalRow48%" name:ident : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `C13BipartiteDefects name.getId))
private noncomputable local instance {i : Type} [Fintype i] : Fintype (Option i) :=
  C13PentagonPartitionBudget.optionFintype

theorem cover_graph {n m : Nat} {G : Graph n} (P : Fin 2→Rim G 5) (L : Fin m ↪ Fin n)
    (cover : (Finset.univ : Finset (Option (Fin 2))).biUnion (block P L)=Finset.univ) :
    ∀ z,z∈Set.range (P 0).vertices ∨ z∈Set.range (P 1).vertices ∨ z∈Set.range L := by
  classical
  intro z
  have inUnion : z∈(Finset.univ : Finset (Option (Fin 2))).biUnion (block P L) := by
    rw [cover];exact Finset.mem_univ _
  obtain ⟨i,_,atI⟩ := Finset.mem_biUnion.mp inUnion
  cases i with
  | none =>
    obtain ⟨j,_,h⟩ := Finset.mem_map.mp atI
    exact Or.inr (Or.inr ⟨j,h⟩)
  | some i =>
    obtain ⟨j,_,h⟩ := Finset.mem_map.mp atI
    have casesTwo : ∀ i : Fin 2,i=0 ∨ i=1 := by decide +kernel
    rcases casesTwo i with rfl|rfl
    · exact Or.inl ⟨j,h⟩
    exact Or.inr (Or.inl ⟨j,h⟩)

private theorem same_route {m : Nat} (H : RamseyC9.Graph m) (part : Fin m→Bool)
    (proper : ∀ x y,H.Adj x y→part x≠part y)
    (sizes : ∀ c,17≤(side part c).card)
    (spent : ∀ c,(∑ z∈side part c,(defects H part c z).card)≤30)
    {x y : Fin m} (ne : x≠y) (same : part x=part y)
    (dx : 3≤H.degreeIn (sideList part (!(part x))) x)
    (dy : 3≤H.degreeIn (sideList part (!(part y))) y) : SameSix H x y := by
  let c := part x
  have hx : x∈side part c := (C13BipartiteDefects.member part c x).mpr rfl
  have hy : y∈side part c := (C13BipartiteDefects.member part c y).mpr same.symm
  exact C13Order48ReservedRoutes.same_shore H part c proper (sizes c) (sizes (!c))
    (spent c) (spent (!c)) hx hy ne dx (by simpa only [←same] using dy)

private theorem across_route {m : Nat} (H : RamseyC9.Graph m) (part : Fin m→Bool)
    (sizes : ∀ c,17≤(side part c).card)
    (spent : ∀ c,(∑ z∈side part c,(defects H part c z).card)≤30)
    {x y : Fin m} (different : part x≠part y)
    (dx : 3≤H.degreeIn (sideList part (!(part x))) x)
    (dy : 3≤H.degreeIn (sideList part (!(part y))) y) :
    ∀ l,5≤l→l≤11→l%2=1→Nonempty (H.SimplePath l x y) := by
  let c := part x
  have hx : x∈side part c := (C13BipartiteDefects.member part c x).mpr rfl
  have bool : ∀ a b : Bool,a≠b→b= !a := by decide +kernel
  have eq : part y= !c := bool _ _ different
  have hy : y∈side part (!c) := (C13BipartiteDefects.member part (!c) y).mpr eq
  exact C13Order48ReservedRoutes.opposite_shores H part c (sizes c) (sizes (!c))
    (spent c) (spent (!c)) hx hy dx (by simpa only [eq,Bool.not_not] using dy)

theorem low {m : Nat} (G : Graph 48) (P Q : Rim G 5) (F : Fin m ↪ Fin 48)
    (two : (relation G).IsTwoConnected)
    (cover : ∀ z,z∈Set.range P.vertices ∨ z∈Set.range Q.vertices ∨ z∈Set.range F)
    (apart : Disjoint (Set.range P.vertices) (Set.range Q.vertices))
    (pc : Disjoint (Set.range P.vertices) (Set.range F)) (qc : Disjoint (Set.range Q.vertices) (Set.range F))
    (short : MissingShorterOdd G 5) (avoid : ¬G.ContainsCycle 13)
    (part : Fin m→Bool) (c : Bool) (proper : ∀ x y,(relation (G.induced F F.injective)).Adj x y→part x≠part y)
    (shape : ((side part c).card=18 ∧ (side part (!c)).card=20) ∨
      ((side part c).card=19 ∧ (side part (!c)).card=19)) (room : 2≤m)
    (debt : (side part c).card*(side part (!c)).card-(G.induced F F.injective).edgeCount≤28)
    (dense : 391≤G.edgeCount) (cut : count P Q≤10)
    (physical : G.edgeCount≤(G.induced F F.injective).edgeCount+10+count P Q+
      (∑ x,(charge P F x+charge Q F x))) : False := by
  classical
  let J := G.induced F F.injective
  let H := relation J
  let a := (side part c).card
  let b := (side part (!c)).card
  have hEdges : H.edgeCount=J.edgeCount := edge_count _
  have sizesAll (s : Bool) : 18≤(side part s).card := by
    have h : 18≤a ∧ 18≤b := by rcases shape with h|h <;> omega
    have alts : ∀ s c : Bool,s=c ∨ s= !c := by decide +kernel
    rcases alts s c with rfl|rfl
    · exact h.1
    exact h.2
  have sizeBounds (s : Bool) : (side part s).card≤20 := by
    have h : a≤20 ∧ b≤20 := by rcases shape with h|h <;> omega
    have alts : ∀ s c : Bool,s=c ∨ s= !c := by decide +kernel
    rcases alts s c with rfl|rfl
    · exact h.1
    exact h.2
  have products (s : Bool) : (side part s).card*(side part (!s)).card=a*b := by
    have alts : ∀ s c : Bool,s=c ∨ s= !c := by decide +kernel
    rcases alts s c with rfl|rfl
    · rfl
    rw [Bool.not_not]
    exact Nat.mul_comm _ _
  have debtAll (s : Bool) : (side part s).card*(side part (!s)).card-H.edgeCount≤28 := by
    rw [products,hEdges];exact debt
  have original (s : Bool) : (∑ x∈side part s,(defects H part s x).card)≤30 := by
    have h := oriented H part proper s
    have d := debtAll s
    omega
  by_cases bad : ∃ x : Fin m,H.degreeIn (sideList part (!(part x))) x≤2
  · obtain ⟨w,low⟩ := bad
    let K := C13Order48PruneVertex.prune H w
    obtain ⟨bills,degrees⟩ := C13Order48PruneVertex.survivors H part proper sizesAll debtAll w low
    have properK : ∀ x y,K.Adj x y→part x≠part y :=
      fun x y h=>proper x y ((C13Order48PruneVertex.adj H w x y).mp h).1
    have same {x y : Fin m} (hx : x≠w) (hy : y≠w) (ne : x≠y) (s : part x=part y) :
        SameSix K x y :=
      same_route K part properK (fun c=>(by decide : 17≤18).trans (sizesAll c)) bills ne s (degrees x hx) (degrees y hy)
    have cross {x y : Fin m} (hx : x≠w) (hy : y≠w) (ne : part x≠part y) :
        ∀ l,5≤l→l≤11→l%2=1→Nonempty (K.SimplePath l x y) :=
      across_route K part (fun c=>(by decide : 17≤18).trans (sizesAll c)) bills ne (degrees x hx) (degrees y hy)
    have shortPaths {x y : Fin m} (hx : x≠w) (hy : y≠w) (ne : x≠y) (same : part x=part y) :
        ∀ l,2≤l→l≤4→l%2=0→Nonempty (K.SimplePath l x y) :=
      C13Order48PruneVertex.short_same H part (part x) (sizesAll _) (sizesAll _) w (bills _)
        ((C13BipartiteDefects.member _ _ _).mpr rfl) ((C13BipartiteDefects.member _ _ _).mpr same.symm)
        ne hx hy
    have productCap : a*b≤361 := by
      change (side part c).card*(side part (!c)).card≤361
      rcases shape with ⟨ha,hb⟩|⟨ha,hb⟩ <;> rw [ha,hb] <;> decide
    have wLoss := (terminalRow48% Erdos556External.C13BipartiteDefects.row_total) H part (part w) w
    have big := sizesAll (!(part w))
    have dW : 16≤(defects H part (part w) w).card := by omega
    have present := oriented H part proper (part w)
    rw [products,hEdges] at present
    have paid := Finset.single_le_sum (s:=side part (part w))
      (fun z _=>Nat.zero_le (defects H part (part w) z).card)
      ((C13BipartiteDefects.member part (part w) w).mpr rfl)
    have edgeBound : J.edgeCount≤345 := by omega
    exact C13Order48RemovedClosure.excludes G P Q F two cover apart pc qc short avoid part sizeBounds room w
      dense edgeBound cut physical @same @cross @shortPaths
  have degrees (x : Fin m) : 3≤H.degreeIn (sideList part (!(part x))) x := by
    by_contra! no
    exact bad ⟨x,by omega⟩
  have same {x y : Fin m} (ne : x≠y) (s : part x=part y) : SameSix H x y :=
    same_route H part proper (fun c=>(by decide : 17≤18).trans (sizesAll c)) original ne s (degrees x) (degrees y)
  have acrossGiven {x y : Fin m} (ne : part x≠part y) : ∀ l,5≤l→l≤11→l%2=1→Nonempty (H.SimplePath l x y) :=
    across_route H part (fun c=>(by decide : 17≤18).trans (sizesAll c)) original ne (degrees x) (degrees y)
  have options {x y : Fin m} (ne : x≠y) :
      C13TerminalPentagonAnchors.ReturnOptions H x y := by
    by_cases eq : part x=part y
    · exact Or.inl ⟨same ne eq 8 (by decide) (by decide) (by decide),same ne eq 10 (by decide) (by decide) (by decide)⟩
    exact Or.inr (fun l lo hi parity=>acrossGiven eq l (by omega) hi parity)
  apply C13Order48TwoConnectedRims.without_deletion G P Q F two cover apart pc qc room avoid @options
  intro x y ne
  by_cases eq : part x=part y
  · exact Or.inl (same ne eq)
  exact Or.inr (fun l lo hi par=>acrossGiven eq l lo (by omega) par)

#print axioms cover_graph
#print axioms low
end Erdos556External.C13Order48PairLow
