module
public meta import Lean.PrivateName
import all C13Order48PairLow

/-! Christian Hissibini, private. Use the actual prescribed routes
in the dense order-49 bipartite remainder when all vertices have
three neighbours. Reuse the order-48 two-rim closure. -/
namespace Erdos556External.C13Order49TwoPentagonLow

open RamseyC12 C12RostaFrame C13ShortestOddRim
open C12ShortCircumference (relation edge_count)
open C13BipartiteDefects (side sideList defects oriented)
open C13Order48ShortSplice (SameSix)
open scoped BigOperators

set_option autoImplicit false

macro "lowRouteFact%" name:ident : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `C13Order48PairLow name.getId))

macro "lowDegreeFact%" name:ident : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `C13BipartiteDefects name.getId))

noncomputable local instance : Fintype (Option (Fin 2)) :=
  C13PentagonPartitionBudget.optionFintype

theorem excludes_under_degree {m : Nat} (G : Graph 49) (F : Fin m ↪ Fin 49)
    (short : MissingShorterOdd G 5) (avoid : ¬G.ContainsCycle 13)
    (two : (relation G).IsTwoConnected)
    (part : Fin m→Bool) (c : Bool)
    (proper : ∀ x y,(relation (G.induced F F.injective)).Adj x y→part x≠part y)
    (left : (side part c).card=19) (right : (side part (!c)).card=20)
    (P : Fin 2→Rim G 5)
    (apart : ∀ {i j}, i≠j → Disjoint (Set.range (P i).vertices) (Set.range (P j).vertices))
    (clean : ∀ i,Disjoint (Set.range (P i).vertices) (Set.range F))
    (cover : (Finset.univ : Finset (Option (Fin 2))).biUnion (C13PentagonPartitionBudget.block P F)=Finset.univ)
    (budget : 380-(G.induced F F.injective).edgeCount≤30)
    (degree : ∀ x : Fin m,3≤(relation (G.induced F F.injective)).degreeIn (sideList part (!(part x))) x) :
    False := by
  classical
  let H := relation (G.induced F F.injective)
  have alternative : ∀ x y : Bool,x=y ∨ x= !y := by decide +kernel
  have stock (b : Bool) : 17≤(side part b).card := by
    rcases alternative b c with rfl|rfl <;> omega
  have bills (b : Bool) : (∑ x∈side part b,(defects H part b x).card)≤30 := by
    have bill := oriented H part proper b
    have edges : H.edgeCount=(G.induced F F.injective).edgeCount := edge_count _
    rcases alternative b c with rfl|rfl
    · rw [edges,left,right] at bill
      omega
    rw [edges,Bool.not_not,left,right] at bill
    omega
  have mStock : 2≤m := by have h := C13BipartiteDefects.size_sum part c;omega
  have same {x y : Fin m} (ne : x≠y) (h : part x=part y) : SameSix H x y :=
    (lowRouteFact% Erdos556External.C13Order48PairLow.same_route)
      H part proper stock bills ne h (degree x) (degree y)
  have cross {x y : Fin m} (ne : part x≠part y) :
      ∀ l,5≤l → l≤11 → l%2=1 → Nonempty (H.SimplePath l x y) :=
    (lowRouteFact% Erdos556External.C13Order48PairLow.across_route)
      H part stock bills ne (degree x) (degree y)
  have options {x y : Fin m} (ne : x≠y) : C13TerminalPentagonAnchors.ReturnOptions H x y := by
    by_cases h : part x=part y
    · exact Or.inl ⟨same ne h 8 (by decide) (by decide) (by decide),
                    same ne h 10 (by decide) (by decide) (by decide)⟩
    exact Or.inr (fun l lower upper parity=>cross h l (by omega) upper parity)
  apply C13Order48TwoConnectedRims.without_deletion G (P 0) (P 1) F two
    (C13Order48PairLow.cover_graph P F cover) (apart (by decide)) (clean 0) (clean 1)
    mStock avoid @options
  intro x y ne
  by_cases h : part x=part y
  · exact Or.inl (same ne h)
  exact Or.inr (fun l lower upper odd=>cross h l lower (by omega) odd)

theorem excludes_very_dense {m : Nat} (G : Graph 49) (F : Fin m ↪ Fin 49)
    (short : MissingShorterOdd G 5) (avoid : ¬G.ContainsCycle 13)
    (two : (relation G).IsTwoConnected)
    (part : Fin m→Bool) (c : Bool)
    (proper : ∀ x y,(relation (G.induced F F.injective)).Adj x y→part x≠part y)
    (left : (side part c).card=19) (right : (side part (!c)).card=20)
    (P : Fin 2→Rim G 5)
    (apart : ∀ {i j}, i≠j → Disjoint (Set.range (P i).vertices) (Set.range (P j).vertices))
    (clean : ∀ i,Disjoint (Set.range (P i).vertices) (Set.range F))
    (cover : (Finset.univ : Finset (Option (Fin 2))).biUnion (C13PentagonPartitionBudget.block P F)=Finset.univ)
    (budget : 380-(G.induced F F.injective).edgeCount≤16) : False := by
  classical
  apply excludes_under_degree G F short avoid two part c proper left right P @apart clean cover (by omega)
  intro x
  let H := relation (G.induced F F.injective)
  let b := part x
  have alternative : ∀ x y : Bool,x=y ∨ x= !y := by decide +kernel
  have stock : 19≤(side part (!b)).card := by
    rcases alternative b c with h|h
    · rw [h,right];decide
    rw [h,Bool.not_not,left]
  have paid := oriented H part proper b
  have edges : H.edgeCount=(G.induced F F.injective).edgeCount := edge_count _
  have defectsBound : (∑ y∈side part b,(defects H part b y).card)≤16 := by
    rcases alternative b c with h|h
    · rw [h,edges,left,right] at paid
      rw [h]
      omega
    rw [h,edges,Bool.not_not,left,right] at paid
    rw [h]
    omega
  have onSide : x∈side part b := (C13BipartiteDefects.member _ _ _).mpr rfl
  have row := (lowDegreeFact% Erdos556External.C13BipartiteDefects.row_total) H part b x
  have spent := Finset.single_le_sum (s:=side part b) (fun y _=>Nat.zero_le (defects H part b y).card) onSide
  change 3≤H.degreeIn (sideList part (!b)) x
  omega

#print axioms excludes_very_dense
end Erdos556External.C13Order49TwoPentagonLow
