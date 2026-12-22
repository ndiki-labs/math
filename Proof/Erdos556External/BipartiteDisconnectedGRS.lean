module
import all Erdos556External.BipartiteComponentBudget
import all Erdos556.OddWindows
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Finite
import Mathlib.Combinatorics.SimpleGraph.DegreeSum

/-! Christian Hissibini. The disconnected case of the GRS edge bound
on the two actual parts and the actual connected components. -/
namespace Erdos556External.BipartiteDisconnectedGRS

open SimpleGraph Erdos556.OddWindows BipartiteComponentBudget
open scoped BigOperators Classical
set_option autoImplicit false
universe u

abbrev Part {V : Type u} (side : V → Bool) (shade : Bool) := {v : V // side v=shade}
abbrev LocalPart {V : Type u} {G : SimpleGraph V} (side : V → Bool) (shade : Bool)
    (C : G.ConnectedComponent) := {v : C.supp // side v.val=shade}

private def part_equiv {V : Type u} (G : SimpleGraph V) (side : V → Bool) (shade : Bool) :
    Part side shade ≃ (Σ C : G.ConnectedComponent, LocalPart side shade C) where
  toFun x := ⟨G.connectedComponentMk x.val,⟨⟨x.val,rfl⟩,x.property⟩⟩
  invFun x := ⟨x.2.val.val,x.2.property⟩
  left_inv := by rintro ⟨x,hx⟩; rfl
  right_inv := by
    rintro ⟨C,⟨⟨x,inC⟩,shadeX⟩⟩
    change G.connectedComponentMk x=C at inC
    subst C
    rfl

private def darts_equiv {V : Type u} (G : SimpleGraph V) :
    G.Dart ≃ (Σ C : G.ConnectedComponent,C.toSimpleGraph.Dart) where
  toFun d :=
    let C := G.connectedComponentMk d.fst
    ⟨C,⟨(⟨d.fst,rfl⟩,⟨d.snd,(ConnectedComponent.connectedComponentMk_eq_of_adj d.adj).symm⟩),d.adj⟩⟩
  invFun d := ⟨(d.2.fst.val,d.2.snd.val),d.2.adj⟩
  left_inv := by rintro ⟨⟨x,y⟩,edge⟩; rfl
  right_inv := by
    rintro ⟨C,⟨⟨⟨x,inC⟩,⟨y,hy⟩⟩,edge⟩⟩
    change G.connectedComponentMk x=C at inC
    cases inC
    rfl

theorem part_sum {V : Type u} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (side : V → Bool) (shade : Bool) :
    (∑ C : G.ConnectedComponent,Nat.card (LocalPart side shade C)) = Nat.card (Part side shade) := by
  classical
  have equal := Nat.card_congr (part_equiv G side shade)
  simpa only [Nat.card_eq_fintype_card,Fintype.card_sigma] using equal.symm

theorem edge_sum {V : Type u} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    (∑ C : G.ConnectedComponent,C.toSimpleGraph.edgeFinset.card) = G.edgeFinset.card := by
  classical
  have count := Nat.card_congr (darts_equiv G)
  simp only [Nat.card_eq_fintype_card,Fintype.card_sigma,dart_card_eq_twice_card_edges] at count
  rw [← Finset.mul_sum] at count
  omega

/-- A forbidden path in the whole graph is also forbidden within each
of its actual connected components. -/
theorem inherits_path_absence {V : Type u} {G : SimpleGraph V} {size : Nat}
    (absent : ¬ Nonempty (Path G.Adj size)) (C : G.ConnectedComponent) :
    ¬ Nonempty (Path C.toSimpleGraph.Adj size) := by
  rintro ⟨P⟩
  exact absent ⟨{
    vertex := fun i => (P.vertex i).val
    injective := fun _ _ h => P.injective (Subtype.ext h)
    step := fun i => P.step i }⟩

/-- The sum uses the exact graph components even when the independently
smaller side differs from component to component. -/
theorem compose {V : Type u} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (side : V → Bool) (c : ℚ) (nonneg : 0≤c)
    (globalOrder : Nat.card (Part side false)≤Nat.card (Part side true))
    (componentBound : ∀ C : G.ConnectedComponent,
      (C.toSimpleGraph.edgeFinset.card : ℚ) ≤ bound c
      (min (Nat.card (LocalPart side false C) : ℚ) (Nat.card (LocalPart side true C) : ℚ))
      (max (Nat.card (LocalPart side false C) : ℚ) (Nat.card (LocalPart side true C) : ℚ))) :
    (G.edgeFinset.card : ℚ) ≤ bound c (Nat.card (Part side false)) (Nat.card (Part side true)) := by
  classical
  let x (C : G.ConnectedComponent) : ℚ := Nat.card (LocalPart side false C)
  let y (C : G.ConnectedComponent) : ℚ := Nat.card (LocalPart side true C)
  let a : ℚ := Nat.card (Part side false)
  let b : ℚ := Nat.card (Part side true)
  have ordered : a≤b := by
    dsimp only [a,b]
    exact_mod_cast globalOrder
  have left : (∑ C : G.ConnectedComponent,x C) = a := by
    dsimp only [x,a]
    exact_mod_cast (part_sum G side false)
  have right : (∑ C : G.ConnectedComponent,y C) = b := by
    dsimp only [y,b]
    exact_mod_cast (part_sum G side true)
  have total : (∑ C : G.ConnectedComponent,(C.toSimpleGraph.edgeFinset.card : ℚ)) =
      (G.edgeFinset.card : ℚ) := by
    exact_mod_cast (edge_sum G)
  have componentTotal :
      (∑ C : G.ConnectedComponent,(C.toSimpleGraph.edgeFinset.card : ℚ)) ≤
      ∑ C : G.ConnectedComponent, bound c (min (x C) (y C)) (max (x C) (y C)) :=
    Finset.sum_le_sum (fun C _ => componentBound C)
  have aNonneg : 0≤a := Nat.cast_nonneg _
  have partNonneg (C : G.ConnectedComponent) : 0≤x C ∧ 0≤y C :=
    ⟨Nat.cast_nonneg _,Nat.cast_nonneg _⟩
  have budget := components Finset.univ x y nonneg aNonneg ordered
    (fun C _ => partNonneg C) left.le right.le
  exact total.symm.le.trans (componentTotal.trans budget)

#check compose
#print axioms compose
#print axioms inherits_path_absence

end Erdos556External.BipartiteDisconnectedGRS
