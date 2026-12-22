module
public meta import Lean.PrivateName
import all NearQuarterRelation
import all OddHFSLargeTargets
import all Erdos556External.WoodallEven
import all Erdos556External.InitialHereditaryCore

/-! Reuse the checked Woodall block budget and the general near-quarter
interpolation at the earlier even order for C121 and C123. -/
namespace Erdos556External.Odd60EvenFirstOrder

open Erdos556 RamseyC9 KopylovBudget ExteriorPotential
set_option autoImplicit false
set_option maxRecDepth 4096

macro "woodallFact%" name:ident : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `Erdos556External.WoodallEven name.getId))
macro "exteriorNumber%" name:ident : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `Erdos556External.ExteriorStrictQuarter name.getId))
macro "blockBudget%" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `Erdos556External.ExteriorBlockReduction
    `Erdos556External.ExteriorBlockReduction.potential_sum))

private theorem edge_cap {m n : Nat} (lo : 60≤m) (hi : m≤61) (size : n=4*m)
    (G : Graph n) (avoid : ¬G.HasCycleAtLeast (2*m+1)) :
    G.edgeCount≤4*m*m-2*m+1 := by
  classical
  let cap := WoodallEven.cap (2*m-1)
  obtain ⟨blocks⟩ := G.exists_blockDecomposition
  have each (b : VertexSubset n) (member : b∈blocks.blocks) :
      (G.induced b.vertex).edgeCount≤cap (b.order-1) := by
    by_cases tiny : b.order≤2*m
    · have complete := InitialHereditaryCore.complete_bound (G.induced b.vertex) (List.finRange b.order)
      rw [Graph.edgeCountIn_finRange,List.length_finRange] at complete
      have positive := blocks.order_ge_two b member
      have same : cap (b.order-1)=Nat.choose b.order 2 := by
        unfold cap WoodallEven.cap
        rw [ite_eq_left (by omega : b.order-1≤2*m-1)]
        rw [triangle,show b.order-1+1=b.order by omega]
      exact same ▸ complete
    have connected : (G.induced b.vertex).IsTwoConnected :=
      (blocks.connected b member).resolve_left (by omega)
    have noLong : ¬(G.induced b.vertex).HasCycleAtLeast (2*m+1) := by
      rintro ⟨len,lower,vertices,distinct,edges⟩
      exact avoid ⟨len,lower,b.vertex ∘ vertices,b.injective.comp distinct,edges⟩
    have bound := KopylovOdd.kopylov_odd (G.induced b.vertex) (by omega : 2≤m)
      (by omega) connected noLong
    rw [show b.order-2*m+1=b.order-(2*m-1) by omega] at bound
    change (G.induced b.vertex).edgeCount≤max (value b.order m m) (value b.order (2*m-1) 2) at bound
    have fits := b.order_le
    apply bound.trans
    by_cases all : b.order=4*m
    · rw [all]
      have split : m=60 ∨ m=61 := by omega
      rcases split with rfl|rfl <;> decide
    have agrees : cap (b.order-1)=budget (2*m-1) (b.order-1) := by
      unfold cap WoodallEven.cap budget
      have top : b.order-1≤2*(2*m-1) := by omega
      simp only [top,ite_true]
    rw [agrees,(exteriorNumber% Erdos556External.ExteriorStrictQuarter.budget_eq_cap) m b.order
      (by omega) (by omega)]
    exact (exteriorNumber% Erdos556External.ExteriorStrictQuarter.endpoint_caps) m b.order
      (by omega) (by omega)
  have sum : ∀ xs : List (VertexSubset n),
      (∀ b∈xs,(G.induced b.vertex).edgeCount≤cap (b.order-1)) →
      (xs.map (fun b=>(G.induced b.vertex).edgeCount)).sum≤(xs.map fun b=>cap (b.order-1)).sum := by
    intro xs
    induction xs with
    | nil => simp
    | cons b bs ih =>
      intro bounds
      exact Nat.add_le_add (bounds b (by simp)) (ih (fun x hx=>bounds x (List.mem_cons_of_mem b hx)))
  have budget := blockBudget% blocks.blocks (fun b : VertexSubset n=>b.order-1) cap (n-1)
    ((woodallFact% Erdos556External.WoodallEven.cap_zero) (2*m-1)) (fun a b room=>
      (woodallFact% Erdos556External.WoodallEven.cap_add) _ a b (by omega)) blocks.vertex_budget
  have monotone := (woodallFact% Erdos556External.WoodallEven.cap_mono) (2*m-1) _ _ blocks.vertex_budget
  rw [blocks.edge_sum]
  refine (sum blocks.blocks each).trans (budget.trans (monotone.trans ?_))
  have exactOrder : n-1=4*m-1 := by omega
  rw [exactOrder]
  have split : m=60 ∨ m=61 := by omega
  rcases split with rfl|rfl <;> decide

theorem first_bipartite {m N : Nat} (lo : 60≤m) (hi : m≤61)
    (colour : Erdos556.EdgeColouring N) (sym : ∀ x y,colour x y=colour y x)
    (c : Fin 3) (absence : ¬MonochromaticCycle (2*m+1) colour)
    (vertices : List (Fin N)) (distinct : vertices.Nodup) (size : vertices.length=4*m)
    (dense : 4*m*m-2*m+2≤(colourGraph colour sym c).edgeCountIn vertices) :
    ∃ part : {v : Fin N // v∈vertices} → Bool,
      ∀ x y : {v : Fin N // v∈vertices},colour x.val y.val=c → x≠y → part x≠part y := by
  classical
  let G := colourGraph colour sym c
  let label : Fin vertices.length → Fin N := fun i=>vertices[i.val]
  have injective : Function.Injective label := by
    intro i j equal
    exact Fin.ext (distinct.eq_of_getElem_eq i.isLt j.isLt equal)
  let V := {v : Fin N // v∈vertices}
  let embed : Fin vertices.length → V := fun i=>⟨label i,List.getElem_mem i.isLt⟩
  have embedInjective : Function.Injective embed :=
    fun _ _ equal=>injective (congrArg Subtype.val equal)
  have onto : Function.Surjective embed := by
    intro v
    obtain ⟨i,inside,same⟩ := List.mem_iff_getElem.mp v.property
    exact ⟨⟨i,inside⟩,Subtype.ext same⟩
  let eq := Equiv.ofBijective embed ⟨embedInjective,onto⟩
  have listed : (List.finRange vertices.length).map label=vertices := by
    apply List.ext_getElem
    · simp
    · intro i hi hj
      simp only [List.getElem_map,List.getElem_finRange,label]
      rfl
  have edges : (G.induced label).edgeCount=G.edgeCountIn vertices := by
    rw [←Graph.edgeCountIn_finRange,G.edgeCountIn_induced,listed]
  have enough : 4*m*m-2*m+2≤(G.induced label).edgeCount := by rw [edges];exact dense
  by_cases bip : (G.induced label).Bipartite
  · obtain ⟨part,proper⟩ := bip
    refine ⟨part ∘ eq.symm,?_⟩
    intro x y colourEdge different
    apply proper
    change G.Adj (label (eq.symm x)) (label (eq.symm y))
    have physical (z : V) : label (eq.symm z)=z.val := congrArg Subtype.val (eq.apply_symm_apply z)
    rw [physical,physical]
    exact ⟨fun h=>different (Subtype.ext h),colourEdge⟩
  exfalso
  have wide : (G.induced label).HasCycleAtLeast (2*m+1) := by
    by_contra noLong
    have bound := edge_cap lo hi size (G.induced label) noLong
    omega
  have density : (vertices.length-1)*(vertices.length-1)+4<4*(G.induced label).edgeCount := by
    have square : (vertices.length-1)*(vertices.length-1) = 4*(4*m*m-2*m)+1 := by
      rw [size]
      have split : m=60 ∨ m=61 := by omega
      rcases split with rfl|rfl <;> decide
    rw [square]
    omega
  have exactCycle := NearQuarterRelation.cycle (by omega)
    (OddHFSLargeTargets.hamiltonian (2*m+1) (by omega) (by omega)) (G.induced label) bip density wide
  obtain ⟨vs,distinct,edges⟩ := ExteriorBlockReduction.exact_cycle_of_induced G label injective exactCycle
  exact absence ⟨vs,distinct,c,fun i=>(edges i).2⟩

#print axioms first_bipartite
end Erdos556External.Odd60EvenFirstOrder
