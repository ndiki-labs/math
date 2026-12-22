module
public meta import Lean.PrivateName
import all C13Bipartite37To38AtFrontier
import all C13Bipartite36AtFrontier
import all C13PathBlockBudget
import all C13ColourBlockFrontier
import all C13StableAsymmetricKernels
import all C13Order48Pentagon

/-! Christian Hissibini, private. Apply the dense-block and independence
bounds to the same real 3-colouring, then give the surviving block
branches with the exact graph data used by the remaining proof. -/
namespace Erdos556External.C13ColourReductionAfter36

open Erdos556 C13ColourBlockFrontier
open C12ShortCircumference (relation edge_count)
open C13BipartiteBlock (StableCap)
open C12RostaFrame (Rim)
open C13ShortestOddRim (MissingShorterOdd)
set_option autoImplicit false

macro "denseFact%" name:ident : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `C13PathBlockBudget name.getId))

theorem reduce (colour : EdgeColouring 49) (symm : ∀ x y,colour x y=colour y x)
    (avoid : ¬MonochromaticCycle 13 colour) :
    ∃ (c : Fin 3),
      let H := RamseyC9.colourGraph colour symm c
      ∃ D : C13PathBlockDecomposition.Blocks H,∃ B : RamseyC9.VertexSubset 49,
      B∈D.decomposition.blocks ∧ 36≤B.order ∧
      let G := booleanView (H.induced B.vertex)
      C13OddRimBudget.manuscriptFloor B.order≤G.edgeCount ∧
      (relation G).IsTwoConnected ∧ ¬G.ContainsCycle 13 ∧ StableCap (relation G) 20 ∧
      ∃ k,(k=3 ∨ k=5 ∧ B.order=49) ∧ Nonempty (Rim G k) ∧ MissingShorterOdd G k := by
  classical
  obtain ⟨c,globalDense⟩ := C13DenseColour.dense_colour colour symm
  have globalAvoid : ¬ExteriorBlockReduction.ContainsExact (RamseyC9.colourGraph colour symm c) 13 := by
    rintro ⟨f,once,links⟩
    exact avoid ⟨f,once,c,fun i=>(links i).2⟩
  obtain ⟨D⟩ := C13PathBlockDecomposition.exists_blocks (RamseyC9.colourGraph colour symm c)
  obtain ⟨B,member,lower,connected,free,dense⟩ :=
    (denseFact% Erdos556External.C13PathBlockBudget.recruit) _ D.decomposition globalDense globalAvoid
      C13DenseColourExact.local_bound
  let H := RamseyC9.colourGraph colour symm c
  let G := booleanView (H.induced B.vertex)
  let label : Fin B.order ↪ Fin 49 := ⟨B.vertex,B.injective⟩
  have view : relation G=H.induced B.vertex := relation_view _
  have globalStable := C13StableAsymmetricKernels.stable_cap colour symm avoid c
  have stable : StableCap (relation G) 20 := by
    rw [view]
    intro S independent
    have cap := globalStable (S.map label) (by
      intro u hu v hv edge
      obtain ⟨i,hi,rfl⟩ := Finset.mem_map.mp hu
      obtain ⟨j,hj,rfl⟩ := Finset.mem_map.mp hv
      exact independent i hi j hj edge)
    simpa using cap
  have two : (relation G).IsTwoConnected := view.symm ▸ connected
  have noCycle : ¬G.ContainsCycle 13 := fun existsCycle=>
    free (view ▸ (C12RimSplice.exact_iff G).mpr existsCycle)
  have floor : C13OddRimBudget.manuscriptFloor B.order≤G.edgeCount := by
    rw [←edge_count G,view]
    exact dense
  refine ⟨c,D,B,member,lower,floor,two,noCycle,stable,?_⟩
  by_cases bip : (relation G).Bipartite
  · have loose := C13BipartiteBlock.bipartite_order_le H label globalStable (view ▸ bip)
    have small : B.order<49 := by change B.order≤2*20 at loose;omega
    obtain ⟨x,fresh⟩ : ∃ x : Fin 49,∀ i : Fin B.order,B.vertex i≠x := by
      by_contra! all
      have cardinal := Fintype.card_le_of_surjective B.vertex all
      simp only [Fintype.card_fin] at cardinal
      omega
    have strict := C13BipartiteBlock.bipartite_order_lt H label globalStable (view ▸ bip) x fresh
      (fun i j hi hj=>D.decomposition.outside_attachment B member x fresh i j hi hj)
    have upper : B.order≤39 := by change B.order<2*20 at strict;omega
    have actual : (H.induced B.vertex).Bipartite := view ▸ bip
    by_cases is36 : B.order=36
    · have minimum : 323≤(H.induced B.vertex).edgeCount := by
        have exactFloor : C13OddRimBudget.manuscriptFloor B.order=323 := by rw [is36];decide
        rw [←view,edge_count]
        exact exactFloor ▸ floor
      exact (C13Bipartite36AtFrontier.excludes colour symm c avoid D globalDense B member is36 actual minimum).elim
    by_cases is39 : B.order=39
    · have edgeFloor : C13OddRimBudget.manuscriptFloor B.order≤(H.induced B.vertex).edgeCount := by
        rw [←view,edge_count]
        exact floor
      exact (C13Bipartite39AtFrontier.excludes colour symm c avoid D.decomposition B member is39 actual edgeFloor).elim
    exact (C13Bipartite37To38AtFrontier.excludes colour symm c avoid D B member (by omega) (by omega) actual).elim
  exact C13Order48Pentagon.from49 G lower B.order_le floor bip noCycle stable two

set_option pp.fullNames true in
#check @reduce
#print axioms reduce

end Erdos556External.C13ColourReductionAfter36
