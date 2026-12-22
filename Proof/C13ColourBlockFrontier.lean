module
import all C13DenseColourExact
import all C13StableAsymmetricKernels
import all C13Order48Pentagon

/-! Christian Hissibini, private. Apply the dense-block and independence
bounds to the same real 3-colouring, then give the surviving block
branches with the exact graph data used by the remaining proof. -/
namespace Erdos556External.C13ColourBlockFrontier

open Erdos556
open C12ShortCircumference (relation edge_count)
open C13BipartiteBlock (StableCap)
open C12RostaFrame (Rim)
open C13ShortestOddRim (MissingShorterOdd)
set_option autoImplicit false

noncomputable def booleanView {n : Nat} (G : RamseyC9.Graph n) : RamseyC12.Graph n := by
  classical
  exact {
    adj := fun u v=>decide (G.Adj u v)
    symm := fun u v=>by
      apply Bool.eq_iff_iff.mpr
      simp only [decide_eq_true_eq]
      exact ⟨G.symmetric,G.symmetric⟩
    loopless := fun u=>by simp [G.loopless u] }

theorem relation_view {n : Nat} (G : RamseyC9.Graph n) : relation (booleanView G)=G := by
  classical
  have adjacency : (relation (booleanView G)).Adj=G.Adj := by
    funext x y
    change (decide (G.Adj x y)=true)=G.Adj x y
    exact decide_eq_true_eq
  cases G with
  | mk adjacent symm loop =>
    cases he : relation (booleanView ⟨adjacent,symm,loop⟩) with
    | mk adjacent' symm' loop' =>
      rw [he] at adjacency
      change adjacent'=adjacent at adjacency
      subst adjacent'
      rfl

theorem reduce (colour : EdgeColouring 49) (symm : ∀ x y,colour x y=colour y x)
    (avoid : ¬MonochromaticCycle 13 colour) :
    ∃ (c : Fin 3) (B : RamseyC9.VertexSubset 49),
      36≤B.order ∧
      let G := booleanView ((RamseyC9.colourGraph colour symm c).induced B.vertex)
      C13OddRimBudget.manuscriptFloor B.order≤G.edgeCount ∧
      (relation G).IsTwoConnected ∧ ¬G.ContainsCycle 13 ∧ StableCap (relation G) 20 ∧
      (((relation G).Bipartite ∧ B.order≤40) ∨
        ∃ k,(k=3 ∨ k=5 ∧ B.order=49) ∧ Nonempty (Rim G k) ∧ MissingShorterOdd G k) := by
  classical
  obtain ⟨c,B,lower,connected,free,dense⟩ := C13DenseColourExact.block_of_colouring colour symm avoid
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
  refine ⟨c,B,lower,floor,two,noCycle,stable,?_⟩
  by_cases bip : (relation G).Bipartite
  · exact Or.inl ⟨bip,C13BipartiteBlock.bipartite_order_le H label globalStable (view ▸ bip)⟩
  exact Or.inr (C13Order48Pentagon.from49 G lower B.order_le floor bip noCycle stable two)

set_option pp.fullNames true in
#check @reduce
#print axioms reduce

end Erdos556External.C13ColourBlockFrontier
