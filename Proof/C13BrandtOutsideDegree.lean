module
import all C13BrandtDescent
import all RamseyC9.BrandtNine

/-! Christian Hissibini, private. The longest-cycle exterior-degree
lemma used by Brandt's descent is already general in the C9 proof. -/
namespace Erdos556External.C13BrandtOutsideDegree

open RamseyC12 C12RostaFrame
open C12ShortCircumference (relation)
open RamseyC9 (cycleStep)
set_option autoImplicit false

private theorem degree_eq {s : Nat} (G : Graph s) (x : Fin s) :
    (relation G).degreeIn (List.finRange s) x=G.degreeIn (List.finRange s) x := by
  classical
  unfold RamseyC9.Graph.degreeIn RamseyC12.Graph.degreeIn
  apply congrArg (fun p : Fin s → Bool => (List.finRange s).countP p)
  funext y
  by_cases yes : G.adj x y=true
  · have adj : (relation G).Adj x y := yes
    rw [yes,decide_eq_true adj]
  have adj : ¬(relation G).Adj x y := yes
  rw [Bool.eq_false_of_not_eq_true yes,decide_eq_false adj]

theorem outside : C13BrandtDescent.OutsideDegreeInput := by
  classical
  intro s k G R long short _ maximal
  let H := relation G
  have actual : ∀ i,H.Adj (R.vertices i) (R.vertices (cycleStep i 1)) := by
    intro i
    apply R.follows
    rfl
  have bounded : ¬H.HasCycleAtLeast (k+1) := by
    rintro ⟨l,more,f,distinct,links⟩
    apply maximal l (by omega)
    exact (C12RimSplice.exact_iff G).mp ⟨f,distinct,links⟩
  obtain ⟨x,off,degree⟩ := H.exists_low_degree_outside_longest_cycle
    R.vertices (by omega) R.vertices.injective actual bounded short
  exact ⟨x,fun ⟨i,eq⟩=>off i eq.symm,by rw [degree_eq G x] at degree;omega⟩

theorem exact (hamiltonian : C13BrandtDescent.HamiltonianInput)
    {s : Nat} (G : Graph s) (large : 13≤s) (small : s≤49) (odd : ¬(relation G).Bipartite)
    (dense : (s-1)*(s-1)+4<4*G.edgeCount)
    (available : ∃ k,13≤k ∧ G.ContainsCycle k) : G.ContainsCycle 13 :=
  C13BrandtDescent.exact hamiltonian outside G large small odd dense available

#print axioms exact
end Erdos556External.C13BrandtOutsideDegree
