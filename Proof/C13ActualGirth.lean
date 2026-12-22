module
public meta import Lean.PrivateName
import all C13OddRimBudget
import all RamseyC9.TriangleFreeExclusion
import Lean

/-! Christian Hissibini, private. The graph in the dense-block
argument has a genuinely recruited shortest odd rim. The C9 proofs
used here are length-independent. The macro only resolves identifiers. -/
namespace Erdos556External.C13ActualGirth

open RamseyC12 C12ShortCircumference C12RimSplice C12RostaFrame
open C13ShortestOddRim C13OddRimBudget
open RamseyC9 (cycleStep)
set_option autoImplicit false
set_option maxRecDepth 16384

macro "genericOddFact%" name:ident : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `RamseyC9.TriangleFreeExclusion name.getId))

theorem actual_odd_cycle {n : Nat} (G : Graph n) (odd : ¬(relation G).Bipartite) :
    ∃ k, 3 ≤ k ∧ k % 2 = 1 ∧ G.ContainsCycle k := by
  obtain ⟨k,⟨C⟩⟩ :=
    (genericOddFact% RamseyC9.Graph.shortestOddCycle_of_nonbipartite) odd
  refine ⟨k,(genericOddFact% RamseyC9.Graph.ShortestOddCycle.lengthGe) C,
    (genericOddFact% RamseyC9.Graph.ShortestOddCycle.odd) C,(exact_iff G).mp ?_⟩
  exact ⟨(genericOddFact% RamseyC9.Graph.ShortestOddCycle.cycle) C,
    (genericOddFact% RamseyC9.Graph.ShortestOddCycle.injective) C,
    (genericOddFact% RamseyC9.Graph.ShortestOddCycle.rim) C⟩

theorem actual_shortest_odd {n : Nat} (G : Graph n) (odd : ¬(relation G).Bipartite) :
    ∃ k, 3 ≤ k ∧ k % 2 = 1 ∧ Nonempty (Rim G k) ∧ MissingShorterOdd G k := by
  classical
  let good (k : Nat) := 3 ≤ k ∧ k % 2 = 1 ∧ G.ContainsCycle k
  have existsGood : ∃ k,good k := actual_odd_cycle G odd
  let k := Nat.find existsGood
  have best : good k := Nat.find_spec existsGood
  obtain ⟨f,once,steps⟩ := best.2.2
  refine ⟨k,best.1,best.2.1,⟨⟨⟨f,once⟩,steps⟩⟩,?_⟩
  intro j parity less proof
  by_cases basic : 3 ≤ j
  · exact (Nat.not_le_of_lt less) (Nat.find_min' existsGood (show good j from ⟨basic,parity,proof⟩))
  have one : j = 1 := by omega
  subst j
  obtain ⟨label,_,edges⟩ := proof
  exact Bool.false_ne_true ((G.loopless (label 0)).symm.trans (edges 0 0 (by decide)))

theorem triangle_above_nonbipartite_ceiling {n : Nat} (G : Graph n)
    (odd : ¬(relation G).Bipartite) (dense : (n-1)*(n-1)/4+1 < G.edgeCount) :
    G.ContainsCycle 3 := by
  by_contra none
  have free := triangle_free_of_no_three G none
  exact (not_le_of_gt dense) (triangle_free_odd_ceiling G free (actual_odd_cycle G odd))

def Allowed (b k : Nat) : Prop :=
  k=3 ∨
  k=5 ∧ 37 ≤ b ∨
  k=7 ∧ 41 ≤ b ∨
  k=9 ∧ 44 ≤ b ∨
  k=11 ∧ 46 ≤ b

private def firstForbidden (b : Nat) : Nat :=
  if b ≤ 36 then 5 else if b ≤ 40 then 7 else if b ≤ 43 then 9 else if b ≤ 45 then 11 else 15

private theorem smallTable : ∀ b : Fin 50,36 ≤ b.val →
    2*b.val-firstForbidden b.val+(b.val-firstForbidden b.val)*(b.val-firstForbidden b.val)/4 <
      manuscriptFloor b.val := by decide +kernel

private theorem lower_of_forbidden {b k : Nat} (five : 5 ≤ k) (odd : k % 2 = 1)
    (not13 : k ≠ 13) (forbidden : ¬Allowed b k) : firstForbidden b ≤ k := by
  unfold Allowed at forbidden
  unfold firstForbidden
  split_ifs <;> omega

theorem dense_block_girth {b : Nat} (G : Graph b)
    (lo : 36 ≤ b) (hi : b ≤ 49) (dense : manuscriptFloor b ≤ G.edgeCount)
    (odd : ¬(relation G).Bipartite) (avoid : ¬G.ContainsCycle 13) :
    ∃ k, Allowed b k ∧ Nonempty (Rim G k) ∧ MissingShorterOdd G k := by
  obtain ⟨k,basic,parity,⟨r⟩,shorter⟩ := actual_shortest_odd G odd
  refine ⟨k,?_,⟨r⟩,shorter⟩
  by_contra forbidden
  have five : 5 ≤ k := by
    by_contra! less
    have three : k=3 := by omega
    exact forbidden (Or.inl three)
  have fits : k≤b := by simpa using Fintype.card_le_of_injective r.vertices r.vertices.injective
  have not13 : k≠13 := fun same=>avoid (same ▸ exactRim G r)
  have lowest := lower_of_forbidden five parity not13 forbidden
  have limits := smallTable ⟨b,by omega⟩ lo
  let f := firstForbidden b
  change 2*b-f+(b-f)*(b-f)/4<manuscriptFloor b at limits
  have room : b-k≤b-f := Nat.sub_le_sub_left lowest b
  have squares := Nat.div_le_div_right (c := 4) (Nat.mul_le_mul room room)
  have leftPart : 2*b-k≤2*b-f := Nat.sub_le_sub_left lowest (2*b)
  have payment := physical G r parity five shorter ((b-k)*(b-k)/4) fun H free=>
    ActualMantelCore.edge_bound H (triangle_free_of_no_three H (free 3 (by decide) (by omega)))
  omega

set_option pp.fullNames true in
#check @dense_block_girth
#print axioms triangle_above_nonbipartite_ceiling
#print axioms dense_block_girth

end Erdos556External.C13ActualGirth
