module
import all C13DenseColour
import all Erdos556External.StrictQuarterCycles

/-! Christian Hissibini, private. The C13 block budget already bounds
the quarter threshold. The previously verified strict-quarter theorem
therefore supplies exactly the cycle interpolation used by recruitment. -/
namespace Erdos556External.C13DenseColourExact

open RamseyC9 ExteriorBlockReduction C13BlockBudget
set_option autoImplicit false

private theorem complete_small : ∀ s : Fin 13,(edgePairs s.val).length=oddCap s.val := by
  decide +kernel

private theorem quarter_cap : ∀ s : Fin 50,s.val*s.val/4≤oddCap s.val := by
  decide +kernel

private theorem kopylov_cap : ∀ s : Fin 50,13≤s.val →
    max (Nat.choose 6 2+6*(s.val-6)) (Nat.choose 11 2+2*(s.val-12+1))≤oddCap s.val := by
  decide +kernel

theorem local_bound (s : Nat) (size : s≤49) (G : Graph s)
    (connected : G.IsTwoConnected) (avoid : ¬ContainsExact G 13) : G.edgeCount≤oddCap s := by
  by_cases tiny : s<13
  · have edgeCap : G.edgeCount≤(edgePairs s).length := by
      unfold Graph.edgeCount
      exact List.countP_le_length
    exact (complete_small ⟨s,tiny⟩) ▸ edgeCap
  by_contra! excessive
  let index : Fin 50 := ⟨s,by omega⟩
  have quarter : s*s/4≤oddCap s := quarter_cap index
  have dense : s*s<4*G.edgeCount := by omega
  have noLong : ¬G.HasCycleAtLeast 13 := fun actual=>
    avoid (StrictQuarterCycles.strict_quarter_cycle_interpolation G dense 13 (by decide) actual)
  have cap := Erdos556External.KopylovOdd.kopylov_odd (m:=6) G
    (by decide) (by omega) connected noLong
  exact (not_le_of_gt excessive) (cap.trans (kopylov_cap index (by change 13≤s;omega)))

theorem block_of_colouring (colour : Erdos556.EdgeColouring 49)
    (symm : ∀ u v,colour u v=colour v u) (avoid : ¬Erdos556.MonochromaticCycle 13 colour) :
    ∃ c, ∃ B : VertexSubset 49,36≤B.order ∧
      let block := (colourGraph colour symm c).induced B.vertex
      block.IsTwoConnected ∧ ¬ContainsExact block 13 ∧ target B.order≤block.edgeCount := by
  obtain ⟨c,dense⟩ := C13DenseColour.dense_colour colour symm
  have free : ¬ContainsExact (colourGraph colour symm c) 13 := by
    rintro ⟨f,once,links⟩
    exact avoid ⟨f,once,c,fun i=>(links i).2⟩
  obtain ⟨B,proof⟩ := C13BlockBudget.recruit _ dense free local_bound
  exact ⟨c,B,proof⟩

set_option pp.fullNames true in
#check @block_of_colouring
#print axioms local_bound
#print axioms block_of_colouring

end Erdos556External.C13DenseColourExact
