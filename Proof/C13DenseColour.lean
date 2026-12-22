module
public meta import Lean.PrivateName
import all C13BlockBudget
import all Erdos556External.KopylovOdd
import all RamseyC9.ShortCircumference
import Lean

/-! Christian Hissibini, private. The precise Brandt input occurs
only on a two-connected non-bipartite C13-free graph above its density
threshold. The other branches are actual checked graph proofs. -/
namespace Erdos556External.C13DenseColour

open RamseyC9 ExteriorBlockReduction C13BlockBudget
set_option autoImplicit false
set_option maxRecDepth 16384

def NeedsBrandt : Prop :=
  ∀ (s : Nat),13 ≤ s → s ≤ 49 → ∀ G : Graph s,G.IsTwoConnected →
    ¬G.Bipartite → (s-1)*(s-1)+4 < 4*G.edgeCount →
    G.HasCycleAtLeast 13 → ContainsExact G 13

private theorem complete_small : ∀ s : Fin 13,(edgePairs s.val).length=oddCap s.val := by decide +kernel

private theorem quarter_cap : ∀ s : Fin 50,s.val*s.val/4≤oddCap s.val := by decide +kernel

private theorem nonbipartite_cap : ∀ s : Fin 50,13≤s.val →
    (s.val-1)*(s.val-1)/4+1≤oddCap s.val := by decide +kernel

private theorem kopylov_cap : ∀ s : Fin 50,13≤s.val →
    max (Nat.choose 6 2+6*(s.val-6)) (Nat.choose 11 2+2*(s.val-12+1))≤oddCap s.val := by
  decide +kernel

theorem local_bound (brandt : NeedsBrandt) (s : Nat) (size : s≤49) (G : Graph s)
    (connected : G.IsTwoConnected) (avoid : ¬ContainsExact G 13) : G.edgeCount≤oddCap s := by
  classical
  by_cases tiny : s<13
  · have edgeCap : G.edgeCount≤(edgePairs s).length := by
      unfold Graph.edgeCount
      exact List.countP_le_length
    exact (complete_small ⟨s,tiny⟩) ▸ edgeCap
  let index : Fin 50 := ⟨s,by omega⟩
  have indexLarge : 13≤index.val := by change 13≤s;omega
  by_cases bip : G.Bipartite
  · exact Nat.le_trans (G.edgeCount_le_quarter_of_bipartite bip) (quarter_cap index)
  by_cases dense : (s-1)*(s-1)+4 < 4*G.edgeCount
  · have noLong : ¬G.HasCycleAtLeast 13 := fun actual=>
      avoid (brandt s (by omega) size G connected bip dense actual)
    exact Nat.le_trans (Erdos556External.KopylovOdd.kopylov_odd (m:=6) G
      (by decide) (by omega) connected noLong) (kopylov_cap index indexLarge)
  have limit : G.edgeCount≤(s-1)*(s-1)/4+1 := by omega
  exact Nat.le_trans limit (nonbipartite_cap index indexLarge)

macro "colourCountFact%" name:ident : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `RamseyC9.ColourGraphs name.getId))

private def count49 (colour : Erdos556.EdgeColouring 49) (c : Fin 3) : Nat :=
  ((edgePairs 49).map fun edge=>colour edge.1 edge.2).count c

private theorem edges49 : (edgePairs 49).length=1176 := by decide +kernel

private theorem count_correct (colour : Erdos556.EdgeColouring 49)
    (symm : ∀ u v,colour u v=colour v u) (c : Fin 3) :
    (colourGraph colour symm c).edgeCount=count49 colour c := by
  classical
  unfold Graph.edgeCount count49
  rw [List.count_eq_countP,List.countP_map]
  apply List.countP_congr
  intro edge member
  simp [colourGraph,Fin.ne_of_lt (edgePairs_lt_of_mem member)]

theorem dense_colour (colour : Erdos556.EdgeColouring 49)
    (symm : ∀ u v,colour u v=colour v u) : ∃ c,392≤(colourGraph colour symm c).edgeCount := by
  have total := (colourCountFact% RamseyC9.count_colours)
    ((edgePairs 49).map fun edge=>colour edge.1 edge.2)
  rw [List.length_map,edges49] at total
  change count49 colour 0+count49 colour 1+count49 colour 2=1176 at total
  by_cases first : 392≤count49 colour 0
  · exact ⟨0,(count_correct colour symm 0).symm ▸ first⟩
  by_cases second : 392≤count49 colour 1
  · exact ⟨1,(count_correct colour symm 1).symm ▸ second⟩
  exact ⟨2,(count_correct colour symm 2).symm ▸ (show 392≤count49 colour 2 by omega)⟩

theorem block_of_colouring (brandt : NeedsBrandt) (colour : Erdos556.EdgeColouring 49)
    (symm : ∀ u v,colour u v=colour v u) (avoid : ¬Erdos556.MonochromaticCycle 13 colour) :
    ∃ c, ∃ B : VertexSubset 49,36≤B.order ∧
      let block := (colourGraph colour symm c).induced B.vertex
      block.IsTwoConnected ∧ ¬ContainsExact block 13 ∧ target B.order≤block.edgeCount := by
  obtain ⟨c,dense⟩ := dense_colour colour symm
  have free : ¬ContainsExact (colourGraph colour symm c) 13 := by
    rintro ⟨f,once,links⟩
    exact avoid ⟨f,once,c,fun i=>(links i).2⟩
  obtain ⟨B,proof⟩ := C13BlockBudget.recruit _ dense free (local_bound brandt)
  exact ⟨c,B,proof⟩

set_option pp.fullNames true in
#check @block_of_colouring
#print axioms local_bound
#print axioms dense_colour
#print axioms block_of_colouring

end Erdos556External.C13DenseColour
