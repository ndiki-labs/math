module
import all C13Order49OneCutReduction
import all C13Order49OneCutThreshold

/-! Christian Hissibini, private. Exclude the eight one-edge cuts
recorded in C13-ORDRE49-FENETRES-COUPE-UNIQUE. -/
namespace Erdos556External.C13Order49OneCutFrontier

open RamseyC12 C12RostaFrame C13ShortestOddRim C13TerminalChain
open C12ShortCircumference (relation)
open C13BipartiteDefects (side)
open C13RimCutContacts (count)
set_option autoImplicit false

noncomputable local instance : Fintype (Option (Fin 2)) :=
  C13PentagonPartitionBudget.optionFintype

theorem excludes {m : Nat} (G : Graph 49) (F : Fin m ↪ Fin 49) (chain : Chain G m F [5,5])
    (short : MissingShorterOdd G 5) (avoid : ¬G.ContainsCycle 13)
    (part : Fin m→Bool) (c : Bool)
    (proper : ∀ x y,(relation (G.induced F F.injective)).Adj x y→part x≠part y)
    (left : (side part c).card=19) (right : (side part (!c)).card=20)
    (dense : 392≤G.edgeCount)
    (P : Fin 2→Rim G 5)
    (apart : ∀ {i j}, i≠j → Disjoint (Set.range (P i).vertices) (Set.range (P j).vertices))
    (clean : ∀ i,Disjoint (Set.range (P i).vertices) (Set.range F))
    (cover : (Finset.univ : Finset (Option (Fin 2))).biUnion (C13PentagonPartitionBudget.block P F)=Finset.univ)
    (cut : count (P 0) (P 1)=1)
    (defect : 380-(G.induced F F.injective).edgeCount ∈
      ([108,109,110,122,123,124,125,135] : List Nat)) : False := by
  let d := 380-(G.induced F F.injective).edgeCount
  change d∈_ at defect
  simp only [List.mem_cons,List.not_mem_nil,or_false] at defect
  have cases : (108≤d ∧ d≤110) ∨ (122≤d ∧ d≤135) := by omega
  rcases cases with ⟨low,high⟩|⟨low,high⟩
  · exact (not_le_of_gt dense) (C13Order49OneCutThreshold.excludes G F short avoid part c proper
      left right P @apart clean cover cut low high)
  have edgeL : 241≤(G.induced F F.injective).edgeCount := by dsimp [d] at high;omega
  have edgeU : (G.induced F F.injective).edgeCount≤260 := by dsimp [d] at low;omega
  exact C13Order49OneCutReduction.excludes G F chain short avoid part c proper
    left right dense P @apart clean cover cut edgeL edgeU

set_option pp.fullNames true in
#check @excludes
#print axioms excludes

end Erdos556External.C13Order49OneCutFrontier
