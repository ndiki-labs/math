module
import all C8LateGraph
import all C8LateProfiles28
import all C8MixedRim12At5
import all C8MixedRim13At3
import all C8MixedRim13At4
import all C8MixedRim14At4
import all C8MixedRim14At5
import all C8MixedRim14At6
import all C8MixedRim15At6
import all C8MixedRim16At5
import all C8MixedRim17At5
import all C8MixedRim19At7
import all C8MixedRim20At7
import all C8MixedRim21At8
import all C8MixedRim22At7
import all C8MixedRim24At10
import all C8OrderTwentySeven

namespace Erdos556External.C8OrderTwentyEight
open Erdos556 RamseyC9 ExteriorBlockReduction C8LateProfiles C8LateGraph
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 8192

private theorem anchors_checked : AnchorEngine 28 := by
  intro m k c G f once rim longest avoid x away hits spec
  change (k,c)∈additional28 m at spec
  by_cases m12 : m=12
  · subst m
    have all : (k=5 ∧ c=16) := by simpa [additional28] using spec
    rcases all with ⟨rfl,rfl⟩
    · exact C8MixedRimCover.bound12At5 G f once rim longest avoid x away hits
  by_cases m13 : m=13
  · subst m
    have all : (k=3 ∧ c=31) ∨ (k=4 ∧ c=18) := by simpa [additional28] using spec
    rcases all with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact C8MixedRimCover.bound13At3 G f once rim longest avoid x away hits
    · exact C8MixedRimCover.bound13At4 G f once rim longest avoid x away hits
  by_cases m14 : m=14
  · subst m
    have all : (k=4 ∧ c=32) ∨ (k=5 ∧ c=29) ∨ (k=6 ∧ c=25) := by simpa [additional28] using spec
    rcases all with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact C8MixedRimCover.bound14At4 G f once rim longest avoid x away hits
    · exact C8MixedRimCover.bound14At5 G f once rim longest avoid x away hits
    · exact C8MixedRimCover.bound14At6 G f once rim longest avoid x away hits
  by_cases m15 : m=15
  · subst m
    have all : (k=6 ∧ c=27) := by simpa [additional28] using spec
    rcases all with ⟨rfl,rfl⟩
    · exact C8MixedRimCover.bound15At6 G f once rim longest avoid x away hits
  by_cases m16 : m=16
  · subst m
    have all : (k=5 ∧ c=32) := by simpa [additional28] using spec
    rcases all with ⟨rfl,rfl⟩
    · exact C8MixedRimCover.bound16At5 G f once rim longest avoid x away hits
  by_cases m17 : m=17
  · subst m
    have all : (k=5 ∧ c=43) := by simpa [additional28] using spec
    rcases all with ⟨rfl,rfl⟩
    · exact C8MixedRimCover.bound17At5 G f once rim longest avoid x away hits
  by_cases m19 : m=19
  · subst m
    have all : (k=7 ∧ c=42) := by simpa [additional28] using spec
    rcases all with ⟨rfl,rfl⟩
    · exact C8MixedRimCover.bound19At7 G f once rim longest avoid x away hits
  by_cases m20 : m=20
  · subst m
    have all : (k=7 ∧ c=54) := by simpa [additional28] using spec
    rcases all with ⟨rfl,rfl⟩
    · exact C8MixedRimCover.bound20At7 G f once rim longest avoid x away hits
  by_cases m21 : m=21
  · subst m
    have all : (k=8 ∧ c=58) := by simpa [additional28] using spec
    rcases all with ⟨rfl,rfl⟩
    · exact C8MixedRimCover.bound21At8 G f once rim longest avoid x away hits
  by_cases m22 : m=22
  · subst m
    have all : (k=7 ∧ c=72) := by simpa [additional28] using spec
    rcases all with ⟨rfl,rfl⟩
    · exact C8MixedRimCover.bound22At7 G f once rim longest avoid x away hits
  by_cases m24 : m=24
  · subst m
    have all : (k=10 ∧ c=91) := by simpa [additional28] using spec
    rcases all with ⟨rfl,rfl⟩
    · exact C8MixedRimCover.bound24At10 G f once rim longest avoid x away hits
  simp [additional28,m12,m13,m14,m15,m16,m17,m19,m20,m21,m22,m24] at spec

private theorem pairs_checked : PairEngine 28 := by
  intro m enabled
  simp [forcedPair] at enabled

theorem contains (G : Graph 28) (linked : G.IsTwoConnected) (dense : 132≤G.edgeCount) :
    ContainsExact G 8 :=
  C8LateGraph.contains (by decide) (by decide) anchors_checked pairs_checked charge28 G linked dense

def TriangleNonspanning : Prop :=
  ∀ (G : Graph 29),G.IsTwoConnected →
    (∀ x,5≤G.degreeIn (List.finRange 29) x) → 136≤G.edgeCount →
    ContainsExact G 3 → ¬G.HasCycleAtLeast 29 → ContainsExact G 8

theorem ramsey_from_nonspanning_triangles29 (rest : TriangleNonspanning) : RamseyProperty 8 29 := by
  apply C8OrderTwentySeven.ramsey_from_nonspanning_triangles28
  intro n G lo hi linked minimum dense tri bounded
  by_cases order : n=28
  · subst n
    exact contains G linked (by omega)
  have order : n=29 := by omega
  subst n
  exact rest G linked minimum (by omega) tri bounded

#print axioms ramsey_from_nonspanning_triangles29
#print axioms contains
end Erdos556External.C8OrderTwentyEight
