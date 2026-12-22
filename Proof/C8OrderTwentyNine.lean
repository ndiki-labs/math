module
import all C8LateGraph
import all C8LateProfiles29
import all C8MixedRim12At3
import all C8MixedRim13At3
import all C8MixedRim13At4
import all C8MixedRim14At3
import all C8MixedRim14At4
import all C8MixedRim15At4
import all C8MixedRim15At5
import all C8MixedRim15At6
import all C8MixedRim16At5
import all C8MixedRim17At4
import all C8MixedRim17At5
import all C8MixedRim17At6
import all C8MixedRim18At4
import all C8MixedRim18At5
import all C8MixedRim19At6
import all C8MixedRim19At7
import all C8MixedRim20At6
import all C8MixedRim21At7
import all C8MixedRim22At7
import all C8MixedRim23At6
import all C8MixedRim24At7
import all C8MixedRim25At8
import all C8MixedRim26At10
import all C8MixedRim27At11
import all C8TwoFan12
import all C8TwoFan14
import all C8OrderTwentyEight

namespace Erdos556External.C8OrderTwentyNine
open Erdos556 RamseyC9 ExteriorBlockReduction C8LateProfiles C8LateGraph
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 8192

private theorem anchors_checked : AnchorEngine 29 := by
  intro m k c G f once rim longest avoid x away hits spec
  change (k,c)∈additional29 m at spec
  by_cases m12 : m=12
  · subst m
    have all : (k=3 ∧ c=22) := by simpa [additional29] using spec
    rcases all with ⟨rfl,rfl⟩
    · exact C8MixedRimCover.bound12At3 G f once rim longest avoid x away hits
  by_cases m13 : m=13
  · subst m
    have all : (k=3 ∧ c=31) ∨ (k=4 ∧ c=18) := by simpa [additional29] using spec
    rcases all with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact C8MixedRimCover.bound13At3 G f once rim longest avoid x away hits
    · exact C8MixedRimCover.bound13At4 G f once rim longest avoid x away hits
  by_cases m14 : m=14
  · subst m
    have all : (k=3 ∧ c=35) ∨ (k=4 ∧ c=32) := by simpa [additional29] using spec
    rcases all with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact C8MixedRimCover.bound14At3 G f once rim longest avoid x away hits
    · exact C8MixedRimCover.bound14At4 G f once rim longest avoid x away hits
  by_cases m15 : m=15
  · subst m
    have all : (k=4 ∧ c=37) ∨ (k=5 ∧ c=31) ∨ (k=6 ∧ c=27) := by simpa [additional29] using spec
    rcases all with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact C8MixedRimCover.bound15At4 G f once rim longest avoid x away hits
    · exact C8MixedRimCover.bound15At5 G f once rim longest avoid x away hits
    · exact C8MixedRimCover.bound15At6 G f once rim longest avoid x away hits
  by_cases m16 : m=16
  · subst m
    have all : (k=5 ∧ c=32) := by simpa [additional29] using spec
    rcases all with ⟨rfl,rfl⟩
    · exact C8MixedRimCover.bound16At5 G f once rim longest avoid x away hits
  by_cases m17 : m=17
  · subst m
    have all : (k=4 ∧ c=49) ∨ (k=5 ∧ c=43) ∨ (k=6 ∧ c=38) := by simpa [additional29] using spec
    rcases all with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact C8MixedRimCover.bound17At4 G f once rim longest avoid x away hits
    · exact C8MixedRimCover.bound17At5 G f once rim longest avoid x away hits
    · exact C8MixedRimCover.bound17At6 G f once rim longest avoid x away hits
  by_cases m18 : m=18
  · subst m
    have all : (k=4 ∧ c=57) ∨ (k=5 ∧ c=49) := by simpa [additional29] using spec
    rcases all with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact C8MixedRimCover.bound18At4 G f once rim longest avoid x away hits
    · exact C8MixedRimCover.bound18At5 G f once rim longest avoid x away hits
  by_cases m19 : m=19
  · subst m
    have all : (k=6 ∧ c=56) ∨ (k=7 ∧ c=42) := by simpa [additional29] using spec
    rcases all with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact C8MixedRimCover.bound19At6 G f once rim longest avoid x away hits
    · exact C8MixedRimCover.bound19At7 G f once rim longest avoid x away hits
  by_cases m20 : m=20
  · subst m
    have all : (k=6 ∧ c=53) := by simpa [additional29] using spec
    rcases all with ⟨rfl,rfl⟩
    · exact C8MixedRimCover.bound20At6 G f once rim longest avoid x away hits
  by_cases m21 : m=21
  · subst m
    have all : (k=7 ∧ c=47) := by simpa [additional29] using spec
    rcases all with ⟨rfl,rfl⟩
    · exact C8MixedRimCover.bound21At7 G f once rim longest avoid x away hits
  by_cases m22 : m=22
  · subst m
    have all : (k=7 ∧ c=72) := by simpa [additional29] using spec
    rcases all with ⟨rfl,rfl⟩
    · exact C8MixedRimCover.bound22At7 G f once rim longest avoid x away hits
  by_cases m23 : m=23
  · subst m
    have all : (k=6 ∧ c=79) := by simpa [additional29] using spec
    rcases all with ⟨rfl,rfl⟩
    · exact C8MixedRimCover.bound23At6 G f once rim longest avoid x away hits
  by_cases m24 : m=24
  · subst m
    have all : (k=7 ∧ c=85) := by simpa [additional29] using spec
    rcases all with ⟨rfl,rfl⟩
    · exact C8MixedRimCover.bound24At7 G f once rim longest avoid x away hits
  by_cases m25 : m=25
  · subst m
    have all : (k=8 ∧ c=95) := by simpa [additional29] using spec
    rcases all with ⟨rfl,rfl⟩
    · exact C8MixedRimCover.bound25At8 G f once rim longest avoid x away hits
  by_cases m26 : m=26
  · subst m
    have all : (k=10 ∧ c=102) := by simpa [additional29] using spec
    rcases all with ⟨rfl,rfl⟩
    · exact C8MixedRimCover.bound26At10 G f once rim longest avoid x away hits
  by_cases m27 : m=27
  · subst m
    have all : (k=11 ∧ c=113) := by simpa [additional29] using spec
    rcases all with ⟨rfl,rfl⟩
    · exact C8MixedRimCover.bound27At11 G f once rim longest avoid x away hits
  simp [additional29,m12,m13,m14,m15,m16,m17,m18,m19,m20,m21,m22,m23,m24,m25,m26,m27] at spec

private theorem pairs_checked : PairEngine 29 := by
  intro m enabled G f once rim longest avoid u v different uOff vOff manyU manyV
  have h : m=12 ∨ m=14 := by simpa [forcedPair] using enabled
  rcases h with rfl|rfl
  · exact C8TwoFanProfiles.no_two12 G f once rim longest avoid u v different uOff vOff manyU manyV
  exact C8TwoFanProfiles.no_two14 G f once rim longest avoid u v different uOff vOff manyU manyV

theorem contains (G : Graph 29) (linked : G.IsTwoConnected) (dense : 136≤G.edgeCount) :
    ContainsExact G 8 :=
  C8LateGraph.contains (by decide) (by decide) anchors_checked pairs_checked charge29 G linked dense

theorem ramsey : RamseyProperty 8 29 :=
  C8OrderTwentyEight.ramsey_from_nonspanning_triangles29 (fun G linked _ dense _ _=>contains G linked dense)

#print axioms ramsey
#print axioms contains
end Erdos556External.C8OrderTwentyNine
