module
import all Erdos556External.OddAdaptiveCutLists
import all Erdos556External.AdaptiveTwoCutChecker

/-! Christian Hissibini, private. Every order comparison is consumed
with the exact physical component lists. The high rooted-degree regime
is excluded by its true count, so no average-degree path premise is used. -/
namespace Erdos556External.OddAdaptiveSeparatorMargins

open SimpleGraph Erdos556 RamseyC9 VariableHereditaryCore OddAdaptiveSeparator
open AdaptiveCutCaps AdaptiveTwoCutChecker OddAdaptiveTwoCutFrontier
set_option autoImplicit false

theorem margins {m : Nat} (large : 128≤m) (checked : verify m=true)
    {colour : Erdos556.EdgeColouring (8*m+1)} {sym : ∀ x y,colour x y=colour y x} {c : Fin 3}
    (absence : ¬ MonochromaticCycle (2*m+1) colour)
    (K : Core m (m/8-1) colour sym c) (cut : FirstSeparator K) :
    let d := degreeAfter K.vertices.length (m/8) cut.removed.ncard
    let a := Nat.card cut.A
    let z := Nat.card cut.B
    (a+2≤2*d ∧ z<3*(d+1) ∧ central z d≤a-2) ∧ lowerPath m a≤d := by
  dsimp only
  classical
  let s := K.vertices.length
  let t := cut.removed.ncard
  let a := Nat.card cut.A
  let z := Nat.card cut.B
  let C := m/8-1
  let d := degreeAfter s (m/8) t
  let G := colourGraph colour sym c
  have low : 4*m+1≤s := K.lower
  have high : s≤8*m+1 := K.upper
  have mass : a+z+t=s := cut.mass
  have sorted : a≤z := cut.ordered
  have few : t≤29 := cut.few
  have two : 2≤t := cut.atLeastTwo
  have floor : 16≤m/8 := by omega
  have room : 2*C+1≤m := by dsimp only [C];omega
  have side : d+1≤a := by
    have raw := cut.aOrder
    change (s+3)/4+(C+1)+1≤a+t at raw
    dsimp only [d,degreeAfter,C] at raw ⊢
    omega
  obtain ⟨P⟩ := OddAdaptiveCutLists.from_cut cut
  let A := P.left++P.removed
  let B := P.removed++P.right
  have sizeA : A.length=a+t := by simp only [A,List.length_append,P.left_size,P.removed_size,a,t]
  have sizeB : B.length=z+t := by
    simp only [B,List.length_append,P.right_size,P.removed_size,z,t,Nat.add_comm]
  have stockA : 0<a := by have := cut.aOrder;omega
  have stockB : 0<z := by omega
  have properA : A.length<s := by omega
  have properB : B.length<s := by omega
  have complete := P.cover.nodup_iff.mpr K.distinct
  have aND : A.Nodup := (List.nodup_append.mp complete).1
  have rearranged : (P.left++(P.removed++P.right)).Nodup := by
    simpa only [List.append_assoc] using complete
  have bND : B.Nodup := (List.nodup_append.mp rearranged).2.1
  have actual := ActualSeparatorBudget.host_edge_budget G K.vertices P.left P.removed P.right P.cover P.noCross
  change G.edgeCountIn K.vertices≤G.edgeCountIn A+G.edgeCountIn B at actual
  have strong := K.above
  change ceiling m C s<G.edgeCountIn K.vertices at strong
  have capSide (W : List (Fin (8*m+1))) (nd : W.Nodup) (proper : W.length<s) :
      G.edgeCountIn W≤cap m C W.length := by
    by_cases small : W.length≤4*m
    · exact actual_small_cap (by omega : 2≤m) colour sym c absence W nd small
    rw [cap_ramp room (by omega : 4*m≤W.length)]
    exact K.proper W nd proper
  have geometry : a+2≤2*d ∧ z<3*(d+1) ∧ central z d≤a-2 := by
    have alternate := checked_sizes large checked low high two few mass sorted side
    rcases alternate with good | impossible
    · exact good
    have ba := capSide A aND properA
    have bb := capSide B bND properB
    rw [sizeA] at ba
    rw [sizeB] at bb
    change cap m C (a+t)+cap m C (z+t)≤cap m C s at impossible
    rw [cap_ramp room (by omega : 4*m≤s)] at impossible
    omega
  refine ⟨geometry,?_⟩
  by_contra! long
  obtain ⟨sizeSmall,sizeWide⟩ := high_glued_bounds large floor low few mass side long
  have countA := (InitialHereditaryCore.complete_bound G A).trans
    (Nat.choose_le_choose 2 (by omega : A.length≤m+38))
  have countB : G.edgeCountIn B≤Nat.choose (2*m) 2+Nat.choose (m+56) 2 := by
    by_cases small : B.length≤2*m
    · have packed := (InitialHereditaryCore.complete_bound G B).trans (Nat.choose_le_choose 2 small)
      omega
    have bound : G.edgeCountIn B≤Nat.choose (2*m) 2+Nat.choose (B.length-2*m+1) 2 :=
      ExteriorStrictQuarter.source_exterior_bound (by omega : 2≤m) B bND (by omega) (by omega) colour sym c absence
    have identity := Nat.choose_le_choose 2 (show B.length-2*m+1≤m+56 by omega)
    exact bound.trans (Nat.add_le_add_left identity _)
  have strict := extreme_caps large
  have base := base_value m C room
  have growth := VariableSmallCutBudget.ceiling_growth m C (4*m) s (Nat.le_refl _) (by omega)
  simp only [pow_two,Nat.mul_assoc] at *
  omega

#print axioms margins

end Erdos556External.OddAdaptiveSeparatorMargins
