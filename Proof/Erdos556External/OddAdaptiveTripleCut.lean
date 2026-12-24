module
import all Erdos556External.AdaptiveRampQuadratic
import all Erdos556External.OddAdaptiveTripleArithmetic
import all Erdos556External.SeparatorGeometry
import all Erdos556External.EvenThreeGroups
import all Erdos556External.VariableInitialPaths
import Lean

/-! Christian Hissibini, private. Actual deletion and actual grouped
components in the adaptive odd core, with the true hereditary comparison. -/
namespace Erdos556External.OddAdaptiveTripleCut

open SimpleGraph Erdos556 RamseyC9 VariableHereditaryCore VariableInitialPaths
open EvenThreeGroups
set_option autoImplicit false

set_option maxHeartbeats 0 in
private theorem ordered_groups_impossible {m C : Nat} (large : 128≤m) (offset : 15≤C) (room : 2*C+1≤m)
    {colour : Erdos556.EdgeColouring (8*m+1)} {sym : ∀ x y,colour x y=colour y x} {c : Fin 3}
    (absent : ¬MonochromaticCycle (2*m+1) colour) (H : Core m C colour sym c)
    (groups : Groups (colourGraph colour sym c) H.vertices)
    (few : groups.removed.length≤30)
    (sorted : groups.first.length≤groups.middle.length ∧ groups.middle.length≤groups.last.length) :
    False := by
  let G := colourGraph colour sym c
  let A := groups.first++groups.removed
  let B := groups.middle++groups.removed
  let W := groups.removed++groups.last
  let s : ℚ := H.vertices.length
  let j : ℚ := groups.removed.length
  let a : ℚ := A.length
  let b : ℚ := B.length
  let w : ℚ := W.length
  let T : ℚ := ceiling m C H.vertices.length
  have allSizes := groups.complete.length_eq
  simp only [List.length_append] at allSizes
  have massN : A.length+B.length+W.length=H.vertices.length+2*groups.removed.length := by
    simp only [A,B,W,List.length_append]
    omega
  have mass : a+b+w=s+2*j := by dsimp only [a,b,w,s,j];exact_mod_cast massN
  have lower : 4*(m : ℚ)+1≤s := by dsimp only [s];exact_mod_cast H.lower
  have upper : s≤8*(m : ℚ)+1 := by dsimp only [s];exact_mod_cast H.upper
  have sep : j≤30 := by dsimp only [j];exact_mod_cast few
  have ordered : a≤b ∧ b≤w := by
    have one : A.length≤B.length := by simp only [A,B,List.length_append];omega
    have two : B.length≤W.length := by simp only [B,W,List.length_append];omega
    exact ⟨by dsimp only [a,b];exact_mod_cast one,by dsimp only [b,w];exact_mod_cast two⟩
  let d := (H.vertices.length+3)/4
  have floorN : H.vertices.length≤4*d := by dsimp only [d];omega
  have floorQ : s≤4*(d : ℚ) := by dsimp only [s];exact_mod_cast floorN
  have hosts := EvenThreeGroups.side_orders groups (d+(C+1)) H.minimum
  have stockA : d+17≤A.length := by have h : d+(C+1)+1≤A.length := hosts.1;omega
  have stockB : d+17≤B.length := by have h : d+(C+1)+1≤B.length := hosts.2;omega
  have aLower : (d : ℚ)+17≤a := by dsimp only [a];exact_mod_cast stockA
  have bLower : (d : ℚ)+17≤b := by dsimp only [b];exact_mod_cast stockB
  obtain ⟨distinctA,distinctB,distinctW⟩ := EvenThreeGroups.distinct_lists groups H.distinct
  have linear (ls : List (Fin (8*m+1))) (nd : ls.Nodup) (small : (ls.length : ℚ)<4*(m : ℚ)) :
      (G.edgeCountIn ls : ℚ)≤(m : ℚ)*ls.length := by
    have bound : ls.length≤4*m := by exact_mod_cast (le_of_lt small)
    exact_mod_cast (fixedSmallCoreFact% Erdos556External.InitialHereditaryCore.small_actual_bound)
      (by omega : 2≤m) colour sym c absent ls nd bound
  have short (ls : List (Fin (8*m+1))) (nd : ls.Nodup)
      (small : (m : ℚ)≤ls.length) (upper : (ls.length : ℚ)≤3*(m : ℚ)) :
      (G.edgeCountIn ls : ℚ)≤3*(m : ℚ)*ls.length/2-(m : ℚ)^2 :=
    AdaptiveRampQuadratic.short_cap large colour sym c absent ls nd
      (by exact_mod_cast small) (by exact_mod_cast upper)
  have long (high : 4*(m : ℚ)≤w) : (G.edgeCountIn W : ℚ)+(m+15)*(s-w)≤T := by
    have first := List.length_pos_iff.2 groups.first_nonempty
    have middle := List.length_pos_iff.2 groups.middle_nonempty
    have proper : W.length<H.vertices.length := by simp only [W,List.length_append];omega
    have above : 4*m≤W.length := by dsimp only [w] at high;exact_mod_cast high
    have step := VariableSmallCutBudget.ceiling_growth m C W.length H.vertices.length above proper.le
    have edges := H.proper W distinctW proper
    have count : G.edgeCountIn W+(m+15)*(H.vertices.length-W.length)≤ceiling m C H.vertices.length := by
      have scaled := Nat.mul_le_mul_right (H.vertices.length-W.length) (show m+15≤m+C by omega)
      exact (Nat.add_le_add edges scaled).trans step
    have exactReal : (G.edgeCountIn W : ℚ)+((m+15 : Nat) : ℚ)*
        ((H.vertices.length-W.length : Nat) : ℚ)≤T := by dsimp only [T];exact_mod_cast count
    rw [Nat.cast_add,Nat.cast_sub proper.le] at exactReal
    simpa only [Nat.cast_ofNat,s,w] using exactReal
  have ramp := AdaptiveRampQuadratic.ramp_lower room (by have := H.lower;omega : 4*m≤H.vertices.length)
  have offsetRatio : (15 : ℚ)≤(C : ℚ) := by exact_mod_cast offset
  have extra := mul_le_mul_of_nonneg_right offsetRatio (show 0≤s-4*(m : ℚ) by linarith)
  have smallerRamp : (m : ℚ)*s+15*(s-4*(m : ℚ))+(s-4*(m : ℚ))^2/8≤T := by
    change (m : ℚ)*s+(C : ℚ)*(s-4*(m : ℚ))+(s-4*(m : ℚ))^2/8≤T at ramp
    linarith only [ramp,extra]
  have exactCap (ls : List (Fin (8*m+1))) (nd : ls.Nodup)
      (small : 2*(m : ℚ)≤ls.length) (upper : (ls.length : ℚ)≤4*(m : ℚ)) :
      2*(G.edgeCountIn ls : ℚ)≤2*(m : ℚ)*(2*(m : ℚ)-1)+
        ((ls.length : ℚ)-2*m)*((ls.length : ℚ)-2*m+1) :=
    AdaptiveRampQuadratic.exact_cap large colour sym c absent ls nd
      (by exact_mod_cast small) (by exact_mod_cast upper)
  have noThree := OddAdaptiveTripleArithmetic.no_three_groups m s j a b w T
    (G.edgeCountIn A) (G.edgeCountIn B) (G.edgeCountIn W) (by exact_mod_cast large)
    lower upper sep ordered mass (by linarith) (by linarith)
    smallerRamp
    (linear A distinctA) (linear B distinctB) (linear W distinctW)
    (short A distinctA) (short B distinctB) (short W distinctW) (exactCap A distinctA) (exactCap B distinctB) long
  have actual : (G.edgeCountIn H.vertices : ℚ)≤(G.edgeCountIn A : ℚ)+
      (G.edgeCountIn B : ℚ)+(G.edgeCountIn W : ℚ) := by exact_mod_cast (EvenThreeGroups.edge_budget groups)
  have higher : T<(G.edgeCountIn H.vertices : ℚ) := by dsimp only [T];exact_mod_cast H.above
  linarith only [noThree,actual,higher]

/-- A small vertex cut in the actual core cannot leave three distinct components. -/
theorem from_budget {m C : Nat}
    {colour : Erdos556.EdgeColouring (8*m+1)} {symmetric : ∀ x y,colour x y=colour y x} {blue : Fin 3}
    (H : Core m C colour symmetric blue)
    (impossible : ∀ groups : Groups (colourGraph colour symmetric blue) H.vertices,
      groups.removed.length≤30 →
      (groups.first.length≤groups.middle.length ∧ groups.middle.length≤groups.last.length) → False)
    (removed : Set ↥({v : Fin (8*m+1) | v∈H.vertices})) (few : removed.ncard≤30)
    (a b c : ((coreGraph H).induce removedᶜ).ConnectedComponent)
    (ab : a≠b) (ac : a≠c) (bc : b≠c) : False := by
  classical
  let X := H.vertices.attach
  have once : X.Nodup := by
    apply List.Nodup.of_map (f := Subtype.val)
    simpa [X] using H.distinct
  obtain ⟨cut,size⟩ := SeparatorGeometry.recruit (coreGraph H) X once (fun x => List.mem_attach H.vertices x) removed a b c ab ac bc
  have cover := cut.cover.map Subtype.val
  simp only [List.map_append,X,List.attach_map_subtype_val] at cover
  let actual : EvenThreeGroups.Groups (colourGraph colour symmetric blue) H.vertices := {
    first := cut.first.map Subtype.val
    middle := cut.middle.map Subtype.val
    last := cut.last.map Subtype.val
    removed := cut.removed.map Subtype.val
    complete := cover
    first_nonempty := fun empty => cut.first_some (List.map_eq_nil_iff.1 empty)
    middle_nonempty := fun empty => cut.middle_some (List.map_eq_nil_iff.1 empty)
    last_nonempty := fun empty => cut.last_some (List.map_eq_nil_iff.1 empty)
    first_middle := by
      intro x xIn y yIn edge
      obtain ⟨v,vIn,rfl⟩ := List.mem_map.1 xIn
      obtain ⟨w,wIn,rfl⟩ := List.mem_map.1 yIn
      exact cut.first_middle v vIn w wIn edge
    first_last := by
      intro x xIn y yIn edge
      obtain ⟨v,vIn,rfl⟩ := List.mem_map.1 xIn
      obtain ⟨w,wIn,rfl⟩ := List.mem_map.1 yIn
      exact cut.first_last v vIn w wIn edge
    middle_last := by
      intro x xIn y yIn edge
      obtain ⟨v,vIn,rfl⟩ := List.mem_map.1 xIn
      obtain ⟨w,wIn,rfl⟩ := List.mem_map.1 yIn
      exact cut.middle_last v vIn w wIn edge }
  obtain ⟨ordered,unchanged,sorted⟩ := EvenThreeGroups.order_groups actual
  have small : ordered.removed.length≤30 := by
    rw [unchanged]
    simpa only [actual,List.length_map] using size.trans few
  exact impossible ordered small sorted


theorem no_three_components {m C : Nat} (large : 128≤m) (offset : 15≤C) (room : 2*C+1≤m)
    {colour : Erdos556.EdgeColouring (8*m+1)} {symmetric : ∀ x y,colour x y=colour y x} {blue : Fin 3}
    (absence : ¬MonochromaticCycle (2*m+1) colour) (H : Core m C colour symmetric blue)
    (removed : Set ↥({v : Fin (8*m+1) | v∈H.vertices})) (few : removed.ncard≤30)
    (a b c : ((coreGraph H).induce removedᶜ).ConnectedComponent)
    (ab : a≠b) (ac : a≠c) (bc : b≠c) : False :=
  from_budget H (ordered_groups_impossible large offset room absence H) removed few a b c ab ac bc

#print axioms from_budget

#print axioms no_three_components

end Erdos556External.OddAdaptiveTripleCut
