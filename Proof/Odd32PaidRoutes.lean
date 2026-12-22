module
import all Odd32CycleMixed
import all Odd32PaidLongNumbers
import all Odd32PaidWindows
import all Odd32LongDetoursBlock

namespace Erdos556External.Odd32PaidRoutes
open SimpleGraph Erdos556.OddWindows PathExtension TwoPathExtension
open Odd32PaidLongNumbers Odd32LongDetoursBlock
set_option autoImplicit false
set_option maxHeartbeats 3000000

private theorem width_bound (s p : Nat) (long : 17≤p) : width s p≤p := by
  unfold width Option.getD
  split
  · rename_i w h
    have member := List.mem_of_find?_eq_some h
    have bound := List.mem_range.mp member
    omega
  · simpa only [Option.getD_none] using (show 8≤p by omega)

private theorem transfer {V : Type} [Fintype V] {p q : Nat} (G : SimpleGraph V)
    (s : Nat) (minimum : ∀ x,degree s≤TwoPathExtension.degree G.Adj x)
    (order : Fintype.card V+surplus s≤4*degree s)
    (P : Path G.Adj (p+1)) (Q : Path G.Adj (q+1)) (apart : ∀ a b,P.vertex a≠Q.vertex b)
    (long : 17≤p) (lo : 7≤q)
    (numeric : Budget s p q 4 ∨ Budget s p q 5 ∨ Budget s p q 6) :
    Extends P ∨ OutsideExtension P Q := by
  have bounds : ∃ a,4≤a ∧ a≤6 ∧
      3*(a-1)+3*q+limit p q+Fintype.card V<4*degree s+p+8 ∧
      contactCap p a+a*((q+2)/2)+Fintype.card V<a*degree s+p+q+2+a := by
    rcases numeric with h|h|h
    · exact ⟨4,by decide,by decide,by have := h.1;omega,by have := h.2;omega⟩
    · exact ⟨5,by decide,by decide,by have := h.1;omega,by have := h.2;omega⟩
    exact ⟨6,by decide,by decide,by have := h.1;omega,by have := h.2;omega⟩
  by_cases found : Extends P
  · exact Or.inl found
  by_cases short : p=45 ∧ q=10
  · obtain ⟨rfl,rfl⟩ := short
    obtain ⟨h,room,window⟩ := Odd32PaidWindows.cheap45 G P Q apart found
    exact extend_from_window G minimum P Q apart long lo h room 27 window bounds
  by_cases large : p=61 ∧ q=18
  · obtain ⟨rfl,rfl⟩ := large
    obtain ⟨h,room,window⟩ := Odd32PaidWindows.cheap61 G P Q apart found
    exact extend_from_window G minimum P Q apart long lo h room 19 window bounds
  simp only [limit,ite_eq_right short,ite_eq_right large] at bounds
  exact Odd32LongDetoursBlock.extend G minimum P Q apart long lo bounds

theorem extend : Odd32CycleMixed.Paid := by
  classical
  intro V _ p G s lo order paid minimum connected P more top
  obtain ⟨minimumBound,dense⟩ := Odd32Numbers.stock s lo
  have rawStock : 41≤Odd32Ramp.minimumDegree 32 s.val := by split_ifs at minimumBound <;> omega
  have rawDense : s.val+14≤4*Odd32Ramp.minimumDegree 32 s.val := by split_ifs at dense <;> omega
  have size : Fintype.card V+surplus s.val≤4*Odd32PaidLongNumbers.degree s.val := by unfold surplus Odd32PaidLongNumbers.degree; omega
  have retain : 40≤Odd32PaidLongNumbers.degree s.val := by unfold Odd32PaidLongNumbers.degree; omega
  have excess : Fintype.card V+11≤4*Odd32PaidLongNumbers.degree s.val := by unfold Odd32PaidLongNumbers.degree; omega
  obtain ⟨enough,wide,estimate,spacing,cells⟩ := ready s paid more top
  let threshold := hits s.val p
  have depend : threshold≤Odd32LateRows.links s.val-1 := Nat.min_le_left _ _
  have room : threshold≤p+1 := Nat.min_le_right _ _
  by_contra absent
  rcases EvenExteriorBlock.recruit (threshold:=threshold) G minimum (by omega) P estimate absent with
    ⟨⟨block⟩⟩ | small
  swap
  · rcases BicycleLengthBound.path_length_cases G minimum P absent small with all | few
    · omega
    · omega
  obtain ⟨i,j,far,near,q,Qlong,Q,apart,enter,leave⟩ :=
    Odd32CyclicExteriorRoutes.route_from_block G (fun D few=>connected D (few.trans_le depend))
      P block enough (by omega) room block.large wide (Or.inr spacing)
  apply absent
  apply Odd32CloseDetour11.close_detour G Odd32ShortOrdinaryAdvance11.short_detours minimum excess retain
    (by omega) top Qlong P Q apart _ i j far near enter leave
  intro r rlo rhi R disjoint
  have cap := width_bound s.val p more
  exact transfer G s.val minimum size P R disjoint more rlo (cells ⟨r,by omega⟩ rlo rhi)

#print axioms transfer
#print axioms extend
end Erdos556External.Odd32PaidRoutes
