module
import all RamseyC11.BlockBounds.Part01

import all RamseyC11.AlternatingCore.Part01Segment001


section
namespace RamseyC11

open RamseyC9

set_option Elab.async false
set_option maxRecDepth 16000
set_option maxHeartbeats 0

theorem covers41At11 :
    ∀ c : Nat, 5 ≤ c → c ≤ 11 → 11 + c ≤ 25 →
      LargeProfileCoverage 41 11 c ∧ LargeRectangleRowsVerified 41 11 c := by
  intro c low ordered size
  rcases (show c = 5 ∨ c = 6 ∨ c = 7 ∨ c = 8 ∨ c = 9 ∨ c = 10 ∨ c = 11 by omega)
    with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · refine ⟨?_, by decide +kernel⟩
    intro u
    rcases (show
        u.val = 0 ∨ u.val = 1 ∨ u.val = 2 ∨ u.val = 3 ∨ u.val = 4 ∨
        u.val = 5 ∨ u.val = 6 ∨ u.val = 7 ∨ u.val = 8 ∨ u.val = 9 ∨
        u.val = 10 ∨ u.val = 11 by omega)
      with h | h | h | h | h | h | h | h | h | h | h | h
    all_goals rw [h]; decide +kernel
  · refine ⟨?_, by decide +kernel⟩
    intro u
    rcases (show
        u.val = 0 ∨ u.val = 1 ∨ u.val = 2 ∨ u.val = 3 ∨ u.val = 4 ∨
        u.val = 5 ∨ u.val = 6 ∨ u.val = 7 ∨ u.val = 8 ∨ u.val = 9 ∨
        u.val = 10 by omega)
      with h | h | h | h | h | h | h | h | h | h | h
    all_goals rw [h]; decide +kernel
  · refine ⟨?_, by decide +kernel⟩
    intro u
    rcases (show
        u.val = 0 ∨ u.val = 1 ∨ u.val = 2 ∨ u.val = 3 ∨ u.val = 4 ∨
        u.val = 5 ∨ u.val = 6 ∨ u.val = 7 ∨ u.val = 8 ∨ u.val = 9 by omega)
      with h | h | h | h | h | h | h | h | h | h
    all_goals rw [h]; decide +kernel
  · refine ⟨?_, by decide +kernel⟩
    intro u
    rcases (show
        u.val = 0 ∨ u.val = 1 ∨ u.val = 2 ∨ u.val = 3 ∨ u.val = 4 ∨
        u.val = 5 ∨ u.val = 6 ∨ u.val = 7 ∨ u.val = 8 by omega)
      with h | h | h | h | h | h | h | h | h
    all_goals rw [h]; decide +kernel
  · refine ⟨?_, by decide +kernel⟩
    intro u
    rcases (show
        u.val = 0 ∨ u.val = 1 ∨ u.val = 2 ∨ u.val = 3 ∨ u.val = 4 ∨
        u.val = 5 ∨ u.val = 6 ∨ u.val = 7 by omega)
      with h | h | h | h | h | h | h | h
    all_goals rw [h]; decide +kernel
  · refine ⟨?_, by decide +kernel⟩
    intro u
    rcases (show
        u.val = 0 ∨ u.val = 1 ∨ u.val = 2 ∨ u.val = 3 ∨ u.val = 4 ∨
        u.val = 5 ∨ u.val = 6 by omega)
      with h | h | h | h | h | h | h
    all_goals rw [h]; decide +kernel
  · refine ⟨?_, by decide +kernel⟩
    intro u
    rcases (show
        u.val = 0 ∨ u.val = 1 ∨ u.val = 2 ∨ u.val = 3 ∨ u.val = 4 ∨
        u.val = 5 by omega)
      with h | h | h | h | h | h
    all_goals rw [h]; decide +kernel

theorem covers41At12 :
    ∀ c : Nat, 5 ≤ c → c ≤ 12 → 12 + c ≤ 25 →
      LargeProfileCoverage 41 12 c ∧ LargeRectangleRowsVerified 41 12 c := by
  intro c low ordered size
  rcases (show c = 5 ∨ c = 6 ∨ c = 7 ∨ c = 8 ∨ c = 9 ∨ c = 10 ∨ c = 11 ∨ c = 12 by omega)
    with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · refine ⟨?_, by decide +kernel⟩
    intro u
    rcases (show
        u.val = 0 ∨ u.val = 1 ∨ u.val = 2 ∨ u.val = 3 ∨ u.val = 4 ∨
        u.val = 5 ∨ u.val = 6 ∨ u.val = 7 ∨ u.val = 8 ∨ u.val = 9 ∨
        u.val = 10 ∨ u.val = 11 by omega)
      with h | h | h | h | h | h | h | h | h | h | h | h
    all_goals rw [h]; decide +kernel
  · refine ⟨?_, by decide +kernel⟩
    intro u
    rcases (show
        u.val = 0 ∨ u.val = 1 ∨ u.val = 2 ∨ u.val = 3 ∨ u.val = 4 ∨
        u.val = 5 ∨ u.val = 6 ∨ u.val = 7 ∨ u.val = 8 ∨ u.val = 9 ∨
        u.val = 10 by omega)
      with h | h | h | h | h | h | h | h | h | h | h
    all_goals rw [h]; decide +kernel
  · refine ⟨?_, by decide +kernel⟩
    intro u
    rcases (show
        u.val = 0 ∨ u.val = 1 ∨ u.val = 2 ∨ u.val = 3 ∨ u.val = 4 ∨
        u.val = 5 ∨ u.val = 6 ∨ u.val = 7 ∨ u.val = 8 ∨ u.val = 9 by omega)
      with h | h | h | h | h | h | h | h | h | h
    all_goals rw [h]; decide +kernel
  · refine ⟨?_, by decide +kernel⟩
    intro u
    rcases (show
        u.val = 0 ∨ u.val = 1 ∨ u.val = 2 ∨ u.val = 3 ∨ u.val = 4 ∨
        u.val = 5 ∨ u.val = 6 ∨ u.val = 7 ∨ u.val = 8 by omega)
      with h | h | h | h | h | h | h | h | h
    all_goals rw [h]; decide +kernel
  · refine ⟨?_, by decide +kernel⟩
    intro u
    rcases (show
        u.val = 0 ∨ u.val = 1 ∨ u.val = 2 ∨ u.val = 3 ∨ u.val = 4 ∨
        u.val = 5 ∨ u.val = 6 ∨ u.val = 7 by omega)
      with h | h | h | h | h | h | h | h
    all_goals rw [h]; decide +kernel
  · refine ⟨?_, by decide +kernel⟩
    intro u
    rcases (show
        u.val = 0 ∨ u.val = 1 ∨ u.val = 2 ∨ u.val = 3 ∨ u.val = 4 ∨
        u.val = 5 ∨ u.val = 6 by omega)
      with h | h | h | h | h | h | h
    all_goals rw [h]; decide +kernel
  · refine ⟨?_, by decide +kernel⟩
    intro u
    rcases (show
        u.val = 0 ∨ u.val = 1 ∨ u.val = 2 ∨ u.val = 3 ∨ u.val = 4 ∨
        u.val = 5 by omega)
      with h | h | h | h | h | h
    all_goals rw [h]; decide +kernel
  · refine ⟨?_, by decide +kernel⟩
    intro u
    rcases (show
        u.val = 0 ∨ u.val = 1 ∨ u.val = 2 ∨ u.val = 3 ∨ u.val = 4 by omega)
      with h | h | h | h | h
    all_goals rw [h]; decide +kernel

end RamseyC11
end

section
namespace RamseyC11

open RamseyC9

set_option Elab.async false
set_option maxRecDepth 16000
set_option maxHeartbeats 0

theorem covers41At13 :
    ∀ c : Nat, 5 ≤ c → c ≤ 13 → 13 + c ≤ 25 →
      LargeProfileCoverage 41 13 c ∧ LargeRectangleRowsVerified 41 13 c := by
  intro c low ordered size
  rcases (show c = 5 ∨ c = 6 ∨ c = 7 ∨ c = 8 ∨ c = 9 ∨ c = 10 ∨ c = 11 ∨ c = 12 by omega)
    with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · refine ⟨?_, by decide +kernel⟩
    intro u
    rcases (show
        u.val = 0 ∨ u.val = 1 ∨ u.val = 2 ∨ u.val = 3 ∨ u.val = 4 ∨
        u.val = 5 ∨ u.val = 6 ∨ u.val = 7 ∨ u.val = 8 ∨ u.val = 9 ∨
        u.val = 10 ∨ u.val = 11 by omega)
      with h | h | h | h | h | h | h | h | h | h | h | h
    all_goals rw [h]; decide +kernel
  · refine ⟨?_, by decide +kernel⟩
    intro u
    rcases (show
        u.val = 0 ∨ u.val = 1 ∨ u.val = 2 ∨ u.val = 3 ∨ u.val = 4 ∨
        u.val = 5 ∨ u.val = 6 ∨ u.val = 7 ∨ u.val = 8 ∨ u.val = 9 ∨
        u.val = 10 by omega)
      with h | h | h | h | h | h | h | h | h | h | h
    all_goals rw [h]; decide +kernel
  · refine ⟨?_, by decide +kernel⟩
    intro u
    rcases (show
        u.val = 0 ∨ u.val = 1 ∨ u.val = 2 ∨ u.val = 3 ∨ u.val = 4 ∨
        u.val = 5 ∨ u.val = 6 ∨ u.val = 7 ∨ u.val = 8 ∨ u.val = 9 by omega)
      with h | h | h | h | h | h | h | h | h | h
    all_goals rw [h]; decide +kernel
  · refine ⟨?_, by decide +kernel⟩
    intro u
    rcases (show
        u.val = 0 ∨ u.val = 1 ∨ u.val = 2 ∨ u.val = 3 ∨ u.val = 4 ∨
        u.val = 5 ∨ u.val = 6 ∨ u.val = 7 ∨ u.val = 8 by omega)
      with h | h | h | h | h | h | h | h | h
    all_goals rw [h]; decide +kernel
  · refine ⟨?_, by decide +kernel⟩
    intro u
    rcases (show
        u.val = 0 ∨ u.val = 1 ∨ u.val = 2 ∨ u.val = 3 ∨ u.val = 4 ∨
        u.val = 5 ∨ u.val = 6 ∨ u.val = 7 by omega)
      with h | h | h | h | h | h | h | h
    all_goals rw [h]; decide +kernel
  · refine ⟨?_, by decide +kernel⟩
    intro u
    rcases (show
        u.val = 0 ∨ u.val = 1 ∨ u.val = 2 ∨ u.val = 3 ∨ u.val = 4 ∨
        u.val = 5 ∨ u.val = 6 by omega)
      with h | h | h | h | h | h | h
    all_goals rw [h]; decide +kernel
  · refine ⟨?_, by decide +kernel⟩
    intro u
    rcases (show
        u.val = 0 ∨ u.val = 1 ∨ u.val = 2 ∨ u.val = 3 ∨ u.val = 4 ∨
        u.val = 5 by omega)
      with h | h | h | h | h | h
    all_goals rw [h]; decide +kernel
  · refine ⟨?_, by decide +kernel⟩
    intro u
    rcases (show
        u.val = 0 ∨ u.val = 1 ∨ u.val = 2 ∨ u.val = 3 ∨ u.val = 4 by omega)
      with h | h | h | h | h
    all_goals rw [h]; decide +kernel

theorem covers41At14 :
    ∀ c : Nat, 5 ≤ c → c ≤ 14 → 14 + c ≤ 25 →
      LargeProfileCoverage 41 14 c ∧ LargeRectangleRowsVerified 41 14 c := by
  intro c low ordered size
  rcases (show c = 5 ∨ c = 6 ∨ c = 7 ∨ c = 8 ∨ c = 9 ∨ c = 10 ∨ c = 11 by omega)
    with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · refine ⟨?_, by decide +kernel⟩
    intro u
    rcases (show
        u.val = 0 ∨ u.val = 1 ∨ u.val = 2 ∨ u.val = 3 ∨ u.val = 4 ∨
        u.val = 5 ∨ u.val = 6 ∨ u.val = 7 ∨ u.val = 8 ∨ u.val = 9 ∨
        u.val = 10 ∨ u.val = 11 by omega)
      with h | h | h | h | h | h | h | h | h | h | h | h
    all_goals rw [h]; decide +kernel
  · refine ⟨?_, by decide +kernel⟩
    intro u
    rcases (show
        u.val = 0 ∨ u.val = 1 ∨ u.val = 2 ∨ u.val = 3 ∨ u.val = 4 ∨
        u.val = 5 ∨ u.val = 6 ∨ u.val = 7 ∨ u.val = 8 ∨ u.val = 9 ∨
        u.val = 10 by omega)
      with h | h | h | h | h | h | h | h | h | h | h
    all_goals rw [h]; decide +kernel
  · refine ⟨?_, by decide +kernel⟩
    intro u
    rcases (show
        u.val = 0 ∨ u.val = 1 ∨ u.val = 2 ∨ u.val = 3 ∨ u.val = 4 ∨
        u.val = 5 ∨ u.val = 6 ∨ u.val = 7 ∨ u.val = 8 ∨ u.val = 9 by omega)
      with h | h | h | h | h | h | h | h | h | h
    all_goals rw [h]; decide +kernel
  · refine ⟨?_, by decide +kernel⟩
    intro u
    rcases (show
        u.val = 0 ∨ u.val = 1 ∨ u.val = 2 ∨ u.val = 3 ∨ u.val = 4 ∨
        u.val = 5 ∨ u.val = 6 ∨ u.val = 7 ∨ u.val = 8 by omega)
      with h | h | h | h | h | h | h | h | h
    all_goals rw [h]; decide +kernel
  · refine ⟨?_, by decide +kernel⟩
    intro u
    rcases (show
        u.val = 0 ∨ u.val = 1 ∨ u.val = 2 ∨ u.val = 3 ∨ u.val = 4 ∨
        u.val = 5 ∨ u.val = 6 ∨ u.val = 7 by omega)
      with h | h | h | h | h | h | h | h
    all_goals rw [h]; decide +kernel
  · refine ⟨?_, by decide +kernel⟩
    intro u
    rcases (show
        u.val = 0 ∨ u.val = 1 ∨ u.val = 2 ∨ u.val = 3 ∨ u.val = 4 ∨
        u.val = 5 ∨ u.val = 6 by omega)
      with h | h | h | h | h | h | h
    all_goals rw [h]; decide +kernel
  · refine ⟨?_, by decide +kernel⟩
    intro u
    rcases (show
        u.val = 0 ∨ u.val = 1 ∨ u.val = 2 ∨ u.val = 3 ∨ u.val = 4 ∨
        u.val = 5 by omega)
      with h | h | h | h | h | h
    all_goals rw [h]; decide +kernel

end RamseyC11
end

section
namespace RamseyC11

open RamseyC9

set_option Elab.async false
set_option maxRecDepth 16000
set_option maxHeartbeats 0

theorem covers41At15 :
    ∀ c : Nat, 5 ≤ c → c ≤ 15 → 15 + c ≤ 25 →
      LargeProfileCoverage 41 15 c ∧ LargeRectangleRowsVerified 41 15 c := by
  intro c low ordered size
  rcases (show c = 5 ∨ c = 6 ∨ c = 7 ∨ c = 8 ∨ c = 9 ∨ c = 10 by omega)
    with rfl | rfl | rfl | rfl | rfl | rfl
  · refine ⟨?_, by decide +kernel⟩
    intro u
    rcases (show
        u.val = 0 ∨ u.val = 1 ∨ u.val = 2 ∨ u.val = 3 ∨ u.val = 4 ∨
        u.val = 5 ∨ u.val = 6 ∨ u.val = 7 ∨ u.val = 8 ∨ u.val = 9 ∨
        u.val = 10 ∨ u.val = 11 by omega)
      with h | h | h | h | h | h | h | h | h | h | h | h
    all_goals rw [h]; decide +kernel
  · refine ⟨?_, by decide +kernel⟩
    intro u
    rcases (show
        u.val = 0 ∨ u.val = 1 ∨ u.val = 2 ∨ u.val = 3 ∨ u.val = 4 ∨
        u.val = 5 ∨ u.val = 6 ∨ u.val = 7 ∨ u.val = 8 ∨ u.val = 9 ∨
        u.val = 10 by omega)
      with h | h | h | h | h | h | h | h | h | h | h
    all_goals rw [h]; decide +kernel
  · refine ⟨?_, by decide +kernel⟩
    intro u
    rcases (show
        u.val = 0 ∨ u.val = 1 ∨ u.val = 2 ∨ u.val = 3 ∨ u.val = 4 ∨
        u.val = 5 ∨ u.val = 6 ∨ u.val = 7 ∨ u.val = 8 ∨ u.val = 9 by omega)
      with h | h | h | h | h | h | h | h | h | h
    all_goals rw [h]; decide +kernel
  · refine ⟨?_, by decide +kernel⟩
    intro u
    rcases (show
        u.val = 0 ∨ u.val = 1 ∨ u.val = 2 ∨ u.val = 3 ∨ u.val = 4 ∨
        u.val = 5 ∨ u.val = 6 ∨ u.val = 7 ∨ u.val = 8 by omega)
      with h | h | h | h | h | h | h | h | h
    all_goals rw [h]; decide +kernel
  · refine ⟨?_, by decide +kernel⟩
    intro u
    rcases (show
        u.val = 0 ∨ u.val = 1 ∨ u.val = 2 ∨ u.val = 3 ∨ u.val = 4 ∨
        u.val = 5 ∨ u.val = 6 ∨ u.val = 7 by omega)
      with h | h | h | h | h | h | h | h
    all_goals rw [h]; decide +kernel
  · refine ⟨?_, by decide +kernel⟩
    intro u
    rcases (show
        u.val = 0 ∨ u.val = 1 ∨ u.val = 2 ∨ u.val = 3 ∨ u.val = 4 ∨
        u.val = 5 ∨ u.val = 6 by omega)
      with h | h | h | h | h | h | h
    all_goals rw [h]; decide +kernel

end RamseyC11
end

section
namespace RamseyC11

open RamseyC9

set_option Elab.async false
set_option maxRecDepth 16000
set_option maxHeartbeats 0

theorem covers41At7_5 : LargeProfileCoverage 41 7 5 ∧ LargeRectangleRowsVerified 41 7 5 := by
  refine ⟨?_, by decide +kernel⟩
  intro u
  rcases (show
      u.val = 0 ∨ u.val = 1 ∨ u.val = 2 ∨ u.val = 3 ∨ u.val = 4 ∨
      u.val = 5 ∨ u.val = 6 ∨ u.val = 7 ∨ u.val = 8 ∨ u.val = 9 ∨
      u.val = 10 ∨ u.val = 11 by omega)
    with h | h | h | h | h | h | h | h | h | h | h | h
  all_goals rw [h]; decide +kernel

end RamseyC11
end

section
namespace RamseyC11

open RamseyC9

set_option Elab.async false
set_option maxRecDepth 16000
set_option maxHeartbeats 0

theorem covers41At7_6 : LargeProfileCoverage 41 7 6 ∧ LargeRectangleRowsVerified 41 7 6 := by
  refine ⟨?_, by decide +kernel⟩
  intro u
  rcases (show
      u.val = 0 ∨ u.val = 1 ∨ u.val = 2 ∨ u.val = 3 ∨ u.val = 4 ∨
      u.val = 5 ∨ u.val = 6 ∨ u.val = 7 ∨ u.val = 8 ∨ u.val = 9 ∨
      u.val = 10 by omega)
    with h | h | h | h | h | h | h | h | h | h | h
  all_goals rw [h]; decide +kernel

end RamseyC11
end

section
namespace RamseyC11

open RamseyC9

set_option Elab.async false
set_option maxRecDepth 16000
set_option maxHeartbeats 0

theorem covers41At7_7 : LargeProfileCoverage 41 7 7 ∧ LargeRectangleRowsVerified 41 7 7 := by
  refine ⟨?_, by decide +kernel⟩
  intro u
  rcases (show
      u.val = 0 ∨ u.val = 1 ∨ u.val = 2 ∨ u.val = 3 ∨ u.val = 4 ∨
      u.val = 5 ∨ u.val = 6 ∨ u.val = 7 ∨ u.val = 8 ∨ u.val = 9 by omega)
    with h | h | h | h | h | h | h | h | h | h
  all_goals rw [h]; decide +kernel

end RamseyC11
end

section
namespace RamseyC11

open RamseyC9

set_option Elab.async false
set_option maxRecDepth 16000
set_option maxHeartbeats 0

theorem covers41At8_5 : LargeProfileCoverage 41 8 5 ∧ LargeRectangleRowsVerified 41 8 5 := by
  refine ⟨?_, by decide +kernel⟩
  intro u
  rcases (show
      u.val = 0 ∨ u.val = 1 ∨ u.val = 2 ∨ u.val = 3 ∨ u.val = 4 ∨
      u.val = 5 ∨ u.val = 6 ∨ u.val = 7 ∨ u.val = 8 ∨ u.val = 9 ∨
      u.val = 10 ∨ u.val = 11 by omega)
    with h | h | h | h | h | h | h | h | h | h | h | h
  all_goals rw [h]; decide +kernel

end RamseyC11
end

section
namespace RamseyC11

open RamseyC9

set_option Elab.async false
set_option maxRecDepth 16000
set_option maxHeartbeats 0

theorem covers41At8_6 : LargeProfileCoverage 41 8 6 ∧ LargeRectangleRowsVerified 41 8 6 := by
  refine ⟨?_, by decide +kernel⟩
  intro u
  rcases (show
      u.val = 0 ∨ u.val = 1 ∨ u.val = 2 ∨ u.val = 3 ∨ u.val = 4 ∨
      u.val = 5 ∨ u.val = 6 ∨ u.val = 7 ∨ u.val = 8 ∨ u.val = 9 ∨
      u.val = 10 by omega)
    with h | h | h | h | h | h | h | h | h | h | h
  all_goals rw [h]; decide +kernel

end RamseyC11
end

section
namespace RamseyC11

open RamseyC9

set_option Elab.async false
set_option maxRecDepth 16000
set_option maxHeartbeats 0

theorem covers41At8_7 : LargeProfileCoverage 41 8 7 ∧ LargeRectangleRowsVerified 41 8 7 := by
  refine ⟨?_, by decide +kernel⟩
  intro u
  rcases (show
      u.val = 0 ∨ u.val = 1 ∨ u.val = 2 ∨ u.val = 3 ∨ u.val = 4 ∨
      u.val = 5 ∨ u.val = 6 ∨ u.val = 7 ∨ u.val = 8 ∨ u.val = 9 by omega)
    with h | h | h | h | h | h | h | h | h | h
  all_goals rw [h]; decide +kernel

end RamseyC11
end

section
namespace RamseyC11

open RamseyC9

set_option Elab.async false
set_option maxRecDepth 16000
set_option maxHeartbeats 0

theorem covers41At8_8 : LargeProfileCoverage 41 8 8 ∧ LargeRectangleRowsVerified 41 8 8 := by
  refine ⟨?_, by decide +kernel⟩
  intro u
  rcases (show
      u.val = 0 ∨ u.val = 1 ∨ u.val = 2 ∨ u.val = 3 ∨ u.val = 4 ∨
      u.val = 5 ∨ u.val = 6 ∨ u.val = 7 ∨ u.val = 8 by omega)
    with h | h | h | h | h | h | h | h | h
  all_goals rw [h]; decide +kernel

end RamseyC11
end

section
namespace RamseyC11

open RamseyC9

set_option Elab.async false
set_option maxRecDepth 16000
set_option maxHeartbeats 0

theorem covers41At7 :
    ∀ c : Nat, 5 ≤ c → c ≤ 7 → 7 + c ≤ 25 →
      LargeProfileCoverage 41 7 c ∧ LargeRectangleRowsVerified 41 7 c := by
  intro c low ordered size
  rcases (show c = 5 ∨ c = 6 ∨ c = 7 by omega)
    with rfl | rfl | rfl
  · exact covers41At7_5
  · exact covers41At7_6
  · exact covers41At7_7

theorem covers41At8 :
    ∀ c : Nat, 5 ≤ c → c ≤ 8 → 8 + c ≤ 25 →
      LargeProfileCoverage 41 8 c ∧ LargeRectangleRowsVerified 41 8 c := by
  intro c low ordered size
  rcases (show c = 5 ∨ c = 6 ∨ c = 7 ∨ c = 8 by omega)
    with rfl | rfl | rfl | rfl
  · exact covers41At8_5
  · exact covers41At8_6
  · exact covers41At8_7
  · exact covers41At8_8

end RamseyC11
end

section
namespace RamseyC11

open RamseyC9

/-- Critical floors for bipartite remainders of orders 26 through 31. -/
def bipartiteRemainderFloor41 (r : Nat) : Nat :=
  match r with
  | 26 => 164
  | 27 => 172
  | 28 => 181
  | 29 => 192
  | 30 => 207
  | 31 => 222
  | _ => 0

set_option maxRecDepth 16000 in
set_option maxHeartbeats 0 in
private theorem nearBipartiteRemainderSizes41 :
    ∀ (a c : Fin 17), 26 ≤ a.val+c.val → a.val+c.val ≤ 31 →
      ∀ d : Fin 19, bipartiteRemainderFloor41 (a.val+c.val)+d.val ≤ a.val*c.val →
        ∀ i j : Fin 4, 6*i.val≤d.val → 6*j.val≤d.val →
          6*(i.val+j.val)≤d.val+i.val*j.val →
          26≤a.val+c.val-i.val-j.val ∧ 11≤a.val-i.val ∧ 11≤c.val-j.val ∧
          7≤a.val-d.val/3 ∧ 7≤c.val-d.val/3 := by decide +kernel

private theorem maximumBipartiteRemainderDeficit41 :
    ∀ a c : Fin 17, 26≤a.val+c.val → a.val+c.val≤31 →
      a.val*c.val ≤ bipartiteRemainderFloor41 (a.val+c.val)+18 := by decide +kernel

private theorem rectangleDeficit_ge_row_threshold {G : Graph n} (A B : List (Fin n))
    (k : Nat) (miss : ∀ x ∈ A, G.degreeIn B x + k ≤ B.length) :
    k*A.length ≤ rectangleDeficit G A B := by
  by_cases zero : A=[]
  · simp [zero,rectangleDeficit,attachmentCut]
  obtain ⟨x,hx⟩ := List.exists_mem_of_ne_nil A zero
  have big : k≤B.length := by have h := miss x hx; omega
  have cut := attachmentCut_le G A B (B.length-k) (fun x hx => by
    have h := miss x hx
    omega)
  unfold rectangleDeficit
  have sum : A.length*(B.length-k)+k*A.length = A.length*B.length := by
    rw [Nat.mul_comm k A.length,← Nat.mul_add,show B.length-k+k=B.length by omega]
  omega

/-- Removing rows and columns missing at least six entries retains a
large enough rectangle at every critical bipartite remainder order. -/
private theorem bipartite_remainder_weak_cut_sizes41 {G : Graph n} (A B : List (Fin n))
    (ndA : A.Nodup) (ndB : B.Nodup)
    (disjoint : ∀ x ∈ A, ∀ y ∈ B, x ≠ y)
    (la : A.length ≤ 16) (lb : B.length ≤ 16) (lo : 26 ≤ A.length+B.length)
    (hi : A.length+B.length ≤ 31)
    (dense : bipartiteRemainderFloor41 (A.length+B.length) ≤ attachmentCut G A B) :
    ∃ L R : List (Fin n), L ⊆ A ∧ R ⊆ B ∧ (L++R).Nodup ∧ rectangleDeficit G L R≤18 ∧
      26≤L.length+R.length ∧ 11≤L.length ∧ 11≤R.length ∧
      (∀ x ∈ L, R.length≤G.degreeIn R x+5) ∧
      (∀ y ∈ R, L.length≤G.degreeIn L y+5) ∧
      7≤(L.filter fun x => by classical exact decide (R.length≤G.degreeIn R x+2)).length ∧
      7≤(R.filter fun y => by classical exact decide (L.length≤G.degreeIn L y+2)).length := by
  classical
  let filterA (x : Fin n) := decide (B.length≤G.degreeIn B x+5)
  let filterB (y : Fin n) := decide (A.length≤G.degreeIn A y+5)
  let L := A.filter filterA
  let R := B.filter filterB
  let I := A.filter (fun x => !filterA x)
  let J := B.filter (fun y => !filterB y)
  have pA : (L++I).Perm A := List.filter_append_perm filterA A
  have pB : (R++J).Perm B := List.filter_append_perm filterB B
  have leftS := pA.length_eq
  have rightS := pB.length_eq
  rw [List.length_append] at leftS rightS
  let d := rectangleDeficit G A B
  have bound : bipartiteRemainderFloor41 (A.length+B.length)+d ≤ A.length*B.length := by
    have cap := attachmentCut_le_product G A B
    unfold d rectangleDeficit
    omega
  have top : A.length*B.length ≤ bipartiteRemainderFloor41 (A.length+B.length)+18 :=
    maximumBipartiteRemainderDeficit41 ⟨A.length,by omega⟩ ⟨B.length,by omega⟩ lo hi
  have dBound : d<19 := by omega
  have iCap : 6*I.length ≤ rectangleDeficit G I B := rectangleDeficit_ge_row_threshold I B 6 (by
    intro x hx
    have h := (List.mem_filter.mp hx).2
    change (!decide (B.length≤G.degreeIn B x+5))=true at h
    have low : ¬ B.length≤G.degreeIn B x+5 := by simpa using h
    omega)
  have jCap : 6*J.length ≤ rectangleDeficit G A J := by
    rw [rectangleDeficit_comm G A J]
    apply rectangleDeficit_ge_row_threshold
    intro y hy
    have h := (List.mem_filter.mp hy).2
    change (!decide (A.length≤G.degreeIn A y+5))=true at h
    have low : ¬ A.length≤G.degreeIn A y+5 := by simpa using h
    omega
  have splitD : d = rectangleDeficit G L R + rectangleDeficit G L J +
      rectangleDeficit G I R + rectangleDeficit G I J := by
    unfold d
    rw [← rectangleDeficit_perm_left pA B,← rectangleDeficit_perm_right pB (L++I),
      rectangleDeficit_append_left,rectangleDeficit_append_right,rectangleDeficit_append_right]
    omega
  rw [← rectangleDeficit_perm_right pB I,rectangleDeficit_append_right] at iCap
  rw [← rectangleDeficit_perm_left pA J,rectangleDeficit_append_left] at jCap
  have overlap : rectangleDeficit G I J ≤ I.length*J.length := by unfold rectangleDeficit; omega
  have nI : 6*I.length≤d := by omega
  have nJ : 6*J.length≤d := by omega
  have coupled : 6*(I.length+J.length)≤d+I.length*J.length := by omega
  have iRange : I.length<4 := by omega
  have jRange : J.length<4 := by omega
  have shapes := nearBipartiteRemainderSizes41
    ⟨A.length,by omega⟩ ⟨B.length,by omega⟩ lo hi ⟨d,dBound⟩ bound
    ⟨I.length,iRange⟩ ⟨J.length,jRange⟩ nI nJ coupled
  have preserve (X Y Z : List (Fin n)) (p : (Y++Z).Perm X) (x : Fin n) (k : Nat)
      (h : X.length≤G.degreeIn X x+k) : Y.length≤G.degreeIn Y x+k := by
    have sz := p.length_eq
    rw [List.length_append] at sz
    have deg := degreeIn_perm_right (G := G) p x
    rw [G.degreeIn_append] at deg
    have cap := degreeIn_le_length G Z x
    omega
  have strong (X Y Y' rest X' : List (Fin n)) (nd : X.Nodup)
      (p : (Y'++rest).Perm Y)
      (keep : ∀ x ∈ X, Y.length≤G.degreeIn Y x+2 → x∈X')
      (count : 7≤X.length-rectangleDeficit G X Y/3) :
      7≤(X'.filter fun x => decide (Y'.length≤G.degreeIn Y' x+2)).length := by
    let good (x : Fin n) := decide (Y.length≤G.degreeIn Y x+2)
    let Bad := X.filter fun x => !good x
    let Strong := X.filter good
    have sp := List.filter_append_perm good X
    have sz := sp.length_eq
    change (Strong++Bad).length=X.length at sz
    rw [List.length_append] at sz
    have d3 : 3*Bad.length ≤ rectangleDeficit G Bad Y := rectangleDeficit_ge_row_threshold Bad Y 3 (by
      intro x hx
      have h := (List.mem_filter.mp hx).2
      change (!decide (Y.length≤G.degreeIn Y x+2))=true at h
      have no : ¬Y.length≤G.degreeIn Y x+2 := by simpa using h
      omega)
    have total : rectangleDeficit G X Y = rectangleDeficit G Strong Y + rectangleDeficit G Bad Y := by
      rw [← rectangleDeficit_perm_left sp Y,rectangleDeficit_append_left]
    have enlarge : Strong ⊆ X'.filter (fun x => decide (Y'.length≤G.degreeIn Y' x+2)) := by
      intro x mem
      obtain ⟨hx,h⟩ := List.mem_filter.mp mem
      have adj : Y.length≤G.degreeIn Y x+2 := of_decide_eq_true h
      exact List.mem_filter.mpr ⟨keep x hx adj,decide_eq_true (preserve Y Y' rest p x 2 adj)⟩
    have goodNodup : Strong.Nodup := nd.filter _
    have size := goodNodup.length_le_of_subset enlarge
    omega
  have lsub : L ⊆ A := fun _ h => (List.mem_filter.mp h).1
  have rsub : R ⊆ B := fun _ h => (List.mem_filter.mp h).1
  have distinct : (L++R).Nodup := List.nodup_append.mpr
    ⟨ndA.filter _,ndB.filter _,fun x hx y hy => disjoint x (lsub hx) y (rsub hy)⟩
  have rem : rectangleDeficit G L R≤18 := by omega
  refine ⟨L,R,lsub,rsub,distinct,rem,?_,?_,?_,?_,?_,?_,?_⟩
  · have h := shapes.1
    change 26≤A.length+B.length-I.length-J.length at h
    omega
  · have h := shapes.2.1
    change 11≤A.length-I.length at h
    omega
  · have h := shapes.2.2.1
    change 11≤B.length-J.length at h
    omega
  · intro x hx
    exact preserve B R J pB x 5 (of_decide_eq_true (List.mem_filter.mp hx).2)
  · intro y hy
    exact preserve A L I pA y 5 (of_decide_eq_true (List.mem_filter.mp hy).2)
  · have count := shapes.2.2.2.1
    change 7≤A.length-d/3 at count
    exact strong A B R J L ndA pB (fun x hx h =>
      List.mem_filter.mpr ⟨hx,decide_eq_true (by omega)⟩) count
  · have count := shapes.2.2.2.2
    change 7≤B.length-d/3 at count
    change 7≤B.length-rectangleDeficit G A B/3 at count
    rw [rectangleDeficit_comm G A B] at count
    exact strong B A L I R ndB pA (fun y hy h =>
      List.mem_filter.mpr ⟨hy,decide_eq_true (by omega)⟩) count

private theorem nearCut_evenPath {G : Graph n} (A B : List (Fin n))
    (ndA : A.Nodup) (ndB : B.Nodup)
    (disj : ∀ a ∈ A, ∀ b ∈ B, a ≠ b)
    (strong : 7 ≤ (A.filter fun x => by classical exact decide (B.length ≤ G.degreeIn B x+2)).length)
    {x y : Fin n} (xa : x ∈ A) (ya : y ∈ A) (ne : x ≠ y)
    (dx : B.length ≤ G.degreeIn B x+5) (dy : B.length ≤ G.degreeIn B y+5) (size : 10 ≤ B.length)
    (endpoint : 11 ≤ B.length ∨ B.length ≤ G.degreeIn B y+2)
    (k : Nat) (positive : 0<k) (bound : k≤4) : CorePath G (2*k) x y (A++B) := by
  classical
  let good (x : Fin n) := decide (B.length ≤ G.degreeIn B x+2)
  let S := A.filter good
  let T := (S.erase x).erase y
  have ns : S.Nodup := ndA.filter _
  have nt : T.Nodup := (ns.erase _).erase _
  have nr : k-1 ≤ T.length := by
    have s7 : 7 ≤ S.length := strong
    simp only [T,List.length_erase]
    split <;> split <;> omega
  have pick (i : Fin (k+1)) (h0 : i.val≠0) (hk : i.val≠k) : i.val-1<T.length := by omega
  let f (i : Fin (k+1)) : Fin n :=
    if h0 : i.val=0 then x
    else if hk : i.val=k then y
    else T[i.val-1]'(pick i h0 hk)
  have f0 : f 0=x := by simp [f]
  have fk : f (Fin.last k)=y := by
    simp [f,show k≠0 by omega]
  have member (i) : f i ∈ A := by
    unfold f
    split
    · exact xa
    split
    · exact ya
    have h : T[i.val-1]'(pick i ‹_› ‹_›) ∈ T := List.getElem_mem _
    exact (List.mem_filter.mp ((List.mem_of_mem_erase (List.mem_of_mem_erase h)) : _ ∈ S)).1
  have inner (i : Fin (k+1)) (h0 : i.val≠0) (hk : i.val≠k) :
      B.length≤G.degreeIn B (f i)+2 := by
    rw [show f i = T[i.val-1]'(pick i h0 hk) by unfold f; rw [dite_eq_right h0,dite_eq_right hk]]
    have h : T[i.val-1]'(pick i h0 hk) ∈ T := List.getElem_mem _
    have hs : T[i.val-1]'(pick i h0 hk) ∈ S := List.mem_of_mem_erase (List.mem_of_mem_erase h)
    exact of_decide_eq_true (List.mem_filter.mp hs).2
  have notX (i : Fin (k+1)) (h0 : i.val≠0) (hk : i.val≠k) :
      f i ≠ x := by
    rw [show f i = T[i.val-1]'(pick i h0 hk) by unfold f; rw [dite_eq_right h0,dite_eq_right hk]]
    have h : T[i.val-1]'(pick i h0 hk) ∈ T := List.getElem_mem _
    exact (ns.mem_erase_iff.mp (List.mem_of_mem_erase h)).1
  have notY (i : Fin (k+1)) (h0 : i.val≠0) (hk : i.val≠k) :
      f i ≠ y := by
    rw [show f i = T[i.val-1]'(pick i h0 hk) by unfold f; rw [dite_eq_right h0,dite_eq_right hk]]
    have h : T[i.val-1]'(pick i h0 hk) ∈ T := List.getElem_mem _
    exact ((ns.erase _).mem_erase_iff.mp h).1
  have injective : Function.Injective f := by
    intro i j eq
    apply Fin.ext
    by_cases h0 : i.val=0
    · have xi : f i=x := by unfold f; rw [dite_eq_left h0]
      by_cases j0 : j.val=0
      · omega
      by_cases jk : j.val=k
      · have yj : f j=y := by unfold f; rw [dite_eq_right j0,dite_eq_left jk]
        exact False.elim (ne (xi.symm.trans (eq.trans yj)))
      · exact False.elim (notX j j0 jk (eq.symm.trans xi))
    by_cases hk : i.val=k
    · have yi : f i=y := by unfold f; rw [dite_eq_right h0,dite_eq_left hk]
      by_cases j0 : j.val=0
      · have xj : f j=x := by unfold f; rw [dite_eq_left j0]
        exact False.elim (ne (xj.symm.trans (eq.symm.trans yi)))
      by_cases jk : j.val=k
      · omega
      · exact False.elim (notY j j0 jk (eq.symm.trans yi))
    by_cases j0 : j.val=0
    · exact False.elim (notX i h0 hk (eq.trans (by unfold f; rw [dite_eq_left j0])))
    by_cases jk : j.val=k
    · exact False.elim (notY i h0 hk (eq.trans (by unfold f; rw [dite_eq_right j0,dite_eq_left jk])))
    have equal : inList T ⟨i.val-1,pick i h0 hk⟩ = inList T ⟨j.val-1,pick j j0 jk⟩ := by
      unfold f at eq
      rw [dite_eq_right h0,dite_eq_right hk,dite_eq_right j0,dite_eq_right jk] at eq
      exact eq
    have nums := congrArg Fin.val (inList_injective T nt equal)
    change i.val-1=j.val-1 at nums
    omega
  have deg (v : Fin n) : G.neighbourCountOn (inList B) v = G.degreeIn B v := by
    rw [← G.cycle_degree_eq_contacts (inList B) v,alternating_map_inList_finRange B]
  have weak (i : Fin (k+1)) : B.length≤G.degreeIn B (f i)+5 := by
    by_cases h₁ : i.val=0
    · unfold f; rwa [dite_eq_left h₁]
    by_cases h₂ : i.val=k
    · unfold f; rwa [dite_eq_right h₁,dite_eq_left h₂]
    have hi := inner i h₁ h₂
    omega
  have enough (i : Fin k) : i.val < G.commonNeighbourCountOn (inList B) (f i.castSucc) (f i.succ) := by
    have h := G.commonNeighbourCountOn_lower (inList B) (f i.castSucc) (f i.succ)
    rw [deg,deg] at h
    have xw := weak i.castSucc
    have yw := weak i.succ
    by_cases single : k=1
    · rcases endpoint with many | ystrong
      · omega
      · have j : i.succ = Fin.last k := by apply Fin.ext; simp; omega
        rw [j,fk] at h ⊢
        omega
    by_cases large : 11≤B.length
    · by_cases first : i.val=0
      · have yhi := inner i.succ (by simp) (by simp; omega)
        omega
      · have xhi := inner i.castSucc first (by simpa using (Nat.ne_of_lt i.isLt))
        omega
    · have ystrong := endpoint.resolve_left large
      have high : B.length≤G.degreeIn B (f i.succ)+2 := by
        by_cases last : i.val+1=k
        · have j : i.succ=Fin.last k := by apply Fin.ext; simpa using last
          rwa [j,fk]
        · exact inner i.succ (by simp) (by simpa using last)
      by_cases first : i.val=0
      · omega
      · have xhi := inner i.castSucc first (by simpa using (Nat.ne_of_lt i.isLt))
        omega
  obtain ⟨P,vertices⟩ := G.alternatingPath_of_common_counts (inList B) f
    (inList_injective _ ndB) injective
    (fun i j => disj _ (member i) _ (inList_mem B j)) enough
  refine ⟨P.reframe f0 fk, fun i => ?_⟩
  rcases vertices i with ⟨j,h⟩ | ⟨j,h⟩
  · exact List.mem_append_left _ (h.symm ▸ member j)
  · exact List.mem_append_right _ (h.symm ▸ inList_mem B j)

private theorem nearCut_crossPath {G : Graph n} (A B : List (Fin n))
    (ndA : A.Nodup) (ndB : B.Nodup)
    (disj : ∀ a ∈ A, ∀ b ∈ B, a ≠ b)
    (strong : 7 ≤ (A.filter fun x => by classical exact decide (B.length ≤ G.degreeIn B x+2)).length)
    {x y : Fin n} (xa : x ∈ A) (yb : y ∈ B)
    (dx : B.length ≤ G.degreeIn B x+5) (dy : A.length ≤ G.degreeIn A y+5)
    (size : 11 ≤ B.length) (k : Nat) (positive : 0 < k) (bound : k ≤ 4) :
    CorePath G (2*k+1) x y (A++B) := by
  classical
  let S := A.filter (fun p => decide (B.length ≤ G.degreeIn B p+2))
  let T := S.erase x
  have ndS : S.Nodup := ndA.filter _
  have sub (t) (ht : t ∈ T) : t ∈ A := (List.mem_filter.mp (List.mem_of_mem_erase ht)).1
  have many : 6 ≤ T.length := by
    have s7 : 7 ≤ S.length := strong
    simp only [T,List.length_erase]
    split <;> omega
  have connector : ∃ t ∈ T, G.Adj y t := by
    apply Classical.byContradiction
    intro no
    have spare := perm_seed_rest ndA ((ndA.filter _).erase x) sub
    have length := spare.length_eq
    change A.length=(T++A.filter (fun x => decide (x ∉ T))).length at length
    rw [List.length_append] at length
    have count : G.degreeIn A y = G.degreeIn (T++A.filter (fun x => decide (x ∉ T))) y :=
      degreeIn_perm_right spare y
    have noEdges : ∀ w ∈ T, ¬ G.Adj y w := fun w hw yw => no ⟨w,hw,yw⟩
    rw [G.degreeIn_append,degreeIn_zero_of_no_adj noEdges,Nat.zero_add] at count
    have cap := degreeIn_le_length G (A.filter fun x => decide (x ∉ T)) y
    omega
  obtain ⟨t,ht,yt⟩ := connector
  have tx : t ≠ x := (ndS.mem_erase_iff.mp ht).1
  have dt : B.length ≤ G.degreeIn B t+2 := of_decide_eq_true (List.mem_filter.mp (List.mem_of_mem_erase ht)).2
  let B' := B.erase y
  have len : B'.length = B.length-1 := List.length_erase_of_mem yb
  have shrink (v : Fin n) (m : Nat) (h : B.length ≤ G.degreeIn B v+m) :
      B'.length ≤ G.degreeIn B' v+m := by
    have perm := List.perm_cons_erase (a := y) yb
    have diff : G.degreeIn B v = G.degreeIn (y::B') v := degreeIn_perm_right perm v
    change G.degreeIn B v = G.degreeIn (y::B') v at diff
    rw [show y::B'= [y]++B' by rfl,G.degreeIn_append] at diff
    have one := degreeIn_le_length G [y] v
    simp only [List.length_singleton] at one
    omega
  have plenty : 7 ≤ (A.filter fun x => decide (B'.length ≤ G.degreeIn B' x+2)).length := by
    have sub : S ⊆ A.filter (fun x => decide (B'.length ≤ G.degreeIn B' x+2)) := by
      intro v mem
      obtain ⟨vA,hd⟩ := List.mem_filter.mp mem
      exact List.mem_filter.mpr ⟨vA,decide_eq_true (shrink v 2 (of_decide_eq_true hd))⟩
    have length := ndS.length_le_of_subset sub
    exact Nat.le_trans strong length
  have even := nearCut_evenPath A B' ndA (ndB.erase y)
    (fun a ha b hb => disj a ha b (List.mem_of_mem_erase hb)) plenty xa (sub t ht) tx.symm
    (shrink x 5 dx) (shrink t 5 (by omega)) (by omega) (Or.inr (shrink t 2 dt)) k positive bound
  have fresh : y ∉ A++B' := fun h => (List.mem_append.mp h).elim
    (fun hy => disj y hy y yb rfl)
    (fun hy => ((ndB.mem_erase_iff.mp hy).1 rfl))
  exact CorePath.mono (CorePath.appendVertex even fresh (G.symmetric yt)) (by
    intro v hv
    rcases List.mem_cons.mp hv with rfl | hv
    · exact List.mem_append_right _ yb
    rcases List.mem_append.mp hv with a | b
    · exact List.mem_append_left _ a
    · exact List.mem_append_right _ (List.mem_of_mem_erase b))

/-- A rectangle with at most five missing entries per vertex and
seven vertices on each side missing at most two has all prescribed paths. -/
private theorem alternatingCore_of_weak_cut {G : Graph n} (A B : List (Fin n))
    (nd : (A++B).Nodup) (a : 11≤A.length) (b : 11≤B.length)
    (stableA : ∀ x ∈ A, ∀ y ∈ A, ¬ G.Adj x y) (stableB : ∀ x ∈ B, ∀ y ∈ B, ¬ G.Adj x y)
    (weakA : ∀ x ∈ A, B.length≤G.degreeIn B x+5) (weakB : ∀ y ∈ B, A.length≤G.degreeIn A y+5)
    (strongA : 7 ≤ (A.filter fun x => by classical exact decide (B.length ≤ G.degreeIn B x+2)).length)
    (strongB : 7 ≤ (B.filter fun y => by classical exact decide (A.length ≤ G.degreeIn A y+2)).length) :
    ∃ D : AlternatingCore G, D.left=A ∧ D.right=B := by
  obtain ⟨ndA,ndB,disj⟩ := List.nodup_append.mp nd
  have even (d : Nat) (hd : d ∈ [2,4,6,8]) : ∃ k, 0<k ∧ k≤4 ∧ d=2*k := by
    simp at hd
    rcases hd with rfl | rfl | rfl | rfl
    · exact ⟨1,by decide,by decide,rfl⟩
    · exact ⟨2,by decide,by decide,rfl⟩
    · exact ⟨3,by decide,by decide,rfl⟩
    · exact ⟨4,by decide,by decide,rfl⟩
  have odd (d : Nat) (hd : d ∈ [3,5,7,9]) : ∃ k, 0<k ∧ k≤4 ∧ d=2*k+1 := by
    simp at hd
    rcases hd with rfl | rfl | rfl | rfl
    · exact ⟨1,by decide,by decide,rfl⟩
    · exact ⟨2,by decide,by decide,rfl⟩
    · exact ⟨3,by decide,by decide,rfl⟩
    · exact ⟨4,by decide,by decide,rfl⟩
  refine ⟨⟨A,B,by omega,by omega,ndA,ndB,disj,stableA,stableB,?_,?_,?_⟩,rfl,rfl⟩
  · intro x hx y hy ne d hd
    obtain ⟨k,k0,k4,rfl⟩ := even d hd
    exact nearCut_evenPath A B ndA ndB disj strongA hx hy ne (weakA x hx) (weakA y hy)
      (by omega) (Or.inl b) k k0 k4
  · intro x hx y hy ne d hd
    obtain ⟨k,k0,k4,rfl⟩ := even d hd
    have p := nearCut_evenPath B A ndB ndA (fun y hy x hx => (disj x hx y hy).symm)
      strongB hx hy ne (weakB x hx) (weakB y hy) (by omega) (Or.inl a) k k0 k4
    exact CorePath.mono p (fun _ h => List.perm_append_comm.mem_iff.mp h)
  · intro x hx y hy d hd
    obtain ⟨k,k0,k4,rfl⟩ := odd d hd
    exact nearCut_crossPath A B ndA ndB disj strongA hx hy (weakA x hx) (weakB y hy) b k k0 k4

set_option maxHeartbeats 0 in
private theorem weakCut_density_table :
    ∀ a b : Fin 17, 11 ≤ a.val → 11 ≤ b.val → 26 ≤ a.val+b.val →
      densityBound (a.val+b.val)+18 < a.val*b.val := by decide +kernel

private theorem seed_in_weak_cut {G : Graph n} (A B : List (Fin n)) (nd : (A++B).Nodup)
    (aLo : 11≤A.length) (bLo : 11≤B.length) (aHi : A.length≤16) (bHi : B.length≤16)
    (size : 26≤A.length+B.length) (limit : rectangleDeficit G A B≤18)
    (stableA : ∀ x ∈ A, ∀ y ∈ A, ¬G.Adj x y) (stableB : ∀ x ∈ B, ∀ y ∈ B, ¬G.Adj x y)
    (indep : ¬G.HasIndependentSet 17) :
    ∃ C : AlternatingCore G, C.left.length=5 ∧ C.right.length=5 ∧
      (∀ a ∈ C.left, ∀ b ∈ C.right, G.Adj a b) ∧
      ((C.left⊆A ∧ C.right⊆B) ∨ (C.left⊆B ∧ C.right⊆A)) := by
  classical
  let R := A++B
  let H := G.induced (inList R)
  have inj := inList_injective R nd
  have counts : H.edgeCount = G.edgeCountIn R := by
    rw [← H.edgeCountIn_finRange,G.edgeCountIn_induced,alternating_map_inList_finRange]
  have budget := weakCut_density_table ⟨A.length,by omega⟩ ⟨B.length,by omega⟩ aLo bLo size
  change densityBound (A.length+B.length)+18 < A.length*B.length at budget
  have bip : H.Bipartite := by
    refine ⟨fun v => decide (inList R v ∈ A), fun i j ij same => ?_⟩
    change G.Adj (inList R i) (inList R j) at ij
    have eq := Bool.eq_iff_iff.mp same
    by_cases first : inList R i ∈ A
    · exact stableA _ first _ (of_decide_eq_true (eq.mp (decide_eq_true first))) ij
    · have second : ¬ inList R j ∈ A := fun h =>
        first (of_decide_eq_true (eq.mpr (decide_eq_true h)))
      exact stableB _ ((List.mem_append.mp (inList_mem R i)).resolve_left first)
        _ ((List.mem_append.mp (inList_mem R j)).resolve_left second) ij
  have indH : ¬ H.HasIndependentSet 17 := by
    rintro ⟨f,injF,stable⟩
    exact indep ⟨inList R∘f,inj.comp injF,stable⟩
  have present : ContainsInducedK55 H := by
    apply Classical.byContradiction
    intro no
    have cap := edgeCount_le_densityBound_of_bipartite (G := H) (by simp [R]; omega) indH no bip
    rw [counts] at cap
    have len : R.length=A.length+B.length := List.length_append
    rw [len] at cap
    have e : G.edgeCountIn R = attachmentCut G A B := by
      rw [show R=A++B by rfl,edgeCountIn_join,
        edgeCountIn_zero_of_stable stableA,edgeCountIn_zero_of_stable stableB,Nat.zero_add]
    rw [e] at cap
    change A.length*B.length - attachmentCut G A B ≤ 18 at limit
    omega
  obtain ⟨labels,injLabels,edge⟩ := present
  let f := inList R ∘ labels
  have mapIn (i) : f i ∈ A ∨ f i ∈ B := List.mem_append.mp (inList_mem R (labels i))
  have adj (i j) : G.Adj (f i) (f j) ↔ (i.val<5 ∧ 5≤j.val) ∨ (j.val<5 ∧ 5≤i.val) := edge i j
  have order (P Q : List (Fin n)) (split : ∀ i, f i ∈ P ∨ f i ∈ Q)
      (stableP : ∀ x ∈ P, ∀ y ∈ P, ¬G.Adj x y) (stableQ : ∀ x ∈ Q, ∀ y ∈ Q, ¬G.Adj x y)
      (hp : f 0 ∈ P) :
      ∃ C : AlternatingCore G, C.left.length=5 ∧ C.right.length=5 ∧
        (∀ a ∈ C.left, ∀ b ∈ C.right, G.Adj a b) ∧ C.left⊆P ∧ C.right⊆Q := by
    have r (j : Fin 10) (hj : 5≤j.val) : f j ∈ Q :=
      (split j).resolve_left (fun hjP => stableP _ hp _ hjP ((adj 0 j).mpr (Or.inl ⟨by decide,hj⟩)))
    have l (i : Fin 10) (hi : i.val<5) : f i ∈ P :=
      (split i).resolve_right (fun hiQ =>
        stableQ _ hiQ _ (r 5 (by decide)) ((adj i 5).mpr (Or.inl ⟨hi,by decide⟩)))
    exact inducedK55_core_with_sides f (inj.comp injLabels) adj P Q l r
  rcases mapIn 0 with atA | atB
  · obtain ⟨C,l,r,cross,ca,cb⟩ := order A B mapIn stableA stableB atA
    exact ⟨C,l,r,cross,Or.inl ⟨ca,cb⟩⟩
  · obtain ⟨C,l,r,cross,ca,cb⟩ := order B A (fun i => (mapIn i).symm) stableB stableA atB
    exact ⟨C,l,r,cross,Or.inr ⟨ca,cb⟩⟩

/-- A bipartite remainder at any of the six critical orders in a dense
order-41 block falls strictly below the required remainder floor. -/
theorem edgeCountIn_lt_bipartite_remainder_floor41 {G : Graph 41}
    (conn : G.IsTwoConnected) (avoid : ¬ ContainsC11 G) (indep : ¬ G.HasIndependentSet 17)
    (nonbip : ¬ G.Bipartite) (dense : requiredBlockEdges 41 ≤ G.edgeCount)
    (R : List (Fin 41)) (ndR : R.Nodup) (lo : 26≤R.length) (hi : R.length≤31)
    (bip : (G.induced (inList R)).Bipartite) :
    G.edgeCountIn R < bipartiteRemainderFloor41 R.length := by
  classical
  apply Classical.byContradiction
  intro over
  obtain ⟨part,proper⟩ := bip
  let A := ((List.finRange R.length).filter part).map (inList R)
  let B := ((List.finRange R.length).filter fun i => !part i).map (inList R)
  have perm : (A++B).Perm R := by
    have cert := (List.filter_append_perm part (List.finRange R.length)).map (inList R)
    simpa only [A,B,List.map_append,alternating_map_inList_finRange] using cert
  have ndAB := perm.nodup_iff.mpr ndR
  obtain ⟨ndA,ndB,ab⟩ := List.nodup_append.mp ndAB
  have stableA (x) (hx : x ∈ A) (y) (hy : y ∈ A) (xy : G.Adj x y) : False := by
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hx
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hy
    exact proper i j xy ((List.mem_filter.mp hi).2.trans (List.mem_filter.mp hj).2.symm)
  have stableB (x) (hx : x ∈ B) (y) (hy : y ∈ B) (xy : G.Adj x y) : False := by
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hx
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hy
    have il : part i = false := by simpa using (List.mem_filter.mp hi).2
    have jl : part j = false := by simpa using (List.mem_filter.mp hj).2
    exact proper i j xy (il.trans jl.symm)
  have sideCap (X : List (Fin 41)) (nd : X.Nodup)
      (st : ∀ x ∈ X, ∀ y ∈ X, ¬G.Adj x y) : X.length ≤ 16 := by
    apply Classical.byContradiction
    intro bad
    exact indep (G.hasIndependentSet_of_list X nd (by omega) st)
  have a16 := sideCap A ndA stableA
  have b16 := sideCap B ndB stableB
  have sum : A.length+B.length=R.length := by simpa only [List.length_append] using perm.length_eq
  have ec : G.edgeCountIn R=attachmentCut G A B := by
    rw [← G.edgeCountIn_perm perm,edgeCountIn_join,
      edgeCountIn_zero_of_stable stableA,edgeCountIn_zero_of_stable stableB,Nat.zero_add]
  have lower : bipartiteRemainderFloor41 (A.length+B.length)≤attachmentCut G A B := by
    rw [sum,← ec]
    omega
  obtain ⟨L,M,lA,mB,ndLM,remaining,lmSize,l11,m11,weakL,weakM,strongL,strongM⟩ :=
    bipartite_remainder_weak_cut_sizes41 A B ndA ndB ab a16 b16 (by omega) (by omega) lower
  -- The two filtered parts retain their independent sides and the original
  -- total missing-edge budget.
  obtain ⟨ndL,ndM,_⟩ := List.nodup_append.mp ndLM
  have ls : ∀ x ∈ L, ∀ y ∈ L, ¬G.Adj x y := fun x hx y hy => stableA _ (lA hx) _ (lA hy)
  have ms : ∀ x ∈ M, ∀ y ∈ M, ¬G.Adj x y := fun x hx y hy => stableB _ (mB hx) _ (mB hy)
  obtain ⟨D,dL,dM⟩ := alternatingCore_of_weak_cut L M ndLM l11 m11 ls ms weakL weakM strongL strongM
  have l16 := Nat.le_trans (ndL.length_le_of_subset lA) a16
  have m16 := Nat.le_trans (ndM.length_le_of_subset mB) b16
  obtain ⟨C,cL,cM,cross,side⟩ := seed_in_weak_cut L M ndLM l11 m11 l16 m16 lmSize remaining ls ms indep
  have impossible (E : AlternatingCore G) (length : 26 ≤ E.order)
      (subL : C.left ⊆ E.left) (subR : C.right ⊆ E.right) : False := by
    obtain ⟨F,fl,fr,maximum⟩ := C.exists_maximum_extension
    have cap := F.dense_maximum_extension_order_le_large_core_limit C maximum cL cM cross
      fl fr (by decide) (by decide) conn avoid indep nonbip dense
    have ge := maximum E subL subR
    omega
  rcases side with ⟨subL,subR⟩ | ⟨subL,subR⟩
  · exact impossible D (by unfold AlternatingCore.order; rwa [dL,dM]) (dL.symm ▸ subL) (dM.symm ▸ subR)
  · exact impossible (AlternatingCore.swap D) (by
      change 26 ≤ D.right.length+D.left.length
      rw [dL,dM]; omega) (by change C.left ⊆ D.right; rwa [dM])
      (by change C.right ⊆ D.left; rwa [dL])

/-- At order 41, the ten-vertex maximal core can survive only if its
31-vertex remainder is nonbipartite and has at least 222 edges. -/
theorem AlternatingCore.dense_nonbipartite_complement_order_thirty_one
    {G : Graph 41} (C seed : AlternatingCore G)
    (maximum : ∀ D : AlternatingCore G, seed.left ⊆ D.left → seed.right ⊆ D.right → D.order ≤ C.order)
    (subL : seed.left ⊆ C.left) (subR : seed.right ⊆ C.right)
    (ls : seed.left.length = 5) (rs : seed.right.length = 5)
    (cross : ∀ x ∈ seed.left, ∀ y ∈ seed.right, G.Adj x y)
    (order : C.order = 10) (conn : G.IsTwoConnected) (avoid : ¬ ContainsC11 G)
    (indep : ¬ G.HasIndependentSet 17) (nonbip : ¬ G.Bipartite)
    (dense : requiredBlockEdges 41 ≤ G.edgeCount) :
    ∃ R : List (Fin 41), R.Nodup ∧ R.length = 31 ∧ 222 ≤ G.edgeCountIn R ∧
      ¬ (G.induced (inList R)).Bipartite := by
  obtain ⟨R,nd,len,edges⟩ := C.dense_complement_of_ten_core_large seed maximum subL subR ls rs cross
    order conn avoid indep nonbip (by decide) (by decide) dense
  change R.length = 31 at len
  change 222 ≤ G.edgeCountIn R at edges
  refine ⟨R,nd,len,edges,?_⟩
  intro bip
  have cap := edgeCountIn_lt_bipartite_remainder_floor41 conn avoid indep nonbip dense
    R nd (by omega) (by omega) bip
  rw [len] at cap
  exact Nat.not_lt_of_ge edges cap

private theorem dense_remainder_delete_for_floor {G : Graph n} (S : List (Fin n))
    (target : Nat) (plenty : target ≤ G.edgeCountIn S)
    (budget : 2*G.edgeCountIn S < S.length*(G.edgeCountIn S-target+1)) :
    ∃ v ∈ S, target ≤ G.edgeCountIn (S.erase v) := by
  classical
  have sumLower (T : List (Fin n)) (k : Nat)
      (degree : ∀ v ∈ T, k ≤ G.degreeIn S v) :
      T.length*k ≤ (T.map (G.degreeIn S)).sum := by
    induction T with
    | nil => simp
    | cons v T ih =>
      have hv := degree v (by simp)
      have cap := ih (fun w hw => degree w (List.mem_cons_of_mem _ hw))
      simp only [List.length_cons,List.map_cons,List.sum_cons,Nat.add_mul,Nat.one_mul]
      omega
  apply Classical.byContradiction
  intro missing
  have large (v : Fin n) (hv : v ∈ S) : G.edgeCountIn S-target+1 ≤ G.degreeIn S v := by
    have split := G.edgeCountIn_erase hv
    have low : G.edgeCountIn (S.erase v)<target := Nat.lt_of_not_ge (fun h => missing ⟨v,hv,h⟩)
    omega
  have count := sumLower S (G.edgeCountIn S-target+1) large
  have total := G.degree_sum S
  omega

/-- The first three minimum-degree deletions in a 31-vertex remainder
stay nonbipartite at the displayed lower edge budgets. -/
theorem dense_order41_remainder_deletion {G : Graph 41}
    (conn : G.IsTwoConnected) (avoid : ¬ ContainsC11 G) (indep : ¬ G.HasIndependentSet 17)
    (nonbip : ¬ G.Bipartite) (dense : requiredBlockEdges 41 ≤ G.edgeCount)
    (S : List (Fin 41)) (nd : S.Nodup) (sz : 29≤S.length) (upper : S.length≤31)
    (edges : (if S.length=31 then 222 else if S.length=30 then 208 else 195) ≤ G.edgeCountIn S) :
    ∃ v ∈ S, ∃ T : List (Fin 41), T = S.erase v ∧ T.Nodup ∧ T.length+1=S.length ∧
      (if S.length=31 then 208 else if S.length=30 then 195 else 182) ≤ G.edgeCountIn T ∧
      ¬ (G.induced (inList T)).Bipartite := by
  classical
  let target := if S.length=31 then 208 else if S.length=30 then 195 else 182
  have shapes : S.length=29 ∨ S.length=30 ∨ S.length=31 := by omega
  have budget : 2*G.edgeCountIn S < S.length*(G.edgeCountIn S-target+1) := by
    dsimp only [target]
    rcases shapes with r | r | r <;> simp [r] at edges ⊢ <;> omega
  have plenty : target ≤ G.edgeCountIn S := by
    dsimp only [target]
    rcases shapes with r | r | r <;> simp [r] at edges ⊢ <;> omega
  obtain ⟨v,hv,ht⟩ := dense_remainder_delete_for_floor S target plenty budget
  let T := S.erase v
  have size : T.length + 1 = S.length := by
    rw [List.length_erase_of_mem hv]
    omega
  have other : (if S.length=31 then 208 else if S.length=30 then 195 else 182) ≤ G.edgeCountIn T := ht
  have ndT : T.Nodup := nd.erase _
  refine ⟨v,hv,T,rfl,ndT,size,other,?_⟩
  intro bip
  have cap := edgeCountIn_lt_bipartite_remainder_floor41 conn avoid indep nonbip dense
    T ndT (by omega) (by omega) bip
  rcases shapes with r | r | r
  · have l : T.length=28 := by omega
    rw [l] at cap
    change G.edgeCountIn T<181 at cap
    simp [r] at other
    omega
  · have l : T.length=29 := by omega
    rw [l] at cap
    change G.edgeCountIn T<192 at cap
    simp [r] at other
    omega
  · have l : T.length=30 := by omega
    rw [l] at cap
    change G.edgeCountIn T<207 at cap
    simp [r] at other
    omega

section
set_option maxHeartbeats 0
set_option maxRecDepth 16000

/-! The critical remainders either contain a cycle of length at least twenty
or can be reduced by deletion. Nine-edge paths in their dense bipartite
cuts ensure that the deleted vertex can be restored without changing parity. -/

open scoped Classical

private theorem rectangle_deficit_mono {G : Graph n} {A B L M : List (Fin n)}
    (na : A.Nodup) (nb : B.Nodup) (nl : L.Nodup) (nm : M.Nodup) (la : L⊆A) (mb : M⊆B) :
    rectangleDeficit G L M ≤ rectangleDeficit G A B := by
  have pl := perm_seed_rest na nl la
  have pm := perm_seed_rest nb nm mb
  rw [rectangleDeficit_perm_left pl B,rectangleDeficit_perm_right pm,
    rectangleDeficit_append_left,rectangleDeficit_append_right]
  omega

private theorem singleton_rectangle_deficit (G : Graph n) (x : Fin n) (B : List (Fin n)) :
    rectangleDeficit G [x] B = B.length-G.degreeIn B x := by
  simp [rectangleDeficit,attachmentCut]

private theorem rectangle_deficit_erase_row {G : Graph n} {A B : List (Fin n)} {x : Fin n} (hx : x∈A) :
    rectangleDeficit G A B = (B.length-G.degreeIn B x)+rectangleDeficit G (A.erase x) B := by
  rw [rectangleDeficit_perm_left (List.perm_cons_erase hx) B,
    show x::A.erase x=[x]++A.erase x by rfl, rectangleDeficit_append_left,singleton_rectangle_deficit]

private theorem rectangle_deficit_erase_col {G : Graph n} {A B : List (Fin n)} {y : Fin n} (hy : y∈B) :
    rectangleDeficit G A B = (A.length-G.degreeIn A y)+rectangleDeficit G A (B.erase y) := by
  rw [rectangleDeficit_comm G A B,rectangle_deficit_erase_row hy,rectangleDeficit_comm G (B.erase y) A]

private theorem endpoint_deficits {G : Graph n} {A B : List (Fin n)} {x y : Fin n}
    (hx : x∈A) (hy : y∈B) :
    rectangleDeficit G A B + (if G.Adj x y then 0 else 1) =
    (B.length-G.degreeIn B x)+(A.length-G.degreeIn A y)+rectangleDeficit G (A.erase x) (B.erase y) := by
  classical
  have a := rectangle_deficit_erase_row (G:=G) (B:=B) hx
  have b := rectangle_deficit_erase_col (G:=G) (A:=A.erase x) hy
  have len := List.length_erase_of_mem hx
  have pos := List.length_pos_of_mem hx
  have cnt := degreeIn_perm_right (G:=G) (List.perm_cons_erase hx) y
  rw [show x::A.erase x=[x]++A.erase x by rfl,G.degreeIn_append] at cnt
  have dA := degreeIn_le_length G A y
  have dR := degreeIn_le_length G (A.erase x) y
  by_cases h : G.Adj x y
  · have dy : G.Adj y x := G.symmetric h
    have one : G.degreeIn [x] y=1 := by simp [Graph.degreeIn,dy]
    rw [one] at cnt
    simp only [ite_eq_left h]
    omega
  · have nd : ¬G.Adj y x := fun e => h (G.symmetric e)
    have zero : G.degreeIn [x] y=0 := by simp [Graph.degreeIn,nd]
    rw [zero] at cnt
    simp only [ite_eq_right h]
    omega

private theorem rectangleDeficit_two_low_rows {G : Graph n} {A B : List (Fin n)}
    (nd : A.Nodup) {x y : Fin n} (hx : x∈A) (hy : y∈A) (ne : x≠y) :
    (B.length-G.degreeIn B x)+(B.length-G.degreeIn B y) ≤ rectangleDeficit G A B := by
  have mem : y∈A.erase x := nd.mem_erase_iff.mpr ⟨ne.symm,hy⟩
  rw [rectangle_deficit_erase_row hx,rectangle_deficit_erase_row mem]
  omega

private theorem at_most_one_low_in_cut {G : Graph n} (A B : List (Fin n))
    (na : A.Nodup) (nb : B.Nodup)
    (oneA : rectangleDeficit G A B<2*(B.length-4))
    (oneB : rectangleDeficit G A B<2*(A.length-4))
    (mixed : rectangleDeficit G A B+1 < A.length+B.length-8) :
    ((A.filter fun x => by classical exact decide (G.degreeIn B x≤4)).length)+
    ((B.filter fun y => by classical exact decide (G.degreeIn A y≤4)).length) ≤ 1 := by
  classical
  let L := A.filter fun x => decide (G.degreeIn B x≤4)
  let M := B.filter fun y => decide (G.degreeIn A y≤4)
  have localCap (X Y W : List (Fin n)) (ns : X.Nodup)
      (deficit : rectangleDeficit G X Y<2*(Y.length-4))
      (members : ∀ u∈W, u∈X ∧ G.degreeIn Y u≤4) (distinct : W.Nodup) : W.length≤1 := by
    cases W with
    | nil => simp
    | cons u W =>
      cases W with
      | nil => simp
      | cons v W =>
        exfalso
        have x := members u (by simp)
        have y := members v (by simp)
        have ne : u≠v := fun h => (List.nodup_cons.mp distinct).1 (by simp [h])
        have cap := rectangleDeficit_two_low_rows (G:=G) (B:=Y) ns x.1 y.1 ne
        omega
  have lCap : L.length≤1 := localCap A B L na oneA (fun x hx => by
    simpa [L] using (List.mem_filter.mp hx)) (na.filter _)
  have oneB' : rectangleDeficit G B A<2*(A.length-4) := by rwa [rectangleDeficit_comm G B A]
  have mCap : M.length≤1 := localCap B A M nb oneB' (fun x hx => by
    simpa [M] using (List.mem_filter.mp hx)) (nb.filter _)
  change L.length+M.length≤1
  apply Classical.byContradiction
  intro tooMany
  obtain ⟨x,hx⟩ := List.exists_mem_of_ne_nil L (fun h => by rw [h,List.length_nil] at tooMany; omega)
  obtain ⟨y,hy⟩ := List.exists_mem_of_ne_nil M (fun h => by rw [h,List.length_nil] at tooMany; omega)
  have hL : x∈A ∧ G.degreeIn B x≤4 := by simpa [L] using hx
  have hM : y∈B ∧ G.degreeIn A y≤4 := by simpa [M] using hy
  have cap := endpoint_deficits (G:=G) hL.1 hM.1
  split at cap <;> omega

private theorem degree_bound_by_neighbour_list {G : Graph n} (B N : List (Fin n))
    (nd : B.Nodup) (v : Fin n) (covers : ∀ u∈B, G.Adj v u → u∈N) :
    G.degreeIn B v ≤ N.length := by
  classical
  unfold Graph.degreeIn
  rw [List.countP_eq_length_filter]
  let p (u : Fin n) := decide (G.Adj v u)
  have nd' : (B.filter p).Nodup := nd.filter _
  exact nd'.length_le_of_subset (fun u h => covers u
    (List.mem_filter.mp h).1 (of_decide_eq_true (List.mem_filter.mp h).2))

private theorem high_neighbours_join {G : Graph n} (A B : List (Fin n))
    (na : A.Nodup) (nb : B.Nodup) {x y : Fin n}
    (xa : x∈A) (yb : y∈B) (minX : 2≤G.degreeIn B x) (minY : 2≤G.degreeIn A y)
    (oneA : rectangleDeficit G A B<2*(B.length-4))
    (oneB : rectangleDeficit G A B<2*(A.length-4))
    (mixed : rectangleDeficit G A B+1 < A.length+B.length-8) :
    ∃ s∈A, ∃ t∈B, s≠x ∧ t≠y ∧ G.Adj y s ∧ G.Adj x t ∧ G.Adj s t ∧
      5≤G.degreeIn B s ∧ 5≤G.degreeIn A t := by
  classical
  let LA := A.filter fun s => decide (G.degreeIn B s≤4)
  let LB := B.filter fun t => decide (G.degreeIn A t≤4)
  have unique : LA.length+LB.length≤1 := at_most_one_low_in_cut A B na nb oneA oneB mixed
  let X := A.filter fun s => decide (s≠x ∧ G.Adj y s ∧ 5≤G.degreeIn B s)
  let Y := B.filter fun t => decide (t≠y ∧ G.Adj x t ∧ 5≤G.degreeIn A t)
  have unwrap (U V : List (Fin n)) (u v : Fin n) :
      ∀ w ∈ U.filter (fun z => decide (z≠u ∧ G.Adj v z ∧ 5≤G.degreeIn V z)),
        w∈U ∧ w≠u ∧ G.Adj v w ∧ 5≤G.degreeIn V w := by
    intro w hw
    obtain ⟨it,test⟩ := List.mem_filter.mp hw
    exact ⟨it,of_decide_eq_true test⟩
  have count (U V : List (Fin n)) (nd : U.Nodup) (u v : Fin n) :
      G.degreeIn U v ≤ 1 +
      (U.filter fun z => decide (z≠u ∧ G.Adj v z ∧ 5≤G.degreeIn V z)).length +
      (U.filter fun z => decide (G.degreeIn V z≤4)).length := by
    apply Nat.le_trans (degree_bound_by_neighbour_list U
      (u :: (U.filter (fun z => decide (z≠u ∧ G.Adj v z ∧ 5≤G.degreeIn V z)) ++
        U.filter (fun z => decide (G.degreeIn V z≤4)))) nd v ?_) (by simp; omega)
    intro w inU adj
    by_cases eq : w=u
    · exact List.mem_cons.mpr (Or.inl eq)
    by_cases big : 5≤G.degreeIn V w
    · exact List.mem_cons.mpr (Or.inr (List.mem_append_left _ (List.mem_filter.mpr ⟨inU,decide_eq_true ⟨eq,adj,big⟩⟩)))
    · exact List.mem_cons.mpr (Or.inr (List.mem_append_right _ (List.mem_filter.mpr ⟨inU,decide_eq_true (by omega)⟩)))
  have dy : G.degreeIn A y ≤ 1+X.length+LA.length := count A B na x y
  have dx : G.degreeIn B x ≤ 1+Y.length+LB.length := count B A nb y x
  have nonempty (U V : List (Fin n)) (nd : U.Nodup) (u v : Fin n) (vV : v∈V)
      (minD : 2≤G.degreeIn U v)
      (cap : G.degreeIn U v≤1+(U.filter fun w => decide (w≠u ∧ G.Adj v w ∧ 5≤G.degreeIn V w)).length+1)
      (limit : rectangleDeficit G U V+1 < U.length+V.length-8) :
      (U.filter fun w => decide (w≠u ∧ G.Adj v w ∧ 5≤G.degreeIn V w))≠[] := by
    intro empty
    have du : G.degreeIn U v≤2 := by rw [empty,List.length_nil] at cap; omega
    have other : ∃ w∈U, w≠u ∧ G.Adj v w := by
      apply Classical.byContradiction
      intro none
      have bound := degree_bound_by_neighbour_list U [u] nd v (fun w hw adj => by
        by_cases eq : w=u
        · simp [eq]
        · exact False.elim (none ⟨w,hw,eq,adj⟩))
      simp only [List.length_singleton] at bound
      omega
    obtain ⟨w,hw,ne,adj⟩ := other
    have low : G.degreeIn V w≤4 := by
      by_cases enough : 5≤G.degreeIn V w
      · have mem : w ∈ U.filter (fun w => decide (w≠u ∧ G.Adj v w ∧ 5≤G.degreeIn V w)) :=
          List.mem_filter.mpr ⟨hw,decide_eq_true ⟨ne,adj,enough⟩⟩
        rw [empty] at mem
        contradiction
      · omega
    have defects := endpoint_deficits (G:=G) hw vV
    rw [ite_eq_left (G.symmetric adj)] at defects
    omega
  have xne : X≠[] := nonempty A B na x y yb minY (by change G.degreeIn A y≤1+X.length+1; omega) mixed
  have mix' : rectangleDeficit G B A+1 < B.length+A.length-8 := by
    rw [rectangleDeficit_comm G B A]; omega
  have yne : Y≠[] := nonempty B A nb y x xa minX (by change G.degreeIn B x≤1+Y.length+1; omega) mix'
  have xp := List.length_pos_iff.mpr xne
  have yp := List.length_pos_iff.mpr yne
  apply Classical.byContradiction
  intro missing
  have apart : ∀ s∈X, ∀ t∈Y, ¬G.Adj s t := by
    intro s hs t ht adj
    obtain ⟨sA,sx,ys,s5⟩ := unwrap A B x y s hs
    obtain ⟨tB,ty,xt,t5⟩ := unwrap B A y x t ht
    exact missing ⟨s,sA,t,tB,sx,ty,ys,xt,adj,s5,t5⟩
  have rect : rectangleDeficit G X Y = X.length*Y.length := by
    have e : attachmentCut G X Y=0 := attachmentCut_zero apart
    simp [rectangleDeficit,e]
  have subA : X⊆A.erase x := fun w hw => na.mem_erase_iff.mpr ⟨(unwrap A B x y w hw).2.1,(unwrap A B x y w hw).1⟩
  have subB : Y⊆B.erase y := fun w hw => nb.mem_erase_iff.mpr ⟨(unwrap B A y x w hw).2.1,(unwrap B A y x w hw).1⟩
  have cap := rectangle_deficit_mono (G:=G) (na.erase x) (nb.erase y) (na.filter _) (nb.filter _) subA subB
  rw [rect] at cap
  have join : X.length+Y.length ≤ X.length*Y.length+1 := by
    have h := Nat.mul_le_mul_left (X.length-1) (show 1≤Y.length by omega)
    rw [Nat.mul_one] at h
    have eq : X.length*Y.length=(X.length-1)*Y.length+Y.length := by
      rw [← Nat.succ_mul,show (X.length-1).succ=X.length by omega]
    omega
  have defects := endpoint_deficits (G:=G) xa yb
  split at defects <;> omega

private theorem complete_four_cut_of_deficit {G : Graph n} (A B : List (Fin n))
    (na : A.Nodup) (nb : B.Nodup) {s t : Fin n}
    (sa : s∈A) (tb : t∈B) (acrossS : ∀ v∈B, G.Adj s v)
    (acrossT : ∀ v∈A, G.Adj v t) (a4 : 4≤A.length) (b4 : 4≤B.length)
    (deficit : rectangleDeficit G A B≤A.length-4+(B.length-4)) :
    ∃ L M : List (Fin n), L⊆A ∧ M⊆B ∧ L.Nodup ∧ M.Nodup ∧
      4≤L.length ∧ 4≤M.length ∧ s∈L ∧ t∈M ∧ ∀ a∈L, ∀ b∈M, G.Adj a b := by
  classical
  induction hsize : A.length+B.length using Nat.strongRecOn generalizing A B with
  | ind n ih =>
    by_cases full : ∀ a∈A, ∀ b∈B, G.Adj a b
    · exact ⟨A,B,fun _ h => h,fun _ h => h,na,nb,a4,b4,sa,tb,full⟩
    have someMissing : ∃ a∈A, ∃ b∈B, ¬G.Adj a b := by
      apply Classical.byContradiction
      intro none
      exact full (fun a ha b hb => Classical.byContradiction fun he => none ⟨a,ha,b,hb,he⟩)
    obtain ⟨u,ua,v,vb,missing⟩ := someMissing
    by_cases wider : 4<A.length
    · have su : s≠u := fun eq => missing (eq ▸ acrossS v vb)
      have cap := degree_bound_by_neighbour_list B (B.erase v) nb u (fun z h e =>
        nb.mem_erase_iff.mpr ⟨fun eq => missing (eq ▸ e),h⟩)
      have e := rectangle_deficit_erase_row (G:=G) (B:=B) ua
      have sz := List.length_erase_of_mem ua
      have vLen := List.length_erase_of_mem vb
      obtain ⟨L,M,lA,mB,nl,nm,l4,m4,sl,tm,cross⟩ := ih ((A.erase u).length+B.length)
        (by omega) (A.erase u) B (na.erase u) nb (na.mem_erase_iff.mpr ⟨su,sa⟩) tb acrossS
        (fun z h => acrossT z (List.mem_of_mem_erase h)) (by omega) b4 (by omega) rfl
      exact ⟨L,M,fun z h => List.mem_of_mem_erase (lA h),mB,nl,nm,l4,m4,sl,tm,cross⟩
    · have tv : t≠v := fun eq => missing (eq ▸ acrossT u ua)
      have cap := degree_bound_by_neighbour_list A (A.erase u) na v (fun z h e =>
        na.mem_erase_iff.mpr ⟨fun eq => missing (G.symmetric (eq ▸ e)),h⟩)
      have e := rectangle_deficit_erase_col (G:=G) (A:=A) vb
      have sz := List.length_erase_of_mem vb
      have uLen := List.length_erase_of_mem ua
      obtain ⟨L,M,lA,mB,nl,nm,l4,m4,sl,tm,cross⟩ := ih (A.length+(B.erase v).length)
        (by omega) A (B.erase v) na (nb.erase v) sa (nb.mem_erase_iff.mpr ⟨tv,tb⟩)
        (fun z h => acrossS z (List.mem_of_mem_erase h)) acrossT a4 (by omega) (by omega) rfl
      exact ⟨L,M,lA,fun z h => List.mem_of_mem_erase (mB h),nl,nm,l4,m4,sl,tm,cross⟩

private theorem path_nine_from_anchored_rectangle {G : Graph n}
    (A B L M : List (Fin n)) (disj : ∀ u∈A, ∀ v∈B, u≠v)
    (onA : L⊆A) (onB : M⊆B) (ndL : L.Nodup) (ndM : M.Nodup)
    (l4 : 4≤L.length) (m4 : 4≤M.length)
    {x y s t : Fin n} (xa : x∈A) (yb : y∈B) (notX : x∉L) (notY : y∉M)
    (sl : s∈L) (tm : t∈M) (incoming : G.Adj x t) (outgoing : G.Adj s y)
    (cross : ∀ u∈L, ∀ v∈M, G.Adj u v) : CorePath G 9 x y (A++B) := by
  classical
  let U := (L.erase s).take 3
  let V := (M.erase t).take 3
  let left := x :: (U++[s])
  let right := t :: V
  have ul : U.length=3 := by
    rw [List.length_take,List.length_erase_of_mem sl,Nat.min_eq_left (by omega)]
  have vl : V.length=3 := by
    rw [List.length_take,List.length_erase_of_mem tm,Nat.min_eq_left (by omega)]
  have nl : left.length=5 := by simp [left,ul]
  have nr : right.length=4 := by simp [right,vl]
  have usub (u) (hu : u∈U) := List.mem_of_mem_erase (List.mem_of_mem_take hu)
  have vsub (v) (hv : v∈V) := List.mem_of_mem_erase (List.mem_of_mem_take hv)
  have lsub (u) (hu : u∈U++[s]) : u∈L :=
    (List.mem_append.mp hu).elim (usub u) (fun z => (List.mem_singleton.mp z).symm ▸ sl)
  have rsub (u) (hu : u∈right) : u∈M :=
    (List.mem_cons.mp hu).elim (fun e => e.symm ▸ tm) (vsub u)
  have leftNd : left.Nodup :=
    List.nodup_cons.mpr ⟨fun h => notX (lsub x h),
      List.nodup_append.mpr ⟨(ndL.erase s).take,by simp,fun u hu v hv => by
          have h := ndL.mem_erase_iff.mp (List.mem_of_mem_take hu)
          rw [List.mem_singleton.mp hv]
          exact h.1⟩⟩
  have rightNd : right.Nodup := List.nodup_cons.mpr
    ⟨fun h => (ndM.mem_erase_iff.mp (List.mem_of_mem_take h)).1 rfl,(ndM.erase t).take⟩
  let f (i : Fin 5) := inList left (Fin.cast nl.symm i)
  let g (j : Fin 4) := inList right (Fin.cast nr.symm j)
  have fst : f 0=x := rfl
  have lst : f (Fin.last 4)=s := by
    change (U++[s])[3]'(by simp [ul]) = s
    rw [List.getElem_append_right (by omega)]
    simp
  have gr : g 0=t := rfl
  have insideL (i : Fin 5) (nz : i.val≠0) : f i∈L := by
    apply lsub
    cases i using Fin.cases with
    | zero => exact False.elim (nz rfl)
    | succ i =>
      have ix : i.val<(U++[s]).length := by simp [ul]
      change (U++[s])[i.val]'ix∈U++[s]
      exact List.getElem_mem _
  have allL (i : Fin 5) : f i∈A := by
    by_cases zero : i.val=0
    · have eq : i=0 := Fin.ext zero
      rwa [eq,fst]
    · exact onA (insideL i zero)
  have allR (j : Fin 4) : g j∈M := rsub _ (inList_mem _ _)
  have fi : Function.Injective f := by
    intro i j eq
    have h := inList_injective left leftNd eq
    apply Fin.ext
    exact congrArg (fun k : Fin left.length => k.val) h
  have gi : Function.Injective g := by
    intro i j eq
    have h := inList_injective right rightNd eq
    apply Fin.ext
    exact congrArg (fun k : Fin right.length => k.val) h
  have pathA (i : Fin 4) : G.Adj (f i.castSucc) (g i) := by
    by_cases z : i=0
    · subst i
      simpa only [Fin.castSucc_zero,fst,gr] using incoming
    exact cross _ (insideL i.castSucc (fun h => z (Fin.ext h))) _ (allR i)
  have pathB (i : Fin 4) : G.Adj (g i) (f i.succ) :=
    G.symmetric (cross _ (insideL i.succ (by simp)) _ (allR i))
  let P := G.alternatingPath f g fi gi (fun i j => disj _ (allL i) _ (onB (allR j))) pathA pathB
  have pinside (i) : P.vertex i ∈ A++M := by
    change (if hi : i.val % 2=0 then f ⟨i.val/2,_⟩ else g ⟨i.val/2,_⟩) ∈ A++M
    split
    · exact List.mem_append_left _ (allL _)
    · exact List.mem_append_right _ (allR _)
  have old : CorePath G 8 x s (A++M) := ⟨P.reframe fst lst,pinside⟩
  have fresh : y∉A++M := fun h => (List.mem_append.mp h).elim
    (fun h => disj y h y yb rfl) notY
  exact CorePath.mono (CorePath.appendVertex old fresh outgoing) (fun v hv =>
    (List.mem_cons.mp hv).elim (fun h => h.symm ▸ List.mem_append_right _ yb)
      (fun h => (List.mem_append.mp h).elim (List.mem_append_left _) (fun w => List.mem_append_right _ (onB w))))

private theorem nine_path_in_dense_cut {G : Graph n}
    (A B : List (Fin n)) (ndA : A.Nodup) (ndB : B.Nodup)
    (disjoint : ∀ a∈A, ∀ b∈B, a≠b)
    {x y : Fin n} (xa : x∈A) (yb : y∈B) (minX : 2≤G.degreeIn B x) (minY : 2≤G.degreeIn A y)
    (oneA : rectangleDeficit G A B<2*(B.length-4))
    (oneB : rectangleDeficit G A B<2*(A.length-4))
    (mixed : rectangleDeficit G A B+1 < A.length+B.length-8)
    (deficit : rectangleDeficit G A B+10≤A.length+B.length) : CorePath G 9 x y (A++B) := by
  classical
  obtain ⟨s,sa,t,tb,sx,ty,ys,xt,st,s5,t5⟩ :=
    high_neighbours_join A B ndA ndB xa yb minX minY oneA oneB mixed
  let L := A.erase x
  let M := B.erase y
  let a (v : Fin n) := decide (G.Adj v t)
  let b (v : Fin n) := decide (G.Adj s v)
  let P := L.filter a
  let Q := M.filter b
  let I := L.filter (fun v => !a v)
  let J := M.filter (fun v => !b v)
  have sl : s∈L := ndA.mem_erase_iff.mpr ⟨sx,sa⟩
  have tm : t∈M := ndB.mem_erase_iff.mpr ⟨ty,tb⟩
  have sp : s∈P := List.mem_filter.mpr ⟨sl,decide_eq_true st⟩
  have tq : t∈Q := List.mem_filter.mpr ⟨tm,decide_eq_true st⟩
  have preserve (R : List (Fin n)) (v z : Fin n) (mem : z∈R) :
      G.degreeIn R v ≤ G.degreeIn (R.erase z) v+1 := by
    have eq := degreeIn_perm_right (G:=G) (List.perm_cons_erase mem) v
    rw [show z::R.erase z=[z]++R.erase z by rfl,G.degreeIn_append] at eq
    have small := degreeIn_le_length G [z] v
    simp only [List.length_singleton] at small
    omega
  have pc : P.length=G.degreeIn L t := by
    unfold P Graph.degreeIn
    rw [List.countP_eq_length_filter]
    apply congrArg List.length
    apply List.filter_congr
    intro v hv
    simp only [a,decide_eq_decide]
    exact ⟨G.symmetric,G.symmetric⟩
  have qc : Q.length=G.degreeIn M s := by
    unfold Q b Graph.degreeIn
    rw [List.countP_eq_length_filter]
  have p4 : 4≤P.length := by
    rw [pc]
    have h : G.degreeIn A t≤G.degreeIn L t+1 := preserve A t x xa
    omega
  have q4 : 4≤Q.length := by
    rw [qc]
    have h : G.degreeIn B s≤G.degreeIn M s+1 := preserve B s y yb
    omega
  have pPerm : (P++I).Perm L := List.filter_append_perm a L
  have qPerm : (Q++J).Perm M := List.filter_append_perm b M
  have pLen := pPerm.length_eq
  have qLen := qPerm.length_eq
  rw [List.length_append] at pLen qLen
  have la : L.length=A.length-1 := List.length_erase_of_mem xa
  have mb : M.length=B.length-1 := List.length_erase_of_mem yb
  have iloss : I.length≤rectangleDeficit G I Q := by
    have z : G.degreeIn I t=0 := degreeIn_zero_of_no_adj (fun v vh h => by
      have no : ¬G.Adj v t := by simpa [a] using (List.mem_filter.mp vh).2
      exact no (G.symmetric h))
    simpa only [z,Nat.sub_zero] using rowDeficit_le (G:=G) (A:=I) tq
  have jloss : J.length≤rectangleDeficit G P J := by
    have z : G.degreeIn J s=0 := degreeIn_zero_of_no_adj (fun v vh h => by
      have no : ¬G.Adj s v := by simpa [b] using (List.mem_filter.mp vh).2
      exact no h)
    rw [rectangleDeficit_comm G P J]
    simpa only [z,Nat.sub_zero] using rowDeficit_le (G:=G) (A:=J) sp
  have split : rectangleDeficit G L M =
      rectangleDeficit G P Q + rectangleDeficit G P J + rectangleDeficit G I Q + rectangleDeficit G I J := by
    rw [← rectangleDeficit_perm_left pPerm M,← rectangleDeficit_perm_right qPerm (P++I),
      rectangleDeficit_append_left,rectangleDeficit_append_right,rectangleDeficit_append_right]
    omega
  have cap : rectangleDeficit G L M≤rectangleDeficit G A B :=
    rectangle_deficit_mono (G:=G) ndA ndB (ndA.erase x) (ndB.erase y)
    (fun _ h => List.mem_of_mem_erase h) (fun _ h => List.mem_of_mem_erase h)
  have a0 := List.length_pos_of_mem xa
  have b0 := List.length_pos_of_mem yb
  have avail : rectangleDeficit G P Q≤P.length-4+(Q.length-4) := by omega
  obtain ⟨U,V,uP,vQ,nu,nv,u4,v4,su,tv,cross⟩ := complete_four_cut_of_deficit
    P Q ((ndA.erase x).filter _) ((ndB.erase y).filter _) sp tq
    (fun v h => of_decide_eq_true (List.mem_filter.mp h).2)
    (fun v h => of_decide_eq_true (List.mem_filter.mp h).2) p4 q4 avail
  have ua : U⊆L := fun v h => (List.mem_filter.mp (uP h)).1
  have vb : V⊆M := fun v h => (List.mem_filter.mp (vQ h)).1
  exact path_nine_from_anchored_rectangle A B U V disjoint
    (fun v h => List.mem_of_mem_erase (ua h)) (fun v h => List.mem_of_mem_erase (vb h))
    nu nv u4 v4 xa yb (fun h => (ndA.mem_erase_iff.mp (ua h)).1 rfl)
    (fun h => (ndB.mem_erase_iff.mp (vb h)).1 rfl) su tv xt (G.symmetric ys) cross

private theorem denseTail_deficit_arithmetic :
    ∀ a b : Fin 17, 20≤a.val+b.val → a.val+b.val≤28 →
      denseTailFloor (a.val+b.val)≤a.val*b.val →
      let d := a.val*b.val-denseTailFloor (a.val+b.val)
      d<2*(a.val-4) ∧ d<2*(b.val-4) ∧ d+1<a.val+b.val-8 ∧ d+10≤a.val+b.val := by decide +kernel

private theorem bipartite_of_dense_tail_erasure {G : Graph n}
    (avoid : ¬ContainsC11 G) (indep : ¬G.HasIndependentSet 17) (v : Fin n)
    (lo : 21≤n) (hi : n≤29)
    (dense : denseTailFloor (n-1)≤G.edgeCountIn ((List.finRange n).erase v))
    (minD : ∀ u≠v, 2≤G.degreeIn ((List.finRange n).erase v) u)
    (bip : (G.induced (inList ((List.finRange n).erase v))).Bipartite) : G.Bipartite := by
  classical
  let R := (List.finRange n).erase v
  have len : R.length=n-1 := by simp [R,List.mem_finRange v]
  have ndR : R.Nodup := (List.nodup_finRange n).erase v
  have valid (u : Fin n) : u∈R ↔ u≠v := by
    simp [R,(List.nodup_finRange n).mem_erase_iff]
  obtain ⟨part,proper⟩ := bip
  let A := ((List.finRange R.length).filter part).map (inList R)
  let B := ((List.finRange R.length).filter fun i => !part i).map (inList R)
  have perm : (A++B).Perm R := by
    have h := (List.filter_append_perm part (List.finRange R.length)).map (inList R)
    simpa only [A,B,List.map_append,alternating_map_inList_finRange] using h
  obtain ⟨ndA,ndB,ab⟩ := List.nodup_append.mp (perm.nodup_iff.mpr ndR)
  have stableA (x) (hx : x∈A) (y) (hy : y∈A) (edge : G.Adj x y) : False := by
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hx
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hy
    exact proper i j edge ((List.mem_filter.mp hi).2.trans (List.mem_filter.mp hj).2.symm)
  have stableB (x) (hx : x∈B) (y) (hy : y∈B) (edge : G.Adj x y) : False := by
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hx
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hy
    have si : part i=false := by simpa using (List.mem_filter.mp hi).2
    have sj : part j=false := by simpa using (List.mem_filter.mp hj).2
    exact proper i j edge (si.trans sj.symm)
  have sideCap (W : List (Fin n)) (nd : W.Nodup)
      (stable : ∀ x∈W, ∀ y∈W, ¬G.Adj x y) : W.length<17 := by
    apply Classical.byContradiction
    intro fail
    exact indep (G.hasIndependentSet_of_list W nd (by omega) stable)
  have sizeA := sideCap A ndA stableA
  have sizeB := sideCap B ndB stableB
  have vertex_sum : A.length+B.length=n-1 := by simpa only [List.length_append,len] using perm.length_eq
  have count : G.edgeCountIn R=attachmentCut G A B := by
    rw [← G.edgeCountIn_perm perm,edgeCountIn_join,
      edgeCountIn_zero_of_stable stableA,edgeCountIn_zero_of_stable stableB,Nat.zero_add]
  have lb : denseTailFloor (A.length+B.length)≤attachmentCut G A B := by
    rw [vertex_sum,← count]
    exact dense
  have prodCap := attachmentCut_le_product G A B
  have d_arith := denseTail_deficit_arithmetic ⟨A.length,sizeA⟩ ⟨B.length,sizeB⟩
    (by change 20≤A.length+B.length; omega)
    (by change A.length+B.length≤28; omega)
    (by change denseTailFloor (A.length+B.length)≤A.length*B.length; omega)
  let d := A.length*B.length-denseTailFloor (A.length+B.length)
  have bound : rectangleDeficit G A B≤d := by
    unfold d rectangleDeficit
    omega
  change d<2*(A.length-4) ∧ d<2*(B.length-4) ∧ d+1<A.length+B.length-8 ∧
    d+10≤A.length+B.length at d_arith
  have mixed {x y} (hx : x∈A) (hy : y∈B) (vx : G.Adj v x) (vy : G.Adj v y) : False := by
    have xne := (valid x).mp (perm.mem_iff.mp (List.mem_append_left _ hx))
    have yne := (valid y).mp (perm.mem_iff.mp (List.mem_append_right _ hy))
    have xD := minD x xne
    have yD := minD y yne
    change 2≤G.degreeIn R x at xD
    change 2≤G.degreeIn R y at yD
    rw [← degreeIn_perm_right perm x,G.degreeIn_append,degreeIn_zero_of_no_adj (stableA x hx),Nat.zero_add] at xD
    rw [← degreeIn_perm_right perm y,G.degreeIn_append,degreeIn_zero_of_no_adj (stableB y hy),Nat.add_zero] at yD
    obtain ⟨P,inside⟩ := nine_path_in_dense_cut A B ndA ndB ab hx hy xD yD
      (by omega) (by omega) (by omega) (by omega)
    exact avoid (containsC11_of_nine_path P
      (fun i eq => (valid _).mp (perm.mem_iff.mp (inside i)) eq) (G.symmetric vy) vx)
  let left (u : Fin n) := u∈A ∨ u=v ∧ (∀ x∈A, ¬G.Adj v x)
  have fromA (u w : Fin n) (hu : left u) (hw : left w) (edge : G.Adj u w) : False := by
    rcases hu with ua | ⟨rfl,none⟩ <;> rcases hw with wa | ⟨rfl,none'⟩
    · exact stableA u ua w wa edge
    · exact none' u ua (G.symmetric edge)
    · exact none w wa edge
    · exact G.loopless _ edge
  have cover (u : Fin n) (notleft : ¬left u) : u∈B ∨ u=v := by
    by_cases eq : u=v
    · exact Or.inr eq
    exact Or.inl ((List.mem_append.mp (perm.mem_iff.mpr ((valid u).mpr eq))).resolve_left
      (fun h => notleft (Or.inl h)))
  have noB (notleft : ¬left v) (w : Fin n) (wb : w∈B) (edge : G.Adj v w) : False := by
    have someA : ∃ x∈A, G.Adj v x := by
      apply Classical.byContradiction
      intro none
      exact notleft (Or.inr ⟨rfl,fun x hx h => none ⟨x,hx,h⟩⟩)
    obtain ⟨x,hx,ex⟩ := someA
    exact mixed hx wb ex edge
  refine ⟨fun u => decide (left u),fun x y edge same => ?_⟩
  have equiv : left x ↔ left y := by simpa only [decide_eq_true_eq] using Bool.eq_iff_iff.mp same
  by_cases inLeft : left x
  · exact fromA x y inLeft (equiv.mp inLeft) edge
  have yr : ¬left y := fun h => inLeft (equiv.mpr h)
  rcases cover x inLeft with hx | rfl <;> rcases cover y yr with hy | rfl
  · exact stableB x hx y hy edge
  · exact noB yr x hx (G.symmetric edge)
  · exact noB inLeft y hy edge
  · exact G.loopless _ edge

private theorem bipartite_of_dense_tail_cycle
    {n} (G : Graph n) (lo : 20≤n) (hi : n≤28) (dense : denseTailFloor n ≤ G.edgeCount)
    (avoid : ¬ ContainsC11 G) (indep : ¬ G.HasIndependentSet 17) (long : G.HasCycleAtLeast 20)
    (minimum : ∀ x, n-18≤G.degreeIn (List.finRange n) x) :
    G.Bipartite := by
  classical
  induction n using Nat.strongRecOn with
  | ind n ih =>
    let admissible (m : Nat) := 20 ≤ m ∧ ∃ cycle : Fin m → Fin n, Function.Injective cycle ∧
      ∀ i, G.Adj (cycle i) (cycle (cycleStep i 1))
    obtain ⟨m,⟨large,cycle,inj,rim⟩,maximal⟩ := exists_maximal_nat_of_bound admissible n long (by
      rintro _ ⟨_,f,inj,_⟩
      exact VertexSubset.order_le ⟨_,f,inj⟩)
    have table : ∀ k : Fin 29, 20<k.val →
        denseTailFloor (k.val-1)+(k.val-1)/2≤denseTailFloor k.val := by decide +kernel
    by_cases span : m=n
    · subst m
      exact bipartite_of_dense_tail_hamiltonian n G lo hi dense cycle inj rim avoid
    have mCap : m ≤ n := VertexSubset.order_le ⟨m,cycle,inj⟩
    have longest : ¬ G.HasCycleAtLeast (m+1) := by
      rintro ⟨j,jlarge,f,inj,edges⟩
      have h := maximal j (show admissible j from ⟨by omega,f,inj,edges⟩)
      omega
    obtain ⟨v,off,low⟩ := G.exists_low_degree_outside_longest_cycle cycle (by omega) inj rim longest (by omega)
    let R := (List.finRange n).erase v
    let f := inList R
    let H := G.induced f
    have nd : R.Nodup := (List.nodup_finRange n).erase _
    have size : R.length = n-1 := by
      simp only [R,List.length_erase_of_mem (List.mem_finRange v),List.length_finRange]
    have spec (x : Fin n) : x ∈ R ↔ x ≠ v := by simp [R,(List.nodup_finRange n).mem_erase_iff]
    have finj : Function.Injective f := inList_injective R nd
    have count : H.edgeCount = G.edgeCountIn R := by
      rw [← H.edgeCountIn_finRange, G.edgeCountIn_induced f, alternating_map_inList_finRange]
    have loss := G.edgeCountIn_erase (List.mem_finRange v)
    rw [G.edgeCountIn_finRange] at loss
    change G.edgeCount = G.edgeCountIn R + G.degreeIn (List.finRange n) v at loss
    have smaller0 := table ⟨n,by omega⟩ (by change 20<n; omega)
    have smaller : denseTailFloor (n-1)+(n-1)/2 ≤ denseTailFloor n := smaller0
    have left : denseTailFloor (n-1) ≤ G.edgeCountIn R := by omega
    have rlo : 20 ≤ R.length := by omega
    have rhi : R.length ≤ 28 := by omega
    have bounds : denseTailFloor R.length ≤ H.edgeCount := by
      calc
        denseTailFloor R.length = denseTailFloor (n-1) := congrArg denseTailFloor size
        _ ≤ G.edgeCountIn R := left
        _ = H.edgeCount := count.symm
    have longH : H.HasCycleAtLeast 20 := by
      have includes (i : Fin m) : ∃ j, f j=cycle i := exists_inList_of_mem ((spec _).mpr (off i).symm)
      let selected (i : Fin m) := Classical.choose (includes i)
      have eq (i) : f (selected i)=cycle i := Classical.choose_spec (includes i)
      refine ⟨m,large,selected,fun i j h => inj ((eq i).symm.trans ((congrArg f h).trans (eq j))),?_⟩
      intro i
      change G.Adj (f (selected i)) (f (selected (cycleStep i 1)))
      rw [eq,eq]
      exact rim i
    have indH : ¬ H.HasIndependentSet 17 := by
      rintro ⟨pts,inj,none⟩
      exact indep ⟨f∘pts,finj.comp inj,none⟩
    have lossDegree (x : Fin n) : G.degreeIn (List.finRange n) x ≤ G.degreeIn R x+1 := by
      have eq := degreeIn_perm_right (G:=G) (List.perm_cons_erase (List.mem_finRange v)) x
      rw [show v::(List.finRange n).erase v=[v]++R by rfl,G.degreeIn_append] at eq
      have small := degreeIn_le_length G [v] x
      simp only [List.length_singleton] at small
      omega
    have minR (i : Fin R.length) : R.length-18≤H.degreeIn (List.finRange R.length) i := by
      change R.length-18 ≤ (G.induced f).degreeIn (List.finRange R.length) i
      rw [G.degreeIn_induced,alternating_map_inList_finRange]
      have bound := lossDegree (f i)
      have minimum := minimum (f i)
      omega
    have bip := ih R.length (by omega) H rlo rhi bounds
      (fun c => avoid (containsC11_of_induced f finj c)) indH longH minR
    exact bipartite_of_dense_tail_erasure avoid indep v (by omega) (by omega) left (fun x _ => by
      have bound := lossDegree x
      have minimum := minimum x
      change 2≤G.degreeIn R x
      omega) bip

private def tailPeelFloor (n : Nat) : Nat :=
  if n=25 then 154 else if n=26 then 163 else if n=27 then 172 else 182

private def smallTailBlocks (n t : Nat) : Nat :=
  if t=n-1 then cycleFreeEdgeBound (n-2)+3
  else if t=n-2 then cycleFreeEdgeBound (n-2)+1
  else cycleFreeEdgeBound (t+1)

private theorem smallTailBlock_step :
    ∀ n t c : Fin 29, 25≤n.val → n.val≤28 → t.val≤n.val-1 → c.val≤n.val-3 → c.val≤t.val →
      cycleFreeEdgeBound (c.val+1)+smallTailBlocks n.val (t.val-c.val)≤smallTailBlocks n.val t.val :=
  by decide +kernel

private theorem has_spanning_block_at_tail_floor {G : Graph n} (lo : 25≤n) (hi : n≤28)
    (D : G.BlockDecomposition) (avoid : ¬ContainsC11 G)
    (dense : tailPeelFloor n≤G.edgeCount) (minimum : ∀ v, 10≤G.degreeIn (List.finRange n) v) :
    ∃ b∈D.blocks, b.order=n := by
  classical
  suffices large : ∃ b∈D.blocks, n-1≤b.order by
    obtain ⟨b,hb,ge⟩ := large
    have top := b.order_le
    by_cases span : b.order=n
    · exact ⟨b,hb,span⟩
    have next : b.order=n-1 := by omega
    let S := (List.finRange b.order).map b.vertex
    have ndS : S.Nodup := (List.nodup_finRange _).map _ (fun _ _ no eq => no (b.injective eq))
    have sl : S.length=n-1 := by simp [S,next]
    have outside : ∃ w : Fin n, w∉S := by
      apply Classical.byContradiction
      intro h
      have sub : List.finRange n⊆S := fun w _ =>
        Classical.byContradiction (fun none => h ⟨w,none⟩)
      have cnt := (List.nodup_finRange n).length_le_of_subset sub
      simp only [List.length_finRange] at cnt
      omega
    obtain ⟨w,ow⟩ := outside
    have cover (u : Fin n) (ne : u≠w) : ∃ i, b.vertex i=u := by
      apply Classical.byContradiction
      intro none
      have off : u∉S := fun hu => by
        obtain ⟨i,_,eq⟩ := List.mem_map.mp hu
        exact none ⟨i,eq⟩
      have nd : (u::w::S).Nodup := List.nodup_cons.mpr
        ⟨by simpa [ne] using off, List.nodup_cons.mpr ⟨ow,ndS⟩⟩
      have cnt := nd.length_le_of_subset (show (u::w::S)⊆List.finRange n from fun _ _ => List.mem_finRange _)
      simp only [List.length_cons,List.length_finRange] at cnt
      omega
    have outside' : ∀ i, b.vertex i≠w := fun i e => ow (List.mem_map.mpr ⟨i,List.mem_finRange _,e⟩)
    by_cases some : ∃ u, G.Adj w u
    · obtain ⟨u,wu⟩ := some
      have uw : u≠w := fun eq => G.loopless w (eq ▸ wu)
      obtain ⟨i,ei⟩ := cover u uw
      have only := degree_bound_by_neighbour_list (G:=G) (List.finRange n) [u] (List.nodup_finRange _) w (by
        intro y _ wy
        obtain ⟨j,ej⟩ := cover y (fun eq => by subst y; exact G.loopless w wy)
        have same := D.outside_attachment b hb w outside' i j (ei.symm ▸ wu) (ej.symm ▸ wy)
        have y_u := ej.symm.trans ((congrArg b.vertex same).symm.trans ei)
        simp [y_u])
      have high := minimum w
      simp at only
      omega
    · have zero : G.degreeIn (List.finRange n) w=0 := degreeIn_zero_of_no_adj (fun v _ h => some ⟨v,h⟩)
      have high := minimum w
      omega
  apply Classical.byContradiction
  intro none
  let data := D.blocks.map fun b => (b.order,(G.induced b.vertex).edgeCount)
  have total : (data.map (fun d => d.1-1)).sum≤n-1 := by
    simpa only [data,List.map_map,Function.comp_def] using D.vertex_budget
  have cap (xs : List (Nat×Nat)) (t : Nat) (ht : t≤n-1)
      (cost : (xs.map (fun d => d.1-1)).sum≤t)
      (good : ∀ d∈xs, 2≤d.1 ∧ d.1≤n-2 ∧ d.2≤cycleFreeEdgeBound d.1) :
      (xs.map Prod.snd).sum≤smallTailBlocks n t := by
    induction xs generalizing t with
    | nil => simp
    | cons d xs ih =>
      obtain ⟨d2,dSmall,dEdge⟩ := good d (by simp)
      simp only [List.map_cons,List.sum_cons] at cost ⊢
      have recCap := ih (t-(d.1-1)) (by omega) (by omega) (fun w h => good w (by simp [h]))
      let k : Fin 29 := ⟨d.1-1,by omega⟩
      let t' : Fin 29 := ⟨t,by omega⟩
      have step := smallTailBlock_step ⟨n,by omega⟩ t' k lo hi
        (by change t≤n-1; omega) (by change d.1-1≤n-3; omega) (by change d.1-1≤t; omega)
      change cycleFreeEdgeBound (d.1-1+1)+smallTailBlocks n (t-(d.1-1))≤smallTailBlocks n t at step
      rw [show d.1-1+1=d.1 by omega] at step
      omega
  have upper := cap data (n-1) (by omega) total (by
    intro d hd
    obtain ⟨b,hb,rfl⟩ := List.mem_map.mp hd
    have order := b.order_le
    have strict : b.order≤n-2 := by
      apply Classical.byContradiction
      intro h
      exact none ⟨b,hb,by omega⟩
    have ed := edgeCount_le_cycleFreeEdgeBound (G:=G.induced b.vertex) (by omega)
      (fun h => avoid (containsC11_of_induced b.vertex b.injective h))
    exact ⟨D.order_ge_two b hb,strict,ed⟩)
  have upper' : G.edgeCount≤smallTailBlocks n (n-1) := by
    rw [D.edge_sum]
    simpa only [data,List.map_map,Function.comp_def] using upper
  have strict : smallTailBlocks n (n-1)<tailPeelFloor n := by
    rcases (show n=25 ∨ n=26 ∨ n=27 ∨ n=28 by omega) with rfl|rfl|rfl|rfl <;> decide
  omega

private theorem has_tail_long_cycle {G : Graph n} (lo : 25≤n) (hi : n≤28)
    (dense : tailPeelFloor n≤G.edgeCount) (avoid : ¬ContainsC11 G)
    (minimum : ∀ u, 10≤G.degreeIn (List.finRange n) u) : G.HasCycleAtLeast 20 := by
  obtain ⟨D⟩ := G.exists_blockDecomposition
  obtain ⟨b,mem,full⟩ := has_spanning_block_at_tail_floor lo hi D avoid dense minimum
  have conn := (D.connected b mem).resolve_left (by omega)
  have inj : Function.Injective (fun i : Fin n => b.vertex (Fin.cast full.symm i)) := by
    intro i j eq
    exact Fin.ext (congrArg (@Fin.val b.order) (b.injective eq))
  let f (i : Fin n) := b.vertex (Fin.cast full.symm i)
  let H := G.induced f
  have Hconn : H.IsTwoConnected := by
    refine ⟨by omega,fun w u v hu hv => ?_⟩
    let lift (i : Fin n) := Fin.cast full.symm i
    have unswap (i : Fin n) : Fin.cast full (lift i) = i := Fin.ext rfl
    obtain ⟨d,P,off⟩ := conn.2 (lift w) (lift u) (lift v)
      (fun h => hu (Fin.ext (congrArg (@Fin.val b.order) h))) (fun h => hv (Fin.ext (congrArg (@Fin.val b.order) h)))
    let vertices (i : Fin (d+1)) := Fin.cast full (P.vertex i)
    have ends (i : Fin (d+1)) : lift (vertices i) = P.vertex i := Fin.ext rfl
    exact ⟨d,{
      vertex := vertices
      injective := fun i j eq => P.injective (Fin.ext (congrArg (@Fin.val n) eq))
      first := (congrArg (Fin.cast full) P.first).trans (unswap u)
      last := (congrArg (Fin.cast full) P.last).trans (unswap v)
      consecutive := by
        intro j
        change G.Adj (b.vertex (lift (vertices j.castSucc))) (b.vertex (lift (vertices j.succ)))
        rw [ends,ends]
        exact P.consecutive j
    }, fun j eq => off j (Fin.ext (congrArg (@Fin.val n) eq))⟩
  have perm : ((List.finRange n).map f).Perm (List.finRange n) := by
    let A := (List.finRange n).map f
    have nd : A.Nodup := (List.nodup_finRange _).map _ (fun _ _ no eq => no (inj eq))
    have length : A.length=n := by simp [A]
    apply (List.perm_ext_iff_of_nodup nd (List.nodup_finRange _)).mpr
    intro x
    refine ⟨fun _ => List.mem_finRange _,fun _ => ?_⟩
    apply Classical.byContradiction
    intro none
    have e := (List.nodup_cons.mpr ⟨none,nd⟩).length_le_of_subset
      (show (x::A)⊆List.finRange n from fun _ _ => List.mem_finRange _)
    simp only [List.length_cons,List.length_finRange] at e
    omega
  have minD (v : Fin n) : 20≤2*H.degreeIn (List.finRange n) v := by
    change 20≤2*(G.induced f).degreeIn (List.finRange n) v
    rw [G.degreeIn_induced,degreeIn_perm_right perm]
    have e := minimum (f v)
    omega
  obtain ⟨m,large,cycle,labelInj,rim⟩ := H.circumference_ge_of_min_degree Hconn (by omega) (by omega) minD
  exact ⟨m,large,f∘cycle,inj.comp labelInj,rim⟩

/-- A dense remainder of orders 25 to 28 is bipartite. The only
input is the finite Hamiltonian tail bound. -/
private theorem bipartite_of_tail_peel_floor
    {G : Graph n} (lo : 25≤n) (hi : n≤28) (dense : tailPeelFloor n≤G.edgeCount)
    (avoid : ¬ContainsC11 G) (indep : ¬G.HasIndependentSet 17) : G.Bipartite := by
  classical
  induction n using Nat.strongRecOn with
  | ind n ih =>
    have table : ∀ k : Fin 29, 25≤k.val → k.val≤28 →
        denseTailFloor k.val≤tailPeelFloor k.val ∧
        (25<k.val → tailPeelFloor (k.val-1)+9≤tailPeelFloor k.val ∧
          cycleFreeEdgeBound (k.val-2)+2≤tailPeelFloor (k.val-1)) := by decide +kernel
    obtain ⟨prior,step⟩ := table ⟨n,by omega⟩ lo hi
    change denseTailFloor n≤tailPeelFloor n at prior
    by_cases minAll : ∀ v, 10≤G.degreeIn (List.finRange n) v
    · have longest := has_tail_long_cycle lo hi dense avoid minAll
      exact bipartite_of_dense_tail_cycle G (by omega) hi (by omega) avoid indep longest
        (fun v => by have h := minAll v; omega)
    have low : ∃ v, G.degreeIn (List.finRange n) v≤9 := by
      apply Classical.byContradiction
      intro no
      apply minAll
      intro w
      by_cases h : G.degreeIn (List.finRange n) w≤9
      · exact False.elim (no ⟨w,h⟩)
      · omega
    obtain ⟨v,small⟩ := low
    let R := (List.finRange n).erase v
    have ndR : R.Nodup := (List.nodup_finRange n).erase v
    have len : R.length=n-1 := by simp [R,List.mem_finRange v]
    have loss := G.edgeCountIn_erase (List.mem_finRange v)
    rw [G.edgeCountIn_finRange] at loss
    change G.edgeCount=G.edgeCountIn R+G.degreeIn (List.finRange n) v at loss
    have great : 25<n := by
      apply Classical.byContradiction
      intro bad
      have ne : n=25 := by omega
      have h := edgeCountIn_le_of_c11_free_through31 avoid R ndR (by omega)
      have remainderOrder : R.length = 24 := by omega
      rw [remainderOrder] at h
      change G.edgeCountIn R≤144 at h
      have bound : tailPeelFloor n=154 := by simpa [ne] using (show tailPeelFloor 25=154 by decide)
      rw [bound] at dense
      omega
    obtain ⟨lowFloor,extra⟩ := step great
    change tailPeelFloor (n-1)+9≤tailPeelFloor n at lowFloor
    change cycleFreeEdgeBound (n-2)+2≤tailPeelFloor (n-1) at extra
    have floorR : tailPeelFloor (n-1)≤G.edgeCountIn R := by omega
    let f := inList R
    let H := G.induced f
    have injective := inList_injective R ndR
    have count : H.edgeCount=G.edgeCountIn R := by
      rw [← H.edgeCountIn_finRange,G.edgeCountIn_induced,alternating_map_inList_finRange]
    have hDense : tailPeelFloor R.length≤H.edgeCount := by rwa [count,len]
    have no : ¬ContainsC11 H := fun c => avoid (containsC11_of_induced f injective c)
    have ind : ¬H.HasIndependentSet 17 := by
      rintro ⟨s,inj,stable⟩
      exact indep ⟨f∘s,injective.comp inj,stable⟩
    have bp := ih R.length (by omega) (G:=H) (by omega) (by omega) hDense no ind
    have atLeast : denseTailFloor (n-1)≤tailPeelFloor (n-1) :=
      (table ⟨n-1,by omega⟩ (by change 25≤n-1; omega) (by change n-1≤28; omega)).1
    apply bipartite_of_dense_tail_erasure avoid indep v (by omega) (by omega) (Nat.le_trans atLeast floorR) _ bp
    intro u ne
    have inR : u∈R := by simp [R,(List.nodup_finRange n).mem_erase_iff,ne]
    have cut := G.edgeCountIn_erase inR
    have cap := edgeCountIn_le_of_c11_free_through31 avoid (R.erase u) (ndR.erase u) (by
      have size := List.length_erase_of_mem inR
      omega)
    rw [List.length_erase_of_mem inR,len,show n-1-1=n-2 by omega] at cap
    change 2≤G.degreeIn R u
    omega

/-- The exterior budget used by the order-41 rectangle check. -/
theorem edgeCountIn_le_remainderCap41
    {G : Graph 41} (conn : G.IsTwoConnected) (avoid : ¬ContainsC11 G)
    (indep : ¬G.HasIndependentSet 17) (nonbip : ¬G.Bipartite)
    (dense : requiredBlockEdges 41≤G.edgeCount) (R : List (Fin 41)) (ndR : R.Nodup)
    (hi : R.length≤31) : G.edgeCountIn R≤remainderCap41 R.length := by
  classical
  induction len : R.length using Nat.strongRecOn generalizing R with
  | ind r ih =>
    by_cases small : r≤25
    · have step : ∀ v : Fin 26, remainderCap41 v.val=cycleFreeEdgeBound v.val := by decide +kernel
      have eq : remainderCap41 r=cycleFreeEdgeBound r := step ⟨r,by omega⟩
      rw [eq]
      have cap := edgeCountIn_le_of_c11_free_through31 avoid R ndR hi
      rw [len] at cap
      exact cap
    apply Classical.byContradiction
    intro over
    by_cases mid : r≤28
    · let f := inList R
      let H := G.induced f
      have inj := inList_injective R ndR
      have count : H.edgeCount=G.edgeCountIn R := by
        rw [← H.edgeCountIn_finRange,G.edgeCountIn_induced,alternating_map_inList_finRange]
      have no : ¬ContainsC11 H := fun c => avoid (containsC11_of_induced f inj c)
      have ind : ¬H.HasIndependentSet 17 := by
        rintro ⟨p,injp,stable⟩
        exact indep ⟨f∘p,inj.comp injp,stable⟩
      have inequalities : ∀ k : Fin 32, 26≤k.val → k.val≤28 →
          tailPeelFloor k.val≤remainderCap41 k.val+1 ∧
          bipartiteRemainderFloor41 k.val≤remainderCap41 k.val+1 := by decide +kernel
      have specs := inequalities ⟨R.length,by omega⟩ (by change 26≤R.length; omega)
        (by change R.length≤28; omega)
      change tailPeelFloor R.length≤remainderCap41 R.length+1 ∧
        bipartiteRemainderFloor41 R.length≤remainderCap41 R.length+1 at specs
      rw [← len] at over
      have bp := bipartite_of_tail_peel_floor (G:=H) (by omega) (by omega)
        (by rw [count]; have h := specs.1; omega) no ind
      have cap := edgeCountIn_lt_bipartite_remainder_floor41 conn avoid indep nonbip dense
        R ndR (by omega) hi bp
      have h := specs.2
      omega
    rw [← len] at over
    have step : ∀ k : Fin 32, 29≤k.val → k.val≤31 →
        (if k.val=31 then 222 else if k.val=30 then 208 else 195)=remainderCap41 k.val+1 ∧
        (if k.val=31 then 208 else if k.val=30 then 195 else 182)=remainderCap41 (k.val-1)+1 :=
      by decide +kernel
    obtain ⟨first,next⟩ := step ⟨R.length,by omega⟩ (by change 29≤R.length; omega) hi
    change (if R.length=31 then 222 else if R.length=30 then 208 else 195)=remainderCap41 R.length+1 at first
    change (if R.length=31 then 208 else if R.length=30 then 195 else 182)=remainderCap41 (R.length-1)+1 at next
    obtain ⟨v,hv,S,eq,ndS,lenS,count,_⟩ := dense_order41_remainder_deletion conn avoid indep nonbip dense
      R ndR (by omega) hi (by rw [first]; omega)
    have cap := ih S.length (by omega) S ndS (by omega) rfl
    rw [next,show R.length-1=S.length by omega] at count
    omega

end

end RamseyC11
end

section
namespace RamseyC11

open RamseyC9

private theorem exclude_maximum_core41 {G : Graph 41} (C seed : AlternatingCore G)
    (maximum : ∀ D : AlternatingCore G, seed.left ⊆ D.left → seed.right ⊆ D.right → D.order ≤ C.order)
    (subL : seed.left ⊆ C.left) (subR : seed.right ⊆ C.right)
    (ls : seed.left.length = 5) (rs : seed.right.length = 5)
    (cross : ∀ x ∈ seed.left, ∀ y ∈ seed.right, G.Adj x y)
    (conn : G.IsTwoConnected) (avoid : ¬ ContainsC11 G)
    (indep : ¬ G.HasIndependentSet 17) (nonbip : ¬ G.Bipartite)
    (dense : requiredBlockEdges 41 ≤ G.edgeCount)
    (table : LargeProfileCoverage 41 C.left.length C.right.length)
    (rows : LargeRectangleRowsVerified 41 C.left.length C.right.length) : False := by
  have a5 := C.left_size
  have c5 := C.right_size
  have small : 41 - C.order ≤ 31 := by unfold AlternatingCore.order; omega
  obtain ⟨u,v,p,q,_,left,right,_,_,budget,both,coupled,seeded,satRight,E,D,edge,R,ndR,lenR,er,cut⟩ :=
    C.first_layer_edge_budget seed maximum subL subR ls rs cross conn avoid indep nonbip small
  have cap := edgeCountIn_le_remainderCap41 conn avoid indep nonbip dense R ndR (by omega)
  rw [lenR,er] at cap
  have rem : E.edges ≤ largeRemainderCap 41 (41-C.left.length-C.right.length) := by
    simpa [largeRemainderCap] using cap
  exact largeProfileAt_sound E D (by omega) a5 c5 left right both budget seeded coupled satRight
    rem edge cut dense rows (table ⟨u,by omega⟩)

/-- The rectangle and second-layer certificates rule out the induced
five-by-five biclique in a dense block of order forty-one. -/
theorem no_inducedK55_of_nonbipartite_dense_block_41 {G : Graph 41}
    (conn : G.IsTwoConnected) (avoid : ¬ ContainsC11 G)
    (indep : ¬ G.HasIndependentSet 17) (nonbip : ¬ G.Bipartite)
    (dense : requiredBlockEdges 41 ≤ G.edgeCount) : ¬ ContainsInducedK55 G := by
  intro biclique
  obtain ⟨seed,ls,rs,cross⟩ := inducedK55_core biclique
  obtain ⟨C,subL,subR,maximal⟩ := seed.exists_maximum_extension
  have ordered (C seed : AlternatingCore G) (le : C.right.length ≤ C.left.length)
      (ls : seed.left.length = 5) (rs : seed.right.length = 5)
      (cross : ∀ x ∈ seed.left, ∀ y ∈ seed.right, G.Adj x y)
      (subL : seed.left ⊆ C.left) (subR : seed.right ⊆ C.right)
      (maximal : ∀ D : AlternatingCore G,
        seed.left ⊆ D.left → seed.right ⊆ D.right → D.order ≤ C.order) : False := by
    let a := C.left.length
    let c := C.right.length
    have a5 : 5 ≤ a := C.left_size
    have cap := C.dense_maximum_extension_order_le_large_core_limit seed maximal ls rs cross
      subL subR (by decide) (by decide) conn avoid indep nonbip dense
    change a+c ≤ 25 at cap
    have c5 : 5 ≤ c := C.right_size
    change c ≤ a at le
    have a15 : a ≤ 15 := (C.sides_le_fifteen conn avoid nonbip indep).1
    have coverage : LargeProfileCoverage 41 a c ∧ LargeRectangleRowsVerified 41 a c := by
      rcases (show a=5 ∨ a=6 ∨ a=7 ∨ a=8 ∨ a=9 ∨ a=10 ∨ a=11 ∨ a=12 ∨ a=13 ∨ a=14 ∨ a=15
        by omega) with h | h | h | h | h | h | h | h | h | h | h
      · rw [h]; exact covers41At5 c c5 (by omega) (by omega)
      · rw [h]; exact covers41At6 c c5 (by omega) (by omega)
      · rw [h]; exact covers41At7 c c5 (by omega) (by omega)
      · rw [h]; exact covers41At8 c c5 (by omega) (by omega)
      · rw [h]; exact covers41At9 c c5 (by omega) (by omega)
      · rw [h]; exact covers41At10 c c5 (by omega) (by omega)
      · rw [h]; exact covers41At11 c c5 (by omega) (by omega)
      · rw [h]; exact covers41At12 c c5 (by omega) (by omega)
      · rw [h]; exact covers41At13 c c5 (by omega) (by omega)
      · rw [h]; exact covers41At14 c c5 (by omega) (by omega)
      · rw [h]; exact covers41At15 c c5 (by omega) (by omega)
    exact exclude_maximum_core41 C seed maximal subL subR ls rs cross conn avoid indep nonbip dense
      coverage.1 coverage.2
  by_cases le : C.right.length ≤ C.left.length
  · exact ordered C seed le ls rs cross subL subR maximal
  · exact ordered C.swap seed.swap (by change C.left.length ≤ C.right.length; omega) rs ls
      (fun x hx y hy => G.symmetric (cross y hy x hx)) subR subL (by
        intro D l r
        simpa [AlternatingCore.order,AlternatingCore.swap,Nat.add_comm] using maximal D.swap r l)

/-- In the 41-vertex host, every candidate block through order forty-one
satisfies the induced biclique restriction. -/
theorem no_inducedK55_of_candidate_block_through41 {G : Graph 41}
    (D : G.BlockDecomposition) (b : VertexSubset 41) (mem : b ∈ D.blocks)
    (lo : 31 ≤ b.order) (hi : b.order ≤ 41)
    (avoid : ¬ ContainsC11 G) (indep : ¬ G.HasIndependentSet 17)
    (conn : (G.induced b.vertex).IsTwoConnected)
    (dense : requiredBlockEdges b.order ≤ (G.induced b.vertex).edgeCount) :
    ¬ ContainsInducedK55 (G.induced b.vertex) := by
  by_cases small : b.order ≤ 40
  · exact no_inducedK55_of_candidate_block_through40 D b mem lo small avoid indep conn dense
  · have transfer (m : Nat) (eq : m=41) (H : Graph m)
        (conn : H.IsTwoConnected) (avoid : ¬ ContainsC11 H)
        (indep : ¬ H.HasIndependentSet 17) (nonbip : ¬ H.Bipartite)
        (dense : requiredBlockEdges m ≤ H.edgeCount) : ¬ ContainsInducedK55 H := by
      subst m
      exact no_inducedK55_of_nonbipartite_dense_block_41 conn avoid indep nonbip dense
    have avoidB : ¬ ContainsC11 (G.induced b.vertex) :=
      fun h => avoid (containsC11_of_induced _ b.injective h)
    have indepB : ¬ (G.induced b.vertex).HasIndependentSet 17 := by
      rintro ⟨f,hf,s⟩
      exact indep ⟨b.vertex ∘ f,b.injective.comp hf,s⟩
    exact transfer b.order (by omega) (G.induced b.vertex) conn avoidB indepB
      (dense_candidate_block_nonbipartite D b mem lo avoid indep dense) dense

end RamseyC11
end
