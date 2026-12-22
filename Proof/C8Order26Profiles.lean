module
import all C8Order26Profile12
import all C8Order26Profile13
import all C8Order26Profile14
import all C8Order26Profile15
import all C8Order26Profile16
import all C8Order26Profile17
import all C8Order26ProfilesLate

namespace Erdos556External.C8Order26Profiles
open C8ExteriorProfile C8Order26Contacts
set_option autoImplicit false

theorem bound {m : Nat} (lo : 12≤m) (hi : m≤25)
    {xs : List Nat} (h : xs∈catalogue (outlet m) (26-m) 0) : charge m xs<124 := by
  have which : m=12 ∨ m=13 ∨ m=14 ∨ m=15 ∨ m=16 ∨ m=17 ∨ m=18 ∨ m=19 ∨ m=20 ∨ m=21 ∨ m=22 ∨ m=23 ∨ m=24 ∨ m=25 := by omega
  rcases which with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact of_decide_eq_true (List.all_eq_true.mp whole12 xs h)
  · exact of_decide_eq_true (List.all_eq_true.mp whole13 xs h)
  · exact of_decide_eq_true (List.all_eq_true.mp whole14 xs h)
  · exact of_decide_eq_true (List.all_eq_true.mp whole15 xs h)
  · exact of_decide_eq_true (List.all_eq_true.mp whole16 xs h)
  · exact of_decide_eq_true (List.all_eq_true.mp whole17 xs h)
  · exact of_decide_eq_true (List.all_eq_true.mp whole18 xs h)
  · exact of_decide_eq_true (List.all_eq_true.mp whole19 xs h)
  · exact of_decide_eq_true (List.all_eq_true.mp whole20 xs h)
  · exact of_decide_eq_true (List.all_eq_true.mp whole21 xs h)
  · exact of_decide_eq_true (List.all_eq_true.mp whole22 xs h)
  · exact of_decide_eq_true (List.all_eq_true.mp whole23 xs h)
  · exact of_decide_eq_true (List.all_eq_true.mp whole24 xs h)
  · exact of_decide_eq_true (List.all_eq_true.mp whole25 xs h)

end Erdos556External.C8Order26Profiles
