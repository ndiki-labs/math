module
import all C8Order27Profile12
import all C8Order27Profile13
import all C8Order27Profile14
import all C8Order27Profile15
import all C8Order27Profile16
import all C8Order27Profile17
import all C8Order27Profile18
import all C8Order27Profile19
import all C8Order27Profile20
import all C8Order27Profile21
import all C8Order27Profile22
import all C8Order27Profile23
import all C8Order27Profile24
import all C8Order27Profile25
import all C8Order27Profile26

namespace Erdos556External.C8Order27Profiles
open C8ExteriorProfile C8Order27Contacts
set_option autoImplicit false

theorem bound {m : Nat} (lo : 12≤m) (hi : m≤26)
    {xs : List Nat} (h : xs∈catalogue (outlet m) (27-m) 0) : charge m xs<128 := by
  have which : m=12 ∨ m=13 ∨ m=14 ∨ m=15 ∨ m=16 ∨ m=17 ∨ m=18 ∨ m=19 ∨ m=20 ∨ m=21 ∨ m=22 ∨ m=23 ∨ m=24 ∨ m=25 ∨ m=26 := by omega
  rcases which with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact row_sound (List.all_eq_true.mp whole12 xs h)
  · exact row_sound (List.all_eq_true.mp whole13 xs h)
  · exact row_sound (List.all_eq_true.mp whole14 xs h)
  · exact row_sound (List.all_eq_true.mp whole15 xs h)
  · exact row_sound (List.all_eq_true.mp whole16 xs h)
  · exact row_sound (List.all_eq_true.mp whole17 xs h)
  · exact row_sound (List.all_eq_true.mp whole18 xs h)
  · exact row_sound (List.all_eq_true.mp whole19 xs h)
  · exact row_sound (List.all_eq_true.mp whole20 xs h)
  · exact row_sound (List.all_eq_true.mp whole21 xs h)
  · exact row_sound (List.all_eq_true.mp whole22 xs h)
  · exact row_sound (List.all_eq_true.mp whole23 xs h)
  · exact row_sound (List.all_eq_true.mp whole24 xs h)
  · exact row_sound (List.all_eq_true.mp whole25 xs h)
  · exact row_sound (List.all_eq_true.mp whole26 xs h)

end Erdos556External.C8Order27Profiles
