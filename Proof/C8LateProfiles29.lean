module
import all C8Late29Rim12
import all C8Late29Rim13
import all C8Late29Rim14
import all C8Late29Rim15
import all C8Late29Rim16
import all C8Late29Rim17
import all C8Late29Rim18
import all C8Late29Rim19
import all C8Late29Rim20
import all C8Late29Rim21
import all C8Late29Rim22
import all C8Late29Rim23
import all C8Late29Rim24
import all C8Late29Rim25
import all C8Late29Rim26
import all C8Late29Rim27
import all C8Late29Rim28

namespace Erdos556External.C8LateProfiles
open C8ExteriorProfile C8LateContacts
set_option autoImplicit false

theorem charge29 {m : Nat} (lo : 12≤m) (hi : m<29)
    {xs : List Nat} (h : xs∈catalogue (outlet m) (29-m) 0) (permit : permitted 29 m xs) :
    charge 29 m xs<136 := by
  have which : m=12 ∨ m=13 ∨ m=14 ∨ m=15 ∨ m=16 ∨ m=17 ∨ m=18 ∨ m=19 ∨ m=20 ∨ m=21 ∨ m=22 ∨ m=23 ∨ m=24 ∨ m=25 ∨ m=26 ∨ m=27 ∨ m=28 := by omega
  rcases which with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact row_sound (List.all_eq_true.mp whole29Rim12 xs h) permit
  · exact row_sound (List.all_eq_true.mp whole29Rim13 xs h) permit
  · exact row_sound (List.all_eq_true.mp whole29Rim14 xs h) permit
  · exact row_sound (List.all_eq_true.mp whole29Rim15 xs h) permit
  · exact row_sound (List.all_eq_true.mp whole29Rim16 xs h) permit
  · exact row_sound (List.all_eq_true.mp whole29Rim17 xs h) permit
  · exact row_sound (List.all_eq_true.mp whole29Rim18 xs h) permit
  · exact row_sound (List.all_eq_true.mp whole29Rim19 xs h) permit
  · exact row_sound (List.all_eq_true.mp whole29Rim20 xs h) permit
  · exact row_sound (List.all_eq_true.mp whole29Rim21 xs h) permit
  · exact row_sound (List.all_eq_true.mp whole29Rim22 xs h) permit
  · exact row_sound (List.all_eq_true.mp whole29Rim23 xs h) permit
  · exact row_sound (List.all_eq_true.mp whole29Rim24 xs h) permit
  · exact row_sound (List.all_eq_true.mp whole29Rim25 xs h) permit
  · exact row_sound (List.all_eq_true.mp whole29Rim26 xs h) permit
  · exact row_sound (List.all_eq_true.mp whole29Rim27 xs h) permit
  · exact row_sound (List.all_eq_true.mp whole29Rim28 xs h) permit

end Erdos556External.C8LateProfiles
