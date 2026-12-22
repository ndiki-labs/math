module
import all C8Late28Rim12
import all C8Late28Rim13
import all C8Late28Rim14
import all C8Late28Rim15
import all C8Late28Rim16
import all C8Late28Rim17
import all C8Late28Rim18
import all C8Late28Rim19
import all C8Late28Rim20
import all C8Late28Rim21
import all C8Late28Rim22
import all C8Late28Rim23
import all C8Late28Rim24
import all C8Late28Rim25
import all C8Late28Rim26
import all C8Late28Rim27

namespace Erdos556External.C8LateProfiles
open C8ExteriorProfile C8LateContacts
set_option autoImplicit false

theorem charge28 {m : Nat} (lo : 12≤m) (hi : m<28)
    {xs : List Nat} (h : xs∈catalogue (outlet m) (28-m) 0) (permit : permitted 28 m xs) :
    charge 28 m xs<132 := by
  have which : m=12 ∨ m=13 ∨ m=14 ∨ m=15 ∨ m=16 ∨ m=17 ∨ m=18 ∨ m=19 ∨ m=20 ∨ m=21 ∨ m=22 ∨ m=23 ∨ m=24 ∨ m=25 ∨ m=26 ∨ m=27 := by omega
  rcases which with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact row_sound (List.all_eq_true.mp whole28Rim12 xs h) permit
  · exact row_sound (List.all_eq_true.mp whole28Rim13 xs h) permit
  · exact row_sound (List.all_eq_true.mp whole28Rim14 xs h) permit
  · exact row_sound (List.all_eq_true.mp whole28Rim15 xs h) permit
  · exact row_sound (List.all_eq_true.mp whole28Rim16 xs h) permit
  · exact row_sound (List.all_eq_true.mp whole28Rim17 xs h) permit
  · exact row_sound (List.all_eq_true.mp whole28Rim18 xs h) permit
  · exact row_sound (List.all_eq_true.mp whole28Rim19 xs h) permit
  · exact row_sound (List.all_eq_true.mp whole28Rim20 xs h) permit
  · exact row_sound (List.all_eq_true.mp whole28Rim21 xs h) permit
  · exact row_sound (List.all_eq_true.mp whole28Rim22 xs h) permit
  · exact row_sound (List.all_eq_true.mp whole28Rim23 xs h) permit
  · exact row_sound (List.all_eq_true.mp whole28Rim24 xs h) permit
  · exact row_sound (List.all_eq_true.mp whole28Rim25 xs h) permit
  · exact row_sound (List.all_eq_true.mp whole28Rim26 xs h) permit
  · exact row_sound (List.all_eq_true.mp whole28Rim27 xs h) permit

end Erdos556External.C8LateProfiles
