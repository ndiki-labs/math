module
import all Erdos556External.SingletonClosureCommon
import all Erdos556External.ShiftedExteriorDetour

/-! Private #556, Christian Hissibini. Necessary actual profile consumers:
force the reserve-to-last-anchor blue edge from real contacts and true
maximal-cycle detours. Candidate, not admitted.
-/
namespace Erdos556External.AlternatingCycleWindow
open RamseyC9 ExteriorBlockReduction ClosureContactProfiles
set_option autoImplicit false

theorem Prepared.red_at_tail_code {N m : Nat} {G H : Graph N} (P : Prepared G H m)
    (covers : ∀ x y,x≠y → G.Adj x y ∨ H.Adj x y) (w : Fin N) (inside : w∈P.E)
    (code : Nat) (equal : P.contactCode w=code) (i : Fin 4) (absent : codeBit code i=false) :
    (if P.red_first then G else H).Adj w
      (P.cycle (cycleStep (cycleStep P.window.base P.window.lastOffset) (1+i.val))) := by
  have edge := P.contact_code_red covers w inside code equal i absent
  simpa only [Prepared.tailPosition,cycleStep_add,Nat.add_assoc] using edge

theorem Prepared.blue_anchor_of_missing_first_tail_contact {N m : Nat} {G H : Graph N}
    (P : Prepared G H m) (covers : ∀ x y,x≠y → G.Adj x y ∨ H.Adj x y)
    (u : Fin N) (inside : u∈P.E) (code : Nat) (equal : P.contactCode u=code)
    (absent : codeBit code 0=false) :
    (if P.red_first then H else G).Adj u (P.cycle (cycleStep P.window.base P.window.lastOffset)) := by
  let R := if P.red_first then G else H
  let B := if P.red_first then H else G
  let T := cycleStep P.window.base P.window.lastOffset
  rcases P.cover_red_blue covers u (P.cycle T) (P.outside u inside T) with red | blue
  · have next := MaximalCycleClosingWindows.blue_next_to_red P.four R B (P.cover_red_blue covers)
      P.cycle P.cycle_injective P.red_rim P.red_cycle_maximum T u (P.outside u inside) red
    have actual : B.Adj u (P.cycle (P.tailPosition 0)) := by
      simpa [T,Prepared.tailPosition,cycleStep_add] using next
    exact False.elim (P.contact_code_not_blue u code equal 0 absent actual)
  · exact blue

theorem Prepared.blue_anchor_from_shifted_triple {N m : Nat} {G H : Graph N}
    (P : Prepared G H m) (covers : ∀ x y,x≠y → G.Adj x y ∨ H.Adj x y)
    (five : 5≤P.length) (u v : Fin N) (uIn : u∈P.E) (vIn : v∈P.E) (different : u≠v)
    (s : Nat) (sSize : s=1 ∨ s=2)
    (left : (if P.red_first then G else H).Adj v
      (P.cycle (cycleStep (cycleStep P.window.base P.window.lastOffset) s)))
    (right : (if P.red_first then G else H).Adj v
      (P.cycle (cycleStep (cycleStep P.window.base P.window.lastOffset) (s+2))))
    (middle : (if P.red_first then G else H).Adj u
      (P.cycle (cycleStep (cycleStep P.window.base P.window.lastOffset) (s+1)))) :
    (if P.red_first then H else G).Adj u (P.cycle (cycleStep P.window.base P.window.lastOffset)) := by
  let R := if P.red_first then G else H
  let T := cycleStep P.window.base P.window.lastOffset
  have one : 1≤s := by rcases sSize with first | second <;> omega
  have small : s≤2 := by rcases sSize with first | second <;> omega
  have first : R.Adj v (P.cycle (cycleStep (cycleStep T s) 0)) := by
    simpa only [R,T,cycleStep_add,Nat.add_zero] using left
  have second : R.Adj v (P.cycle (cycleStep (cycleStep T s) 2)) := by
    simpa only [R,T,cycleStep_add,Nat.add_assoc] using right
  have contact : R.Adj u (P.cycle (cycleStep (cycleStep T s) 1)) := by
    simpa only [R,T,cycleStep_add,Nat.add_assoc] using middle
  have forbidden := MaximalCycleReplacement.two_contacts_forbid_backward_contacts five R P.cycle P.cycle_injective
    P.red_rim P.red_cycle_maximum (cycleStep T s) v u (P.outside v vIn) (P.outside u uIn)
    different first second contact s sSize
  have turn : cycleStep (cycleStep T s) (P.length-s)=T := by
    rw [cycleStep_add,show s+(P.length-s)=P.length by omega,cycleStep_period]
  rw [turn] at forbidden
  rcases P.cover_red_blue covers u (P.cycle T) (P.outside u uIn T) with red | blue
  · exact False.elim (forbidden red)
  · exact blue

theorem Prepared.blue_anchor_from_shifted_detour {N m : Nat} {G H : Graph N}
    (P : Prepared G H m) (covers : ∀ x y,x≠y → G.Adj x y ∨ H.Adj x y)
    (u v : Fin N) (uIn : u∈P.E) (vIn : v∈P.E) (different : u≠v)
    (h k : Nat) (two : 2≤h) (shift : k=h+1 ∨ k=h+2) (small : k<P.length)
    (uh : (if P.red_first then G else H).Adj u
      (P.cycle (cycleStep (cycleStep P.window.base P.window.lastOffset) h)))
    (v1 : (if P.red_first then G else H).Adj v
      (P.cycle (cycleStep (cycleStep P.window.base P.window.lastOffset) 1)))
    (vk : (if P.red_first then G else H).Adj v
      (P.cycle (cycleStep (cycleStep P.window.base P.window.lastOffset) k))) :
    (if P.red_first then H else G).Adj u (P.cycle (cycleStep P.window.base P.window.lastOffset)) := by
  let R := if P.red_first then G else H
  let T := cycleStep P.window.base P.window.lastOffset
  rcases P.cover_red_blue covers u (P.cycle T) (P.outside u uIn T) with red | blue
  · have zero : cycleStep T 0=T := by
      apply Fin.ext
      change (T.val+0)%P.length=T.val
      rw [Nat.add_zero,Nat.mod_eq_of_lt T.isLt]
    have u0 : R.Adj u (P.cycle (cycleStep T 0)) := by rw [zero];exact red
    have longer := ShiftedExteriorDetour.long_cycle_from_shifted_contacts R P.cycle P.cycle_injective P.red_rim
      T h k two shift small u v (P.outside u uIn) (P.outside v vIn) different u0 uh v1 vk
    exact False.elim (P.red_cycle_maximum longer)
  · exact blue

#check Prepared.blue_anchor_from_shifted_detour
end Erdos556External.AlternatingCycleWindow
