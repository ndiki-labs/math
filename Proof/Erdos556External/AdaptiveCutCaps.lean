module
import all Erdos556External.DiscreteConvexCutEnds
import all Erdos556External.VariableHereditaryCore

/-! Christian Hissibini, private. The exact edge cap on a proper glued
side and its discrete convexity on the three closed order intervals. -/
namespace Erdos556External.AdaptiveCutCaps

open RamseyC9 Erdos556 VariableHereditaryCore DiscreteConvexCutEnds
set_option autoImplicit false

def cap (m C x : Nat) : Nat :=
  if x≤2*m then Nat.choose x 2
  else if x≤4*m then Nat.choose (2*m) 2+Nat.choose (x-2*m+1) 2
  else ceiling m C x

theorem cap_small {m C x : Nat} (upper : x≤2*m) : cap m C x=Nat.choose x 2 := if_pos upper

theorem cap_middle {m C x : Nat} (lower : 2*m≤x) (upper : x≤4*m) :
    cap m C x=Nat.choose (2*m) 2+Nat.choose (x-2*m+1) 2 := by
  by_cases equal : x=2*m
  · subst x
    rw [cap_small (Nat.le_refl _),Nat.sub_self,Nat.zero_add]
    simp
  simp only [cap,if_neg (show ¬x≤2*m by omega),if_pos upper]

theorem cap_ramp {m C x : Nat} (room : 2*C+1≤m) (lower : 4*m≤x) :
    cap m C x=ceiling m C x := by
  by_cases equal : x=4*m
  · subst x
    rw [cap_middle (by omega : 2*m≤4*m) (Nat.le_refl _),base_value m C room,
      show 4*m-2*m+1=2*m+1 by omega]
    have one := InitialHereditaryCore.choose_twice (2*m)
    have two := InitialHereditaryCore.choose_twice (2*m+1)
    have predecessor : 2*m-1+1=2*m := by omega
    have product : (2*m)*(2*m-1)+(2*m)=(2*m)*(2*m) := by
      calc
        _ = (2*m)*(2*m-1+1) := by ring
        _ = _ := by rw [predecessor]
    rw [show 2*m+1-1=2*m by omega,Nat.add_mul,Nat.one_mul] at two
    rw [show (2*m)*(2*m)=4*m*m by ring] at two product
    omega
  have pos : 1≤m := by omega
  simp only [cap,if_neg (show ¬x≤2*m by omega),if_neg (show ¬x≤4*m by omega)]

private theorem choose_step (i : Nat) : Nat.choose (i+1) 2=Nat.choose i 2+i := by
  simpa only [Nat.choose_one_right,Nat.add_comm] using Nat.choose_succ_succ i 1

theorem convex_small {m C lo hi : Nat} (upper : hi≤2*m) : Convex (cap m C) lo hi := by
  intro x low high
  rw [cap_small (by omega : x+1≤2*m),cap_small (by omega : x≤2*m),
    cap_small (by omega : x+2≤2*m),choose_step (x+1),choose_step x]
  omega

theorem convex_middle {m C lo hi : Nat} (lower : 2*m≤lo) (upper : hi≤4*m) :
    Convex (cap m C) lo hi := by
  intro x low high
  rw [cap_middle (by omega : 2*m≤x+1) (by omega),
    cap_middle (by omega : 2*m≤x) (by omega),cap_middle (by omega : 2*m≤x+2) (by omega)]
  have first : x+1-2*m+1=(x-2*m+1)+1 := by omega
  have last : x+2-2*m+1=((x-2*m+1)+1)+1 := by omega
  rw [first,last,choose_step (x-2*m+1+1),choose_step (x-2*m+1)]
  omega

theorem convex_ramp {m C lo hi : Nat} (room : 2*C+1≤m) (lower : 4*m≤lo) :
    Convex (cap m C) lo hi := by
  intro x low high
  rw [cap_ramp room (by omega : 4*m≤x+1),cap_ramp room (by omega : 4*m≤x),
    cap_ramp room (by omega : 4*m≤x+2),ceiling_step m C (x+1) (by omega),
    ceiling_step m C x (by omega)]
  omega

theorem actual_small_cap {m N C : Nat} (two : 2≤m)
    (colour : Erdos556.EdgeColouring N) (sym : ∀ x y,colour x y=colour y x) (c : Fin 3)
    (absence : ¬MonochromaticCycle (2*m+1) colour) (xs : List (Fin N))
    (distinct : xs.Nodup) (upper : xs.length≤4*m) :
    (colourGraph colour sym c).edgeCountIn xs≤cap m C xs.length := by
  by_cases small : xs.length≤2*m
  · rw [cap_small small]
    exact InitialHereditaryCore.complete_bound _ xs
  rw [cap_middle (by omega) upper]
  exact ExteriorStrictQuarter.source_exterior_bound two xs distinct (by omega) upper
    colour sym c absence

#print axioms convex_small
#print axioms convex_middle
#print axioms convex_ramp
#print axioms actual_small_cap

end Erdos556External.AdaptiveCutCaps
