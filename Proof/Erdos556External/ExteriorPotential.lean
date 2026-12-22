module
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.Ring
import all Erdos556External.ExteriorBlockReduction

/-! Private #556, Christian Hissibini.
Numerical block budget for the upper bound needed in r85 equation (4).
For p<=4m, budget(p-1) is the complete-graph bound up to p=2m,
then choose(2m,2)+choose(p-2m+1,2). No graph enumeration.
The two-connected extremal theorem remains an explicit OPEN premise.
-/
namespace Erdos556External.ExteriorPotential

open RamseyC9 ExteriorBlockReduction
set_option autoImplicit false

def triangle (t : Nat) : Nat := Nat.choose (t+1) 2

def budget (c t : Nat) : Nat :=
  if t ≤ c then triangle t else triangle c+triangle (t-c)

private theorem triangle_double (t : Nat) : 2*triangle t=t*(t+1) := by
  simpa only [triangle,Nat.choose_one_right,Nat.mul_comm] using (Nat.add_one_mul_choose_eq t 1).symm

private theorem triangle_add (a b : Nat) : triangle (a+b)=triangle a+triangle b+a*b := by
  have ha := triangle_double a
  have hb := triangle_double b
  have hs := triangle_double (a+b)
  have polynomial : (a+b)*(a+b+1)=a*(a+1)+b*(b+1)+2*(a*b) := by ring
  omega

private theorem triangle_mono {a b : Nat} (below : a ≤ b) : triangle a ≤ triangle b :=
  Nat.choose_le_choose 2 (by omega)

private theorem bounded_pair {a b c : Nat} (left : a ≤ c) (right : b ≤ c) (large : c ≤ a+b) :
    triangle a+triangle b ≤ triangle c+triangle (a+b-c) := by
  let d := a+b-c
  let u := c-a
  let v := c-b
  have ac : a+u=c := by omega
  have db : d+u=b := by omega
  have da : d+v=a := by omega
  have first := triangle_add a u
  have second := triangle_add d u
  have product : a*u=d*u+u*v := by rw [← da];ring
  rw [ac] at first
  rw [db] at second
  change triangle a+triangle b ≤ triangle c+triangle d
  omega

private theorem budget_mono (c : Nat) {a b : Nat} (below : a ≤ b) : budget c a ≤ budget c b := by
  by_cases smallA : a ≤ c
  · by_cases smallB : b ≤ c
    · simpa only [budget,ite_eq_left smallA,ite_eq_left smallB] using triangle_mono below
    · have cap := triangle_mono smallA
      simp only [budget,ite_eq_left smallA,ite_eq_right smallB]
      omega
  · have largeB : ¬ b ≤ c := by omega
    have cap := triangle_mono (show a-c ≤ b-c by omega)
    simp only [budget,ite_eq_right smallA,ite_eq_right largeB]
    omega

private theorem budget_add (c a b : Nat) (room : a+b ≤ 2*c+1) :
    budget c a+budget c b ≤ budget c (a+b) := by
  by_cases smallA : a ≤ c
  · by_cases smallB : b ≤ c
    · by_cases smallSum : a+b ≤ c
      · simp only [budget,ite_eq_left smallA,ite_eq_left smallB,ite_eq_left smallSum]
        have expansion := triangle_add a b
        omega
      · simpa only [budget,ite_eq_left smallA,ite_eq_left smallB,ite_eq_right smallSum] using
          bounded_pair smallA smallB (by omega)
    · have largeSum : ¬ a+b ≤ c := by omega
      have same : a+b-c=a+(b-c) := by omega
      simp only [budget,ite_eq_left smallA,ite_eq_right smallB,ite_eq_right largeSum,same]
      have expansion := triangle_add a (b-c)
      omega
  · have smallB : b ≤ c := by omega
    have largeSum : ¬ a+b ≤ c := by omega
    have same : a+b-c=(a-c)+b := by omega
    simp only [budget,ite_eq_right smallA,ite_eq_left smallB,ite_eq_right largeSum,same]
    have expansion := triangle_add (a-c) b
    omega

/-- All numerical premises required by the real-graph block reduction. -/
theorem potential_laws (c : Nat) (positive : 1 ≤ c) :
    budget c 0=0 ∧ 1 ≤ budget c 1 ∧
    (∀ a b,a ≤ b → budget c a ≤ budget c b) ∧
    (∀ a b,a+b ≤ 2*c+1 → budget c a+budget c b ≤ budget c (a+b)) := by
  exact ⟨by simp [budget,triangle],by simp [budget,positive,triangle],
    fun _ _ below => budget_mono c below,budget_add c⟩

/-- The source exterior upper bound, reduced to the exact unresolved
two-connected case. Labels and edge count refer to the original graph. -/
theorem source_exterior_bound {N m : Nat} (two : 2 ≤ m)
    (exterior : List (Fin N)) (distinct : exterior.Nodup)
    (lower : 2*m ≤ exterior.length) (upper : exterior.length ≤ 4*m)
    (colour : Erdos556.EdgeColouring N) (symmetric : ∀ x y,colour x y=colour y x) (c : Fin 3)
    (cycleFree : ¬ Erdos556.MonochromaticCycle (2*m+1) colour)
    (localBound : ∀ p,p ≤ exterior.length → ∀ H : Graph p,H.IsTwoConnected →
      ¬ ContainsExact H (2*m+1) → H.edgeCount ≤ budget (2*m-1) (p-1)) :
    (colourGraph colour symmetric c).edgeCountIn exterior ≤
      Nat.choose (2*m) 2+Nat.choose (exterior.length-2*m+1) 2 := by
  obtain ⟨zero,one,mono,add⟩ := potential_laws (2*m-1) (by omega)
  have cap := actual_exterior_budget exterior distinct colour symmetric c cycleFree
    (budget (2*m-1)) zero one (fun a b below _ => mono a b below)
    (fun a b room => add a b (by omega)) localBound
  have base : triangle (2*m-1)=Nat.choose (2*m) 2 := by
    unfold triangle
    congr 1
    omega
  by_cases small : exterior.length-1 ≤ 2*m-1
  · have same : exterior.length=2*m := by omega
    rw [budget,ite_eq_left small,show exterior.length-1=2*m-1 by omega,base] at cap
    simpa only [same,Nat.sub_self,Nat.zero_add,
      Nat.choose_eq_zero_of_lt (by decide : 1 < 2),Nat.add_zero] using cap
  · have remainder : exterior.length-1-(2*m-1)+1=exterior.length-2*m+1 := by omega
    rw [budget,ite_eq_right small,base] at cap
    change (colourGraph colour symmetric c).edgeCountIn exterior ≤
      Nat.choose (2*m) 2+Nat.choose (exterior.length-1-(2*m-1)+1) 2 at cap
    rwa [remainder] at cap

#check potential_laws
#print axioms potential_laws
#check source_exterior_bound
#print axioms source_exterior_bound

end Erdos556External.ExteriorPotential
