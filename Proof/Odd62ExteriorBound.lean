module
public meta import Lean.PrivateName
import all Odd62LayerSchedule
import all Erdos556External.ExteriorStrictQuarter

/-! The untruncated block potential suffices even on the larger first
exteriors after the departure of order (4m-1). -/
namespace Erdos556External.Odd62ExteriorBound

open RamseyC9 ExteriorPotential ExteriorBlockReduction
set_option autoImplicit false

macro "priorPotential%" name:ident : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `Erdos556External.ExteriorPotential name.getId))

macro "priorExterior%" name:ident : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `Erdos556External.ExteriorLargeBlocks name.getId))

/-- Concentrating two smaller leftover blocks preserves the untruncated
upper bound. This removes the restriction (a+b≤2c+1) from its use as a
potential. -/
theorem full_budget_add (c a b : Nat) :
    budget c a+budget c b≤budget c (a+b) := by
  by_cases room : a+b≤2*c+1
  · exact (priorPotential% Erdos556External.ExteriorPotential.budget_add) c a b room
  by_cases smallA : a≤c
  · have bigB : ¬b≤c := by omega
    have bigSum : ¬a+b≤c := by omega
    have rest : a+b-c=a+(b-c) := by omega
    have bound := (priorPotential% Erdos556External.ExteriorPotential.triangle_add) a (b-c)
    simp only [budget,ite_eq_left smallA,ite_eq_right bigB,ite_eq_right bigSum,rest]
    omega
  by_cases smallB : b≤c
  · have bigSum : ¬a+b≤c := by omega
    have rest : a+b-c=(a-c)+b := by omega
    have bound := (priorPotential% Erdos556External.ExteriorPotential.triangle_add) (a-c) b
    simp only [budget,ite_eq_right smallA,ite_eq_left smallB,ite_eq_right bigSum,rest]
    omega
  have bigSum : ¬a+b≤c := by omega
  have rest : a+b-c=(c+(a-c))+(b-c) := by omega
  have first := (priorPotential% Erdos556External.ExteriorPotential.triangle_add) c (a-c)
  have second := (priorPotential% Erdos556External.ExteriorPotential.triangle_add) (c+(a-c)) (b-c)
  simp only [budget,ite_eq_right smallA,ite_eq_right smallB,ite_eq_right bigSum,rest]
  omega

private theorem chooseTwo_eq (n : Nat) : Odd62LayerSchedule.chooseTwo n=Nat.choose n 2 := by
  by_cases zero : n=0
  · subst n
    decide
  have equality : 2*Nat.choose n 2=n*(n-1) := by
    have h := (Nat.add_one_mul_choose_eq (n-1) 1).symm
    have pred : n-1+1=n := by omega
    simpa only [Nat.choose_one_right,pred,Nat.mul_comm] using h
  unfold Odd62LayerSchedule.chooseTwo
  omega

theorem exact_actual_exterior {N m : Nat} (two : 2≤m)
    (exterior : List (Fin N)) (distinct : exterior.Nodup)
    (colour : Erdos556.EdgeColouring N) (symmetric : ∀ x y,colour x y=colour y x)
    (c : Fin 3) (cycleFree : ¬Erdos556.MonochromaticCycle (2*m+1) colour) :
    (colourGraph colour symmetric c).edgeCountIn exterior≤Odd62LayerSchedule.outsideCap m exterior.length := by
  obtain ⟨zero,one,mono,_⟩ := potential_laws (2*m-1) (by omega)
  have result := actual_exterior_budget exterior distinct colour symmetric c cycleFree
    (budget (2*m-1)) zero one (fun x y ordered _=>mono x y ordered)
    (fun a b _=>full_budget_add (2*m-1) a b) (by
      intro p _ G connected avoid
      by_cases small : p≤2*m
      · exact Nat.le_trans
          ((priorExterior% Erdos556External.ExteriorLargeBlocks.complete_bound) G)
          ((priorExterior% Erdos556External.ExteriorLargeBlocks.small_budget) two small)
      · exact ExteriorStrictQuarter.two_connected_exterior_cap two (by omega) G connected avoid)
  unfold Odd62LayerSchedule.outsideCap
  by_cases small : exterior.length≤2*m
  · rw [ite_eq_left small,chooseTwo_eq]
    refine Nat.le_trans result ?_
    by_cases empty : exterior.length=0
    · simp [empty,zero]
    · rw [budget,ite_eq_left (by omega : exterior.length-1≤2*m-1),triangle]
      rw [show exterior.length-1+1=exterior.length by omega]
  · rw [ite_eq_right small,chooseTwo_eq,chooseTwo_eq]
    have first : 2*m-1+1=2*m := by omega
    have rest : exterior.length-1-(2*m-1)+1=exterior.length-2*m+1 := by omega
    simpa only [budget,ite_eq_right (by omega : ¬exterior.length-1≤2*m-1),triangle,first,rest] using result

#print axioms full_budget_add
#print axioms exact_actual_exterior

end Erdos556External.Odd62ExteriorBound
