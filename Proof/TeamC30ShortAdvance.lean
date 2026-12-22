module
import all TeamC30CyclicNumbers
import all C32ShortConnectivity
import all C32ExtendedShortConnectivity
import all C30ShortMargin

namespace Erdos556External.TeamC30ShortAdvance

open SimpleGraph Erdos556.OddWindows PathExtension TwoPathExtension
open EvenAdaptiveDetourNumbers (pathStart)
open TeamC30CyclicNumbers (OrderPlan ShortPlan shortFan)
set_option autoImplicit false
universe u

theorem extend {V : Type u} [Fintype V] {s d links p : Nat} (G : SimpleGraph V)
    (plan : OrderPlan s d links) (size : Fintype.card V=s-1)
    (minimum : ∀ v,d-1 ≤ degree G.Adj v)
    (connected : ∀ D : Set V,D.ncard < links-1 → (G.induce Dᶜ).Connected)
    (P : Path G.Adj (p+1)) (lower : pathStart s d ≤ p) (long : 3 ≤ p) (short : p≤15) :
    C36PathGrowth.ExtendsShort P := by
  have order := plan.order
  have density := plan.density
  have degreeFloor := plan.degree
  let m := 4*d-s-3
  have positive : 1≤m := by dsimp [m];omega
  have dense : Fintype.card V+m≤4*(d-1) := by dsimp [m];omega
  have payments := plan.short p lower long short
  unfold ShortPlan at payments
  rcases payments with ⟨early,stock,few⟩|⟨_,space,amount,method⟩
  · exact C32ShortConnectivity.extend_of_cut G minimum stock positive dense few connected P long early
  have counted : Fintype.card V-(p+1)<(shortFan s d p+1)*(d-1-(p+2)/2) := by rw [size];exact amount
  rcases method with ⟨few,room⟩|old|new
  · exact C32ExtendedShortConnectivity.extend_of_cut G minimum space counted room dense few connected P long
  · exact C32ExtendedShortConnectivity.extend_of_budget G minimum space counted dense old connected P long
  exact C30ShortMargin.extend G minimum space counted dense new P long

#print axioms extend
end Erdos556External.TeamC30ShortAdvance
