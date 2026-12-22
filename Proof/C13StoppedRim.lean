module
import all Erdos556External.KopylovEven

/-! Christian Hissibini, private. The dense stability blocks have a true
longest rim of exactly twelve vertices. This also applies at order fifteen. -/
namespace Erdos556External.C13StoppedRim

open RamseyC9
set_option autoImplicit false

theorem exists_twelve {n : Nat} (G : Graph n) (lower : 15≤n)
    (connected : G.IsTwoConnected) (ceiling : ¬G.HasCycleAtLeast 13)
    (dense : 5*n-12<G.edgeCount) :
    ∃ rim : Fin 12 → Fin n, Function.Injective rim ∧ ∀ i,G.Adj (rim i) (rim (cycleStep i 1)) := by
  classical
  have lowerCycle : G.HasCycleAtLeast 12 := by
    by_contra missing
    have limit := KopylovEven.kopylov_even (m:=6) G (by decide) (by omega) connected missing
    norm_num [Nat.choose] at limit
    omega
  obtain ⟨length,lo,rim,injective,edges⟩ := lowerCycle
  have exactLength : length=12 := by
    by_contra other
    exact ceiling ⟨length,by omega,rim,injective,edges⟩
  subst length
  exact ⟨rim,injective,edges⟩

#check exists_twelve
#print axioms exists_twelve
end Erdos556External.C13StoppedRim
