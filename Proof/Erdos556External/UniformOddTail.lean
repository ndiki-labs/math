module
import all Erdos556External.ActualInitialPaths
import all Erdos556StableCap

/-! Private final selected uniform-tail consumer, Christian Hissibini.
r85 Appendix A, odd n>=2999. All initial graph data are recruited from the
colouring; no external mathematical result is supplied as a premise.
This does not assert the even, coupled-order or remaining finite branches. -/
namespace Erdos556External.UniformOddTail
open Erdos556
set_option autoImplicit false

theorem palette (blue:Fin 3):∃red green:Fin 3,red≠green ∧ red≠blue ∧ green≠blue := by
  fin_cases blue
  · exact ⟨1,2,by decide,by decide,by decide⟩
  · exact ⟨0,2,by decide,by decide,by decide⟩
  · exact ⟨0,1,by decide,by decide,by decide⟩

theorem ramsey_m {m:Nat} (tail:1499 ≤ m):RamseyProperty (2*m+1) (8*m+1) := by
  classical
  intro colour symmetric
  by_contra cycleFree
  obtain ⟨blue,density,initial,paths,distinct,apart,independent,lower⟩:=
    ActualInitialPaths.recruit tail colour symmetric cycleFree
  obtain ⟨red,green,rg,rb,gb⟩:=palette blue
  exact cycleFree (ActualTailWithoutStableCap.uniform_tail_bound_under_initial_paths tail
    initial colour symmetric red green blue rg rb gb paths distinct apart independent lower density)

/-- The exact Appendix A formulation for the entire uniform odd tail. -/
theorem annexA_uniform (n:Nat) (tail:2999 ≤ n) (odd:n%2=1):AnnexA n (4*n-3) := by
  let m:=n/2
  have same:n=2*m+1:=by dsimp only [m];omega
  have large:1499 ≤ m:=by dsimp only [m];omega
  have order:4*n-3=8*m+1:=by omega
  have conclusion:AnnexA (2*m+1) (8*m+1):=
    (annexA_iff_ramseyProperty (by omega : 2 ≤ 2*m+1)).mpr (ramsey_m large)
  simpa only [←same,←order] using conclusion

#check ramsey_m
#print axioms ramsey_m
#check annexA_uniform
#print axioms annexA_uniform
end Erdos556External.UniformOddTail
