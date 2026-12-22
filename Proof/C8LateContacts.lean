module
import all C8Order27Contacts
import all C8FastRimProfiles

/-! Christian Hissibini, private. Bound the contacts on the two latest
rims by rejecting the complete normalized contact profile. -/
namespace Erdos556External.C8LateContacts
open RamseyC9 ExteriorBlockReduction
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 4096

private theorem at27 : C8FastRimProfiles.normalized 27 12=[] := by decide +kernel
private theorem at28 : C8FastRimProfiles.normalized 28 13=[] := by decide +kernel

def outlet (m : Nat) : Nat := if m=27 then 11 else if m=28 then 12 else C8Order27Contacts.outlet m

theorem bound {n m : Nat} (G : Graph n) (f : Fin m → Fin n) (lo : 12≤m)
    (once : Function.Injective f) (rim : ∀ i,G.Adj (f i) (f (cycleStep i 1)))
    (longest : ¬G.HasCycleAtLeast (m+1)) (avoid : ¬ContainsExact G 8)
    {x : Fin n} (away : ∀ i,x≠f i) : G.neighbourCountOn f x≤outlet m := by
  have blocked {k : Nat} (nonempty : 1≤k) (none : C8FastRimProfiles.normalized m k=[]) :
      ¬k≤G.neighbourCountOn f x := by
    intro many
    obtain ⟨g,_,_,_,_,row,member,_⟩ :=
      C8AnchorProfile.choose_profile G f (by omega) once rim longest avoid x away nonempty many
    have selected := C8FastRimProfiles.covers m k member
    rw [none] at selected
    exact List.not_mem_nil selected
  by_cases special : m=27
  · subst m
    change G.neighbourCountOn f x≤11
    have no := blocked (by decide) at27
    omega
  by_cases other : m=28
  · subst m
    change G.neighbourCountOn f x≤12
    have no := blocked (by decide) at28
    omega
  simpa [outlet,special,other] using C8Order27Contacts.bound G f lo once rim longest avoid away

#print axioms bound
end Erdos556External.C8LateContacts
