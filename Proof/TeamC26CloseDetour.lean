module
import all TeamC26CloseKernel
import all OddThreeDetour14
import all OddFourDetour14
import all Odd36FiveDetour
import all Odd36SixDetour
import all C26ThreeDetour
import all C26FourDetour
import all C26WeakDetour
import all C26Q5CertificatesChoose
import all C26Q6CertificatesChoose

namespace Erdos556External.TeamC26CloseDetour
open SimpleGraph Erdos556.OddWindows PathExtension TwoPathExtension
set_option autoImplicit false
set_option maxRecDepth 32768
set_option maxHeartbeats 0

private def allowance (s : Nat) : Nat := 4*C26ProfileTables.degree s-s-3

private theorem budget (s : Fin 102) (lower : 52≤s.val) :
    let d := C26ProfileTables.degree s.val
    let m := allowance s.val
    s.val+4≤4*d ∧ 19≤d ∧
      (m<14 → 19≤d-1 ∧ 23≤(d-1)+m ∧ 42≤2*(d-1)+m ∧
        18≤C26ProfileTables.links s.val-1+m) := by
  revert lower s
  decide +kernel

theorem shorten : TeamC26CloseKernel.Shortener := by
  intro V _ p q G order lower minimum size _ _ long roof qLong P Q apart i j gap _ _ _ absent _
  have ⟨density,stock,_⟩ := budget order lower
  obtain ⟨r,lo,hi,R,first,last,fresh⟩ :=
    C32ShortenEight.shorten_eight G minimum (by omega) (by omega) long (by omega)
      P Q qLong apart absent
  exact ⟨r,lo,by omega,R,first,last,fresh⟩

theorem shortDetours : TeamC26CloseKernel.ShortDetours := by
  intro V _ p r G order lower minimum size network plan pLong roof rLong rSmall P R apart i j gap near enter leave
  let d := C26ProfileTables.degree order.val
  let m := allowance order.val
  obtain ⟨density,degreeFloor,narrow⟩ := budget order lower
  change order.val+4≤4*d at density
  change 19≤d at degreeFloor
  have margin : Fintype.card V+m≤4*(d-1) := by dsimp [m,allowance,d];dsimp [d] at density;omega
  have one : 1≤m := by dsimp [m,allowance,d];dsimp [d] at density;omega
  have casesR : r=3 ∨ r=4 ∨ r=5 ∨ r=6 := by omega
  by_cases rich : 14≤m
  · have dense : Fintype.card V+14≤4*(d-1) := by omega
    rcases casesR with rfl|rfl|rfl|rfl
    · exact OddThreeDetour14.extend G minimum dense P R apart
    · exact OddFourDetour14.extend G minimum dense (by omega) P R apart
    · exact Odd36FiveDetour.extend G minimum dense (by omega) (by omega) P R apart
    exact Odd36SixDetour.extend G minimum dense (by omega) (by omega) P R apart
  change m<14 → 19≤d-1 ∧ 23≤(d-1)+m ∧ 42≤2*(d-1)+m ∧
    18≤C26ProfileTables.links order.val-1+m at narrow
  obtain ⟨stock,credit,heavy,reach⟩ := narrow (by omega)
  rcases casesR with rfl|rfl|rfl|rfl
  · apply C26ThreeDetour.extend G minimum margin one credit reach pLong roof network P R apart i j gap _ enter leave
    intro tight
    have arithmetic : 4*d≤order.val+5 := by
      dsimp [m,allowance,d] at tight
      dsimp [d]
      omega
    have width := plan.tight arithmetic
    omega
  · exact C26FourDetour.extend G minimum margin one stock credit pLong roof P R apart
  · exact C26WeakDetour.extend G (by decide) (by decide) C26Q5Certificates.choose
      minimum margin stock credit heavy pLong roof P R apart
  exact C26WeakDetour.extend G (by decide) (by decide) C26Q6Certificates.choose
    minimum margin stock credit heavy pLong roof P R apart

theorem close : TeamC26Bicycle.Closer :=
  TeamC26CloseKernel.close shorten shortDetours

#print axioms close
end Erdos556External.TeamC26CloseDetour
