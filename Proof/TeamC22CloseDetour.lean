module
import all TeamC22CloseKernel
import all C22ShortenEight
import all C22ThreeDetour
import all C22FourDetour
import all C22BalancedDetour
import all C22Q5CertificatesChoose
import all C22Q6CertificatesChoose

namespace Erdos556External.TeamC22CloseDetour
open SimpleGraph Erdos556.OddWindows PathExtension TwoPathExtension
set_option autoImplicit false
set_option maxRecDepth 32768
set_option maxHeartbeats 0

private def allowance (s : Nat) : Nat := 4*C22ProfileTables.degree s-s-3

private theorem budget (s : Fin 86) (lower : 44≤s.val) :
    let d := C22ProfileTables.degree s.val
    let m := allowance s.val
    s.val+4≤4*d ∧ 16≤d-1 ∧ 20≤(d-1)+m ∧ 38≤2*(d-1)+m ∧
      15≤C22ProfileTables.links s.val-1+m := by
  revert lower s
  decide +kernel

theorem shorten : TeamC22CloseKernel.Shortener := by
  intro V _ p q G order lower minimum size _ _ long roof qLong P Q apart i j gap _ _ _ absent _
  have ⟨density,stock,_⟩ := budget order lower
  obtain ⟨r,lo,hi,R,first,last,fresh⟩ :=
    C22ShortenEight.shorten_eight G minimum (by omega) stock long roof P Q qLong apart absent
  exact ⟨r,lo,by omega,R,first,last,fresh⟩

theorem shortDetours : TeamC22CloseKernel.ShortDetours := by
  intro V _ p r G order lower minimum size network plan pLong roof rLong rSmall P R apart i j gap near enter leave
  let d := C22ProfileTables.degree order.val
  let m := allowance order.val
  obtain ⟨density,stock,credit,heavy,reach⟩ := budget order lower
  change order.val+4≤4*d at density
  have margin : Fintype.card V+m≤4*(d-1) := by dsimp [m,allowance,d];dsimp [d] at density;omega
  have one : 1≤m := by dsimp [m,allowance,d];dsimp [d] at density;omega
  have large : 32≤Fintype.card V := by omega
  have casesR : r=3 ∨ r=4 ∨ r=5 ∨ r=6 := by omega
  rcases casesR with rfl|rfl|rfl|rfl
  · apply C22ThreeDetour.extend G minimum margin one stock credit reach pLong roof network P R apart i j gap _ enter leave
    intro tight
    have arithmetic : 4*d≤order.val+5 := by
      dsimp [m,allowance,d] at tight
      dsimp [d]
      omega
    have width := plan.tight arithmetic
    omega
  · exact C22FourDetour.extend G minimum margin one stock credit pLong roof P R apart
  · exact C22WeakDetour.extend G (by decide) (by decide) C22Q5Certificates.choose
      minimum margin stock credit heavy large pLong roof P R apart
  exact C22WeakDetour.extend G (by decide) (by decide) C22Q6Certificates.choose
    minimum margin stock credit heavy large pLong roof P R apart

theorem close : TeamC22Bicycle.Closer :=
  TeamC22CloseKernel.close shorten shortDetours

#print axioms close
end Erdos556External.TeamC22CloseDetour
