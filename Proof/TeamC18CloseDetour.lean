module
import all TeamC18Framework
import all C18ShortenBook
import all C18ThreeBook
import all C18FourLogicBook
import all C18WeakDetour
import all C18Q5CertificatesBook
import all C18Q6CertificatesBook

namespace Erdos556External.TeamC18CloseDetour
open SimpleGraph Erdos556.OddWindows PathExtension TwoPathExtension
set_option autoImplicit false
set_option maxRecDepth 32768
set_option maxHeartbeats 0

private def allowance (s : Nat) : Nat := 4*C18ProfileTables.degree s-s-3

private theorem budget (s : Fin 70) (lower : 36≤s.val) :
    let d := C18ProfileTables.degree s.val
    let m := allowance s.val
    s.val+4≤4*d ∧ 12≤d-1 ∧ 17≤(d-1)+m ∧ 31≤2*(d-1)+m ∧
      13≤C18ProfileTables.links s.val-1+m := by
  revert lower s
  decide +kernel

theorem shorten : TeamC18CloseKernel.Shortener := by
  intro V _ p q G order lower minimum size _ _ long roof qLong P Q apart i j gap _ _ _ absent _
  have ⟨density,stock,_⟩ := budget order lower
  obtain ⟨r,lo,hi,R,first,last,fresh⟩ :=
    C18ShortenEight.shorten_eight G minimum (by omega) stock long roof P Q qLong apart absent
  exact ⟨r,lo,by omega,R,first,last,fresh⟩

theorem shortDetours : TeamC18CloseKernel.ShortDetours := by
  intro V _ p r G order lower minimum size network plan pLong roof rLong rSmall P R apart _noGrowth i j gap near enter leave
  let d := C18ProfileTables.degree order.val
  let m := allowance order.val
  obtain ⟨density,stock,credit,heavy,reach⟩ := budget order lower
  change order.val+4≤4*d at density
  have margin : Fintype.card V+m≤4*(d-1) := by dsimp [m,allowance,d];dsimp [d] at density;omega
  have one : 1≤m := by dsimp [m,allowance,d];dsimp [d] at density;omega
  have large : 32≤Fintype.card V := by omega
  have casesR : r=3 ∨ r=4 ∨ r=5 ∨ r=6 := by omega
  rcases casesR with rfl|rfl|rfl|rfl
  · exact C18ThreeDetour.extend_without_anchors G minimum margin one stock credit reach pLong roof network P R apart
  · have width := plan.tight
    exact C18FourDetour.extend G minimum margin one stock credit pLong roof P R apart i j (by omega) enter leave
  · exact C18WeakDetour.extend G (by decide) (by decide) C18Q5Certificates.choose
      minimum margin stock credit heavy large pLong roof P R apart
  exact C18WeakDetour.extend G (by decide) (by decide) C18Q6Certificates.choose
    minimum margin stock credit heavy large pLong roof P R apart

theorem close : TeamC18Bicycle.Closer :=
  TeamC18CloseKernel.close shorten shortDetours

#print axioms close
end Erdos556External.TeamC18CloseDetour
