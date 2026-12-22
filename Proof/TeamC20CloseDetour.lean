module
import all TeamC20CloseKernel
import all C20ShortenEight
import all C20ThreeDetour
import all C20FourDetour
import all C20WeakDetour
import all C20Q5CertificatesBook
import all C20Q6CertificatesBook

namespace Erdos556External.TeamC20CloseDetour
open SimpleGraph Erdos556.OddWindows PathExtension TwoPathExtension
set_option autoImplicit false
set_option maxRecDepth 32768
set_option maxHeartbeats 0

private def allowance (s : Nat) : Nat := 4*C20ProfileTables.degree s-s-3

private theorem budget (s : Fin 78) (lower : 40≤s.val) :
    let d := C20ProfileTables.degree s.val
    let m := allowance s.val
    s.val+4≤4*d ∧ 14≤d-1 ∧ 20≤(d-1)+m ∧ 34≤2*(d-1)+m ∧
      15≤C20ProfileTables.links s.val-1+m := by
  revert lower s
  decide +kernel

theorem shorten : TeamC20CloseKernel.Shortener := by
  intro V _ p q G order lower minimum size _ _ long roof qLong P Q apart i j gap _ _ _ absent _
  have ⟨density,stock,_⟩ := budget order lower
  obtain ⟨r,lo,hi,R,first,last,fresh⟩ :=
    C20ShortenEight.shorten_eight G minimum (by omega) stock long roof P Q qLong apart absent
  exact ⟨r,lo,by omega,R,first,last,fresh⟩

theorem shortDetours : TeamC20CloseKernel.ShortDetours := by
  intro V _ p r G order lower minimum size network plan pLong roof rLong rSmall P R apart _ _ _ _ _ _
  let d := C20ProfileTables.degree order.val
  let m := allowance order.val
  obtain ⟨density,stock,credit,heavy,reach⟩ := budget order lower
  change order.val+4≤4*d at density
  have margin : Fintype.card V+m≤4*(d-1) := by dsimp [m,allowance,d];dsimp [d] at density;omega
  have one : 1≤m := by dsimp [m,allowance,d];dsimp [d] at density;omega
  have large : 32≤Fintype.card V := by omega
  have casesR : r=3 ∨ r=4 ∨ r=5 ∨ r=6 := by omega
  rcases casesR with rfl|rfl|rfl|rfl
  · exact C20ThreeDetour.extend_without_anchors G minimum margin one stock credit reach pLong roof network P R apart
  · exact C20FourDetour.extend G minimum margin one stock credit pLong roof P R apart
  · exact C20WeakDetour.extend G (by decide) (by decide) C20Q5Certificates.choose
      minimum margin stock credit heavy large pLong roof P R apart
  exact C20WeakDetour.extend G (by decide) (by decide) C20Q6Certificates.choose
    minimum margin stock credit heavy large pLong roof P R apart

theorem close : TeamC20Bicycle.Closer :=
  TeamC20CloseKernel.close shorten shortDetours

#print axioms close
end Erdos556External.TeamC20CloseDetour
