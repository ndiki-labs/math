module
import all TeamC16Framework
import all C16Shorten
import all C16ThreeBook
import all C16FourLogicBook
import all C16WeakDetour
import all C16Q6CertificatesBook
import all C16FanRecruit
import all C16FanRecruitSix

namespace Erdos556External.TeamC16CloseDetour
open SimpleGraph Erdos556.OddWindows PathExtension TwoPathExtension
set_option autoImplicit false
set_option maxRecDepth 32768
set_option maxHeartbeats 0

private def allowance (s : Nat) : Nat := 4*C16ProfileTables.degree s-s-3

private theorem budget (s : Fin 62) (lower : 32≤s.val) :
    let d := C16ProfileTables.degree s.val
    let m := allowance s.val
    s.val+4≤4*d ∧ 11≤d-1 ∧ 15≤(d-1)+m ∧ 27≤2*(d-1)+m ∧
      11≤C16ProfileTables.links s.val-1+m ∧
      (s.val<46 → s.val-1<3*(d-1)+9 ∧ 12≤C16ProfileTables.links s.val-1+m) ∧
      (46≤s.val → 12≤d-1) ∧ 8≤C16ProfileTables.links s.val-1 ∧
      (s.val<46 → 16≤(d-1)+m) := by
  revert lower s
  decide +kernel

theorem shorten : TeamC16CloseKernel.Shortener := by
  intro V _ p q G order lower minimum size _ long roof qLong P Q apart i j gap enter leave _ noGrowth _
  obtain ⟨density,stock,_,_,_,small,_⟩ := budget order lower
  obtain ⟨r,lo,hi,R,first,last,fresh⟩ :=
    C16Shorten.shorten G minimum (by omega) stock long roof P Q qLong apart noGrowth i j
      (by omega) (fun h e=>by rw [size]; exact (small (by omega)).1) enter leave
  exact ⟨r,lo,by omega,R,first,last,fresh⟩

theorem shortDetours : TeamC16CloseKernel.ShortDetours := by
  intro V _ p r G order lower minimum size network pLong roof rLong rSmall special P R apart noGrowth i j gap enter leave
  let d := C16ProfileTables.degree order.val
  let m := allowance order.val
  obtain ⟨density,stock,credit,heavy,reach,small,wide,linksFloor,early⟩ := budget order lower
  change order.val+4≤4*d at density
  have margin : Fintype.card V+m≤4*(d-1) := by dsimp [m,allowance,d];dsimp [d] at density;omega
  have one : 1≤m := by dsimp [m,allowance,d];dsimp [d] at density;omega
  have large : 31≤Fintype.card V := by omega
  have spread : i.val+7=j.val ∨ (p=13 ∧ i.val+8=j.val) := by omega
  have narrow : p=13 → i.val+7=j.val → 12≤C16ProfileTables.links order.val-1+m :=
    fun h e=>(small (by omega)).2
  have casesR : r=3 ∨ r=4 ∨ r=5 ∨ r=6 := by omega
  rcases casesR with rfl|rfl|rfl|rfl
  · exact Or.inr (C16ThreeDetour.extend G minimum margin one stock credit reach pLong roof network
      P R apart noGrowth i j spread narrow enter leave)
  · exact Or.inr (C16FourDetour.extend G minimum margin one stock credit heavy linksFloor pLong roof network
      P R apart noGrowth i j spread (fun h e=>early (by omega)) enter leave)
  · exact C16WeakDetour.extend G (by decide) (by decide) C16Q5Certificates.choose
      minimum margin stock credit heavy large pLong roof P R apart
      (fun a b=>C16FanRecruit.recruit G minimum margin stock credit heavy pLong roof P R apart a b noGrowth)
  have ⟨eq,high⟩ := special rfl
  exact C16WeakDetour.extend G (by decide) (by decide) C16Q6Certificates.choose
    minimum margin stock credit heavy large pLong roof P R apart
    (fun a b=>C16FanRecruitSix.recruit G minimum margin (wide high) credit heavy (by omega) roof P R apart a b noGrowth)

theorem close : TeamC16Bicycle.Closer :=
  TeamC16CloseKernel.close shorten shortDetours

#print axioms close
end Erdos556External.TeamC16CloseDetour
