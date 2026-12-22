module
import all TeamC12Shorten
import all C12Q3ThreeBook

namespace Erdos556External.TeamC12CloseDetour
open SimpleGraph Erdos556.OddWindows PathExtension TwoPathExtension
set_option autoImplicit false
set_option maxRecDepth 32768
set_option maxHeartbeats 0

theorem shortDetours : TeamC12CloseKernel.ShortDetours := by
  intro V _ p r G order lower minimum size network pLong roof rLong rSmall P R apart noGrowth i j gap enter leave
  obtain ⟨density,stock,links,short⟩ := budget order lower
  have margin : Fintype.card V+1≤4*(C12ProfileTables.degree order.val-1) := by omega
  have ord : Fintype.card V≤3*(C12ProfileTables.degree order.val-1)+9 := by rw [size];exact short
  have eq : r=3 := by omega
  subst r
  refine Or.inr (C12Q3ThreeDetour.extend G minimum margin stock pLong roof
    (fun D small => network D (small.trans_le links)) P R apart noGrowth i j gap enter leave ?_)
  intro full T clean start finish
  subst p
  have first : G.Adj (P.vertex i) (T.vertex 0) := by rw [start];exact enter
  have last : G.Adj (T.vertex 6) (P.vertex j) := by rw [finish];exact leave
  exact (C12Six.impossible G minimum P T clean noGrowth i j gap first last stock ord margin).elim

theorem close : TeamC12Bicycle.Closer :=
  TeamC12CloseKernel.close shorten shortDetours

#print axioms shortDetours
#print axioms close
end Erdos556External.TeamC12CloseDetour
