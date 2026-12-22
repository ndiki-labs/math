module
import all C32WeakDetourData

namespace Erdos556External.C32Q6Certificates
open C32WeakDetourData
set_option autoImplicit false

private def profiles : List (Finset (Core 6)) :=
  [ {0,2}, {0,3}, {1,3}, {0,4}, {1,4}, {2,4}, {0,2,4}, {0,5}, {1,5}, {2,5}, {0,2,5}, {3,5}, {0,3,5}, {1,3,5}, {0,6}, {1,6}, {2,6}, {0,2,6}, {3,6}, {0,3,6}, {1,3,6}, {4,6}, {0,4,6}, {1,4,6}, {2,4,6}, {0,2,4,6} ]

def profile (i : Fin 26) : Finset (Core 6) := (profiles[i.val]?).getD ∅

theorem profile_cover (B : Finset (Core 6)) (h : ValidProfile B) :
    ∃ i : Fin 26,profile i=B := by
  obtain ⟨s,listed,equal⟩ := Odd35StockSets.covers B.card (List.finRange 7) B rfl
    (fun i _=>List.mem_finRange i)
  have small : B.card≤4 := by have := h.2.1;omega
  have audit : ∀ a : Fin 5, ∀ s∈Odd35StockSets.enumerate a.val (List.finRange 7),
      ValidProfile s.toFinset → ∃ i : Fin 26,profile i=s.toFinset := by decide +kernel
  obtain ⟨i,eq⟩ := audit ⟨B.card,by omega⟩ s listed (by simpa only [equal] using h)
  exact ⟨i,eq.trans equal⟩

end Erdos556External.C32Q6Certificates
