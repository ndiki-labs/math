module
import Mathlib.Data.Finset.Basic
import all Odd35FiveLineCharge

namespace Erdos556External.Odd35StockSets
set_option autoImplicit false

def enumerate {α : Type} (n : Nat) : List α → List (List α)
  | [] => if n=0 then [[]] else []
  | e::rest => if n=0 then [[]] else
    enumerate n rest ++ (enumerate (n-1) rest).map (e::·)

theorem covers {α : Type} [DecidableEq α] (n : Nat) (edges : List α) (M : Finset α)
    (exactSize : M.card=n) (available : ∀ e∈M,e∈edges) :
    ∃ row∈enumerate n edges,row.toFinset=M := by
  induction edges generalizing n M with
  | nil =>
    have empty : M=∅ := Finset.eq_empty_iff_forall_notMem.mpr (fun e h=>by simpa using available e h)
    subst M
    have zero : n=0 := exactSize.symm
    subst n
    exact ⟨[],by simp [enumerate],rfl⟩
  | cons e rest ih =>
    cases n with
    | zero => exact ⟨[],by simp [enumerate],(Finset.card_eq_zero.mp exactSize).symm⟩
    | succ n =>
      by_cases hit : e∈M
      · obtain ⟨row,member,exactRow⟩ := ih n (M.erase e)
          (by rw [Finset.card_erase_of_mem hit,exactSize];omega)
          (fun x h=>(List.mem_cons.mp (available x (Finset.mem_of_mem_erase h))).resolve_left
            (Finset.mem_erase.mp h).1)
        refine ⟨e::row,?_,?_⟩
        · rw [enumerate,if_neg (Nat.succ_ne_zero _)]
          exact List.mem_append_right _ (List.mem_map.mpr ⟨row,by simpa using member,rfl⟩)
        rw [List.toFinset_cons,exactRow,Finset.insert_erase hit]
      obtain ⟨row,member,exactRow⟩ := ih (n+1) M exactSize
        (fun x h=>(List.mem_cons.mp (available x h)).resolve_left (fun same=>hit (same ▸ h)))
      refine ⟨row,?_,exactRow⟩
      rw [enumerate,if_neg (Nat.succ_ne_zero _)]
      exact List.mem_append_left _ member

end Erdos556External.Odd35StockSets
