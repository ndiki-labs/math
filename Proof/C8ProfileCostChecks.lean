module
import all C8ExteriorPathBudget

/-! Christian Hissibini, private. Reflect a minimum of exterior costs
by checking the least expensive tests before computing deeper costs. -/
namespace Erdos556External.C8ProfileCostChecks
set_option autoImplicit false

def test (fixed limit base : Nat) (xs : List Nat) : Bool :=
  (base::xs).any (fun v=>decide (fixed+v<limit))

private theorem base_cap (xs : List Nat) (base : Nat) : xs.foldr min base≤base := by
  induction xs with
  | nil => exact le_rfl
  | cons _ _ ih => exact (min_le_right _ _).trans ih

private theorem member_cap (xs : List Nat) (base value : Nat) (mem : value∈xs) :
    xs.foldr min base≤value := by
  induction xs with
  | nil => simp at mem
  | cons a rest ih =>
    rcases List.mem_cons.mp mem with rfl|later
    · exact min_le_left _ _
    exact (min_le_right _ _).trans (ih later)

theorem sound (fixed limit base : Nat) (xs : List Nat) (ok : test fixed limit base xs=true) :
    fixed+xs.foldr min base<limit := by
  obtain ⟨v,mem,strict⟩ := List.any_eq_true.mp ok
  have descending : xs.foldr min base≤v := by
    rcases List.mem_cons.mp mem with rfl|found
    · exact base_cap xs _
    exact member_cap xs base v found
  exact (Nat.add_le_add_left descending fixed).trans_lt (of_decide_eq_true strict)

theorem all_lower (xs : List Nat) (base bound : Nat)
    (baseOK : bound≤base) (rowOK : ∀ value∈xs,bound≤value) :
    bound≤xs.foldr min base := by
  induction xs with
  | nil => exact baseOK
  | cons value rest ih =>
    exact le_min (rowOK value (by simp))
      (ih (fun v mem=>rowOK v (List.mem_cons_of_mem _ mem)))

#print axioms sound
end Erdos556External.C8ProfileCostChecks
