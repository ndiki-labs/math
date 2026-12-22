module
import all Erdos556External.ExteriorBlockReduction
import Mathlib.Data.Nat.Choose.Basic
namespace Erdos556External.C19Blocks

open RamseyC9 ExteriorBlockReduction
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 16384

def oddCap (s : Nat) : Nat :=
  if s≤18 then Nat.choose s 2 else max (s*s/4)
    (max (Nat.choose 9 2+9*(s-9)) (Nat.choose 17 2+2*(s-18+1)))

def table53 : Array Nat := #[0, 1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 154, 156, 159, 163, 168, 174, 181, 189, 198, 208, 219, 231, 244, 258, 273, 289, 306, 324, 342, 361, 380, 400, 420, 441, 462, 484, 506, 529, 552, 576, 600, 625, 650, 676, 702, 703, 705, 708, 712, 717, 723, 730, 738, 747, 757, 768, 780, 793, 807, 822, 838, 855, 856, 858, 861]
def table73 : Array Nat := #[0, 1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 154, 156, 159, 163, 168, 174, 181, 189, 198, 208, 219, 231, 244, 258, 273, 289, 306, 324, 342, 361, 380, 400, 420, 441, 462, 484, 506, 529, 552, 576, 600, 625, 650, 676, 702, 729, 756, 784, 812, 841, 870, 900, 930, 961, 992, 1024, 1056, 1089, 1122, 1156, 1190, 1225, 1260, 1296, 1332]

def allowance (M t : Nat) : Nat :=
  (if M=53 then table53 else table73)[t]?.getD 0

private theorem step53 : ∀ t i : Fin 73,1 ≤ i.val → i.val≤t.val → i.val+1≤53 →
    oddCap (i.val+1)+allowance 53 (t.val-i.val)≤allowance 53 t.val := by decide +kernel

private theorem step73 : ∀ t i : Fin 73,1 ≤ i.val → i.val≤t.val → i.val+1≤73 →
    oddCap (i.val+1)+allowance 73 (t.val-i.val)≤allowance 73 t.val := by decide +kernel

theorem monotone53 : ∀ a b : Fin 73,a.val≤b.val → allowance 53 a.val≤allowance 53 b.val := by
  decide +kernel

theorem monotone73 : ∀ a b : Fin 73,a.val≤b.val → allowance 73 a.val≤allowance 73 b.val := by
  decide +kernel

theorem packing {α : Type} (M : Nat) (chosen : M=53 ∨ M=73)
    (L : List α) (cost value : α→Nat)
    (fits : (L.map cost).sum≤72)
    (levels : ∀ x∈L,1≤cost x ∧ cost x+1≤M ∧ value x≤oddCap (cost x+1)) :
    (L.map value).sum≤allowance M (L.map cost).sum := by
  induction L with
  | nil => exact Nat.zero_le _
  | cons a rest ih =>
    have ⟨nonzero,width,direct⟩ := levels a (by simp)
    have used : cost a+(rest.map cost).sum≤72 := by simpa using fits
    have other := ih (by omega) (fun x hx=>levels x (List.mem_cons_of_mem a hx))
    let t : Fin 73 := ⟨cost a+(rest.map cost).sum,by omega⟩
    let i : Fin 73 := ⟨cost a,by omega⟩
    have step : oddCap (cost a+1)+allowance M (rest.map cost).sum≤
        allowance M (cost a+(rest.map cost).sum) := by
      have check : oddCap (i.val+1)+allowance M (t.val-i.val)≤allowance M t.val := by
        rcases chosen with rfl | rfl
        · exact step53 t i nonzero (by dsimp [t,i];omega) width
        exact step73 t i nonzero (by dsimp [t,i];omega) width
      have difference : t.val-i.val=(rest.map cost).sum := by dsimp [t,i];omega
      rwa [difference] at check
    exact Nat.le_trans (Nat.add_le_add direct other) step

theorem full53 : allowance 53 72=861 := by decide +kernel

def cost (s : Nat) : Nat :=
  if 73-s≤17 then Nat.choose (73-s+1) 2 else 153+Nat.choose (73-s-17+1) 2

theorem targets : ∀ b : Fin 74,54≤b.val → allowance 73 (73-b.val)=cost b.val := by decide +kernel

#print axioms packing
#print axioms targets
end Erdos556External.C19Blocks
