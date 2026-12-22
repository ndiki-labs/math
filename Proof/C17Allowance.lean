module
import all Erdos556External.ExteriorBlockReduction
import Mathlib.Data.Nat.Choose.Basic
namespace Erdos556External.C17Blocks

open RamseyC9 ExteriorBlockReduction
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 16384

def oddCap (s : Nat) : Nat :=
  if s≤16 then Nat.choose s 2 else max (s*s/4)
    (max (Nat.choose 8 2+8*(s-8)) (Nat.choose 15 2+2*(s-16+1)))

def table47 : Array Nat := #[0, 1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 121, 123, 126, 130, 135, 141, 148, 156, 165, 175, 186, 198, 211, 225, 240, 256, 272, 289, 306, 324, 342, 361, 380, 400, 420, 441, 462, 484, 506, 529, 552, 553, 555, 558, 562, 567, 573, 580, 588, 597, 607, 618, 630, 643, 657, 672, 673, 675, 678]
def table65 : Array Nat := #[0, 1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 121, 123, 126, 130, 135, 141, 148, 156, 165, 175, 186, 198, 211, 225, 240, 256, 272, 289, 306, 324, 342, 361, 380, 400, 420, 441, 462, 484, 506, 529, 552, 576, 600, 625, 650, 676, 702, 729, 756, 784, 812, 841, 870, 900, 930, 961, 992, 1024, 1056]

def allowance (M t : Nat) : Nat :=
  (if M=47 then table47 else table65)[t]?.getD 0

private theorem step47 : ∀ t i : Fin 65,1 ≤ i.val → i.val≤t.val → i.val+1≤47 →
    oddCap (i.val+1)+allowance 47 (t.val-i.val)≤allowance 47 t.val := by decide +kernel

private theorem step65 : ∀ t i : Fin 65,1 ≤ i.val → i.val≤t.val → i.val+1≤65 →
    oddCap (i.val+1)+allowance 65 (t.val-i.val)≤allowance 65 t.val := by decide +kernel

theorem monotone47 : ∀ a b : Fin 65,a.val≤b.val → allowance 47 a.val≤allowance 47 b.val := by
  decide +kernel

theorem monotone65 : ∀ a b : Fin 65,a.val≤b.val → allowance 65 a.val≤allowance 65 b.val := by
  decide +kernel

theorem packing {α : Type} (M : Nat) (chosen : M=47 ∨ M=65)
    (L : List α) (cost value : α→Nat)
    (fits : (L.map cost).sum≤64)
    (levels : ∀ x∈L,1≤cost x ∧ cost x+1≤M ∧ value x≤oddCap (cost x+1)) :
    (L.map value).sum≤allowance M (L.map cost).sum := by
  induction L with
  | nil => exact Nat.zero_le _
  | cons a rest ih =>
    have ⟨nonzero,width,direct⟩ := levels a (by simp)
    have used : cost a+(rest.map cost).sum≤64 := by simpa using fits
    have other := ih (by omega) (fun x hx=>levels x (List.mem_cons_of_mem a hx))
    let t : Fin 65 := ⟨cost a+(rest.map cost).sum,by omega⟩
    let i : Fin 65 := ⟨cost a,by omega⟩
    have step : oddCap (cost a+1)+allowance M (rest.map cost).sum≤
        allowance M (cost a+(rest.map cost).sum) := by
      have check : oddCap (i.val+1)+allowance M (t.val-i.val)≤allowance M t.val := by
        rcases chosen with rfl | rfl
        · exact step47 t i nonzero (by dsimp [t,i];omega) width
        exact step65 t i nonzero (by dsimp [t,i];omega) width
      have difference : t.val-i.val=(rest.map cost).sum := by dsimp [t,i];omega
      rwa [difference] at check
    exact Nat.le_trans (Nat.add_le_add direct other) step

theorem full47 : allowance 47 64=678 := by decide +kernel

def cost (s : Nat) : Nat :=
  if 65-s≤15 then Nat.choose (65-s+1) 2 else 120+Nat.choose (65-s-15+1) 2

theorem targets : ∀ b : Fin 66,48≤b.val → allowance 65 (65-b.val)=cost b.val := by decide +kernel

#print axioms packing
#print axioms targets
end Erdos556External.C17Blocks
