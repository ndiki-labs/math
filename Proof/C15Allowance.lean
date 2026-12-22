module
import all Erdos556External.ExteriorBlockReduction
import Mathlib.Data.Nat.Choose.Basic
namespace Erdos556External.C15Blocks

open RamseyC9 ExteriorBlockReduction
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 16384

def oddCap (s : Nat) : Nat :=
  if s≤14 then Nat.choose s 2 else max (s*s/4)
    (max (Nat.choose 7 2+7*(s-7)) (Nat.choose 13 2+2*(s-14+1)))

def table41 : Array Nat := #[0, 1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 92, 94, 97, 101, 106, 112, 119, 127, 136, 146, 157, 169, 182, 196, 210, 225, 240, 256, 272, 289, 306, 324, 342, 361, 380, 400, 420, 421, 423, 426, 430, 435, 441, 448, 456, 465, 475, 486, 498, 511, 512, 514, 517]
def table57 : Array Nat := #[0, 1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 92, 94, 97, 101, 106, 112, 119, 127, 136, 146, 157, 169, 182, 196, 210, 225, 240, 256, 272, 289, 306, 324, 342, 361, 380, 400, 420, 441, 462, 484, 506, 529, 552, 576, 600, 625, 650, 676, 702, 729, 756, 784, 812]

def allowance (M t : Nat) : Nat :=
  (if M=41 then table41 else table57)[t]?.getD 0

private theorem step41 : ∀ t i : Fin 57,1≤i.val → i.val≤t.val → i.val+1≤41 →
    oddCap (i.val+1)+allowance 41 (t.val-i.val)≤allowance 41 t.val := by decide +kernel

private theorem step57 : ∀ t i : Fin 57,1≤i.val → i.val≤t.val → i.val+1≤57 →
    oddCap (i.val+1)+allowance 57 (t.val-i.val)≤allowance 57 t.val := by decide +kernel

theorem monotone41 : ∀ a b : Fin 57,a.val≤b.val → allowance 41 a.val≤allowance 41 b.val := by
  decide +kernel

theorem monotone57 : ∀ a b : Fin 57,a.val≤b.val → allowance 57 a.val≤allowance 57 b.val := by
  decide +kernel

theorem packing {α : Type} (M : Nat) (chosen : M=41 ∨ M=57)
    (L : List α) (cost value : α→Nat)
    (fits : (L.map cost).sum≤56)
    (levels : ∀ x∈L,1≤cost x ∧ cost x+1≤M ∧ value x≤oddCap (cost x+1)) :
    (L.map value).sum≤allowance M (L.map cost).sum := by
  induction L with
  | nil => exact Nat.zero_le _
  | cons a rest ih =>
    have ⟨nonzero,width,direct⟩ := levels a (by simp)
    have used : cost a+(rest.map cost).sum≤56 := by simpa using fits
    have other := ih (by omega) (fun x hx=>levels x (List.mem_cons_of_mem a hx))
    let t : Fin 57 := ⟨cost a+(rest.map cost).sum,by omega⟩
    let i : Fin 57 := ⟨cost a,by omega⟩
    have step : oddCap (cost a+1)+allowance M (rest.map cost).sum≤
        allowance M (cost a+(rest.map cost).sum) := by
      have check : oddCap (i.val+1)+allowance M (t.val-i.val)≤allowance M t.val := by
        rcases chosen with rfl | rfl
        · exact step41 t i nonzero (by dsimp [t,i];omega) width
        exact step57 t i nonzero (by dsimp [t,i];omega) width
      have difference : t.val-i.val=(rest.map cost).sum := by dsimp [t,i];omega
      rwa [difference] at check
    exact Nat.le_trans (Nat.add_le_add direct other) step

theorem full41 : allowance 41 56=517 := by decide +kernel

def cost (s : Nat) : Nat :=
  if 57-s≤13 then Nat.choose (57-s+1) 2 else 91+Nat.choose (57-s-13+1) 2

theorem targets : ∀ b : Fin 58,42≤b.val → allowance 57 (57-b.val)=cost b.val := by decide +kernel

#print axioms packing
#print axioms targets
end Erdos556External.C15Blocks
