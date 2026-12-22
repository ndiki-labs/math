module
import all C13CliqueSevenBipartiteCore

/-! Christian Hissibini, private. The six-edge path obstruction
bounds the physical cut from the marked vertices to the other vertices. -/
namespace Erdos556External.C13CliqueSixCut

open RamseyC12 C13CliqueSevenBipartiteCore C13CliqueTenRowLedger
open C13PartitionEdgeLedger (directed symmetric)
open scoped BigOperators
set_option autoImplicit false

def cap (h l : Nat) : Nat := min (h*l) (2*(h+l)+(l-6))

theorem paid {n : Nat} (G : Graph n) (H L : Finset (Fin n)) (apart : Disjoint H L)
    (free : Free G H L) : directed G H L≤cap H.card L.card := by
  classical
  unfold cap
  apply le_min
  · rw [directed_rows]
    exact (Finset.sum_le_sum (s:=H)
      (fun x (_ : x∈H)=>Finset.card_le_card (Finset.filter_subset (fun y=>G.adj x y=true) L))).trans_eq (by simp)
  obtain ⟨D⟩ := C13CliqueSevenCorePeel.peel G 2 2 H L
  have bill := D.bill
  by_cases empty : D.left=∅
  · have zero : directed G D.left D.right=0 := by rw [empty];simp [directed]
    omega
  have leftBig : 3≤D.left.card := by
    obtain ⟨x,hx⟩ := Finset.nonempty_iff_ne_empty.mpr empty
    obtain ⟨Q⟩ := component G D.left D.right (apart.mono D.left_sub D.right_sub)
      (free_mono free D.left_sub D.right_sub) D.liveLeft D.liveRight x hx
    exact Q.left_size ▸ Finset.card_le_card Q.left_sub
  have rows (y : Fin n) (hy : y∈D.right) : (row G D.left y).card=3 := by
    have pos : 0<(row G D.left y).card := by have := D.liveRight y hy;omega
    obtain ⟨x,hx⟩ := Finset.card_pos.mp pos
    obtain ⟨newX,edge⟩ := Finset.mem_filter.mp hx
    obtain ⟨Q⟩ := component G D.left D.right (apart.mono D.left_sub D.right_sub)
      (free_mono free D.left_sub D.right_sub) D.liveLeft D.liveRight x newX
    have posY : y∈row G D.right x := Finset.mem_filter.mpr ⟨hy,(G.symm _ _).trans edge⟩
    rw [Q.left_rows x Q.anchor] at posY
    rw [Q.right_rows y posY,Q.left_size]
  have exactCut : directed G D.left D.right=3*D.right.card := by
    rw [symmetric G D.left D.right,directed_rows,
      Finset.sum_congr rfl rows,Finset.sum_const,Nat.nsmul_eq_mul,Nat.mul_comm]
  have room := Finset.card_le_card D.right_sub
  omega

#print axioms paid
end Erdos556External.C13CliqueSixCut
