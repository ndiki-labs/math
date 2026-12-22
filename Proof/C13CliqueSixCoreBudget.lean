module
public meta import Lean.PrivateName
import all C13CliqueSixCoreLight

/-! Christian Hissibini, private. Pay for the light edges and the cut
with the same actual complete component of the peeled marked cut. -/
namespace Erdos556External.C13CliqueSixCoreBudget

open RamseyC12 C13PathsOnDisjointSets C13CliqueSevenBipartiteCore
open C13CliqueTenRowLedger (row directed_rows)
open C13PartitionEdgeLedger (directed symmetric)
open C12ShortCircumference (relation)
open scoped Classical BigOperators
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 0

macro "splitSixCore%" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `C13CliqueNineLongBudget
    `Erdos556External.C13CliqueNineLongBudget.edge_split))

theorem alternatives {n : Nat} (G : Graph n) (H L : Finset (Fin n))
    (apart : Disjoint H L) (free : Free G H L) (room : L.card≤31) (avoid : ¬G.ContainsCycle 13) :
    directed G H L≤C13CliqueSixActiveCut.emptyCap (H.card+L.card) ∨
      ∃ t,3≤t ∧ t≤L.card ∧ 3≤H.card ∧
        G.edgeCountIn L.toList≤C13CliqueSixCoreLight.lightCap L.card t ∧
          (directed G H L≤2*(H.card+L.card)+t-6 ∨
            (4≤H.card ∧ directed G H L≤2*(H.card+L.card)+L.card-8)) := by
  classical
  rcases C13CliqueSixActiveCut.peel G H L with empty|⟨D,alive⟩
  · exact Or.inl empty
  obtain ⟨x,hx⟩ := alive
  have dev := free_mono free D.left_sub D.right_sub
  have sep := apart.mono D.left_sub D.right_sub
  obtain ⟨Q⟩ := component G D.left D.right sep dev D.liveLeft D.liveRight x hx
  have min : 3≤D.left.card := Q.left_size ▸ Finset.card_le_card Q.left_sub
  have leftWidth := Finset.card_le_card D.left_sub
  have rWidth := Finset.card_le_card D.right_sub
  have tWidth := Finset.card_le_card Q.right_sub
  have paid := C13CliqueSixCoreLight.paid Q apart D.left_sub D.right_sub free room avoid
  refine Or.inr ⟨Q.right.card,Q.right_size,by omega,by omega,paid,?_⟩
  have rows (y : Fin n) (hy : y∈D.right) : (row G D.left y).card=3 := by
    have pos : 0<(row G D.left y).card := by have := D.liveRight y hy;omega
    obtain ⟨z,hz⟩ := Finset.card_pos.mp pos
    obtain ⟨newZ,edge⟩ := Finset.mem_filter.mp hz
    obtain ⟨C⟩ := component G D.left D.right sep dev D.liveLeft D.liveRight z newZ
    have posY : y∈row G D.right z := Finset.mem_filter.mpr ⟨hy,(G.symm _ _).trans edge⟩
    rw [C.left_rows z C.anchor] at posY
    rw [C.right_rows y posY,C.left_size]
  have cut : directed G D.left D.right=3*D.right.card := by
    rw [symmetric G D.left D.right,directed_rows,
      Finset.sum_congr rfl rows,Finset.sum_const,Nat.nsmul_eq_mul,Nat.mul_comm]
  have tax := D.bill
  by_cases three : D.left.card=3
  · have full : Q.right=D.right := by
      apply Finset.Subset.antisymm Q.right_sub
      intro y hy
      have exactRow := rows y hy
      have all : row G D.left y=D.left := Finset.eq_of_subset_of_card_le (Finset.filter_subset _ _)
        (by rw [exactRow,three])
      have hook : x∈row G D.left y := all.symm ▸ hx
      have touch := (Finset.mem_filter.mp hook).2
      have yMem : y∈row G D.right x := Finset.mem_filter.mpr ⟨hy,(G.symm _ _).trans touch⟩
      rwa [Q.left_rows x Q.anchor] at yMem
    have count := congrArg Finset.card full
    exact Or.inl (by omega)
  exact Or.inr ⟨by omega,by omega⟩

theorem sharpen {n : Nat} (G : Graph n) (H L : Finset (Fin n))
    (apart : Disjoint H L) (free : Free G H L) (room : L.card≤31) (avoid : ¬G.ContainsCycle 13) :
    ∃ t : Nat, (t=0 ∧ G.edgeCountIn L.toList≤C13CliqueSixLongBudget.cap L.card ∧
        directed G H L≤C13CliqueSixActiveCut.emptyCap (H.card+L.card)) ∨
        (3≤t ∧ t≤L.card ∧ 3≤H.card ∧ G.edgeCountIn L.toList≤C13CliqueSixCoreLight.lightCap L.card t ∧
          (directed G H L≤2*(H.card+L.card)+t-6 ∨
            (4≤H.card ∧ directed G H L≤2*(H.card+L.card)+L.card-8))) := by
  rcases alternatives G H L apart free room avoid with empty|⟨t,low,hi,head,light,cut⟩
  · exact ⟨0,Or.inl ⟨rfl,C13CliqueSixRemainder.paid G L room avoid,empty⟩⟩
  exact ⟨t,Or.inr ⟨low,hi,head,light,cut⟩⟩

#print axioms alternatives
end Erdos556External.C13CliqueSixCoreBudget
