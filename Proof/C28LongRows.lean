module
import all C28LongRank
import all C28LongReorder
import all CroppedDiagonalGapBudget

namespace Erdos556External.C28LongRows
open SimpleGraph Erdos556.OddWindows PathExtension TwoPathExtension
open PathDoubleSweep (contacts)
open C28LongChordRoute (Chords)
open scoped BigOperators Classical
set_option autoImplicit false
universe u

def rows {q r : Nat} (row : Fin r→Fin (q+1)) : Finset (Fin (q+1)) :=
  Finset.univ.image row

theorem rows_card {q r : Nat} {row : Fin r→Fin (q+1)} (ordered : StrictMono row) :
    (rows row).card=r := by
  rw [rows,Finset.card_image_of_injective _ ordered.injective,Finset.card_univ,Fintype.card_fin]

theorem p_contacts {V : Type u} [Fintype V] {p q r lo hi : Nat} (G : SimpleGraph V)
    (P : Path G.Adj (p+1)) (Q : Path G.Adj (q+1)) (apart : ∀ i j,P.vertex i≠Q.vertex j)
    (absent : ¬Extends P) (row : Fin r→Fin (q+1)) (ordered : StrictMono row)
    (within : ∀ i,lo≤(row i).val ∧ (row i).val≤hi) (le : lo≤hi) (roof : hi≤q) :
    (∑ i ∈ rows row,contacts P (Q.vertex i))≤(p+(hi-lo)+1)-(p+(hi-lo)+1)/(r+1) := by
  let span := hi-lo
  let T : Path G.Adj (span+1) := by
    let old (i : Fin (span+1)) : Fin (q+1) := ⟨lo+i.val,by
      have fits:=i.isLt
      change i.val<hi-lo+1 at fits
      omega⟩
    refine ⟨Q.vertex ∘ old,?_ ,?_⟩
    · intro i j eq
      have vals := congrArg Fin.val (Q.injective eq)
      change lo+i.val=lo+j.val at vals
      exact Fin.ext (by omega)
    intro i
    exact Q.step ⟨lo+i.val,by have fits:=i.isLt;change i.val<hi-lo at fits;omega⟩
  let slot (i : Fin r) : Fin (span+1) := ⟨(row i).val-lo,by
    have h:=within i
    dsimp [span]
    omega⟩
  have monotone : StrictMono slot := by
    intro x y less
    have strict := ordered less
    have a := within x
    have b := within y
    change (row x).val<(row y).val at strict
    change (row x).val-lo<(row y).val-lo
    omega
  have clean (i : Fin (p+1)) (j : Fin (span+1)) : P.vertex i≠T.vertex j := apart i _
  have matching (i : Fin r) : T.vertex (slot i)=Q.vertex (row i) := by
    apply congrArg Q.vertex
    apply Fin.ext
    change lo+((row i).val-lo)=(row i).val
    have h:=within i
    omega
  have paid := CroppedDiagonalGapBudget.selected G P T clean absent slot monotone
  simp only [matching] at paid
  unfold rows
  rw [Finset.sum_image (fun x _ y _ eq=>ordered.injective eq)]
  dsimp [span] at paid
  omega

def upperRows {q : Nat} (allowed : Chords q) (R : Finset (Fin (q+1))) : Nat :=
  ∑ i ∈ R,(Finset.univ.filter (fun j=>allowed i j)).card

theorem q_contacts {V : Type u} [Fintype V] {q : Nat} (G : SimpleGraph V)
    (Q : Path G.Adj (q+1)) (allowed : Chords q)
    (correct : ∀ i j,G.Adj (Q.vertex i) (Q.vertex j) → allowed i j=true)
    (R : Finset (Fin (q+1))) : (∑ i ∈ R,contacts Q (Q.vertex i))≤upperRows allowed R := by
  classical
  apply Finset.sum_le_sum
  intro i _
  exact Fintype.card_le_of_injective
    (fun j : {j : Fin (q+1) // G.Adj (Q.vertex i) (Q.vertex j)} =>
      (⟨j.val,Finset.mem_filter.mpr ⟨Finset.mem_univ _,correct i j.val j.property⟩⟩ :
          ↥(Finset.univ.filter (fun j=>allowed i j))))
    (fun x y eq=>Subtype.ext (congrArg
      (fun z : ↥(Finset.univ.filter (fun j=>allowed i j))=>z.val) eq))
    |>.trans_eq (Fintype.card_coe _)

#print axioms p_contacts
#print axioms q_contacts
end Erdos556External.C28LongRows
