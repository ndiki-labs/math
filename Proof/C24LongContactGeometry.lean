module
import all C24LongContactCounts
import all Odd32FanBlockBudget

namespace Erdos556External.C24LongContactGeometry
open SimpleGraph Erdos556.OddWindows PathExtension TwoPathExtension
open PathDoubleSweep (contacts)
open scoped Classical BigOperators
set_option autoImplicit false
universe u

theorem bound {V : Type u} {p : Nat} (G : SimpleGraph V)
    (P : Path G.Adj (p+1)) (W : Fin 4→V) (roof : p≤21)
    (outside : ∀ i j,P.vertex i≠W j) (noStandard : ¬Extends P)
    (cross : ∀ a b : Fin 4,a≠b → ∀ i j : Fin (p+1),i.val+2≤j.val → j.val≤ i.val+5 →
      ¬(G.Adj (W a) (P.vertex i) ∧ G.Adj (W b) (P.vertex j))) :
    (∑ r : Fin 4,contacts P (W r))≤(if p≤20 then 17 else 18) := by
  classical
  let cols (j : Nat) : Finset (Fin 4) :=
    if bound : j<p+1 then Finset.univ.filter (fun r=>G.Adj (W r) (P.vertex ⟨j,bound⟩)) else ∅
  let col (j : Nat) : Nat := (cols j).card
  have fits {j : Nat} {r : Fin 4} (hit : r∈cols j) : j<p+1 := by
    by_contra notFit
    simp only [cols,dite_eq_right notFit,Finset.notMem_empty] at hit
  have edge {j : Nat} {r : Fin 4} (hit : r∈cols j) :
      G.Adj (W r) (P.vertex ⟨j,fits hit⟩) := by
    have use := fits hit
    simpa only [cols,dite_eq_left use,Finset.mem_filter,Finset.mem_univ,true_and] using hit
  have adjacentRows {i j : Nat} (near : j=i+1) {r : Fin 4} (first : r∈cols i) (last : r∈cols j) :
      False := by
    exact noStandard (CommonNeighborExtension.consecutive (fun _ _ e=>e.symm) P (W r)
      (fun k=>outside k r) ⟨i,fits first⟩ ⟨j,fits last⟩ near.symm (edge first) (edge last))
  have sameRow {i j : Nat} (lo : i + 2 ≤ j) (hi : j ≤ i + 5)
      {a b : Fin 4} (first : a∈cols i) (last : b∈cols j) : a=b := by
    by_contra ne
    exact cross a b ne ⟨i,fits first⟩ ⟨j,fits last⟩ lo hi ⟨edge first,edge last⟩
  have cap (k : Nat) : col k≤4 := by
    simpa only [Fintype.card_fin] using Finset.card_le_univ (cols k)
  have adjacent (k : Nat) : col k+col (k+1)≤4 := by
    have disjoint : Disjoint (cols k) (cols (k+1)) :=
      Finset.disjoint_left.mpr (fun _ a b=>adjacentRows rfl a b)
    simpa only [Finset.card_union_of_disjoint disjoint,Fintype.card_fin]
      using Finset.card_le_univ (cols k∪cols (k+1))
  have distant (i j : Nat) (lo : i + 2 ≤ j) (hi : j ≤ i + 5) (someI : 0<col i) (someJ : 0<col j) :
      col i≤1 ∧ col j≤1 := by
    obtain ⟨a,ha⟩ := Finset.card_pos.mp someI
    obtain ⟨b,hb⟩ := Finset.card_pos.mp someJ
    have first : cols i ⊆ {b} := fun _ hx=>Finset.mem_singleton.mpr (sameRow lo hi hx hb)
    have last : cols j ⊆ {a} := fun _ hx=>Finset.mem_singleton.mpr (sameRow lo hi ha hx).symm
    simpa only [Finset.card_singleton] using ⟨Finset.card_le_card first,Finset.card_le_card last⟩
  have noRun (i : Nat) : ¬(0<col i ∧ 0<col (i+1) ∧ 0<col (i+2) ∧ 0<col (i+3)) := by
    rintro ⟨a,b,_,d⟩
    obtain ⟨u,hu⟩ := Finset.card_pos.mp a
    obtain ⟨v,hv⟩ := Finset.card_pos.mp b
    obtain ⟨z,hz⟩ := Finset.card_pos.mp d
    have equal : u=v :=
      (sameRow (i:=i) (j:=i+3) (by omega) (by omega) hu hz).trans
        (sameRow (i:=i+1) (j:=i+3) (by omega) (by omega) hv hz).symm
    exact adjacentRows rfl (equal ▸ hu) hv
  have total := C24LongContactCounts.bound col (p+1) (by omega) cap adjacent distant noRun
  let E := Σ j : Fin (p+1),{r : Fin 4 // G.Adj (W r) (P.vertex j)}
  let F := Σ r : Fin 4,{j : Fin (p+1) // G.Adj (W r) (P.vertex j)}
  let reorder : E ≃ F :=
    ⟨fun e=>⟨e.2.val,⟨e.1,e.2.property⟩⟩,fun f=>⟨f.2.val,⟨f.1,f.2.property⟩⟩,
      fun _=>rfl,fun _=>rfl⟩
  have count (j : Fin (p+1)) : Fintype.card {r : Fin 4 // G.Adj (W r) (P.vertex j)}=col j.val := by
    refine Fintype.card_of_subtype (cols j.val) (fun r=>?_ )
    simp only [cols,dite_eq_left j.isLt,Finset.mem_filter,Finset.mem_univ,true_and]
  calc
    (∑ r : Fin 4,contacts P (W r)) = Fintype.card F := Fintype.card_sigma.symm
    _ = Fintype.card E := Fintype.card_congr reorder.symm
    _ = ∑ j : Fin (p+1),col j.val := by rw [Fintype.card_sigma]; exact Finset.sum_congr rfl (fun i _=>count i)
    _ = ∑ k ∈ Finset.range (p+1),col k := Fin.sum_univ_eq_sum_range col (p+1)
    _ ≤ (if p≤20 then 17 else 18) := by
      simpa only [show p+1≤21 ↔ p≤20 by omega] using total

#print axioms bound
end Erdos556External.C24LongContactGeometry
