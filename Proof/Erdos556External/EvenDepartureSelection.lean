module
import all Erdos556External.EvenDepartureSpan
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Data.List.Sort

/-! Christian Hissibini, private candidate. Turn the numerical span
and residue counts into a pair of actual, distinct departures. -/
namespace Erdos556External.EvenDepartureSelection

open EvenDepartureSpan
set_option autoImplicit false

theorem select {p u d : Nat} (positive : 1≤d) (width : 8≤u)
    (enough : Enough p u d) (f : Fin d → Fin (p+1)) (injective : Function.Injective f) :
    ∃ i j, (f i).val+8≤(f j).val ∧ (f j).val≤(f i).val+u := by
  classical
  by_cases narrow : u<14
  · have count : shortCapacity p<d := by simpa only [Enough, ite_eq_left narrow] using enough
    by_contra absent
    let encode (i : Fin d) : Fin (shortCapacity p) :=
      ⟨shortCode (f i).val, short_code_bound (Nat.le_of_lt_succ (f i).isLt)⟩
    have single : Function.Injective encode := by
      intro i j same
      have collision := short_code_collision (congrArg Fin.val same)
      rcases collision with equal | forward | backward
      · exact injective (Fin.ext equal)
      · exact False.elim (absent ⟨i,j,by omega,by omega⟩)
      · exact False.elim (absent ⟨j,i,by omega,by omega⟩)
    have bound := Fintype.card_le_of_injective encode single
    simp only [Fintype.card_fin] at bound
    omega
  have wide : 14≤u := by omega
  let L := (List.ofFn f).insertionSort (·≤·)
  have perm : L.Perm (List.ofFn f) := List.perm_insertionSort (·≤·) _
  have size : L.length=d := by simp only [L,List.length_insertionSort,List.length_ofFn]
  have unique : L.Nodup := perm.nodup_iff.mpr (List.nodup_ofFn.mpr injective)
  have sorted : L.SortedLT :=
    ((List.pairwise_insertionSort (·≤·) (List.ofFn f)).sortedLE).sortedLT_of_nodup unique
  let pos (i : Nat) : Fin L.length := ⟨min i (d-1),by rw [size];omega⟩
  let x (i : Nat) : Nat := (L.get (pos i)).val
  have strict (i j : Nat) (earlier : i<j) (inside : j≤d-1) : x i<x j := by
    apply sorted.strictMono_get
    change min i (d-1)<min j (d-1)
    omega
  have fits : x (d-1)≤p := Nat.le_of_lt_succ (L.get (pos (d-1))).isLt
  have enoughSpan : p<d-1+((d-1)/8)*u := by simpa only [Enough,ite_eq_right narrow] using enough
  obtain ⟨i,j,_,_,far,near⟩ := exists_gap x (d-1) u p wide strict fits enoughSpan
  have origin (k : Nat) : ∃ r : Fin d, (f r).val=x k := by
    have member := perm.mem_iff.mp (List.get_mem L (pos k))
    obtain ⟨r,equal⟩ := List.mem_ofFn.mp member
    exact ⟨r,congrArg Fin.val equal⟩
  obtain ⟨a,ha⟩ := origin i
  obtain ⟨b,hb⟩ := origin j
  exact ⟨a,b,by rw [ha,hb];exact far,by rw [ha,hb];exact near⟩

#print axioms select

end Erdos556External.EvenDepartureSelection
