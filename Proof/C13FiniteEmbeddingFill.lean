module
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Finset.Card

/-! Christian Hissibini, private. Extend a fixed finite sequence of
named vertices using only the complement of its image. -/
namespace Erdos556External.C13FiniteEmbeddingFill

set_option autoImplicit false

theorem extend {V : Type} [Fintype V] {k n : Nat} (order : Fintype.card V=n) (room : k≤n)
    (f : Fin k ↪ V) : ∃ g : Fin n ↪ V,∀ i : Fin k,g ⟨i.val,by have := i.isLt;omega⟩=f i := by
  classical
  let used := (Finset.univ : Finset (Fin k)).map f
  let free := (Finset.univ : Finset V) \ used
  have count : Fintype.card ↥free=n-k := by
    rw [Fintype.card_coe]
    unfold free
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _),Finset.card_univ,order]
    simp [used]
  let e := (finCongr count).symm.trans (Fintype.equivFin ↥free).symm
  let old (i : Fin (k+(n-k))) : V := Fin.addCases (m:=k) (n:=n-k) f (Subtype.val ∘ e) i
  have oldInj : Function.Injective old := by
    intro i j same
    induction i using (@Fin.addCases k (n-k)) with
    | left i =>
      induction j using (@Fin.addCases k (n-k)) with
      | left j => exact congrArg (Fin.castAdd (n-k)) (f.injective (by simpa only [old,Fin.addCases_left] using same))
      | right j =>
        have value : f i=(e j).val := by simpa only [old,Fin.addCases_left,Fin.addCases_right,Function.comp_apply] using same
        have member : f i∈used := Finset.mem_map.mpr ⟨i,Finset.mem_univ _,rfl⟩
        exact ((Finset.mem_sdiff.mp (e j).property).2 (value ▸ member)).elim
    | right i =>
      induction j using (@Fin.addCases k (n-k)) with
      | left j =>
        have value : f j=(e i).val := by simpa only [old,Fin.addCases_left,Fin.addCases_right,Function.comp_apply] using same.symm
        have member : f j∈used := Finset.mem_map.mpr ⟨j,Finset.mem_univ _,rfl⟩
        exact ((Finset.mem_sdiff.mp (e i).property).2 (value ▸ member)).elim
      | right j =>
        exact congrArg (Fin.natAdd k) (e.injective (Subtype.ext (by
          simpa only [old,Fin.addCases_right,Function.comp_apply] using same)))
  let cast : Fin n → Fin (k+(n-k)) := Fin.cast (by omega)
  refine ⟨⟨old ∘ cast,oldInj.comp (Fin.cast_injective _)⟩,?_⟩
  intro i
  have label : cast ⟨i.val,by have := i.isLt;omega⟩=i.castAdd (n-k) := Fin.ext rfl
  change old (cast ⟨i.val,by have := i.isLt;omega⟩)=f i
  rw [label]
  exact Fin.addCases_left i

#print axioms extend
end Erdos556External.C13FiniteEmbeddingFill
