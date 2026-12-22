module
public meta import Lean.PrivateName
import all C30EarAugment

namespace Erdos556External.C28EarAugment
open SimpleGraph PathExtension
open scoped Classical
set_option autoImplicit false
universe u

macro "oldEarEnd%" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `C30EarAugment `Erdos556External.C30EarAugment.one_ear_end))
macro "oldEarEnds%" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `C30EarAugment `Erdos556External.C30EarAugment.both_ear_ends))
macro "oldEarReverse%" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `C30EarAugment `Erdos556External.C30EarAugment.reverse_inside))

theorem adjoin {V : Type u} [Fintype V] (H : SimpleGraph V)
    (B : Finset V) (old : C30EarAugment.SafeSupport H B)
    {a b : V} (aB : a∈B) (bB : b∈B) (ab : a≠b)
    (E : H.Walk a b) (ear : C30EarCounting.IsEar H B E) :
    ∃ S : Finset V, B⊆S ∧ B.card+1≤S.card ∧ C30EarAugment.SafeSupport H S := by
  classical
  let S := B∪E.support.toFinset
  have enlarge : B⊆S := Finset.subset_union_left
  have hit (z : V) : z∈S ↔ z∈B ∨ z∈E.support := by simp [S]
  have interior : E.getVert 1∉B := by
    intro inside
    rcases ear.2.2 _ (E.getVert_mem_support 1) inside with start|finish
    · have equal := ear.1.getVert_injOn (show 1≤E.length by have h:=ear.2.1;omega)
        (show 0≤E.length by omega) (start.trans E.getVert_zero.symm)
      omega
    have equal := ear.1.getVert_injOn (show 1≤E.length by have h:=ear.2.1;omega)
      (show E.length≤E.length by omega) (finish.trans E.getVert_length.symm)
    have lo := ear.2.1
    omega
  have strict : B ⊂ S := by
    apply Finset.ssubset_iff_subset_ne.mpr
    refine ⟨enlarge,fun eq=>interior (eq.symm ▸ (hit _).mpr (Or.inr (E.getVert_mem_support 1)))⟩
  refine ⟨S,enlarge,Finset.card_lt_card strict,?_⟩
  intro x hx y hy xy
  have build (u v : V) (hu : u∈B ∨ u∈E.support) (hv : v∈B) (uv : u≠v) :
      ∃ w : H.Walk u v,w.IsPath ∧ 3≤w.length ∧ ∀ z∈w.support,z∈S := by
    by_cases h : u∈B
    · obtain ⟨w,path,long,support⟩ := old u h v hv uv
      exact ⟨w,path,long,fun z hz=>enlarge (support z hz)⟩
    obtain ⟨w,path,long,support⟩ :=
      (oldEarEnd%) E ear old aB bB ab (hu.resolve_left h) h hv
    exact ⟨w,path,long,fun z hz=>(hit z).mpr (support z hz)⟩
  by_cases yB : y∈B
  · exact build x y ((hit x).mp hx) yB xy
  by_cases xB : x∈B
  · obtain ⟨w,path,long,support⟩ := build y x ((hit y).mp hy) xB xy.symm
    exact ⟨w.reverse,path.reverse,by rwa [Walk.length_reverse],
      fun z hz=>support z ((oldEarReverse%) w hz)⟩
  obtain ⟨w,path,long,support⟩ :=
    (oldEarEnds%) E ear old aB bB ab (((hit x).mp hx).resolve_left xB) (((hit y).mp hy).resolve_left yB) xy
  exact ⟨w,path,long,fun z hz=>(hit z).mpr (support z hz)⟩

#print axioms adjoin
end Erdos556External.C28EarAugment
