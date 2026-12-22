module
import all C30EarCounting

namespace Erdos556External.C30EarAugment

open SimpleGraph PathExtension
open scoped Classical
set_option autoImplicit false
universe u

/-- Distinct vertices of the support are joined by a simple path of at least
three edges using only the support. -/
def SafeSupport {V : Type u} (H : SimpleGraph V) (B : Finset V) : Prop :=
  ∀ x∈B, ∀ y∈B, x≠y → ∃ w : H.Walk x y,
    w.IsPath ∧ 3≤w.length ∧ ∀ z∈w.support, z∈B

private theorem support_join {V : Type u} {H : SimpleGraph V} {x y z v : V}
    (L : H.Walk x y) (R : H.Walk y z) :
    v∈(L.append R).support ↔ v∈L.support ∨ v∈R.support := by
  have head : R.support=y::R.support.tail := by
    have form := List.cons_head_tail R.support_ne_nil
    rw [R.head_support] at form
    exact form.symm
  rw [Walk.support_append,List.mem_append]
  constructor
  · rintro (h|h)
    · exact Or.inl h
    exact Or.inr (List.mem_of_mem_tail h)
  rintro (h|h)
  · exact Or.inl h
  rw [head,List.mem_cons] at h
  rcases h with rfl|h
  · exact Or.inl L.end_mem_support
  exact Or.inr h

private theorem overlap_of_simple {V : Type u} {H : SimpleGraph V} {x y z : V}
    (L : H.Walk x y) (R : H.Walk y z) (simple : (L.append R).IsPath)
    {v : V} (left : v∈L.support) (right : v∈R.support) : v=y := by
  have head : R.support=y::R.support.tail := by
    have form := List.cons_head_tail R.support_ne_nil
    rw [R.head_support] at form
    exact form.symm
  rw [head,List.mem_cons] at right
  rcases right with same|tail
  · exact same
  have disjoint := simple.support_nodup
  rw [Walk.support_append] at disjoint
  exact False.elim ((List.nodup_append.mp disjoint).2.2 _ left _ tail rfl)

private theorem sub_simple {V : Type u} {H : SimpleGraph V} {x y z : V}
    (L : H.Walk x y) (R : H.Walk y z) (simple : (L.append R).IsPath) :
    L.IsPath ∧ R.IsPath := by
  have head : R.support=y::R.support.tail := by
    have form := List.cons_head_tail R.support_ne_nil
    rw [R.head_support] at form
    exact form.symm
  have no := simple.support_nodup
  rw [Walk.support_append] at no
  have parts := List.nodup_append.mp no
  constructor
  · rw [Walk.isPath_def]
    exact parts.1
  rw [Walk.isPath_def,head,List.nodup_cons]
  exact ⟨fun hit=>parts.2.2 y L.end_mem_support y hit rfl,parts.2.1⟩

private theorem split {V : Type u} {H : SimpleGraph V} {a b x : V}
    (E : H.Walk a b) (simple : E.IsPath) (hx : x∈E.support) :
    ∃ L : H.Walk a x, ∃ R : H.Walk x b,
      E=L.append R ∧ L.IsPath ∧ R.IsPath ∧
      (∀ v∈L.support, v∈E.support) ∧
      (∀ v∈R.support, v∈E.support) ∧
      ∀ v∈L.support, v∈R.support → v=x := by
  obtain ⟨L,R,eq⟩ := Walk.mem_support_iff_exists_append.mp hx
  have form : E=L.append R := eq
  have simple' : (L.append R).IsPath := form ▸ simple
  obtain ⟨first,last⟩ := sub_simple L R simple'
  refine ⟨L,R,form,first,last,?_,?_,?_⟩
  · intro v hit
    rw [form]
    exact (support_join L R).mpr (Or.inl hit)
  · intro v hit
    rw [form]
    exact (support_join L R).mpr (Or.inr hit)
  exact fun _ hx hy=>overlap_of_simple L R simple' hx hy

private theorem reverse_inside {V : Type u} {H : SimpleGraph V} {x y : V} (w : H.Walk x y)
    {z : V} (seen : z∈w.reverse.support) : z∈w.support := by
  simpa only [Walk.support_reverse,List.mem_reverse] using seen

private theorem one_ear_end {V : Type u} {H : SimpleGraph V} {B : Finset V}
    {a b x y : V} (E : H.Walk a b) (ear : C30EarCounting.IsEar H B E)
    (old : SafeSupport H B) (aB : a∈B) (bB : b∈B) (ab : a≠b)
    (hx : x∈E.support) (xOff : x∉B) (hy : y∈B) :
    ∃ w : H.Walk x y, w.IsPath ∧ 3≤w.length ∧
      ∀ z∈w.support, z∈B ∨ z∈E.support := by
  obtain ⟨L,R,_,simpleL,simpleR,inL,inR,meet⟩ := split E ear.1 hx
  have prefixOnly (z : V) (seen : z∈L.support) (oldZ : z∈B) : z=a := by
    rcases ear.2.2 z (inL z seen) oldZ with start|finish
    · exact start
    exact False.elim (xOff ((meet b (finish ▸ seen) R.end_mem_support) ▸ bB))
  have suffixOnly (z : V) (seen : z∈R.support) (oldZ : z∈B) : z=b := by
    rcases ear.2.2 z (inR z seen) oldZ with start|finish
    · exact False.elim (xOff ((meet a L.start_mem_support (start ▸ seen)) ▸ aB))
    exact finish
  by_cases left : a=y
  · obtain ⟨middle,simple,long,inside⟩ := old b bB y hy (by simpa only [←left] using ab.symm)
    have clean (z : V) (tail : z∈R.support) (body : z∈middle.support) : z=b :=
      suffixOnly z tail (inside z body)
    refine ⟨R.append middle,RootedWalkJoin.append_simple R middle simpleR simple clean,
      ?_,?_⟩
    · simp only [Walk.length_append]
      omega
    intro z seen
    exact ((support_join R middle).mp seen).elim (fun h=>Or.inr (inR _ h)) (fun h=>Or.inl (inside _ h))
  obtain ⟨middle,simple,long,inside⟩ := old a aB y hy left
  have clean (z : V) (tail : z∈L.reverse.support) (body : z∈middle.support) : z=a :=
    prefixOnly z (reverse_inside L tail) (inside z body)
  refine ⟨L.reverse.append middle,RootedWalkJoin.append_simple L.reverse middle simpleL.reverse simple clean,
    ?_,?_⟩
  · simp only [Walk.length_append]
    omega
  intro z seen
  exact ((support_join L.reverse middle).mp seen).elim
    (fun h=>Or.inr (inL _ (reverse_inside L h))) (fun h=>Or.inl (inside _ h))

private theorem leg_pair {V : Type u} {H : SimpleGraph V} {a b x y : V}
    (E : H.Walk a b) (simple : E.IsPath) (hx : x∈E.support) (hy : y∈E.support)
    (xy : x≠y) :
    (∃ L : H.Walk a x, ∃ R : H.Walk y b,
      L.IsPath ∧ R.IsPath ∧ (∀ z∈L.support, z∈E.support) ∧ (∀ z∈R.support, z∈E.support) ∧
      (∀ z∈L.support, z∉R.support)) ∨
    (∃ L : H.Walk a y, ∃ R : H.Walk x b,
      L.IsPath ∧ R.IsPath ∧ (∀ z∈L.support, z∈E.support) ∧ (∀ z∈R.support, z∈E.support) ∧
      (∀ z∈L.support, z∉R.support)) := by
  obtain ⟨L,R,form,simpleL,simpleR,inL,inR,meet⟩ := split E simple hx
  by_cases left : y∈L.support
  · obtain ⟨first,rest,_,firstSimple,_,insideFirst,_,agree⟩ := split L simpleL left
    refine .inr ⟨first,R,firstSimple,simpleR,fun z hz=>inL z (insideFirst z hz),inR,?_⟩
    intro z hz hr
    have zX := meet z (insideFirst z hz) hr
    have zY := agree z hz (zX.symm ▸ rest.end_mem_support)
    exact xy (zX.symm.trans zY)
  have right : y∈R.support := by
    rw [form] at hy
    exact ((support_join L R).mp hy).resolve_left left
  obtain ⟨first,last,_,_,lastSimple,_,insideLast,agree⟩ := split R simpleR right
  refine .inl ⟨L,last,simpleL,lastSimple,inL,fun z hz=>inR z (insideLast z hz),?_⟩
  intro z hz hr
  have zX := meet z hz (insideLast z hr)
  have zY := agree z (zX.symm ▸ first.start_mem_support) hr
  exact xy (zX.symm.trans zY)

private theorem both_ear_ends {V : Type u} {H : SimpleGraph V} {B : Finset V}
    {a b x y : V} (E : H.Walk a b) (ear : C30EarCounting.IsEar H B E)
    (old : SafeSupport H B) (aB : a∈B) (bB : b∈B) (ab : a≠b)
    (hx : x∈E.support) (hy : y∈E.support) (xy : x≠y) :
    ∃ w : H.Walk x y, w.IsPath ∧ 3≤w.length ∧
      ∀ z∈w.support, z∈B ∨ z∈E.support := by
  have through {u v : V} (L : H.Walk a u) (R : H.Walk v b)
      (simpleL : L.IsPath) (simpleR : R.IsPath)
      (inL : ∀ z∈L.support, z∈E.support) (inR : ∀ z∈R.support, z∈E.support)
      (disjoint : ∀ z∈L.support, z∉R.support) :
      ∃ w : H.Walk u v, w.IsPath ∧ 3≤w.length ∧
        ∀ z∈w.support, z∈B ∨ z∈E.support := by
    obtain ⟨middle,simple,long,inside⟩ := old a aB b bB ab
    let first := L.reverse.append middle
    have firstSimple : first.IsPath := by
      apply RootedWalkJoin.append_simple _ _ simpleL.reverse simple
      intro z lhs rhs
      rcases ear.2.2 z (inL z (reverse_inside L lhs)) (inside z rhs) with start|finish
      · exact start
      exact False.elim (disjoint z (reverse_inside L lhs) (finish.symm ▸ R.end_mem_support))
    have finishSimple : (first.append R.reverse).IsPath := by
      apply RootedWalkJoin.append_simple _ _ firstSimple simpleR.reverse
      intro z lhs rhs
      have hr := reverse_inside R rhs
      rcases (support_join L.reverse middle).mp lhs with lead|body
      · exact False.elim (disjoint z (reverse_inside L lead) hr)
      rcases ear.2.2 z (inR z hr) (inside z body) with start|finish
      · exact False.elim (disjoint z (start.symm ▸ L.start_mem_support) hr)
      exact finish
    refine ⟨first.append R.reverse,finishSimple,?_,?_⟩
    · simp only [first,Walk.length_append]
      omega
    intro z seen
    rcases (support_join first R.reverse).mp seen with initial|last
    · rcases (support_join L.reverse middle).mp initial with leg|body
      · exact Or.inr (inL z (reverse_inside L leg))
      exact Or.inl (inside z body)
    exact Or.inr (inR z (reverse_inside R last))
  rcases leg_pair E ear.1 hx hy xy with forward|backward
  · obtain ⟨L,R,l,r,inL,inR,apart⟩ := forward
    exact through L R l r inL inR apart
  obtain ⟨L,R,l,r,inL,inR,apart⟩ := backward
  obtain ⟨w,simple,long,inside⟩ := through L R l r inL inR apart
  exact ⟨w.reverse,simple.reverse,by rwa [Walk.length_reverse],
    fun z hz=>inside z (reverse_inside w hz)⟩

theorem augment_small_block {V : Type u} [Fintype V] (H : SimpleGraph V)
    (B : Finset V) {stock : Nat} (old : SafeSupport H B)
    (minimum : ∀ v,stock≤TwoPathExtension.degree H.Adj v)
    (leaves : ∀ v∈B, ∃ z,z∉B ∧ H.Adj v z)
    (budget : Fintype.card V < B.card+B.card*stock) :
    ∃ S : Finset V, B⊆S ∧ B.card+1≤S.card ∧ SafeSupport H S := by
  classical
  obtain ⟨a,aB,b,bB,ab,E,ear⟩ := C30EarCounting.exists_ear H B minimum leaves budget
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
      one_ear_end E ear old aB bB ab (hu.resolve_left h) h hv
    exact ⟨w,path,long,fun z hz=>(hit z).mpr (support z hz)⟩
  by_cases yB : y∈B
  · exact build x y ((hit x).mp hx) yB xy
  by_cases xB : x∈B
  · obtain ⟨w,path,long,support⟩ := build y x ((hit y).mp hy) xB xy.symm
    exact ⟨w.reverse,path.reverse,by rwa [Walk.length_reverse],
      fun z hz=>support z (reverse_inside w hz)⟩
  obtain ⟨w,path,long,support⟩ :=
    both_ear_ends E ear old aB bB ab (((hit x).mp hx).resolve_left xB) (((hit y).mp hy).resolve_left yB) xy
  exact ⟨w,path,long,fun z hz=>(hit z).mpr (support z hz)⟩

#print axioms augment_small_block
end Erdos556External.C30EarAugment
