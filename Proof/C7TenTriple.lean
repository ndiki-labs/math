module
import all C7TenTerms
import all C7TenReturn

namespace Erdos556External.C7TenFinish
open RamseyC9 ExteriorBlockReduction C7NoGift C7TenReturn
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 3500000

variable {A B R S : Finset (Fin 25)} {G : Graph 25} {x y : Fin 25}

theorem enlarge {k : Nat} (sub : A⊆S) (low : A.card≤k) (high : k≤S.card) :
    ∃ T : Finset (Fin 25), A⊆T ∧ T⊆S ∧ T.card=k := by
  have pay : k-A.card≤(S\A).card := by rw [Finset.card_sdiff_of_subset sub];omega
  let chosen := Finset.univ.map (pick (S\A) pay)
  have inside : chosen⊆S\A := by
    intro i hi
    obtain ⟨j,_,rfl⟩ := Finset.mem_map.mp hi
    exact picked _ pay j
  have apart : Disjoint A chosen :=
    Finset.disjoint_left.mpr (fun _ ha hb=>(Finset.mem_sdiff.mp (inside hb)).2 ha)
  refine ⟨A∪chosen,Finset.subset_union_left,?_,?_⟩
  · intro i hi
    rcases Finset.mem_union.mp hi with ha|hb
    · exact sub ha
    exact (Finset.mem_sdiff.mp (inside hb)).1
  rw [Finset.card_union_of_disjoint apart]
  have size : chosen.card=k-A.card := by simp [chosen]
  omega

theorem allJoined (no : NoGift G) (enough : 10≤A.card) (large : 3≤S.card)
    (apart : Disjoint A S) (free : Independent G A) (thin : Thin G A S)
    (hx : x∈S) (hy : y∈S) :
    (∃ r∈A,G.Adj x r ∧ G.Adj y r) ∧ (x≠y → G.Adj x y) := by
  have small : ({x,y} : Finset (Fin 25)).card≤3 := by
    have b := Finset.card_insert_le x ({y} : Finset (Fin 25))
    rw [Finset.card_singleton] at b
    omega
  have member : ({x,y} : Finset (Fin 25))⊆S := by
    intro z hz
    simp only [Finset.mem_insert,Finset.mem_singleton] at hz
    rcases hz with rfl|rfl <;> assumption
  obtain ⟨B,inc,sub,three⟩ := enlarge member small large
  have one : x∈B := inc (by simp)
  have two : y∈B := inc (by simp)
  have notBreak : ¬ Break G A B :=
    fun stop=>no A B enough three (Disjoint.mono_right sub apart) free (fun v hv=>thin v (sub hv)) stop
  unfold Break at notBreak
  push Not at notBreak
  obtain ⟨r,hr,all,tied⟩ := notBreak
  exact ⟨⟨r,hr,G.symmetric (all _ one),G.symmetric (all _ two)⟩,tied _ one _ two⟩

theorem few (no : NoGift G) (enough : 10≤A.card) (apart : Disjoint A S)
    (free : Independent G A) (thin : Thin G A S) (hx : x∈S)
    (none : ∀ r∈A,¬G.Adj x r) : S.card≤2 := by
  by_contra! large
  obtain ⟨r,hr,adj,_⟩ := (allJoined no enough large apart free thin hx hx).1
  exact none _ hr adj

theorem independentLimit (no : NoGift G) (free : Independent G S) : S.card≤12 := by
  by_contra! high
  obtain ⟨A,_,sub,ten⟩ := enlarge (Finset.empty_subset S) (by simp : (∅ : Finset (Fin 25)).card≤10) (by omega)
  have size : 3≤(S\A).card := by rw [Finset.card_sdiff_of_subset sub];omega
  obtain ⟨x,hx⟩ := Finset.card_pos.mp (by omega : 0<(S\A).card)
  have apart : Disjoint A (S\A) :=
    Finset.disjoint_left.mpr (fun _ ha hb=>(Finset.mem_sdiff.mp hb).2 ha)
  have freeA : Independent G A := fun _ hu _ hv=>free _ (sub hu) _ (sub hv)
  have none (x) (h : x∈S\A) (y) (hy : y∈A) := free x (Finset.mem_sdiff.mp h).1 y (sub hy)
  have thin : Thin G A (S\A) := by
    intro v hv
    exact Finset.card_le_one.mpr (fun _ hi=> (none v hv _ (Finset.mem_filter.mp hi).1 (Finset.mem_filter.mp hi).2).elim)
  have limit := few no ten.ge apart freeA thin hx (none x hx)
  omega

theorem lightCost (no : NoGift G) (size : 11≤R.card) (free : Independent G R)
    (apart : Disjoint R S) (thin : Thin G R S) : R.card+S.card≤12 := by
  obtain ⟨A,_,sub,ten⟩ := enlarge (Finset.empty_subset R) (by simp : (∅ : Finset (Fin 25)).card≤10) (by omega)
  have diff : (R\A).card=R.card-10 := by rw [Finset.card_sdiff_of_subset sub,ten]
  obtain ⟨x,hx⟩ := Finset.card_pos.mp (by omega : 0<(R\A).card)
  have separated : Disjoint (R\A) S := Disjoint.mono_left Finset.sdiff_subset apart
  have dis : Disjoint A ((R\A)∪S) := by
    apply Finset.disjoint_left.mpr
    intro y hy mem
    rcases Finset.mem_union.mp mem with hl|hr
    · exact (Finset.mem_sdiff.mp hl).2 hy
    exact Finset.disjoint_left.mp apart (sub hy) hr
  have own : Independent G A := fun _ hu _ hv=>free _ (sub hu) _ (sub hv)
  have pay : Thin G A ((R\A)∪S) := by
    intro v hv
    rcases Finset.mem_union.mp hv with left|right
    · apply Finset.card_le_one.mpr
      intro y hy
      exact (free _ (Finset.mem_sdiff.mp left).1 _ (sub (Finset.mem_filter.mp hy).1) (Finset.mem_filter.mp hy).2).elim
    exact (Finset.card_le_card (Finset.filter_subset_filter _ sub)).trans (thin _ right)
  have n := few no ten.ge dis own pay (Finset.mem_union_left _ hx)
    (fun _ hy=>free _ (Finset.mem_sdiff.mp hx).1 _ (sub hy))
  rw [Finset.card_union_of_disjoint separated] at n
  omega

#print axioms allJoined
#print axioms lightCost
end Erdos556External.C7TenFinish
