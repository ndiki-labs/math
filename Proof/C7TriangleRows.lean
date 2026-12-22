module
import all C7TriangleGap
namespace Erdos556External.C7TriangleRows
open C7ThetaTrace C7ThetaRules C7TriangleGap
open RamseyC9 ExteriorBlockReduction
set_option autoImplicit false
set_option maxHeartbeats 3600000
set_option maxRecDepth 24000
open scoped Classical
variable {n δ : Nat} {G : Graph n} {T : Tri G} {i j : Fin 3} {x y : Fin n}

noncomputable def row (G : Graph n) (x : Fin n) := Finset.univ.filter (G.Adj x)
noncomputable def off (T : Tri G) (x : Fin n) := (row G x).filter (Out T)
noncomputable def rim (T : Tri G) := Finset.univ.map T.t
noncomputable def ring (T : Tri G) (x : Fin n) := insert x (off T x)

theorem row_size (G : Graph n) (x : Fin n) : (row G x).card=load G x := by
  simp [row,load,Fintype.card_subtype]

@[simp] theorem mem_row : y∈row G x ↔ G.Adj x y := by simp [row]
theorem mem_off : y∈off T x ↔ Out T y ∧ G.Adj x y := by simp [off,and_comm]
theorem off_touch : y∈off T (T.t i) ↔ Touch T i y := mem_off
theorem mem_rim : y∈rim T ↔ ∃ i,T.t i=y := by simp [rim]
theorem rim_size (T : Tri G) : (rim T).card=3 := by simp [rim]
theorem away_iff : y∉rim T ↔ Out T y := by simp [mem_rim,Out]
theorem ring_size (T : Tri G) (x : Fin n) : (ring T x).card=(off T x).card+1 := by
  have h : x∉off T x := fun e=>G.loopless _ (mem_off.mp e).2
  exact Finset.card_insert_of_notMem h

theorem ring_out (hx : Out T x) (e : y∈ring T x) : Out T y := by
  rcases Finset.mem_insert.mp e with rfl|p
  · exact hx
  exact (mem_off.mp p).1

theorem split (T : Tri G) (x : Fin n) :
    (off T x).card+(row G x ∩ rim T).card=load G x := by
  rw [←row_size]
  have same : row G x ∩ rim T=(row G x).filter (fun y=>¬Out T y) := by
    ext y
    simp only [Finset.mem_inter,Finset.mem_filter,←away_iff,not_not]
  rw [same]
  exact Finset.card_filter_add_card_filter_not _

variable (bd : Floor G δ)
include bd

theorem off_lower (T : Tri G) (x : Fin n) : δ≤(off T x).card+3 := by
  have le := Finset.card_le_card (show row G x ∩ rim T ⊆ rim T from Finset.inter_subset_right)
  rw [rim_size] at le
  have := bd.minimum x
  have := split T x
  omega

theorem touch_lower (T : Tri G) (i : Fin 3) : δ≤(off T (T.t i)).card+2 := by
  have mem : T.t i∈rim T := mem_rim.mpr ⟨i,rfl⟩
  have le : row G (T.t i) ∩ rim T ⊆ (rim T).erase (T.t i) := by
    intro x hx
    obtain ⟨edge,core⟩ := Finset.mem_inter.mp hx
    exact Finset.mem_erase.mpr ⟨(ne (mem_row.mp edge)).symm,core⟩
  have up := Finset.card_le_card le
  rw [Finset.card_erase_of_mem mem,rim_size] at up
  have := bd.minimum (T.t i)
  have := split T (T.t i)
  omega

theorem pluck (T : Tri G) (i : Fin 3) (S : Finset (Fin n)) (cap : S.card≤3) :
    ∃ x,Touch T i x ∧ x∉S := by
  by_contra! fail
  have sub : off T (T.t i) ⊆ S := fun _ h=>fail _ (off_touch.mp h)
  have := Finset.card_le_card sub
  have := touch_lower bd T i
  have := bd.stock
  omega

theorem deeper (T : Tri G) (x : Fin n) : ∃ y,Out T y ∧ G.Adj x y := by
  have := off_lower bd T x
  have := bd.stock
  obtain ⟨y,e⟩ := Finset.card_pos.mp (show 0<(off T x).card by omega)
  exact ⟨y,mem_off.mp e⟩

theorem second_large (hx : Touch T i x) (hy : Out T y) (e : G.Adj x y) :
    δ≤(ring T y).card := by
  have le : row G y ∩ rim T ⊆ {T.t i} := by
    intro z hz
    obtain ⟨link,core⟩ := Finset.mem_inter.mp hz
    obtain ⟨j,rfl⟩ := mem_rim.mp core
    by_cases same : i=j
    · rw [same]
      exact Finset.mem_singleton_self _
    exact (gap1 bd same hx ⟨hy,G.symmetric (mem_row.mp link)⟩ e).elim
  have up := Finset.card_le_card le
  rw [Finset.card_singleton] at up
  have := bd.minimum y
  have := split T y
  rw [ring_size]
  omega

theorem second_apart (ij : i≠j) (hx : Touch T i x) (hy : Touch T j y) (xy : x≠y)
    {u v : Fin n} (hu : Out T u) (hv : Out T v) (xu : G.Adj x u) (yv : G.Adj y v) :
    Disjoint (ring T u) (ring T v) := by
  apply Finset.disjoint_left.mpr
  intro z left right
  rcases Finset.mem_insert.mp left with rfl|a <;> rcases Finset.mem_insert.mp right with b|b
  · exact gap2 bd ij hx hy xy hu xu (b.symm ▸ yv)
  · exact gap3 bd ij hx hy xy hu hv xu yv (G.symmetric (mem_off.mp b).2)
  · exact gap3 bd ij hx hy xy hu hv xu yv (b ▸ (mem_off.mp a).2)
  exact gap4 bd ij hx hy xy hu hv (mem_off.mp a).1 xu yv (mem_off.mp a).2 (mem_off.mp b).2

omit bd in
theorem pack {ι : Type} [Fintype ι] {k : Nat} (T : Tri G)
    (f : ι→Finset (Fin n))
    (outside : ∀ i,∀ x∈f i,Out T x)
    (apart : ∀ i j,i≠j→Disjoint (f i) (f j))
    (large : ∀ i,k≤(f i).card) : 3+Fintype.card ι*k≤n := by
  have separate : (↑(Finset.univ : Finset ι) : Set ι).PairwiseDisjoint f := fun i _ j _=>apart i j
  have total : Finset.univ.biUnion f ⊆ (rim T)ᶜ := by
    intro x h
    obtain ⟨i,_,hi⟩ := Finset.mem_biUnion.mp h
    exact Finset.mem_compl.mpr (away_iff.mpr (outside i x hi))
  have count := Finset.card_le_card total
  rw [Finset.card_biUnion separate] at count
  have sum := Finset.sum_le_sum (s:=(Finset.univ : Finset ι)) (fun i _=>large i)
  rw [Finset.sum_const,Nat.nsmul_eq_mul,Finset.card_univ] at sum
  have tot : (rim T).card+(rim T)ᶜ.card=n := by simp
  rw [rim_size] at tot
  omega

#print axioms pack
#print axioms second_apart
end Erdos556External.C7TriangleRows
