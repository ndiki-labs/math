module
import all C7NoGift
import all C7OuterSeparate
namespace Erdos556External.C7OuterGift
open RamseyC9 ExteriorBlockReduction C7CorePeel C7CoreSides C7CoreContacts C7CorePaths C7CoreTransfer
open C7CoreExclusion C7CoreExpand C7CoreSecond C7OuterGrid C7OuterCross C7OuterSeparate C7NoGift
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 26000
open scoped Classical

variable {G : Graph 25} {A B : Finset (Fin 25)}
abbrev Stable (G : Graph 25) (A : Finset (Fin 25)) := ∀ x∈A,∀ y∈A,¬G.Adj x y
noncomputable def quiet (G : Graph 25) (A : Finset (Fin 25)) :=
  Finset.univ.filter (fun x=>∀ y∈A,¬G.Adj x y)
@[simp] theorem quiet_mem {x : Fin 25} : x∈quiet G A ↔ ∀ y∈A,¬G.Adj x y := by
  simp [quiet]
theorem inside (st : Stable G A) : A ⊆ quiet G A := fun _ h=>quiet_mem.mpr (st _ h)

variable (nogift : NoGift G)
include nogift

theorem bound (st : Stable G A) (ten : 10≤A.card) : (quiet G A).card≤12 := by
  by_contra! large
  obtain ⟨I,sub,size⟩ := Finset.exists_subset_card_eq ten
  have cap : 3≤(quiet G A \ I).card := by
    rw [Finset.card_sdiff_of_subset (sub.trans (inside st))]
    omega
  obtain ⟨J,inc,amount⟩ := Finset.exists_subset_card_eq cap
  have dis : Disjoint I J := Finset.disjoint_left.mpr (fun {_} h k=>(Finset.mem_sdiff.mp (inc k)).2 h)
  have clear (y : Fin 25) (hy : y∈J) : ∀ x∈I,¬G.Adj y x :=
    fun x hx=>quiet_mem.mp (Finset.mem_sdiff.mp (inc hy)).1 x (sub hx)
  apply nogift I J (by omega) amount dis (fun x hx y hy=>st _ (sub hx) _ (sub hy))
  · intro y hy
    have empty : I.filter (G.Adj y)=∅ := by
      apply Finset.eq_empty_of_forall_notMem
      intro x hx
      exact clear y hy _ (Finset.mem_filter.mp hx).1 (Finset.mem_filter.mp hx).2
    simp [empty]
  intro x hx all
  obtain ⟨y,hy⟩ := Finset.card_pos.mp (show 0<J.card by omega)
  exact (clear _ hy _ hx (G.symmetric (all y hy))).elim

theorem limited (st : Stable G A) : A.card≤12 := by
  by_cases ten : 10≤A.card
  · exact (Finset.card_le_card (inside st)).trans (bound nogift st ten)
  omega

theorem dozen (st : Stable G A) (twelve : A.card=12) (x : Fin 25) (outside : x∉A) :
    2≤(contacts G A x).card := by
  by_contra! one
  let J := A \ contacts G A x
  have card : 10≤J.card := by
    unfold J
    rw [Finset.card_sdiff_of_subset (show contacts G A x ⊆ A from Finset.filter_subset _ _)]
    omega
  have sub : J ⊆ A := Finset.sdiff_subset
  have stable : Stable G J := fun _ hx _ hy=>st _ (sub hx) _ (sub hy)
  have large : insert x A ⊆ quiet G J := by
    intro y hy
    apply quiet_mem.mpr
    intro z hz
    rcases Finset.mem_insert.mp hy with rfl|a
    · exact fun e=>(Finset.mem_sdiff.mp hz).2 (member.mpr ⟨sub hz,e⟩)
    exact st _ a _ (sub hz)
  have cap := (Finset.card_le_card large).trans (bound nogift stable card)
  rw [Finset.card_insert_of_notMem outside] at cap
  omega

theorem sides (sa : Stable G A) (sb : Stable G B) (ten : 10≤A.card) (ten' : 10≤B.card)
    (avoid : ∀ z,Away A B z→∀ x∈A,∀ y∈B,G.Adj x z→G.Adj y z→False) : False := by
  have cover : quiet G A ∪ quiet G B=Finset.univ := by
    apply Finset.eq_univ_of_forall
    intro z
    by_contra n
    have left : z∉quiet G A := fun h=>n (Finset.mem_union_left _ h)
    have right : z∉quiet G B := fun h=>n (Finset.mem_union_right _ h)
    have out : Away A B z := ⟨fun h=>left (inside sa h),fun h=>right (inside sb h)⟩
    simp only [quiet_mem] at left right
    push Not at left right
    obtain ⟨x,hx,zx⟩ := left
    obtain ⟨y,hy,zy⟩ := right
    exact avoid z out x hx y hy (G.symmetric zx) (G.symmetric zy)
  have sum := Finset.card_union_le (quiet G A) (quiet G B)
  rw [cover,Finset.card_univ,Fintype.card_fin] at sum
  have := bound nogift sa ten
  have := bound nogift sb ten'
  omega

#print axioms sides
#print axioms dozen
end Erdos556External.C7OuterGift
