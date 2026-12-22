module
import all C64CrossTail

/-! Private Erdős #556 collaboration under Christian Hissibini.
Construct the nine-edge path in the shore of 61 actual vertices. -/
namespace Erdos556External.C64ShortShore

open RamseyC9 Finset
open scoped Classical BigOperators
set_option autoImplicit false

private theorem degree_card {n : Nat} (G : Graph n) (B : Finset (Fin n)) (x : Fin n) :
    G.degreeIn B.toList x = (B.filter (G.Adj x)).card := by
  classical
  unfold Graph.degreeIn
  rw [List.countP_eq_length_filter,←List.toFinset_card_of_nodup (B.nodup_toList.filter _),
    List.toFinset_filter,toList_toFinset]
  simp only [decide_eq_true_eq]

private theorem after_snoc {n d : Nat} {G : Graph n} {a b c : Fin n}
    (P : G.SimplePath d a b) (fresh : ∀ i, P.vertex i ≠ c) (link : G.Adj b c)
    (B : Finset (Fin n)) (onB : ∀ i, P.vertex i ∈ B) (inside : c ∈ B) :
    ∀ i, (P.snoc c fresh link).vertex i ∈ B := by
  intro i
  induction i using Fin.lastCases with
  | last => simpa only [Graph.SimplePath.snoc,Fin.lastCases_last] using inside
  | cast i => simpa only [Graph.SimplePath.snoc,Fin.lastCases_castSucc] using onB i

private theorem next_count {n d : Nat} {G : Graph n} {a b : Fin n}
    (P : G.SimplePath d a b) (B : Finset (Fin n)) :
    G.degreeIn B.toList b - d ≤
      ((B.filter (G.Adj b)) \ (univ.image P.vertex)).card := by
  classical
  let U := univ.image P.vertex
  have sz : U.card = d+1 := by simp only [U,card_image_of_injective _ P.injective,card_univ,Fintype.card_fin]
  have last : b ∈ U := mem_image.mpr ⟨Fin.last d,mem_univ _,P.last⟩
  have stock : U ∩ B.filter (G.Adj b) ⊆ U.erase b := by
    intro x hx
    obtain ⟨onU,possible⟩ := mem_inter.mp hx
    have link := (mem_filter.mp possible).2
    exact mem_erase.mpr ⟨fun same => G.loopless _ (same ▸ link),onU⟩
  have cap := card_le_card stock
  rw [card_erase_of_mem last,sz] at cap
  change G.degreeIn B.toList b - d ≤ ((B.filter (G.Adj b)) \ U).card
  rw [degree_card,card_sdiff]
  omega

private theorem grow {n : Nat} (G : Graph n) (B : Finset (Fin n))
    (minimum : ∀ b ∈ B, 23 ≤ G.degreeIn B.toList b)
    (a : Fin n) (inside : a ∈ B) :
    ∀ d, 1 ≤ d → d ≤ 7 → ∃ b, ∃ P : G.SimplePath d a b, ∀ i, P.vertex i ∈ B := by
  classical
  intro d
  induction d with
  | zero => omega
  | succ d ih =>
    intro positive limit
    by_cases base : d=0
    · subst d
      have edgeCount := minimum a inside
      rw [degree_card] at edgeCount
      obtain ⟨b,available⟩ := card_pos.mp (by omega : 0 < (B.filter (G.Adj a)).card)
      obtain ⟨onB,link⟩ := mem_filter.mp available
      refine ⟨b,Graph.SimplePath.one link,?_⟩
      intro i
      change (if i.val=0 then a else b)∈B
      split <;> assumption
    obtain ⟨b,P,supported⟩ := ih (by omega) (by omega)
    have available := next_count P B
    have one := minimum b (P.last ▸ supported (Fin.last d))
    obtain ⟨c,valid⟩ := card_pos.mp (by omega : 0 < ((B.filter (G.Adj b)) \ (univ.image P.vertex)).card)
    obtain ⟨target,new⟩ := mem_sdiff.mp valid
    obtain ⟨here,link⟩ := mem_filter.mp target
    have fresh (i : Fin (d+1)) : P.vertex i ≠ c :=
      fun same => new (mem_image.mpr ⟨i,mem_univ _,same⟩)
    exact ⟨c,P.snoc c fresh link,after_snoc P fresh link B supported here⟩

theorem path_b59 {n : Nat} (G : Graph n) (B : Finset (Fin n))
    (minimum : ∀ b ∈ B,23 ≤ G.degreeIn B.toList b)
    (a z : Fin n) (inside : a ∈ B) {misses : Nat}
    (contact : 59 ≤ (B.filter (G.Adj z)).card + misses)
    (budget : (EdgeDeficitBudget.missing G).edgeCountIn B.toList + 17*misses ≤ 678) :
    ∃ b, ∃ P : G.SimplePath 9 a b, (∀ i, P.vertex i ∈ B) ∧ G.Adj z b := by
  classical
  obtain ⟨q,P,supported⟩ := grow G B minimum a inside 7 (by decide) (by decide)
  let U := univ.image P.vertex
  let X := (B.filter (G.Adj q)) \ U
  let Y := (B.filter (G.Adj z)) \ U
  have sz : U.card = 8 := by simp only [U,card_image_of_injective _ P.injective,card_univ,Fintype.card_fin]
  have xCount : 16 ≤ X.card := by
    have next := next_count P B
    have lower := minimum q (P.last ▸ supported (Fin.last 7))
    change G.degreeIn B.toList q - 7 ≤ X.card at next
    omega
  have yCount : 51 ≤ Y.card + misses := by
    have small := card_le_card (inter_subset_left : U ∩ B.filter (G.Adj z) ⊆ U)
    rw [sz] at small
    unfold Y
    rw [card_sdiff]
    omega
  have partX : X ⊆ B := fun x hx => (mem_filter.mp (mem_sdiff.mp hx).1).1
  have partY : Y ⊆ B := fun y hy => (mem_filter.mp (mem_sdiff.mp hy).1).1
  obtain ⟨x,hx,y,hy,xy⟩ := C64CrossTail.two_tail_edge52 G B X Y partX partY xCount yCount budget
  obtain ⟨onBX,qx⟩ := mem_filter.mp (mem_sdiff.mp hx).1
  obtain ⟨onBY,zy⟩ := mem_filter.mp (mem_sdiff.mp hy).1
  have freshX (i : Fin 8) : P.vertex i ≠ x :=
    fun eq => (mem_sdiff.mp hx).2 (mem_image.mpr ⟨i,mem_univ _,eq⟩)
  let Q := P.snoc x freshX qx
  have onQ : ∀ i, Q.vertex i ∈ B := after_snoc P freshX qx B supported onBX
  have freshY (i : Fin 9) : Q.vertex i ≠ y := by
    induction i using Fin.lastCases with
    | last =>
      simp only [Q,Graph.SimplePath.snoc,Fin.lastCases_last]
      exact fun same => G.loopless _ (same ▸ xy)
    | cast i =>
      simp only [Q,Graph.SimplePath.snoc,Fin.lastCases_castSucc]
      exact fun eq => (mem_sdiff.mp hy).2 (mem_image.mpr ⟨i,mem_univ _,eq⟩)
  exact ⟨y,Q.snoc y freshY xy,after_snoc Q freshY xy B onQ onBY,zy⟩

#print axioms path_b59

theorem path_b58 {n : Nat} (G : Graph n) (B : Finset (Fin n))
    (minimum : ∀ b ∈ B,23 ≤ G.degreeIn B.toList b)
    (a z : Fin n) (inside : a ∈ B) {misses : Nat}
    (contact : 58 ≤ (B.filter (G.Adj z)).card + misses)
    (budget : (EdgeDeficitBudget.missing G).edgeCountIn B.toList + 17*misses ≤ 610) :
    ∃ b, ∃ P : G.SimplePath 8 a b, (∀ i, P.vertex i ∈ B) ∧ G.Adj z b := by
  classical
  obtain ⟨q,P,supported⟩ := grow G B minimum a inside 6 (by decide) (by decide)
  let U := univ.image P.vertex
  let X := (B.filter (G.Adj q)) \ U
  let Y := (B.filter (G.Adj z)) \ U
  have sz : U.card = 7 := by simp only [U,card_image_of_injective _ P.injective,card_univ,Fintype.card_fin]
  have xCount : 17 ≤ X.card := by
    have next := next_count P B
    have lower := minimum q (P.last ▸ supported (Fin.last 6))
    change G.degreeIn B.toList q - 6 ≤ X.card at next
    omega
  have yCount : 51 ≤ Y.card + misses := by
    have small := card_le_card (inter_subset_left : U ∩ B.filter (G.Adj z) ⊆ U)
    rw [sz] at small
    unfold Y
    rw [card_sdiff]
    omega
  have partX : X ⊆ B := fun x hx => (mem_filter.mp (mem_sdiff.mp hx).1).1
  have partY : Y ⊆ B := fun y hy => (mem_filter.mp (mem_sdiff.mp hy).1).1
  obtain ⟨x,hx,y,hy,xy⟩ := C64CrossTail.two_tail_edge53 G B X Y partX partY xCount yCount budget
  obtain ⟨onBX,qx⟩ := mem_filter.mp (mem_sdiff.mp hx).1
  obtain ⟨onBY,zy⟩ := mem_filter.mp (mem_sdiff.mp hy).1
  have freshX (i : Fin 7) : P.vertex i ≠ x :=
    fun eq => (mem_sdiff.mp hx).2 (mem_image.mpr ⟨i,mem_univ _,eq⟩)
  let Q := P.snoc x freshX qx
  have onQ : ∀ i, Q.vertex i ∈ B := after_snoc P freshX qx B supported onBX
  have freshY (i : Fin 8) : Q.vertex i ≠ y := by
    induction i using Fin.lastCases with
    | last =>
      simp only [Q,Graph.SimplePath.snoc,Fin.lastCases_last]
      exact fun same => G.loopless _ (same ▸ xy)
    | cast i =>
      simp only [Q,Graph.SimplePath.snoc,Fin.lastCases_castSucc]
      exact fun eq => (mem_sdiff.mp hy).2 (mem_image.mpr ⟨i,mem_univ _,eq⟩)
  exact ⟨y,Q.snoc y freshY xy,after_snoc Q freshY xy B onQ onBY,zy⟩

#print axioms path_b58

end Erdos556External.C64ShortShore
