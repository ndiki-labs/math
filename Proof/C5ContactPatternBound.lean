module
import all C5ContactPatternGraph
import all C5SixPositiveWitnesses
import all C5IndependentPositiveAccounting

namespace Erdos556External.C5ContactPatternBound

open RamseyC12 C12ShortCircumference C5NeighbourhoodExterior C5NeighbourhoodBudget C5NeighbourhoodReserve
open C5ContactPatternGraph C5ContactPatternCertificate C5IndependentPositiveAccounting
open scoped BigOperators
set_option autoImplicit false
set_option maxHeartbeats 350000

private theorem positions_lt {i : Nat} (hi : i ∈ positions) : i < 6 := by
  have eq : positions = List.range 6 := rfl
  simpa [eq] using hi

private theorem pair_indices {i j : Nat} (h : (i,j) ∈ C5ContactPatternCertificate.pairs) : i < j ∧ j < 6 := by
  obtain ⟨_, _, use⟩ := List.mem_flatMap.mp h
  obtain ⟨_, some, eq⟩ := List.mem_map.mp use
  rw [Prod.mk.injEq] at eq
  rcases eq with ⟨rfl,rfl⟩
  have info := List.mem_filter.mp some
  exact ⟨of_decide_eq_true info.2, positions_lt info.1⟩

private theorem triple_indices {i j k : Nat} (h : (i,j,k) ∈ triples) : i < j ∧ j < k ∧ k < 6 := by
  obtain ⟨_, _, use⟩ := List.mem_flatMap.mp h
  obtain ⟨_, two, use⟩ := List.mem_flatMap.mp use
  obtain ⟨_, three, eq⟩ := List.mem_map.mp use
  simp only [Prod.mk.injEq] at eq
  rcases eq with ⟨rfl,rfl,rfl⟩
  have jInfo := List.mem_filter.mp two
  have kInfo := List.mem_filter.mp three
  exact ⟨of_decide_eq_true jInfo.2, of_decide_eq_true kInfo.2, positions_lt kInfo.1⟩

private theorem sum_rest (G : Graph 17) (P S : Finset (Fin 17)) (size : P.card = 7) (part : S ⊆ P)
    (cap : ∀ v, G.degree v ≤ 6) :
    (∑ v ∈ P, G.degree v) ≤ (∑ v ∈ S, G.degree v) + 6*(7-S.card) := by
  have rest := Finset.sum_le_card_nsmul (P \ S) G.degree 6 (fun x _ => cap x)
  rw [Finset.card_sdiff_of_subset part, size, nsmul_eq_mul, Nat.mul_comm] at rest
  have tally := Finset.sum_sdiff (f := G.degree) part
  rw [← tally, Nat.add_comm (∑ x ∈ P \ S, G.degree x)]
  exact Nat.add_le_add_left rest _

theorem degree_sum_cap (G : Graph 17) (v : Fin 17) (Z : Layout G v)
    (avoid : ¬ G.ContainsCycle 5) (degree : G.degree v = 6) (maxDegree : ∀ x, G.degree x ≤ 6)
    (pSize : (exterior G v \ zeroRows G v).card = 7)
    (independent : IndependentPositive G v)
    (twice : ∀ z ∈ zeroRows G v, 2 ≤ G.degreeIn (exterior G v \ zeroRows G v).toList z) :
    (∑ x ∈ exterior G v \ zeroRows G v, G.degree x) ≤ 36 := by
  classical
  let P := exterior G v \ zeroRows G v
  let N := near G v
  have nSize : N.card = 6 := (C12AnchorCutBudget.whole G v).trans degree
  have ninety : (zeroRows G v).card = 3 := by rw [Z.cover]; simp [Z.ab,Z.ac,Z.bc]
  obtain ⟨S⟩ := C5SixPositiveWitnesses.select G P (zeroRows G v) Z.key (by rw [pSize]; decide) ninety twice
  let codes := S.vertices.map Z.key
  let pick (i : Nat) : Fin 17 := S.vertices[i]?.getD 0
  have source (i : Nat) (hi : i < 6) : pick i ∈ P := by
    have index : i < S.vertices.length := S.length.symm ▸ hi
    have hf : pick i = S.vertices[i] := by simp [pick, List.getElem?_eq_getElem index]
    rw [hf]
    exact S.inside _ (List.getElem_mem index)
  have distinct (i j : Nat) (hi : i < 6) (hj : j < 6) (neq : i ≠ j) : pick i ≠ pick j := by
    have il : i < S.vertices.length := S.length.symm ▸ hi
    have jl : j < S.vertices.length := S.length.symm ▸ hj
    simp only [pick, List.getElem?_eq_getElem il, List.getElem?_eq_getElem jl, Option.getD_some]
    exact fun eq => neq (S.nodup.getElem_inj_iff.mp eq)
  have code_at (i : Nat) (hi : i < 6) : slice codes i = Z.key (pick i) := by
    have len : i < S.vertices.length := S.length.symm ▸ hi
    have len' : i < codes.length := by simpa [codes] using len
    simp only [slice, pick, List.getElem?_eq_getElem len, List.getElem?_eq_getElem len',
      Option.getD_some, codes, List.getElem_map]
  have numericTwice : twoWitnesses codes = true := by
    apply List.all_eq_true.mpr
    intro z hz
    simp only [zeros, List.mem_cons, List.not_mem_nil, or_false] at hz
    have aZ : Z.a ∈ zeroRows G v := by rw [Z.cover]; simp
    have bZ : Z.b ∈ zeroRows G v := by rw [Z.cover]; simp
    have cZ : Z.c ∈ zeroRows G v := by rw [Z.cover]; simp
    simp only [decide_eq_true_eq, ← List.countP_eq_length_filter, codes, List.countP_map]
    rcases hz with rfl | rfl | rfl
    · simp only [Function.comp_def, Z.hit_a]
      rw [show (fun x => G.adj x Z.a) = G.adj Z.a from funext (fun x => G.symm x Z.a)]
      exact S.twice Z.a aZ
    · simp only [Function.comp_def, Z.hit_b]
      rw [show (fun x => G.adj x Z.b) = G.adj Z.b from funext (fun x => G.symm x Z.b)]
      exact S.twice Z.b bZ
    · simp only [Function.comp_def, Z.hit_c]
      rw [show (fun x => G.adj x Z.c) = G.adj Z.c from funext (fun x => G.symm x Z.c)]
      exact S.twice Z.c cZ
  have free : noCycle Z.triangle codes = true := by
    apply List.all_eq_true.mpr
    rintro ⟨i,j⟩ ij
    obtain ⟨ij, hj⟩ := pair_indices ij
    have hi : i < 6 := by omega
    change (!closes Z.triangle (slice codes i) (slice codes j)) = true
    rw [code_at i hi, code_at j hj, Z.not_closes avoid (source i hi) (source j hj)
      (distinct i j hi hj (by omega))]
    rfl
  have observed := find Z.triangle codes (by simpa [codes] using S.length) S.ordered
    (by
      intro m hm
      obtain ⟨x, _, rfl⟩ := List.mem_map.mp hm
      exact Z.key_bound x) numericTwice free
  have rowInside (x : Fin 17) : row G v x ⊆ N := fun y hy =>
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hy).2.1⟩
  have split (i : Nat) (hi : i < 6) :
      G.degree (pick i) = (row G v (pick i)).card + contacts (slice codes i) := by
    rw [code_at i hi, Z.count]
    exact degree_split G v independent _ (source i hi)
  have separate (i j : Nat) (hi : i < 6) (hj : j < 6) (ij : i ≠ j)
      (edge : conflict Z.triangle (slice codes i) (slice codes j) = true) :
      Disjoint (row G v (pick i)) (row G v (pick j)) := by
    rw [code_at i hi, code_at j hj] at edge
    exact Z.conflict_disjoint avoid (distinct i j hi hj ij) edge
  simp only [witness, Bool.or_eq_true] at observed
  rcases observed with tri | pair
  · obtain ⟨⟨i,j,k⟩, positions, conditions⟩ := List.any_eq_true.mp tri
    obtain ⟨ij,jk,hk⟩ := triple_indices positions
    have hi : i < 6 := by omega
    have hj : j < 6 := by omega
    simp only [tripleWitness, Bool.and_eq_true, decide_eq_true_eq] at conditions
    obtain ⟨⟨⟨ijConf,ikConf⟩,jkConf⟩,contactCap⟩ := conditions
    have apartIJ := separate i j hi hj (by omega) ijConf
    have apartIK := separate i k hi hk (by omega) ikConf
    have apartJK := separate j k hj hk (by omega) jkConf
    have allApart := Finset.disjoint_union_left.mpr ⟨apartIK,apartJK⟩
    have fit := Finset.card_le_card (Finset.union_subset
      (Finset.union_subset (rowInside (pick i)) (rowInside (pick j))) (rowInside (pick k)))
    rw [Finset.card_union_of_disjoint allApart, Finset.card_union_of_disjoint apartIJ, nSize] at fit
    have tripleCap : G.degree (pick i) + G.degree (pick j) + G.degree (pick k) ≤ 12 := by
      rw [split i hi, split j hj, split k hk]
      omega
    let R : Finset (Fin 17) := {pick i,pick j,pick k}
    have pIJ := distinct i j hi hj (by omega)
    have pIK := distinct i k hi hk (by omega)
    have pJK := distinct j k hj hk (by omega)
    have sizeR : R.card = 3 := by simp [R,pIJ,pIK,pJK]
    have rInside : R ⊆ P := by simp [R, Finset.insert_subset_iff, source i hi, source j hj, source k hk]
    have cap := sum_rest G P R pSize rInside maxDegree
    have bill : (∑ x ∈ R, G.degree x) ≤ 12 := by
      change (∑ x ∈ ({pick i,pick j,pick k} : Finset (Fin 17)), G.degree x) ≤ 12
      rw [Finset.sum_insert (by simp [pIJ,pIK]), Finset.sum_pair pJK]
      omega
    rw [sizeR] at cap
    exact cap.trans (by omega)
  · obtain ⟨⟨i,j⟩, first, options⟩ := List.any_eq_true.mp pair
    obtain ⟨⟨k,l⟩, second, conditions⟩ := List.any_eq_true.mp options
    obtain ⟨ij,hj⟩ := pair_indices first
    obtain ⟨kl,hl⟩ := pair_indices second
    have hi : i < 6 := by omega
    have hk : k < 6 := by omega
    simp only [pairWitness, Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne] at conditions
    obtain ⟨⟨⟨⟨⟨⟨ik,il⟩,jk⟩,jl⟩,ijConf⟩,klConf⟩,contactCap⟩ := conditions
    have fitPair (s t : Nat) (hs : s < 6) (ht : t < 6) (diff : s ≠ t)
        (yes : conflict Z.triangle (slice codes s) (slice codes t) = true) :
        (row G v (pick s)).card + (row G v (pick t)).card ≤ 6 := by
      have fit := Finset.card_le_card (Finset.union_subset (rowInside (pick s)) (rowInside (pick t)))
      rw [Finset.card_union_of_disjoint (separate s t hs ht diff yes), nSize] at fit
      exact fit
    have fit1 := fitPair i j hi hj (by omega) ijConf
    have fit2 := fitPair k l hk hl (by omega) klConf
    have fourCap : G.degree (pick i) + G.degree (pick j) + G.degree (pick k) + G.degree (pick l) ≤ 18 := by
      rw [split i hi, split j hj, split k hk, split l hl]
      omega
    let R : Finset (Fin 17) := {pick i,pick j,pick k,pick l}
    have pIJ := distinct i j hi hj (by omega)
    have pIK := distinct i k hi hk ik
    have pIL := distinct i l hi hl il
    have pJK := distinct j k hj hk jk
    have pJL := distinct j l hj hl jl
    have pKL := distinct k l hk hl (by omega)
    have sizeR : R.card = 4 := by simp [R,pIJ,pIK,pIL,pJK,pJL,pKL]
    have rInside : R ⊆ P := by simp [R, Finset.insert_subset_iff, source i hi, source j hj, source k hk, source l hl]
    have cap := sum_rest G P R pSize rInside maxDegree
    have bill : (∑ x ∈ R, G.degree x) ≤ 18 := by
      change (∑ x ∈ ({pick i,pick j,pick k,pick l} : Finset (Fin 17)), G.degree x) ≤ 18
      rw [Finset.sum_insert (by simp [pIJ,pIK,pIL]), Finset.sum_insert (by simp [pJK,pJL]),
        Finset.sum_pair pKL]
      omega
    rw [sizeR] at cap
    exact cap.trans (by omega)

end Erdos556External.C5ContactPatternBound

#print axioms Erdos556External.C5ContactPatternBound.degree_sum_cap
