module
import all C13TerminalSafe

/-! Christian Hissibini, private. The actual safe vertices provide the
two independent-set estimates used in the terminal numerical bound. -/
namespace Erdos556External.C13TerminalStableBudget

open RamseyC12 C12RimSplice C12RostaFrame C13ShortestOddRim
open C12ShortCircumference (relation)
open C13BipartiteBlock (StableCap)
open C13TerminalChain C13TerminalSafe C13TerminalCutNumbers
set_option autoImplicit false

private theorem max_seen (lengths : List Nat) (b : Nat) :
    lengths.foldl max b=b ∨ lengths.foldl max b∈lengths := by
  induction lengths generalizing b with
  | nil => exact Or.inl rfl
  | cons k tail ih =>
    rcases ih (max b k) with eq | atTail
    · by_cases ordered : b≤k
      · rw [List.foldl_cons,eq,max_eq_right ordered]
        exact Or.inr List.mem_cons_self
      rw [List.foldl_cons,eq,max_eq_left (by omega : k≤b)]
      exact Or.inl rfl
    exact Or.inr (List.mem_cons_of_mem _ atTail)

private theorem threshold {n : Nat} (G : Graph n) (T : Finset (Fin n)) (r : Nat)
    (space : r≤T.card) (three : 3≤r)
    (triangle : ∀ x y z,(relation G).Adj x y → (relation G).Adj x z → ¬(relation G).Adj y z) :
    ∃ S⊆T,(if 21≤r then 6 else if 15≤r then 5 else if 10≤r then 4 else
      if 6≤r then 3 else if 3≤r then 2 else 1)≤S.card ∧ Independent G S := by
  by_cases h21 : 21≤r
  · simp only [if_pos h21]
    exact TriangleFreeStableSize.recruit (relation G) triangle 6 T (by
      have x : TriangleFreeStableSize.order 6=21 := rfl
      omega)
  by_cases h15 : 15≤r
  · simp only [if_neg h21,if_pos h15]
    exact TriangleFreeStableSize.recruit (relation G) triangle 5 T (by
      have x : TriangleFreeStableSize.order 5=15 := rfl
      omega)
  by_cases h10 : 10≤r
  · simp only [if_neg h21,if_neg h15,if_pos h10]
    exact TriangleFreeStableSize.recruit (relation G) triangle 4 T (by
      have x : TriangleFreeStableSize.order 4=10 := rfl
      omega)
  by_cases h6 : 6≤r
  · simp only [if_neg h21,if_neg h15,if_neg h10,if_pos h6]
    exact TriangleFreeStableSize.recruit (relation G) triangle 3 T (by
      have x : TriangleFreeStableSize.order 3=6 := rfl
      omega)
  simp only [if_neg h21,if_neg h15,if_neg h10,if_neg h6,if_pos three]
  exact TriangleFreeStableSize.recruit (relation G) triangle 2 T (by
    have x : TriangleFreeStableSize.order 2=3 := rfl
    omega)

theorem augmented {n m : Nat} {G : Graph n} {label : Fin m ↪ Fin n} {lengths : List Nat}
    (chain : Chain G m label lengths) (U : Finset (Fin m))
    (stable : StableCap (relation G) 20) (avoid : ¬G.ContainsCycle 13)
    (small : ∀ k∈lengths,k≤11) (mass : 3≤(lengths.map (fun k=>k-2)).sum)
    (triangle : ∀ x y z,(relation G).Adj x y → (relation G).Adj x z → ¬(relation G).Adj y z)
    (unlinked : Independent (G.induced label label.injective) U)
    (routes : Routes (relation (G.induced label label.injective)) U lengths) :
    U.card+stableNeed lengths≤20 := by
  classical
  obtain ⟨T,space,apart,clear,sets⟩ := reserve chain U avoid small routes
  have full (S : Finset (Fin n)) (within : S⊆T) (safe : Independent G S) : U.card+S.card≤20 := by
    have separate : Disjoint (U.map label) S := (apart.mono_left within).symm
    have node (x y : Fin n) (hx : x∈U.map label) (hy : y∈U.map label) :
        ¬(relation G).Adj x y := by
      obtain ⟨i,hi,rfl⟩ := Finset.mem_map.mp hx
      obtain ⟨j,hj,rfl⟩ := Finset.mem_map.mp hy
      exact unlinked i hi j hj
    have union : Independent G (U.map label∪S) := by
      intro x hx y hy linked
      rcases Finset.mem_union.mp hx with atU | atS <;> rcases Finset.mem_union.mp hy with inU | inS
      · exact node x y atU inU linked
      · exact clear y (within inS) x atU ((relation G).symmetric linked)
      · exact clear x (within atS) y inU linked
      exact safe x atS y inS linked
    have pay := stable _ union
    rw [Finset.card_union_of_disjoint separate,Finset.card_map] at pay
    exact pay
  have high : U.card+(lengths.foldl max 0-1)/2≤20 := by
    rcases max_seen lengths 0 with none | present
    · rw [none]
      simpa using full ∅ (Finset.empty_subset _) (by simp [Independent])
    obtain ⟨S,within,card,independent⟩ := sets _ present
    have pay := full S within independent
    omega
  obtain ⟨S,inside,card,independent⟩ :=
    threshold G T ((lengths.map (fun k=>k-2)).sum) space mass triangle
  have pay := full S inside independent
  let remaining := (lengths.map (fun k=>k-2)).sum
  let required := if 21≤remaining then 6 else if 15≤remaining then 5 else
    if 10≤remaining then 4 else if 6≤remaining then 3 else if 3≤remaining then 2 else 1
  have low : U.card+required≤20 := (Nat.add_le_add_left card _).trans pay
  change U.card+max ((lengths.foldl max 0-1)/2) required≤20
  by_cases use : (lengths.foldl max 0-1)/2≤required
  · rwa [max_eq_right use]
  rwa [max_eq_left (Nat.le_of_lt (Nat.lt_of_not_ge use))]

#print axioms augmented

end Erdos556External.C13TerminalStableBudget
