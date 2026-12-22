module
import all RamseyC12.Graph

namespace RamseyC12

abbrev EdgeColouring (n : Nat) := Fin n → Fin n → Fin 3

def colourGraph (colour : EdgeColouring n)
    (hsym : ∀ u v, colour u v = colour v u) (c : Fin 3) : Graph n where
  adj u v := decide (u ≠ v ∧ colour u v = c)
  symm u v := by simp [hsym u v, ne_comm]
  loopless u := by simp

def MonochromaticC12 (colour : EdgeColouring n)
    (hsym : ∀ u v, colour u v = colour v u) : Prop :=
  ∃ c, ContainsC12 (colourGraph colour hsym c)

/-- Partition of a finite list among three colours, with no enumerative oracle. -/
theorem three_colour_partition (xs : List α) (c : α → Fin 3) :
    (xs.filter (fun x => c x = 0)).length +
    (xs.filter (fun x => c x = 1)).length +
    (xs.filter (fun x => c x = 2)).length = xs.length := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    have cases : c x = 0 ∨ c x = 1 ∨ c x = 2 := by
      have := (c x).isLt
      omega
    rcases cases with h | h | h <;> simp [h] at * <;> omega

theorem colourGraph_edgeCount (colour : EdgeColouring n)
    (hsym : ∀ u v, colour u v = colour v u) (c : Fin 3) :
    (colourGraph colour hsym c).edgeCount =
      ((pairs n).filter fun e => colour e.1 e.2 = c).length := by
  unfold Graph.edgeCount
  congr 1
  apply List.filter_congr
  intro e he
  have hlt : e.1 < e.2 := by
    simp only [pairs, List.mem_flatMap, List.mem_map, List.mem_filter] at he
    obtain ⟨u, _, v, ⟨_, hv⟩, rfl⟩ := he
    exact of_decide_eq_true hv
  have hne : e.1 ≠ e.2 := by omega
  simp [colourGraph, hne]

set_option maxRecDepth 4096 in
theorem pairs45_card : (pairs 45).length = 990 := by decide

theorem exists_dense_colour (colour : EdgeColouring 45)
    (hsym : ∀ u v, colour u v = colour v u) :
    ∃ c, 330 ≤ (colourGraph colour hsym c).edgeCount := by
  have hsum := three_colour_partition (pairs 45) (fun e => colour e.1 e.2)
  rw [pairs45_card] at hsum
  by_cases h0 : 330 ≤ (colourGraph colour hsym 0).edgeCount
  · exact ⟨0, h0⟩
  by_cases h1 : 330 ≤ (colourGraph colour hsym 1).edgeCount
  · exact ⟨1, h1⟩
  refine ⟨2, ?_⟩
  simp only [colourGraph_edgeCount] at *
  omega

theorem exists_dense_c12_free_colour (colour : EdgeColouring 45)
    (hsym : ∀ u v, colour u v = colour v u)
    (havoid : ¬ MonochromaticC12 colour hsym) :
    ∃ c, 330 ≤ (colourGraph colour hsym c).edgeCount ∧
      ¬ ContainsC12 (colourGraph colour hsym c) := by
  obtain ⟨c, hd⟩ := exists_dense_colour colour hsym
  exact ⟨c, hd, fun hc => havoid ⟨c, hc⟩⟩

/-- Explicit external obligation: the upper-bound part of R(C12,C12)=17,
expressed with three labels of which one is absent off the diagonal. -/
def TwoColourC12At17 : Prop :=
  ∀ (colour : EdgeColouring 17) (hsym : ∀ u v, colour u v = colour v u)
    (missing : Fin 3), (∀ u v, u ≠ v → colour u v ≠ missing) →
      MonochromaticC12 colour hsym

theorem monochromatic_of_embedding (colour : EdgeColouring n)
    (hsym : ∀ u v, colour u v = colour v u)
    (f : Fin m → Fin n) (hf : Function.Injective f)
    (hc : MonochromaticC12 (fun u v => colour (f u) (f v))
      (fun u v => hsym (f u) (f v))) : MonochromaticC12 colour hsym := by
  obtain ⟨c, cycle, hi, he⟩ := hc
  refine ⟨c, f ∘ cycle, hf.comp hi, ?_⟩
  intro i j hij
  have h := of_decide_eq_true (he i j hij)
  apply decide_eq_true
  exact ⟨fun hsame => h.1 (hf hsame), h.2⟩

theorem no_independent17_of_two_colour (two : TwoColourC12At17)
    (colour : EdgeColouring n) (hsym : ∀ u v, colour u v = colour v u)
    (havoid : ¬ MonochromaticC12 colour hsym) (c : Fin 3) :
    ¬ (colourGraph colour hsym c).HasIndependentSet 17 := by
  rintro ⟨f, hf, he⟩
  apply havoid
  apply monochromatic_of_embedding colour hsym f hf
  apply two _ _ c
  intro u v huv
  have h := he u v
  have hne : f u ≠ f v := fun eq => huv (hf eq)
  simpa [colourGraph, hne] using h

end RamseyC12
