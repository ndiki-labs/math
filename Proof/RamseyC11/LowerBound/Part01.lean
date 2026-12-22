module
import all RamseyC9.Statement
import all RamseyC9.ColourGraphs

section
namespace RamseyC11.FourBlock

open RamseyC9 (EdgeColouring)

/-- The successor in a cyclic ordering, including the closing edge. -/
def next (i : Fin length) : Fin length :=
  ⟨(i.val + 1) % length, Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)⟩

def MonochromaticCycle (length : Nat) (colour : EdgeColouring n) : Prop :=
  ∃ vertices : Fin length → Fin n, Function.Injective vertices ∧
    ∃ c : Fin 3, ∀ i, colour (vertices i) (vertices (next i)) = c

def HasRamseyProperty (length n : Nat) : Prop :=
  ∀ colour : EdgeColouring n,
    (∀ u v, colour u v = colour v u) → MonochromaticCycle length colour

private def block {size : Nat} (v : Fin (4 * size)) : Nat := v.val / size
private def half {size : Nat} (v : Fin (4 * size)) : Nat := v.val / (size * 2)

/-- Colour 0 stays in a block. Colour 1 crosses blocks within each half,
and colour 2 crosses between the two halves. -/
def colouring (size : Nat) (u v : Fin (4 * size)) : Fin 3 :=
  if block u = block v then 0 else if half u = half v then 1 else 2

theorem colouring_symmetric (size : Nat) (u v : Fin (4 * size)) :
    colouring size u v = colouring size v u := by
  simp only [colouring, eq_comm (a := block u) (b := block v),
    eq_comm (a := half u) (b := half v)]

private theorem next_of_not_last (i : Fin length) (hi : i.val + 1 < length) :
    next i = ⟨i.val + 1, hi⟩ := Fin.ext (Nat.mod_eq_of_lt hi)

private theorem eq_at_start (f : Fin length → Nat) (hpos : 0 < length)
    (h : ∀ i, f i = f (next i)) : ∀ i, f i = f ⟨0, hpos⟩ := by
  have walk (j : Nat) (hj : j < length) : f ⟨j, hj⟩ = f ⟨0, hpos⟩ := by
    induction j with
    | zero => rfl
    | succ j ih =>
      let i : Fin length := ⟨j, by omega⟩
      have step := h i
      rw [next_of_not_last i hj] at step
      exact step.symm.trans (ih i.isLt)
  intro i
  exact walk i.val i.isLt

private theorem no_alternating_cycle (f : Fin length → Nat) (hodd : length % 2 = 1)
    (hbit : ∀ i, f i ≤ 1) (h : ∀ i, f i ≠ f (next i)) : False := by
  have hpos : 0 < length := by omega
  let start : Fin length := ⟨0, hpos⟩
  have twoSteps (j : Nat) (hj : j + 2 < length) :
      f ⟨j, by omega⟩ = f ⟨j + 2, hj⟩ := by
    let a : Fin length := ⟨j, by omega⟩
    let b : Fin length := ⟨j + 1, by omega⟩
    let c : Fin length := ⟨j + 2, hj⟩
    have h₁ := h a
    have h₂ := h b
    rw [next_of_not_last a b.isLt] at h₁
    rw [next_of_not_last b c.isLt] at h₂
    change f a ≠ f b at h₁
    change f b ≠ f c at h₂
    change f a = f c
    have ha := hbit a
    have hb := hbit b
    have hc := hbit c
    omega
  have evenIndex (j : Nat) (hj : 2 * j < length) :
      f ⟨2 * j, hj⟩ = f start := by
    induction j with
    | zero => rfl
    | succ j ih =>
      have step := twoSteps (2 * j) (by omega)
      have hs : (⟨2 * j + 2, by omega⟩ : Fin length) = ⟨2 * (j + 1), hj⟩ :=
        Fin.ext (by change 2 * j + 2 = 2 * (j + 1); omega)
      rw [hs] at step
      exact step.symm.trans (ih (by omega))
  let last : Fin length := ⟨length - 1, by omega⟩
  have hl : (⟨2 * (length / 2), by omega⟩ : Fin length) = last :=
    Fin.ext (by change 2 * (length / 2) = length - 1; omega)
  have close : next last = start := Fin.ext (by
    change (length - 1 + 1) % length = 0
    rw [show length - 1 + 1 = length by omega, Nat.mod_self])
  have same := evenIndex (length / 2) (by omega)
  rw [hl] at same
  exact h last (close.symm ▸ same)

private theorem no_injection (f : Fin length → Fin size) (hf : Function.Injective f)
    (hsize : size < length) : False := by
  have hn : ((List.finRange length).map f).Nodup := by
    apply List.pairwise_map.mpr
    exact (List.nodup_finRange length).imp (fun hne heq => hne (hf heq))
  have hs : (List.finRange length).map f ⊆ List.finRange size := by
    intro x _
    exact List.mem_finRange x
  have h := hn.length_le_of_subset hs
  simp at h
  omega

private theorem block_lt_four {size : Nat} (hsize : 0 < size) (v : Fin (4 * size)) :
    block v < 4 :=
  (Nat.div_lt_iff_lt_mul hsize).mpr v.isLt

private theorem block_div_two (v : Fin (4 * size)) : block v / 2 = half v := by
  simp only [block, half, Nat.div_div_eq_div_mul]

/-- Four blocks of equal size avoid every odd cycle longer than a block.
The other two colour classes are bipartite. -/
theorem colouring_avoids (size length : Nat) (hsize : 0 < size) (hlength : size < length)
    (hodd : length % 2 = 1) : ¬ MonochromaticCycle length (colouring size) := by
  rintro ⟨v, hv, c, hc⟩
  by_cases h₀ : c = 0
  · have edges : ∀ i, block (v i) = block (v (next i)) := by
      intro i
      have h := hc i
      rw [h₀] at h
      by_cases heq : block (v i) = block (v (next i))
      · exact heq
      · simp only [colouring, ite_eq_right heq] at h
        split at h <;> contradiction
    have sameBlock := eq_at_start (fun i => block (v i)) (by omega) edges
    let offset (i : Fin length) : Fin size := ⟨(v i).val % size, Nat.mod_lt _ hsize⟩
    apply no_injection offset _ hlength
    intro i j h
    apply hv
    apply Fin.ext
    have hrem := congrArg Fin.val h
    have hblock := (sameBlock i).trans (sameBlock j).symm
    change (v i).val % size = (v j).val % size at hrem
    change (v i).val / size = (v j).val / size at hblock
    have hi := Nat.mod_add_div (v i).val size
    rw [hrem, hblock] at hi
    exact hi.symm.trans (Nat.mod_add_div (v j).val size)
  · by_cases h₁ : c = 1
    · apply no_alternating_cycle (fun i => block (v i) % 2) hodd
      · intro i
        omega
      · intro i
        have h := hc i
        rw [h₁] at h
        unfold colouring at h
        split at h
        · contradiction
        · rename_i differentBlocks
          split at h
          · rename_i sameHalf
            rw [← block_div_two, ← block_div_two] at sameHalf
            change block (v i) % 2 ≠ block (v (next i)) % 2
            omega
          · contradiction
    · have h₂ : c = 2 := by
        apply Fin.ext
        have hc₀ : c.val ≠ 0 := fun eq => h₀ (Fin.ext eq)
        have hc₁ : c.val ≠ 1 := fun eq => h₁ (Fin.ext eq)
        have hlt := c.isLt
        change c.val = 2
        omega
      apply no_alternating_cycle (fun i => half (v i)) hodd
      · intro i
        have hblock := block_lt_four hsize (v i)
        change half (v i) ≤ 1
        rw [← block_div_two]
        omega
      · intro i
        have h := hc i
        rw [h₂] at h
        unfold colouring at h
        split at h
        · contradiction
        · split at h
          · contradiction
          · assumption

/-- Restrict the avoiding colouring to any smaller complete graph. -/
theorem no_ramsey_through (size length n : Nat) (hsize : 0 < size) (hlength : size < length)
    (hodd : length % 2 = 1) (hn : n ≤ 4 * size) : ¬ HasRamseyProperty length n := by
  intro allColourings
  let embed (v : Fin n) : Fin (4 * size) := ⟨v.val, Nat.lt_of_lt_of_le v.isLt hn⟩
  obtain ⟨v, hv, c, hc⟩ := allColourings (fun x y => colouring size (embed x) (embed y))
    (fun x y => colouring_symmetric size (embed x) (embed y))
  apply colouring_avoids size length hsize hlength hodd
  refine ⟨embed ∘ v, ?_, c, hc⟩
  intro i j h
  exact hv (Fin.ext (congrArg (fun x : Fin (4 * size) => x.val) h))

end RamseyC11.FourBlock
end

section
namespace RamseyC11

abbrev EdgeColouring := RamseyC9.EdgeColouring

abbrev next (i : Fin 11) : Fin 11 := FourBlock.next i

theorem next_last : next (Fin.last 10) = 0 := rfl

theorem ne_next (i : Fin 11) : i ≠ next i := by
  intro h
  have heq := congrArg Fin.val h
  change i.val = (i.val + 1) % 11 at heq
  have hi := i.isLt
  omega

/-- A monochromatic 11-cycle consists of eleven distinct vertices, with the
same colour on each consecutive edge and on the closing edge. -/
def MonochromaticC11 (colour : EdgeColouring n) : Prop :=
  ∃ vertices : Fin 11 → Fin n, Function.Injective vertices ∧
    ∃ c : Fin 3, ∀ i, colour (vertices i) (vertices (next i)) = c

/-- A cycle in the simple graph uses edges between distinct vertices.
Edges between nonconsecutive vertices are unrestricted. -/
def ContainsC11 (G : RamseyC9.Graph n) : Prop :=
  ∃ vertices : Fin 11 → Fin n, Function.Injective vertices ∧
    ∀ i, G.Adj (vertices i) (vertices (next i))

/-- A monochromatic cycle is precisely a cycle in one of the colour graphs. -/
theorem monochromatic_iff_colour_graph (colour : EdgeColouring n)
    (hsym : ∀ u v, colour u v = colour v u) :
    MonochromaticC11 colour ↔ ∃ c, ContainsC11 (RamseyC9.colourGraph colour hsym c) := by
  constructor
  · rintro ⟨vertices, hinj, c, hc⟩
    exact ⟨c, vertices, hinj, fun i => ⟨fun h => ne_next i (hinj h), hc i⟩⟩
  · rintro ⟨c, vertices, hinj, hc⟩
    exact ⟨vertices, hinj, c, fun i => (hc i).2⟩

/-- Symmetry represents an edge colouring of the undirected complete graph.
The cycle condition only reads colours on pairs of distinct vertices. -/
def HasRamseyProperty (n : Nat) : Prop :=
  ∀ colour : EdgeColouring n, (∀ u v, colour u v = colour v u) → MonochromaticC11 colour

/-- The least order at which every three-colouring has a monochromatic 11-cycle. -/
def IsRamseyNumber (n : Nat) : Prop :=
  HasRamseyProperty n ∧ ∀ m < n, ¬ HasRamseyProperty m

end RamseyC11
end

section
namespace RamseyC11

/-- The four-block construction on forty vertices, with blocks of size ten. -/
def colouring40 (u v : Fin 40) : Fin 3 := FourBlock.colouring 10 u v

theorem colouring40_symmetric (u v : Fin 40) : colouring40 u v = colouring40 v u :=
  FourBlock.colouring_symmetric 10 u v

theorem colouring40_avoids_c11 : ¬ MonochromaticC11 colouring40 :=
  FourBlock.colouring_avoids 10 11 (by decide) (by decide) (by decide)

/-- Restricting the avoiding colouring gives the lower bound at all smaller orders. -/
theorem no_ramsey_through_40 (n : Nat) (hn : n ≤ 40) : ¬ HasRamseyProperty n :=
  FourBlock.no_ramsey_through 10 11 n (by decide) (by decide) (by decide) hn

theorem ramsey_number_lower_bound {n : Nat} (h : IsRamseyNumber n) : 41 ≤ n := by
  have hn : ¬ n ≤ 40 := fun hle => no_ramsey_through_40 n hle h.1
  omega

/-- The upper bound at order 41 is the remaining obligation for the equality. -/
theorem ramsey_number_iff_upper_bound : IsRamseyNumber 41 ↔ HasRamseyProperty 41 :=
  ⟨And.left, fun h => ⟨h, fun n hn => no_ramsey_through_40 n (by omega)⟩⟩

#print axioms colouring40_avoids_c11
#print axioms no_ramsey_through_40
#print axioms ramsey_number_lower_bound
#print axioms ramsey_number_iff_upper_bound

end RamseyC11
end
