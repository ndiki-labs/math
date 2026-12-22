module
import all RamseyC9.Cycle10Core

namespace RamseyC9

/-- Advance by a given number of positions in the cyclic order. -/
def cycleStep (i : Fin m) (length : Nat) : Fin m :=
  ⟨(i.val + length) % m, Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)⟩

def TwoColouring.MonochromaticCycle (paint : TwoColouring n) (length : Nat) : Prop :=
  ∃ vertices : Fin length → Fin n, Function.Injective vertices ∧
    ∃ colour : Bool, ∀ i, paint (vertices i) (vertices (cycleStep i 1)) = colour

theorem TwoColouring.monochromaticCycle_nine (paint : TwoColouring n) :
    paint.MonochromaticCycle 9 ↔ paint.MonochromaticC9 := Iff.rfl

theorem TwoColouring.monochromaticCycle_ten (paint : TwoColouring n) :
    paint.MonochromaticCycle 10 ↔ paint.MonochromaticC10 := Iff.rfl

theorem cycleStep_add (a : Fin m) (x y : Nat) :
    cycleStep (cycleStep a x) y = cycleStep a (x + y) := by
  apply Fin.ext
  change ((a.val + x) % m + y) % m = (a.val + (x + y)) % m
  rw [Nat.mod_add_mod, Nat.add_assoc]

theorem cycleStep_period (a : Fin m) : cycleStep a m = a := by
  apply Fin.ext
  change (a.val + m) % m = a.val
  rw [Nat.add_mod_right, Nat.mod_eq_of_lt a.isLt]

theorem cycleRotation_injective (a : Fin m) :
    Function.Injective fun j : Fin m => cycleStep a j.val := by
  intro i j h
  have hval := congrArg Fin.val (congrArg (fun k => cycleStep k (m - a.val)) h)
  simp only [cycleStep, Nat.mod_add_mod] at hval
  have hshift (u : Nat) : a.val + u + (m - a.val) = m + u := by omega
  rw [hshift i.val, hshift j.val, Nat.add_mod_left, Nat.add_mod_left,
    Nat.mod_eq_of_lt i.isLt, Nat.mod_eq_of_lt j.isLt] at hval
  exact Fin.ext hval

/-- A chord of jump `jump` cuts off the complementary arc of length
`length - jump`. That arc and the chord form the shorter cycle. -/
private theorem TwoColouring.cycle_of_chord (paint : TwoColouring n)
    (vertices : Fin length → Fin n) (hinj : Function.Injective vertices)
    (hcycle : ∀ i, paint (vertices i) (vertices (cycleStep i 1)) = c)
    (a : Fin length) (jump small : Nat) (hjump : 0 < jump)
    (hsize : jump + small = length + 1)
    (hchord : paint (vertices a) (vertices (cycleStep a jump)) = c) :
    paint.MonochromaticCycle small := by
  let index (i : Fin small) := cycleStep a (jump + i.val)
  refine ⟨vertices ∘ index, ?_, c, ?_⟩
  · intro i j heq
    let start := cycleStep a jump
    have h : cycleStep start i.val = cycleStep start j.val := by
      simpa only [Function.comp_apply, index, start, cycleStep_add] using hinj heq
    have hzip : small ≤ length := by omega
    have hi : (Fin.castLE hzip i : Fin length) = Fin.castLE hzip j :=
      cycleRotation_injective start h
    exact Fin.ext (congrArg (fun t : Fin length => t.val) hi)
  · intro i
    change paint (vertices (index i)) (vertices (index (cycleStep i 1))) = c
    by_cases h : i.val + 1 < small
    · have hnext : (cycleStep i 1).val = i.val + 1 := Nat.mod_eq_of_lt h
      have hstep : index (cycleStep i 1) = cycleStep (index i) 1 := by
        simp only [index, cycleStep_add, hnext, Nat.add_assoc]
      rw [hstep]
      exact hcycle _
    · have hlast : i.val + 1 = small := by omega
      have hnext : (cycleStep i 1).val = 0 := by
        change (i.val + 1) % small = 0
        rw [hlast, Nat.mod_self]
      have hstart : index (cycleStep i 1) = cycleStep a jump := by
        simp [index, hnext]
      have hfinish : index i = a := by
        have hturn : jump + i.val = length := by omega
        simp only [index, hturn, cycleStep_period]
      rw [hstart, hfinish]
      exact hchord

private theorem TwoColouring.opposite_chord (paint : TwoColouring n)
    (vertices : Fin length → Fin n) (hinj : Function.Injective vertices)
    (hcycle : ∀ i, paint (vertices i) (vertices (cycleStep i 1)) = c)
    (a : Fin length) (jump small : Nat) (hjump : 0 < jump)
    (hsize : jump + small = length + 1) (hno : ¬ paint.MonochromaticCycle small) :
    paint (vertices a) (vertices (cycleStep a jump)) = !c := by
  have hne : paint (vertices a) (vertices (cycleStep a jump)) ≠ c :=
    fun h => hno (paint.cycle_of_chord vertices hinj hcycle a jump small hjump hsize h)
  cases c <;> cases h : paint (vertices a) (vertices (cycleStep a jump)) <;> simp_all

private theorem TwoColouring.no_long_cycle_of_chord_pattern (paint : TwoColouring n)
    (hsym : ∀ u v, paint u v = paint v u)
    (h9 : ¬ paint.MonochromaticC9) (h10 : ¬ paint.MonochromaticC10)
    (jump9 jump10 : Nat) (hjump9 : 0 < jump9) (hjump10 : 0 < jump10)
    (hsize9 : jump9 + 9 = length + 1) (hsize10 : jump10 + 10 = length + 1)
    (word : Fin 9 → Fin length) (hinj : Function.Injective word)
    (hpattern : ∀ i, let a := word i; let b := word (cycleStep i 1);
      cycleStep a jump9 = b ∨ cycleStep b jump9 = a ∨
      cycleStep a jump10 = b ∨ cycleStep b jump10 = a) :
    ¬ paint.MonochromaticCycle length := by
  rintro ⟨vertices, hinj', c, hcycle⟩
  have chord9 (a : Fin length) := paint.opposite_chord vertices hinj' hcycle a jump9 9
    hjump9 hsize9 (fun h => h9 (paint.monochromaticCycle_nine.mp h))
  have chord10 (a : Fin length) := paint.opposite_chord vertices hinj' hcycle a jump10 10
    hjump10 hsize10 (fun h => h10 (paint.monochromaticCycle_ten.mp h))
  apply h9
  refine paint.monochromaticCycle_nine.mp ⟨vertices ∘ word, hinj'.comp hinj, !c, ?_⟩
  intro i
  change paint (vertices (word i)) (vertices (word (cycleStep i 1))) = !c
  rcases hpattern i with h | h | h | h
  · rw [← h]
    exact chord9 _
  · rw [hsym, ← h]
    exact chord9 _
  · rw [← h]
    exact chord10 _
  · rw [hsym, ← h]
    exact chord10 _

private def word11 (i : Fin 9) : Fin 11 := ([0, 3, 6, 8, 10, 1, 4, 7, 9] : List (Fin 11))[i.val]'(by exact i.isLt)

private def word12 (i : Fin 9) : Fin 12 :=
  ([0, 4, 7, 11, 2, 6, 9, 5, 8] : List (Fin 12))[i.val]'(by exact i.isLt)

private def word13 (i : Fin 9) : Fin 13 :=
  ([0, 4, 8, 12, 7, 11, 6, 1, 5] : List (Fin 13))[i.val]'(by exact i.isLt)

theorem TwoColouring.no_cycle_eleven (paint : TwoColouring n)
    (hsym : ∀ u v, paint u v = paint v u)
    (h9 : ¬ paint.MonochromaticC9) (h10 : ¬ paint.MonochromaticC10) :
    ¬ paint.MonochromaticCycle 11 :=
  paint.no_long_cycle_of_chord_pattern hsym h9 h10 3 2 (by decide) (by decide)
    rfl rfl word11 (show ∀ i j, word11 i = word11 j → i = j by decide) (by decide)

theorem TwoColouring.no_cycle_twelve (paint : TwoColouring n)
    (hsym : ∀ u v, paint u v = paint v u)
    (h9 : ¬ paint.MonochromaticC9) (h10 : ¬ paint.MonochromaticC10) :
    ¬ paint.MonochromaticCycle 12 :=
  paint.no_long_cycle_of_chord_pattern hsym h9 h10 4 3 (by decide) (by decide)
    rfl rfl word12 (show ∀ i j, word12 i = word12 j → i = j by decide) (by decide)

theorem TwoColouring.no_cycle_thirteen (paint : TwoColouring n)
    (hsym : ∀ u v, paint u v = paint v u)
    (h9 : ¬ paint.MonochromaticC9) (h10 : ¬ paint.MonochromaticC10) :
    ¬ paint.MonochromaticCycle 13 :=
  paint.no_long_cycle_of_chord_pattern hsym h9 h10 5 4 (by decide) (by decide)
    rfl rfl word13 (show ∀ i j, word13 i = word13 j → i = j by decide) (by decide)

theorem TwoColouring.no_cycle_from_nine_through_thirteen (paint : TwoColouring n)
    (hsym : ∀ u v, paint u v = paint v u)
    (h9 : ¬ paint.MonochromaticC9) (h10 : ¬ paint.MonochromaticC10)
    (hlo : 9 ≤ length) (hhi : length ≤ 13) :
    ¬ paint.MonochromaticCycle length := by
  have hcases : length = 9 ∨ length = 10 ∨ length = 11 ∨ length = 12 ∨ length = 13 := by omega
  rcases hcases with rfl | rfl | rfl | rfl | rfl
  · exact fun h => h9 (paint.monochromaticCycle_nine.mp h)
  · exact fun h => h10 (paint.monochromaticCycle_ten.mp h)
  · exact paint.no_cycle_eleven hsym h9 h10
  · exact paint.no_cycle_twelve hsym h9 h10
  · exact paint.no_cycle_thirteen hsym h9 h10

def LongCycleRamsey13 : Prop :=
  ∀ (paint : TwoColouring 13), (∀ u v, paint u v = paint v u) →
    ∃ length, 9 ≤ length ∧ length ≤ 13 ∧ paint.MonochromaticCycle length

theorem cycle10_ramsey13_of_long_cycle (hlong : LongCycleRamsey13) : Cycle10Ramsey13 := by
  intro paint hsym h9
  obtain ⟨length, hlo, hhi, hcycle⟩ := hlong paint hsym
  exact Classical.byContradiction fun h10 =>
    paint.no_cycle_from_nine_through_thirteen hsym h9 h10 hlo hhi hcycle

#print axioms TwoColouring.no_cycle_eleven
#print axioms TwoColouring.no_cycle_twelve
#print axioms TwoColouring.no_cycle_thirteen
#print axioms cycle10_ramsey13_of_long_cycle

end RamseyC9
