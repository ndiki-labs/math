module
import all RamseyC11.ColourStability.Part01

import all RamseyC11.Independence.Part01Segment001


section
namespace RamseyC11

open RamseyC9

private def firstGroup (mode : Fin 12) : Nat :=
  if mode.val < 6 then mode.val else
    ([2,2,2,3,3,4] : List Nat)[mode.val-6]?.getD 0

private def secondGroup (mode : Fin 12) : Nat :=
  ([4,5,6,4,5,4] : List Nat)[mode.val-6]?.getD 0

private theorem small_cycle_with_red_connectors {G : Graph n} (mode : Fin 12)
    (f : Fin 8 → Fin n) (Q : Fin 3 → Fin n) (fi : Function.Injective f) (qi : Function.Injective Q)
    (sep : ∀ i j, f i ≠ Q j)
    (miss : ∀ i : Fin 8, ∃ b : Fin 3, ∀ j : Fin 3, firstGroup mode ≤ i.val ∨ j ≠ b → G.Adj (f i) (Q j))
    (within : ∀ i j : Fin 8, i.val ≤ j.val →
      (if mode.val < 6 then i ≠ j else
        (i.val < firstGroup mode ∧ firstGroup mode ≤ j.val ∧ j.val < firstGroup mode + secondGroup mode) ∨
        (firstGroup mode = 2 ∧ i.val = firstGroup mode ∧ j.val = firstGroup mode+1)) →
      G.Adj (f i) (f j)) : ContainsC11 G := by
  classical
  let bad (i : Fin 8) := Classical.choose (miss i)
  let holes (i : Fin 5) := bad (Fin.castLE (by decide : 5 ≤ 8) i)
  let vert := appendFin f Q
  have cap : firstGroup mode ≤ 5 := (show ∀ i : Fin 12, firstGroup i ≤ 5 by decide) mode
  have forward (u v : Fin 11) (uv : u.val ≤ v.val) (e : smallModel mode holes u v = true) :
      G.Adj (vert u) (vert v) := by
    simp only [smallModel,Nat.min_eq_left uv,Nat.max_eq_right uv] at e
    change (if u.val ≥ 8 then false else if v.val ≥ 8 then
        if hu : u.val < 5 then decide (firstGroup mode ≤ u.val ∨ v.val-8 ≠ (holes ⟨u.val,hu⟩).val) else true
      else if mode.val < 6 then u.val != v.val else
        decide ((u.val < firstGroup mode ∧ firstGroup mode ≤ v.val ∧ v.val < firstGroup mode+secondGroup mode) ∨
          (firstGroup mode = 2 ∧ u.val = firstGroup mode ∧ v.val = firstGroup mode+1))) = true at e
    by_cases hu : u.val < 8
    · rw [show vert u = f ⟨u.val,hu⟩ from dite_eq_left hu]
      by_cases hv : v.val < 8
      · rw [show vert v = f ⟨v.val,hv⟩ from dite_eq_left hv]
        apply within _ _ uv
        by_cases h : mode.val < 6
        · have nz : u.val ≠ v.val := by simpa [Nat.not_le.mpr hu,Nat.not_le.mpr hv,h] using e
          simpa only [h,ite_true] using (fun eq : (⟨u.val,hu⟩ : Fin 8) = ⟨v.val,hv⟩ =>
            nz (congrArg (fun i : Fin 8 => i.val) eq))
        · simpa [Nat.not_le.mpr hu,Nat.not_le.mpr hv,h] using e
      · have j : v.val - 8 < 3 := by have := v.isLt; omega
        rw [show vert v = Q ⟨v.val-8,j⟩ from dite_eq_right hv]
        apply Classical.choose_spec (miss ⟨u.val,hu⟩)
        by_cases h : u.val < 5
        · have al : firstGroup mode ≤ u.val ∨ v.val-8 ≠ (holes ⟨u.val,h⟩).val := by
            simpa [Nat.not_le.mpr hu,Nat.le_of_not_gt hv,h] using e
          exact al.elim Or.inl (fun n => Or.inr (fun eq => n (congrArg Fin.val eq)))
        · apply Or.inl
          change firstGroup mode ≤ u.val
          omega
    · simp [Nat.le_of_not_gt hu] at e
  exact checked_red_word_sound (smallModel mode holes) (smallCycleWord mode holes) vert
    (appendFin_injective f Q fi qi sep) (fun i j e => by
    rcases Nat.le_total i.val j.val with h | h
    · exact forward i j h e
    · apply G.symmetric (forward j i h ?_)
      simpa only [smallModel,Nat.min_comm j.val i.val,Nat.max_comm j.val i.val] using e)
    (small_model_check mode holes)


private def retainedSix (triangle : Bool) (i : Fin 6) : Fin 8 :=
  ((if triangle then [0,3,4,5,6,7] else [0,2,4,5,6,7]) : List (Fin 8))[i.val]?.getD 0

private theorem retained_six_injective (triangle : Bool) : Function.Injective (retainedSix triangle) := by
  change ∀ i j : Fin 6, retainedSix triangle i = retainedSix triangle j → i = j
  cases triangle <;> decide

private def matchingOrTriangle (triangle : Bool) (u v : Nat) : Prop :=
  (u = 0 ∧ v = 1) ∨
    (if triangle then (u = 0 ∧ v = 2) ∨ (u = 1 ∧ v = 2) else u = 2 ∧ v = 3)

private theorem matchingOrTriangle_bounds (triangle : Bool) {u v : Nat}
    (h : matchingOrTriangle triangle u v) : u < 4 ∧ v < 4 := by
  cases triangle
  · change (u = 0 ∧ v = 1) ∨ (u = 2 ∧ v = 3) at h
    rcases h with h | h <;> omega
  · change (u = 0 ∧ v = 1) ∨ (u = 0 ∧ v = 2) ∨ (u = 1 ∧ v = 2) at h
    rcases h with h | h | h <;> omega

private instance (triangle : Bool) (u v : Nat) : Decidable (matchingOrTriangle triangle u v) :=
  inferInstanceAs (Decidable ((u = 0 ∧ v = 1) ∨
    (if triangle then (u = 0 ∧ v = 2) ∨ (u = 1 ∧ v = 2) else u = 2 ∧ v = 3)))

private def checksCycleWord {m : Nat} [NeZero m] (edge : Fin m → Fin m → Bool)
    (word : List (Fin m)) : Bool :=
  decide (word.length = 11) && decide word.Nodup &&
    (List.finRange 11).all fun i => edge (word[i.val]?.getD 0) (word[(next i).val]?.getD 0)

private theorem checkedCycleWord_sound {G : Graph n} [NeZero m] (edge : Fin m → Fin m → Bool)
    (word : List (Fin m)) (vertices : Fin m → Fin n) (vinj : Function.Injective vertices)
    (hedge : ∀ u v, edge u v = true → G.Adj (vertices u) (vertices v))
    (h : checksCycleWord edge word = true) : ContainsC11 G := by
  simp only [checksCycleWord,Bool.and_eq_true_iff,decide_eq_true_eq] at h
  obtain ⟨⟨len,nd⟩,edges⟩ := h
  let f (i : Fin 11) := word[i.val]'(by omega)
  refine ⟨vertices ∘ f,fun _ _ e => Fin.ext (nd.eq_of_getElem_eq _ _ (vinj e)),fun i => ?_⟩
  apply hedge
  have he := List.all_eq_true.mp edges i (List.mem_finRange _)
  have hi : i.val < word.length := by omega
  have hj : (next i).val < word.length := by omega
  simpa only [f,List.getElem?_eq_getElem hi,List.getElem?_eq_getElem hj,Option.getD_some] using he

private def twelveModel (triangle : Bool) (a b : Fin 6) (i j : Fin 12) : Bool :=
  let u := min i.val j.val
  let v := max i.val j.val
  decide ((u < 8 ∧ 9 ≤ v) ∨ (u < 7 ∧ v = 8) ∨ matchingOrTriangle triangle u v ∨
    (u = (retainedSix triangle a).val ∧ v = (retainedSix triangle b).val))

section
set_option maxHeartbeats 0
set_option maxRecDepth 9000

private theorem twelveModel_false_0_1 : ∃ word, checksCycleWord (twelveModel false 0 1) word = true :=
  ⟨[9, 1, 0, 2, 3, 8, 4, 10, 5, 11, 6], by decide +kernel⟩

private theorem twelveModel_false_0_2 : ∃ word, checksCycleWord (twelveModel false 0 2) word = true :=
  ⟨[9, 1, 0, 4, 8, 2, 3, 10, 5, 11, 6], by decide +kernel⟩

private theorem twelveModel_false_0_3 : ∃ word, checksCycleWord (twelveModel false 0 3) word = true :=
  ⟨[9, 1, 0, 5, 8, 2, 3, 10, 4, 11, 6], by decide +kernel⟩

private theorem twelveModel_false_0_4 : ∃ word, checksCycleWord (twelveModel false 0 4) word = true :=
  ⟨[9, 1, 0, 6, 8, 2, 3, 10, 4, 11, 5], by decide +kernel⟩

private theorem twelveModel_false_0_5 : ∃ word, checksCycleWord (twelveModel false 0 5) word = true :=
  ⟨[9, 1, 0, 7, 10, 2, 3, 8, 4, 11, 5], by decide +kernel⟩

private theorem twelveModel_false_1_2 : ∃ word, checksCycleWord (twelveModel false 1 2) word = true :=
  ⟨[9, 0, 1, 8, 3, 2, 4, 10, 5, 11, 6], by decide +kernel⟩

private theorem twelveModel_false_1_3 : ∃ word, checksCycleWord (twelveModel false 1 3) word = true :=
  ⟨[9, 0, 1, 8, 3, 2, 5, 10, 4, 11, 6], by decide +kernel⟩

private theorem twelveModel_false_1_4 : ∃ word, checksCycleWord (twelveModel false 1 4) word = true :=
  ⟨[9, 0, 1, 8, 3, 2, 6, 10, 4, 11, 5], by decide +kernel⟩

private theorem twelveModel_false_1_5 : ∃ word, checksCycleWord (twelveModel false 1 5) word = true :=
  ⟨[9, 0, 1, 8, 3, 2, 7, 10, 4, 11, 5], by decide +kernel⟩

private theorem twelveModel_false_2_3 : ∃ word, checksCycleWord (twelveModel false 2 3) word = true :=
  ⟨[9, 0, 1, 8, 2, 3, 10, 4, 5, 11, 6], by decide +kernel⟩

private theorem twelveModel_false_2_4 : ∃ word, checksCycleWord (twelveModel false 2 4) word = true :=
  ⟨[9, 0, 1, 8, 2, 3, 10, 4, 6, 11, 5], by decide +kernel⟩

private theorem twelveModel_false_2_5 : ∃ word, checksCycleWord (twelveModel false 2 5) word = true :=
  ⟨[9, 0, 1, 8, 2, 3, 10, 4, 7, 11, 5], by decide +kernel⟩

private theorem twelveModel_false_3_4 : ∃ word, checksCycleWord (twelveModel false 3 4) word = true :=
  ⟨[9, 0, 1, 8, 2, 3, 10, 4, 11, 5, 6], by decide +kernel⟩

private theorem twelveModel_false_3_5 : ∃ word, checksCycleWord (twelveModel false 3 5) word = true :=
  ⟨[9, 0, 1, 8, 2, 3, 10, 4, 11, 5, 7], by decide +kernel⟩

private theorem twelveModel_false_4_5 : ∃ word, checksCycleWord (twelveModel false 4 5) word = true :=
  ⟨[9, 0, 1, 8, 2, 3, 10, 4, 11, 6, 7], by decide +kernel⟩

private theorem twelveModel_true_0_1 : ∃ word, checksCycleWord (twelveModel true 0 1) word = true :=
  ⟨[9, 1, 2, 0, 3, 8, 4, 10, 5, 11, 6], by decide +kernel⟩

private theorem twelveModel_true_0_2 : ∃ word, checksCycleWord (twelveModel true 0 2) word = true :=
  ⟨[9, 1, 2, 0, 4, 8, 3, 10, 5, 11, 6], by decide +kernel⟩

private theorem twelveModel_true_0_3 : ∃ word, checksCycleWord (twelveModel true 0 3) word = true :=
  ⟨[9, 1, 2, 0, 5, 8, 3, 10, 4, 11, 6], by decide +kernel⟩

private theorem twelveModel_true_0_4 : ∃ word, checksCycleWord (twelveModel true 0 4) word = true :=
  ⟨[9, 1, 2, 0, 6, 8, 3, 10, 4, 11, 5], by decide +kernel⟩

private theorem twelveModel_true_0_5 : ∃ word, checksCycleWord (twelveModel true 0 5) word = true :=
  ⟨[9, 1, 2, 0, 7, 10, 3, 8, 4, 11, 5], by decide +kernel⟩

private theorem twelveModel_true_1_2 : ∃ word, checksCycleWord (twelveModel true 1 2) word = true :=
  ⟨[9, 0, 1, 2, 8, 3, 4, 10, 5, 11, 6], by decide +kernel⟩

private theorem twelveModel_true_1_3 : ∃ word, checksCycleWord (twelveModel true 1 3) word = true :=
  ⟨[9, 0, 1, 2, 8, 3, 5, 10, 4, 11, 6], by decide +kernel⟩

private theorem twelveModel_true_1_4 : ∃ word, checksCycleWord (twelveModel true 1 4) word = true :=
  ⟨[9, 0, 1, 2, 8, 3, 6, 10, 4, 11, 5], by decide +kernel⟩

private theorem twelveModel_true_1_5 : ∃ word, checksCycleWord (twelveModel true 1 5) word = true :=
  ⟨[9, 0, 1, 2, 8, 3, 7, 10, 4, 11, 5], by decide +kernel⟩

private theorem twelveModel_true_2_3 : ∃ word, checksCycleWord (twelveModel true 2 3) word = true :=
  ⟨[9, 0, 1, 2, 8, 3, 10, 4, 5, 11, 6], by decide +kernel⟩

private theorem twelveModel_true_2_4 : ∃ word, checksCycleWord (twelveModel true 2 4) word = true :=
  ⟨[9, 0, 1, 2, 8, 3, 10, 4, 6, 11, 5], by decide +kernel⟩

private theorem twelveModel_true_2_5 : ∃ word, checksCycleWord (twelveModel true 2 5) word = true :=
  ⟨[9, 0, 1, 2, 8, 3, 10, 4, 7, 11, 5], by decide +kernel⟩

private theorem twelveModel_true_3_4 : ∃ word, checksCycleWord (twelveModel true 3 4) word = true :=
  ⟨[9, 0, 1, 2, 8, 3, 10, 4, 11, 5, 6], by decide +kernel⟩

private theorem twelveModel_true_3_5 : ∃ word, checksCycleWord (twelveModel true 3 5) word = true :=
  ⟨[9, 0, 1, 2, 8, 3, 10, 4, 11, 5, 7], by decide +kernel⟩

private theorem twelveModel_true_4_5 : ∃ word, checksCycleWord (twelveModel true 4 5) word = true :=
  ⟨[9, 0, 1, 2, 8, 3, 10, 4, 11, 6, 7], by decide +kernel⟩

private theorem twelve_model_check (triangle : Bool) (a b : Fin 6) (ordered : a < b) :
    ∃ word, checksCycleWord (twelveModel triangle a b) word = true := by
  have indices : ∀ i : Fin 6, i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 := by decide
  cases triangle <;> rcases indices a with rfl | rfl | rfl | rfl | rfl | rfl <;>
    rcases indices b with rfl | rfl | rfl | rfl | rfl | rfl
  all_goals try contradiction
  all_goals first
    | exact False.elim ((by decide : ¬ ((0 : Fin 6) < 0)) ordered)
    | exact False.elim ((by decide : ¬ ((1 : Fin 6) < 0)) ordered)
    | exact False.elim ((by decide : ¬ ((1 : Fin 6) < 1)) ordered)
    | exact False.elim ((by decide : ¬ ((2 : Fin 6) < 0)) ordered)
    | exact False.elim ((by decide : ¬ ((2 : Fin 6) < 1)) ordered)
    | exact False.elim ((by decide : ¬ ((2 : Fin 6) < 2)) ordered)
    | exact False.elim ((by decide : ¬ ((3 : Fin 6) < 0)) ordered)
    | exact False.elim ((by decide : ¬ ((3 : Fin 6) < 1)) ordered)
    | exact False.elim ((by decide : ¬ ((3 : Fin 6) < 2)) ordered)
    | exact False.elim ((by decide : ¬ ((3 : Fin 6) < 3)) ordered)
    | exact False.elim ((by decide : ¬ ((4 : Fin 6) < 0)) ordered)
    | exact False.elim ((by decide : ¬ ((4 : Fin 6) < 1)) ordered)
    | exact False.elim ((by decide : ¬ ((4 : Fin 6) < 2)) ordered)
    | exact False.elim ((by decide : ¬ ((4 : Fin 6) < 3)) ordered)
    | exact False.elim ((by decide : ¬ ((4 : Fin 6) < 4)) ordered)
    | exact False.elim ((by decide : ¬ ((5 : Fin 6) < 0)) ordered)
    | exact False.elim ((by decide : ¬ ((5 : Fin 6) < 1)) ordered)
    | exact False.elim ((by decide : ¬ ((5 : Fin 6) < 2)) ordered)
    | exact False.elim ((by decide : ¬ ((5 : Fin 6) < 3)) ordered)
    | exact False.elim ((by decide : ¬ ((5 : Fin 6) < 4)) ordered)
    | exact False.elim ((by decide : ¬ ((5 : Fin 6) < 5)) ordered)
    | exact twelveModel_false_0_1
    | exact twelveModel_false_0_2
    | exact twelveModel_false_0_3
    | exact twelveModel_false_0_4
    | exact twelveModel_false_0_5
    | exact twelveModel_false_1_2
    | exact twelveModel_false_1_3
    | exact twelveModel_false_1_4
    | exact twelveModel_false_1_5
    | exact twelveModel_false_2_3
    | exact twelveModel_false_2_4
    | exact twelveModel_false_2_5
    | exact twelveModel_false_3_4
    | exact twelveModel_false_3_5
    | exact twelveModel_false_4_5
    | exact twelveModel_true_0_1
    | exact twelveModel_true_0_2
    | exact twelveModel_true_0_3
    | exact twelveModel_true_0_4
    | exact twelveModel_true_0_5
    | exact twelveModel_true_1_2
    | exact twelveModel_true_1_3
    | exact twelveModel_true_1_4
    | exact twelveModel_true_1_5
    | exact twelveModel_true_2_3
    | exact twelveModel_true_2_4
    | exact twelveModel_true_2_5
    | exact twelveModel_true_3_4
    | exact twelveModel_true_3_5
    | exact twelveModel_true_4_5

end

private theorem twelve_model_sound {G : Graph n} (triangle : Bool) (f : Fin 8 → Fin n)
    (v : Fin n) (Q : Fin 3 → Fin n) (fi : Function.Injective f) (qi : Function.Injective Q)
    (fv : ∀ i, f i ≠ v) (fq : ∀ i j, f i ≠ Q j) (vq : ∀ j, v ≠ Q j)
    (join : ∀ i j, G.Adj (f i) (Q j))
    (vZ : ∀ i : Fin 8, i.val < 7 → G.Adj (f i) v)
    (matching : ∀ i j : Fin 8, matchingOrTriangle triangle i.val j.val → G.Adj (f i) (f j))
    (a b : Fin 6) (ab : a < b)
    (extra : G.Adj (f (retainedSix triangle a)) (f (retainedSix triangle b))) : ContainsC11 G := by
  let one : Fin 1 → Fin n := fun _ => v
  let tail := appendFin one Q
  have ti := appendFin_injective one Q (fun i j _ => Fin.ext (by omega)) qi (fun _ j => vq j)
  have st (i : Fin 8) (j : Fin 4) : f i ≠ tail j := by
    by_cases h : j.val < 1
    · rw [show tail j = v from dite_eq_left h]
      exact fv i
    · rw [show tail j = Q ⟨j.val-1,by omega⟩ from dite_eq_right h]
      exact fq i _
  let vert := appendFin f tail
  have first (i : Fin 12) (h : i.val < 8) : vert i = f ⟨i.val,h⟩ := dite_eq_left h
  have atV (i : Fin 12) (h : i.val = 8) : vert i = v := by
    unfold vert
    rw [show appendFin f tail i = tail ⟨i.val-8,by have := i.isLt; omega⟩ from
      dite_eq_right (show ¬ i.val < 8 by omega)]
    exact dite_eq_left (show i.val-8 < 1 by omega)
  have atQ (i : Fin 12) (h : 9 ≤ i.val) : vert i = Q ⟨i.val-9,by have := i.isLt; omega⟩ := by
    unfold vert
    rw [show appendFin f tail i = tail ⟨i.val-8,by have := i.isLt; omega⟩ from
      dite_eq_right (show ¬ i.val < 8 by omega)]
    rw [show tail ⟨i.val-8,by have := i.isLt; omega⟩ = Q ⟨i.val-8-1,by have := i.isLt; omega⟩ from
      dite_eq_right (show ¬ i.val-8 < 1 by omega)]
    congr 1
  have forward (i j : Fin 12) (ij : i.val ≤ j.val) (e : twelveModel triangle a b i j = true) :
      G.Adj (vert i) (vert j) := by
    simp only [twelveModel,Nat.min_eq_left ij,Nat.max_eq_right ij,decide_eq_true_eq] at e
    rcases e with ⟨hi,hj⟩ | ⟨hi,hj⟩ | shape | ⟨hi,hj⟩
    · rw [first i hi,atQ j hj]
      exact join _ _
    · rw [first i (by omega),atV j hj]
      exact vZ _ hi
    · have b : i.val < 8 ∧ j.val < 8 := by
        have b := matchingOrTriangle_bounds triangle shape
        omega
      rw [first i b.1,first j b.2]
      exact matching _ _ shape
    · have ib := (retainedSix triangle a).isLt
      have jb := (retainedSix triangle b).isLt
      rw [first i (by omega),first j (by omega)]
      have e₁ : (⟨i.val,by omega⟩ : Fin 8) = retainedSix triangle a := Fin.ext hi
      have e₂ : (⟨j.val,by omega⟩ : Fin 8) = retainedSix triangle b := Fin.ext hj
      exact e₁.symm ▸ e₂.symm ▸ extra
  obtain ⟨word,hword⟩ := twelve_model_check triangle a b ab
  exact checkedCycleWord_sound (twelveModel triangle a b) word vert (appendFin_injective f tail fi ti st) (fun i j e => by
    rcases Nat.le_total i.val j.val with h | h
    · exact forward i j h e
    · apply G.symmetric (forward j i h ?_)
      simpa only [twelveModel,Nat.min_comm j.val i.val,Nat.max_comm j.val i.val] using e)
    hword


private theorem extend_list {α : Type} [DecidableEq α] (pool seed : List α)
    (nd : pool.Nodup) (ns : seed.Nodup) (sub : seed ⊆ pool)
    (k : Nat) (lo : seed.length ≤ k) (hi : k ≤ pool.length) :
    ∃ tail : List α, tail.length = k-seed.length ∧ (seed ++ tail).Nodup ∧ (seed ++ tail) ⊆ pool := by
  let rest := pool.filter fun x => decide (x ∉ seed)
  have cover : pool ⊆ seed ++ rest := by
    intro x hx
    by_cases h : x ∈ seed <;> simp [rest,h,hx]
  have enough := nd.length_le_of_subset cover
  simp only [List.length_append] at enough
  let t := rest.take (k-seed.length)
  refine ⟨t,by simp [t,Nat.min_eq_left (show k-seed.length ≤ rest.length by omega)],?_,?_⟩
  · exact List.nodup_append.mpr ⟨ns,(List.Pairwise.filter _ nd).sublist (List.take_sublist _ _),
      fun x hx y hy e => (of_decide_eq_true (List.mem_filter.mp (List.mem_of_mem_take hy)).2) (e ▸ hx)⟩
  · intro x hx
    exact (List.mem_append.mp hx).elim (fun h => sub h)
      (fun h => (List.mem_filter.mp (List.mem_of_mem_take h)).1)

private theorem choose_edge_or_stable {G : Graph n} (L : List (Fin n)) (nd : L.Nodup)
    (k : Nat) (len : k ≤ L.length)
    (no : ∀ S : List (Fin n), S.Nodup → S ⊆ L → S.length = k →
      S.Pairwise (fun u v => ¬ G.Adj u v) → False) : ∃ u ∈ L, ∃ v ∈ L, G.Adj u v := by
  classical
  apply Classical.byContradiction
  intro none
  let S := L.take k
  have ns : S.Nodup := nd.sublist (List.take_sublist _ _)
  have s : S ⊆ L := fun _ h => List.mem_of_mem_take h
  exact no S ns s (by simp [S,Nat.min_eq_left len])
    (ns.imp_of_mem (fun ha hb _ he => none ⟨_,s ha,_,s hb,he⟩))

private theorem choose_matching_or_triangle {G : Graph n} (Z : List (Fin n)) (zn : Z.Nodup)
    (size : 7 ≤ Z.length)
    (edgeSix : ∀ L : List (Fin n), L.Nodup → L ⊆ Z → 6 ≤ L.length → ∃ x ∈ L, ∃ y ∈ L, G.Adj x y) :
    ∃ (triangle : Bool) (a b c d : Fin n), [a,b,c,d].Nodup ∧ [a,b,c,d] ⊆ Z ∧
      ∀ i j : Fin 4, matchingOrTriangle triangle i.val j.val →
        G.Adj ([a,b,c,d][i.val]'i.isLt) ([a,b,c,d][j.val]'j.isLt) := by
  classical
  by_cases matchPair : ∃ a b c d : Fin n, a ∈ Z ∧ b ∈ Z ∧ c ∈ Z ∧ d ∈ Z ∧
      [a,b,c,d].Nodup ∧ G.Adj a b ∧ G.Adj c d
  · obtain ⟨a,b,c,d,ha,hb,hc,hd,nd,ab,cd⟩ := matchPair
    refine ⟨false,a,b,c,d,nd,by simp [ha,hb,hc,hd],fun i j e => ?_⟩
    change (i.val = 0 ∧ j.val = 1) ∨ (i.val = 2 ∧ j.val = 3) at e
    rcases e with ⟨h,k⟩ | ⟨h,k⟩
    · rw [show i = 0 from Fin.ext h,show j = 1 from Fin.ext k]
      exact ab
    · rw [show i = 2 from Fin.ext h,show j = 3 from Fin.ext k]
      exact cd
  obtain ⟨a,ha,b,hb,ab⟩ := edgeSix Z zn (fun _ h => h) (by omega)
  have abn : a ≠ b := fun e => G.loopless _ (e ▸ ab)
  have incident (p q : Fin n) (hp : p ∈ Z) (hq : q ∈ Z) (pq : G.Adj p q) :
      p = a ∨ p = b ∨ q = a ∨ q = b := by
    apply Classical.byContradiction
    intro h
    have pa : p ≠ a := fun e => h (Or.inl e)
    have pb : p ≠ b := fun e => h (Or.inr (Or.inl e))
    have qa : q ≠ a := fun e => h (Or.inr (Or.inr (Or.inl e)))
    have qb : q ≠ b := fun e => h (Or.inr (Or.inr (Or.inr e)))
    have pn : p ≠ q := fun e => G.loopless _ (e ▸ pq)
    exact matchPair ⟨a,b,p,q,ha,hb,hp,hq,by simp [abn,pa.symm,pb.symm,qa.symm,qb.symm,pn],ab,pq⟩
  have other (x y : Fin n) (hy : y ∈ Z) (xy : x ≠ y)
      (cover : ∀ p q, p ∈ Z → q ∈ Z → G.Adj p q → p = x ∨ p = y ∨ q = x ∨ q = y) :
      ∃ c ∈ Z, c ≠ x ∧ c ≠ y ∧ G.Adj x c := by
    let L := Z.erase y
    have len : 6 ≤ L.length := by rw [show L = Z.erase y from rfl,List.length_erase,ite_eq_left hy]; omega
    obtain ⟨p,hp,q,hq,pq⟩ := edgeSix L (zn.erase _) (fun _ h => List.mem_of_mem_erase h) len
    have pm := zn.mem_erase_iff.mp hp
    have qm := zn.mem_erase_iff.mp hq
    rcases cover p q pm.2 qm.2 pq with h | h | h | h
    · subst p
      exact ⟨q,qm.2,fun e => G.loopless _ (e ▸ pq),qm.1,pq⟩
    · exact False.elim (pm.1 h)
    · subst q
      exact ⟨p,pm.2,fun e => G.loopless _ (e ▸ pq),pm.1,G.symmetric pq⟩
    · exact False.elim (qm.1 h)
  obtain ⟨c,hc,ca,cb,ac⟩ := other a b hb abn incident
  obtain ⟨d,hd,db,da,bd⟩ := other b a ha abn.symm
    (fun p q hp hq pq => by simpa [or_left_comm,or_comm,or_assoc] using incident p q hp hq pq)
  have cd : c = d := by
    apply Classical.byContradiction
    intro ne
    exact matchPair ⟨a,c,b,d,ha,hc,hb,hd,by simp [ca.symm,abn,da.symm,cb,ne,db.symm],ac,bd⟩
  subst d
  obtain ⟨e,he,ef⟩ := find_outside (used := [a,b,c]) zn (by simp; omega)
  have ea : a ≠ e := fun h => ef (by simp [h])
  have eb : b ≠ e := fun h => ef (by simp [h])
  have ec : c ≠ e := fun h => ef (by simp [h])
  refine ⟨true,a,b,c,e,by simp [abn,ca.symm,cb.symm,ea,eb,ec],by simp [ha,hb,hc,he],fun i j h => ?_⟩
  change (i.val = 0 ∧ j.val = 1) ∨ (i.val = 0 ∧ j.val = 2) ∨ (i.val = 1 ∧ j.val = 2) at h
  rcases h with ⟨h,k⟩ | ⟨h,k⟩ | ⟨h,k⟩
  · rw [show i = 0 from Fin.ext h,show j = 1 from Fin.ext k]
    exact ab
  · rw [show i = 0 from Fin.ext h,show j = 2 from Fin.ext k]
    exact ac
  · rw [show i = 1 from Fin.ext h,show j = 2 from Fin.ext k]
    exact bd

private theorem ConfinedSites.exclude {colour : EdgeColouring 41} {red : Fin 3}
    {C : BlueCliquePair colour red 7 10} {hsym : ∀ u v, colour u v = colour v u}
    {E : Stable17Exterior C hsym} (F : ConfinedSites E) (K : GreenStarCut C)
    (no : ¬ MonochromaticC11 colour)
    (lowCap : (E.P.filter fun x => decide
      ((colourGraph colour hsym C.blue).neighbourCountOn C.left x ≤ 2)).length ≤ 5) : False := by
  classical
  let B := colourGraph colour hsym C.blue
  let R := colourGraph colour hsym red
  let Q := C.left ∘ F.sites
  let V := E.P.filter fun x => decide (1 ≤ B.neighbourCountOn Q x)
  let S := E.P.filter fun x => decide (B.neighbourCountOn Q x = 0)
  let Z := S.filter fun x => decide (1 ≤ B.neighbourCountOn C.left x)
  let O := S.filter fun x => decide (B.neighbourCountOn C.left x = 0)
  have vm (x) (h : x ∈ V) : x ∈ E.P ∧ 1 ≤ B.neighbourCountOn Q x := by simpa [V] using h
  have sm (x) (h : x ∈ S) : x ∈ E.P ∧ B.neighbourCountOn Q x = 0 := by simpa [S] using h
  have zm (x) (h : x ∈ Z) : x ∈ S ∧ 1 ≤ B.neighbourCountOn C.left x := by simpa [Z] using h
  have om (x) (h : x ∈ O) : x ∈ S ∧ B.neighbourCountOn C.left x = 0 := by simpa [O] using h
  have subV : V ⊆ E.P := fun x h => (vm x h).1
  have subS : S ⊆ E.P := fun x h => (sm x h).1
  have subZ : Z ⊆ S := fun x h => (zm x h).1
  have subO : O ⊆ S := fun x h => (om x h).1
  have vn : V.Nodup := List.Pairwise.filter _ E.P_nodup
  have sn : S.Nodup := List.Pairwise.filter _ E.P_nodup
  have zn : Z.Nodup := List.Pairwise.filter _ sn
  have onn : O.Nodup := List.Pairwise.filter _ sn
  have sepVS (x) (hx : x ∈ V) : x ∉ S := fun h => by
    have a := (vm x hx).2
    have b := (sm x h).2
    omega
  have sepZO (x) (hx : x ∈ Z) : x ∉ O := fun h => by
    have a := (zm x hx).2
    have b := (om x h).2
    omega
  have splitP : E.P.length = S.length + V.length := by
    have a := filter_budget (B.neighbourCountOn Q) 0 E.P
    simpa only [S,V,Nat.le_zero, Nat.zero_add,List.countP_eq_length_filter] using a
  have splitS : S.length = O.length + Z.length := by
    have a := filter_budget (B.neighbourCountOn C.left) 0 S
    simpa only [O,Z,Nat.le_zero,Nat.zero_add,List.countP_eq_length_filter] using a
  have vlow (x) (hx : x ∈ V) : B.neighbourCountOn C.left x ≤ 1 := by
    have a := (vm x hx).2
    apply Classical.byContradiction
    intro big
    have e := (B.neighbourCountOn_eq_zero Q x).mpr (fun i =>
      F.noBlue x (List.mem_append_left _ (subV hx)) (show 2 ≤ B.neighbourCountOn C.left x by omega) i)
    omega
  have vcap : V.length ≤ 5 := by
    let L := E.P.filter fun x => decide (B.neighbourCountOn C.left x ≤ 2)
    have sub : V ⊆ L := fun x h => List.mem_filter.mpr
      ⟨subV h,decide_eq_true (Nat.le_trans (vlow x h) (by decide : 1 ≤ 2))⟩
    exact Nat.le_trans (vn.length_le_of_subset sub) lowCap
  have zmin : E.P.length ≤ Z.length + 5 := by
    let L := E.P.filter fun x => decide (B.neighbourCountOn C.left x ≤ 2)
    have sub : E.P ⊆ Z ++ L := by
      intro x hx
      by_cases low : B.neighbourCountOn C.left x ≤ 2
      · exact List.mem_append_right _ (List.mem_filter.mpr ⟨hx,decide_eq_true low⟩)
      apply List.mem_append_left _
      have e := (B.neighbourCountOn_eq_zero Q x).mpr (fun i =>
        F.noBlue x (List.mem_append_left _ hx) (show 2 ≤ B.neighbourCountOn C.left x by omega) i)
      exact List.mem_filter.mpr
        ⟨List.mem_filter.mpr ⟨hx,decide_eq_true e⟩,decide_eq_true (by omega)⟩
    have le := E.P_nodup.length_le_of_subset sub
    change L.length ≤ 5 at lowCap
    rw [List.length_append] at le
    omega
  have redOfNo (x) (hx : x ∈ E.P) (i : Fin 3) (e : ¬ B.Adj x (Q i)) : R.Adj x (Q i) :=
    adj_blue_of_no_red_green C.red_ne_blue.symm C.blue_ne_green C.red_ne_green
      (E.fresh_left x (List.mem_append_left _ hx) (F.sites i)) e (E.P_no_green_left x hx (F.sites i))
  have reS (x) (hx : x ∈ S) (i : Fin 3) : R.Adj x (Q i) :=
    redOfNo x (subS hx) i ((B.neighbourCountOn_eq_zero Q x).mp (sm x hx).2 i)
  have reV (x) (hx : x ∈ V) : ∃ bad : Fin 3, ∀ i, i ≠ bad → R.Adj x (Q i) := by
    have d := (vm x hx).2
    obtain ⟨b,hb,_⟩ := B.exists_neighbourOn_avoiding Q x [] (by simp; omega)
    refine ⟨b,fun i ne => redOfNo x (subV hx) i (fun h => ?_)⟩
    exact ne (F.blueOnSites_unique x (List.mem_append_left _ (subV hx)) i b h hb)
  have reVZ (x) (hx : x ∈ V) (y) (hy : y ∈ Z) : R.Adj x y :=
    F.redCross x (subV hx) y (subS (subZ hy)) (vm x hx).2 (sm y (subZ hy)).2 (zm y hy).2
  have qt := C.left_injective.comp F.inj
  have qFresh (x) (hx : x ∈ E.P) (i : Fin 3) : x ≠ Q i :=
    E.fresh_left x (List.mem_append_left _ hx) (F.sites i)
  have noCycle : ¬ ContainsC11 R :=
    fun h => no ((monochromatic_iff_colour_graph colour hsym).mpr ⟨red,h⟩)
  have noSix (L : List (Fin 41)) (nd : L.Nodup) (sub : L ⊆ E.P) (len : 6 ≤ L.length)
      (stable : L.Pairwise fun u v => ¬ R.Adj u v) : False := by
    let six := L.take 6
    have sixSub : six ⊆ E.P := fun _ h => sub (List.mem_of_mem_take h)
    apply F.noBlueSix K no six (nd.sublist (List.take_sublist _ _)) sixSub (by simp [six,Nat.min_eq_left len])
    intro x hx y hy ne
    exact adj_blue_of_no_red_green C.red_ne_blue C.red_ne_green C.blue_ne_green ne
      (stable_of_pairwise stable x (List.mem_of_mem_take hx) y (List.mem_of_mem_take hy))
      (E.P_no_green x (sixSub hx) y (sixSub hy))
  have edgeSix (L : List (Fin 41)) (nd : L.Nodup) (sub : L ⊆ E.P) (len : 6 ≤ L.length) :
      ∃ x ∈ L, ∃ y ∈ L, R.Adj x y :=
    choose_edge_or_stable L nd 6 len (fun M mn ms ml mr => noSix M mn (fun _ h => sub (ms h)) (by omega) mr)
  have total := E.total
  have wBound := E.W_bound
  have redFreeS (hw : 12 ≤ E.W.length) (x) (hx : x ∈ S) (y) (hy : y ∈ E.W) : ¬ R.Adj x y :=
    E.no_red_edge_on_sites K no F.sites F.inj x (subS hx) (reS x hx) E.W E.W_nodup hw
      (fun _ h => h) (fun z hz => by
        have b := F.blueOnSites_le_one z (List.mem_append_right _ hz)
        change B.neighbourCountOn Q z ≤ 1 at b
        change B.neighbourCountOn Q z + 2 ≤ 3
        omega) y hy
  have redFreeP (small : E.P.length ≤ 9) (x) (hx : x ∈ E.P) (y) (hy : y ∈ E.W) : ¬ R.Adj x y := by
    by_cases p : x ∈ S
    · exact redFreeS (by omega) x p y hy
    have qdeg : 1 ≤ B.neighbourCountOn Q x := by
      by_cases h : B.neighbourCountOn Q x = 0
      · exact False.elim (p (List.mem_filter.mpr ⟨hx,decide_eq_true h⟩))
      · omega
    have vx : x ∈ V := List.mem_filter.mpr ⟨hx,decide_eq_true qdeg⟩
    have low := vlow x vx
    have sum := red_degree_from_small_blue x hx
    change R.neighbourCountOn C.left x + B.neighbourCountOn C.left x = 7 at sum
    exact E.no_red_edge_of_twelve K no (by decide) 4 E.W E.W_nodup (by omega)
      (fun _ h => h) (fun z hz => F.degree z (List.mem_append_right _ hz)) x hx
      (show 6 ≤ R.neighbourCountOn C.left x by omega) y hy
  have close (L : List (Fin 41)) (nd : L.Nodup) (sub : L ⊆ E.P)
      (hw : 12 ≤ E.W.length) (large : E.P.length ≤ L.length+6)
      (stable : L.Pairwise fun u v => ¬ R.Adj u v)
      (cross : ∀ x ∈ L, ∀ y ∈ E.W, ¬ R.Adj x y) : False :=
    E.no_large_red_join no L nd sub (by omega) (by omega) (stable_of_pairwise stable) cross
  have closeS (pSize : E.P.length ≤ 12) (L : List (Fin 41)) (nd : L.Nodup) (sub : L ⊆ S)
      (large : E.P.length ≤ L.length+6) (stable : L.Pairwise fun u v => ¬ R.Adj u v) : False :=
    close L nd (fun _ h => subS (sub h)) (by omega) large stable
      (fun x hx => redFreeS (by omega) x (sub hx))
  have closeP (small : E.P.length ≤ 9) (L : List (Fin 41)) (nd : L.Nodup) (sub : L ⊆ E.P)
      (large : E.P.length ≤ L.length+6) (stable : L.Pairwise fun u v => ¬ R.Adj u v) : False :=
    close L nd sub (by omega) large stable (fun x hx => redFreeP small x (sub hx))
  have model (mode : Fin 12) (Vl Zl Ol : List (Fin 41))
      (vN : Vl.Nodup) (zN : Zl.Nodup) (oN : Ol.Nodup)
      (vsub : Vl ⊆ V) (zsub : Zl ⊆ Z) (osub : Ol ⊆ S)
      (apart : ∀ x ∈ Zl, x ∉ Ol)
      (hV : Vl.length = firstGroup mode) (hZ : mode.val ≥ 6 → Zl.length = secondGroup mode)
      (size : Vl.length + Zl.length + Ol.length = 8)
      (dense : mode.val < 6 → ∀ x ∈ E.P, ∀ y ∈ E.P, x ≠ y → R.Adj x y)
      (pair : ∀ a b : Fin Zl.length, mode.val ≥ 6 → firstGroup mode = 2 → a.val = 0 → b.val = 1 →
        R.Adj (inList Zl a) (inList Zl b)) : False := by
    let L := Vl ++ (Zl ++ Ol)
    have len : L.length = 8 := by simpa [L,Nat.add_assoc] using size
    have lN : L.Nodup := List.nodup_append.mpr ⟨vN,List.nodup_append.mpr ⟨zN,oN,
      fun x hx y hy e => apart x hx (e ▸ hy)⟩,fun x hx y hy e => by
        have h := List.mem_append.mp hy
        exact sepVS x (vsub hx) (e ▸ h.elim (fun h => subZ (zsub h)) (fun h => osub h))⟩
    let f (i : Fin 8) := inList L (Fin.cast len.symm i)
    have fi : Function.Injective f := (inList_injective L lN).comp
      (fun _ _ h => Fin.ext (congrArg (fun i : Fin L.length => i.val) h))
    have fm (i : Fin 8) : f i ∈ E.P :=
      (List.mem_append.mp (inList_mem L (Fin.cast len.symm i))).elim
        (fun h => subV (vsub h)) (fun h =>
          (List.mem_append.mp h).elim (fun h => subS (subZ (zsub h))) (fun h => subS (osub h)))
    have first (i : Fin 8) (h : i.val < Vl.length) : f i ∈ V := by
      apply vsub
      change (Vl ++ (Zl ++ Ol))[i.val]'(Nat.lt_of_lt_of_le i.isLt (Nat.le_of_eq len.symm)) ∈ Vl
      rw [List.getElem_append_left h]
      exact List.getElem_mem _
    have middle (i : Fin 8) (lo : Vl.length ≤ i.val) (hi : i.val < Vl.length + Zl.length) :
        f i = inList Zl ⟨i.val-Vl.length,by omega⟩ := by
      change (Vl ++ (Zl ++ Ol))[i.val]'(Nat.lt_of_lt_of_le i.isLt (Nat.le_of_eq len.symm)) = _
      rw [List.getElem_append_right lo,List.getElem_append_left (by omega : i.val-Vl.length < Zl.length)]
      rfl
    have rest (i : Fin 8) (lo : Vl.length ≤ i.val) : f i ∈ S := by
      have h : f i ∈ Zl ++ Ol := by
        change (Vl ++ (Zl ++ Ol))[i.val]'(Nat.lt_of_lt_of_le i.isLt (Nat.le_of_eq len.symm)) ∈ Zl ++ Ol
        rw [List.getElem_append_right lo]
        exact List.getElem_mem _
      exact (List.mem_append.mp h).elim (fun h => subZ (zsub h)) (fun h => osub h)
    apply noCycle
    apply small_cycle_with_red_connectors mode f Q fi qt (fun i => qFresh _ (fm i)) ?_ ?_
    · intro i
      by_cases h : Vl.length ≤ i.val
      · exact ⟨0,fun j _ => reS _ (rest i h) j⟩
      · obtain ⟨bad,rb⟩ := reV _ (first i (by omega))
        exact ⟨bad,fun j e => rb j (e.resolve_left (by omega))⟩
    · intro i j le e
      by_cases cl : mode.val < 6
      · exact dense cl _ (fm i) _ (fm j) (fun he => (by simpa [cl] using e : i ≠ j) (fi he))
      have zz := hZ (by omega)
      simp only [cl,ite_false] at e
      rcases e with ⟨iv,vj,jz⟩ | ⟨hv,iv,jv⟩
      · rw [middle j (by omega) (by omega)]
        exact reVZ _ (first i (by omega)) _ (zsub (inList_mem _ _))
      · have zpos : 2 ≤ secondGroup mode :=
          (show ∀ mode : Fin 12, 6 ≤ mode.val → 2 ≤ secondGroup mode by decide) mode (by omega)
        rw [middle i (by omega) (by omega),middle j (by omega) (by omega)]
        exact pair _ _ (by omega) hv (by change i.val-Vl.length = 0; omega)
          (by change j.val-Vl.length = 1; omega)
  have fromGroups (mode : Fin 12) (v z o : Nat)
      (hv : v = firstGroup mode) (hz : z = secondGroup mode) (modeLarge : 6 ≤ mode.val)
      (vv : v ≤ V.length) (zz : z ≤ Z.length) (oo : o ≤ O.length) (size : v+z+o=8)
      (edge : v = 2 → ∃ a ∈ Z, ∃ b ∈ Z, R.Adj a b) : False := by
    let Vl := V.take v
    let Ol := O.take o
    have zSelect : ∃ Zl : List (Fin 41), Zl.Nodup ∧ Zl ⊆ Z ∧ Zl.length = z ∧
        (v = 2 → ∀ a b : Fin Zl.length, a.val = 0 → b.val = 1 → R.Adj (inList Zl a) (inList Zl b)) := by
      by_cases h : v = 2
      · obtain ⟨a,ha,b,hb,ab⟩ := edge h
        have ne : a ≠ b := fun he => R.loopless _ (he ▸ ab)
        have lo : 2 ≤ z :=
          (show ∀ mode : Fin 12, 6 ≤ mode.val → 2 ≤ secondGroup mode by decide) mode modeLarge |> fun h => hz.symm ▸ h
        obtain ⟨tail,tl,tn,ts⟩ := extend_list Z [a,b] zn (by simp [ne]) (by simp [ha,hb]) z lo zz
        refine ⟨[a,b] ++ tail,tn,ts,by simp at tl ⊢; omega,fun _ i j hi hj => ?_⟩
        change R.Adj (([a,b] ++ tail)[i.val]'i.isLt) (([a,b] ++ tail)[j.val]'j.isLt)
        rw [List.getElem_append_left (by simp [hi]),List.getElem_append_left (by simp [hj])]
        simpa [hi,hj] using ab
      · exact ⟨Z.take z,zn.sublist (List.take_sublist _ _),fun _ h => List.mem_of_mem_take h,
          by simp [Nat.min_eq_left zz],fun he => False.elim (h he)⟩
    obtain ⟨Zl,nd,sub,len,firstPair⟩ := zSelect
    have lenV : Vl.length = v := by simp [Vl,Nat.min_eq_left vv]
    have lenO : Ol.length = o := by simp [Ol,Nat.min_eq_left oo]
    exact model mode Vl Zl Ol (vn.sublist (List.take_sublist _ _)) nd (onn.sublist (List.take_sublist _ _))
      (fun _ h => List.mem_of_mem_take h) sub (fun _ h => subO (List.mem_of_mem_take h))
      (fun x hx h => sepZO x (sub hx) (List.mem_of_mem_take h))
      (lenV.trans hv) (fun _ => len.trans hz) (by omega)
      (fun h => False.elim (by omega)) (fun a b _ h => firstPair (hv.trans h) a b)
  have freshS (i : Fin 3) : Q i ∉ S := fun h => qFresh _ (subS h) i rfl
  have stableS (k : Fin 3) (size : 8+2*k.val ≤ S.length) :=
    maximum_three_path_stable S sn Q qt freshS reS noCycle k size
  by_cases seven : E.P.length ≤ 7
  · obtain ⟨p,hp,_⟩ := find_outside (used := []) E.P_nodup (by simp; omega)
    exact closeP (by omega) [p] (by simp) (by simp [hp]) (by simp; omega) (by simp)
  by_cases eight : E.P.length = 8
  · have allRed (x) (hx : x ∈ E.P) (y) (hy : y ∈ E.P) (ne : x ≠ y) : R.Adj x y := by
      apply Classical.byContradiction
      intro e
      exact closeP (by omega) [x,y] (by simp [ne]) (by simp [hx,hy]) (by simp; omega) (by simpa using e)
    let mode : Fin 12 := ⟨V.length,by omega⟩
    have small : mode.val < 6 := by change V.length < 6; omega
    exact model mode V [] S vn (by simp) sn (fun _ h => h) (by simp) (fun _ h => h)
      (by simp) (by simp [firstGroup,small,mode]) (fun h => False.elim (by omega))
      (by simp; omega) (fun _ => allRed) (by simp)
  by_cases bigBoth : 3 ≤ V.length ∧ 5 ≤ Z.length
  · exact fromGroups 10 3 5 0 rfl rfl (by decide) bigBoth.1 bigBoth.2 (by omega) (by decide)
      (fun h => False.elim (by omega))
  by_cases pairSix : 2 ≤ V.length ∧ 6 ≤ Z.length
  · exact fromGroups 8 2 6 0 rfl rfl (by decide) pairSix.1 pairSix.2 (by omega) (by decide)
      (fun _ => edgeSix Z zn (fun _ h => subS (subZ h)) pairSix.2)
  by_cases nine : E.P.length = 9
  · by_cases short : V.length ≤ 1
    · obtain ⟨L,nd,sub,size,stable⟩ := stableS 0 (by omega)
      exact closeS (by omega) L nd sub (by omega) stable
    have e : ∃ a ∈ Z, ∃ b ∈ Z, R.Adj a b :=
      choose_edge_or_stable Z zn 3 (by omega) (fun L nd sub len st =>
        closeP (by omega) L nd (fun _ h => subS (subZ (sub h))) (by omega) st)
    have zv : Z.length ≤ 5 := by
      apply Classical.byContradiction; intro h; exact pairSix ⟨by omega,by omega⟩
    by_cases v₂ : V.length = 2
    · by_cases z₄ : Z.length = 4
      · exact fromGroups 6 2 4 2 rfl rfl (by decide) (by omega) (by omega) (by omega) (by decide) (fun _ => e)
      · exact fromGroups 7 2 5 1 rfl rfl (by decide) (by omega) (by omega) (by omega) (by decide) (fun _ => e)
    have z₄ : Z.length = 4 := by
      apply Classical.byContradiction; intro h; exact bigBoth ⟨by omega,by omega⟩
    by_cases v₃ : V.length = 3
    · exact fromGroups 9 3 4 1 rfl rfl (by decide) (by omega) (by omega) (by omega) (by decide) (fun h => False.elim (by omega))
    · exact fromGroups 11 4 4 0 rfl rfl (by decide) (by omega) (by omega) (by omega) (by decide) (fun h => False.elim (by omega))
  by_cases ten : E.P.length = 10
  · have vCap : V.length ≤ 2 := by
      apply Classical.byContradiction; intro h; exact bigBoth ⟨by omega,by omega⟩
    obtain ⟨L,nd,sub,size,stable⟩ := stableS 0 (by omega)
    exact closeS (by omega) L nd sub (by omega) stable
  have vCap : V.length ≤ 1 := by
    apply Classical.byContradiction; intro h; exact pairSix ⟨by omega,by omega⟩
  by_cases eleven : E.P.length = 11
  · obtain ⟨L,nd,sub,size,stable⟩ := stableS 1 (by omega)
    exact closeS (by omega) L nd sub (by omega) stable
  by_cases sLarge : 12 ≤ S.length
  · obtain ⟨L,nd,sub,size,stable⟩ := stableS 2 (by omega)
    exact noSix L nd (fun _ h => subS (sub h)) (by omega) stable
  have p12 : E.P.length = 12 := by omega
  have vOne : V.length = 1 := by omega
  have s11 : S.length = 11 := by omega
  have zSeven : 7 ≤ Z.length := by omega
  obtain ⟨tri,a,b,c,d,nd,sub,pattern⟩ := choose_matching_or_triangle Z zn zSeven
    (fun L n h l => edgeSix L n (fun _ e => subS (subZ (h e))) l)
  obtain ⟨tail,tl,tn,ts⟩ := extend_list Z [a,b,c,d] zn nd sub 7 (by simp) zSeven
  let Seven := [a,b,c,d] ++ tail
  have sevenLen : Seven.length = 7 := by simp [Seven] at tl ⊢; omega
  obtain ⟨e,he,ef⟩ := find_outside (used := Seven) sn (by omega)
  obtain ⟨v,hv,_⟩ := find_outside (used := []) vn (by simp; omega)
  let L := Seven ++ [e]
  have len : L.length = 8 := by simp [L,sevenLen]
  have Lₙ : L.Nodup := List.nodup_append.mpr
    ⟨tn,by simp,fun x hx y hy eq => ef ((eq.trans (List.mem_singleton.mp hy)) ▸ hx)⟩
  have ls : L ⊆ S := by
    intro x hx
    exact (List.mem_append.mp hx).elim (fun h => subZ (ts h)) (fun h => (List.mem_singleton.mp h).symm ▸ he)
  let f (i : Fin 8) := inList L (Fin.cast len.symm i)
  have fi : Function.Injective f := (inList_injective L Lₙ).comp
    (fun _ _ h => Fin.ext (congrArg (fun i : Fin L.length => i.val) h))
  have fm (i : Fin 8) : f i ∈ S := ls (inList_mem _ _)
  have fz (i : Fin 8) (h : i.val < 7) : f i ∈ Z := by
    change (Seven ++ [e])[i.val]'(Nat.lt_of_lt_of_le i.isLt (Nat.le_of_eq len.symm)) ∈ Z
    rw [List.getElem_append_left (by omega : i.val < Seven.length)]
    exact ts (List.getElem_mem _)
  have fg (i : Fin 8) (h : i.val < 4) :
      f i = ([a,b,c,d] : List (Fin 41))[i.val]'h := by
    change (([a,b,c,d] ++ tail) ++ [e])[i.val]'(Nat.lt_of_lt_of_le i.isLt (Nat.le_of_eq len.symm)) = _
    rw [List.getElem_append_left (by change i.val < Seven.length; omega),List.getElem_append_left h]
  have shape (i j : Fin 8) (h : matchingOrTriangle tri i.val j.val) : R.Adj (f i) (f j) := by
    have bounds : i.val < 4 ∧ j.val < 4 := by
      exact matchingOrTriangle_bounds tri h
    rw [fg i bounds.1,fg j bounds.2]
    exact pattern ⟨i.val,bounds.1⟩ ⟨j.val,bounds.2⟩ h
  let six := (List.finRange 6).map (f ∘ retainedSix tri)
  have sixNd : six.Nodup := List.pairwise_map.mpr ((List.nodup_finRange 6).imp
    (fun h e => h ((fi.comp (retained_six_injective tri)) e)))
  have sixSub : six ⊆ E.P := fun x hx => by
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp hx
    exact subS (fm _)
  obtain ⟨u,hu,w,hw,edge⟩ := edgeSix six sixNd sixSub (by simp [six])
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp hu
  obtain ⟨j,_,rfl⟩ := List.mem_map.mp hw
  have finish (i j : Fin 6) (ij : i < j)
      (ed : R.Adj (f (retainedSix tri i)) (f (retainedSix tri j))) : False :=
    noCycle (twelve_model_sound tri f v Q fi qt
      (fun l eq => sepVS v hv (eq ▸ fm l))
      (fun l => qFresh _ (subS (fm l))) (qFresh v (subV hv))
      (fun l k => reS _ (fm l) k)
      (fun l h => R.symmetric (reVZ v hv _ (fz l h)))
      shape i j ij ed)
  rcases Nat.lt_trichotomy i.val j.val with h | h | h
  · exact finish i j h edge
  · have eq : i = j := Fin.ext h
    subst j
    exact R.loopless _ edge
  · exact finish j i h (R.symmetric edge)

/-- Four-site confinement is incompatible with a red stable seventeen. -/
theorem Stable17Exterior.exclude_confined_attachments {colour : EdgeColouring 41} {red : Fin 3}
    {C : BlueCliquePair colour red 7 10} {hsym : ∀ u v, colour u v = colour v u}
    (E : Stable17Exterior C hsym) (K : GreenStarCut C) (no : ¬ MonochromaticC11 colour)
    (many : 5 ≤ (E.P ++ E.W).countP (fun x => decide
      (3 ≤ (colourGraph colour hsym C.blue).neighbourCountOn C.left x)))
    (low : (E.P.filter fun x => decide
      ((colourGraph colour hsym C.blue).neighbourCountOn C.left x ≤ 2)).length ≤ 5)
    (cap : blueSupportUnion (colourGraph colour hsym C.blue) C.left
      ((E.P ++ E.W).filter fun v => decide
        (2 ≤ (colourGraph colour hsym C.blue).neighbourCountOn C.left v)) ≤ 4) : False := by
  obtain ⟨F⟩ := confined_sites E no many cap
  exact F.exclude K no low

end RamseyC11
end
