module
import all RamseyC9.ColourGraphs

namespace RamseyC9

/-- A simple path of a specified length between labelled vertices. -/
structure Graph.SimplePath (G : Graph n) (length : Nat) (start finish : Fin n) where
  vertex : Fin (length + 1) → Fin n
  injective : Function.Injective vertex
  first : vertex ⟨0, Nat.succ_pos length⟩ = start
  last : vertex (Fin.last length) = finish
  consecutive (i : Fin length) : G.Adj (vertex i.castSucc) (vertex i.succ)

def Graph.SimplePath.liftInduced {G : Graph n} (vertices : Fin m → Fin n)
    (hinj : Function.Injective vertices) {a b : Fin m}
    (path : (G.induced vertices).SimplePath length a b) :
    G.SimplePath length (vertices a) (vertices b) where
  vertex := vertices ∘ path.vertex
  injective := fun _ _ heq => path.injective (hinj heq)
  first := congrArg vertices path.first
  last := congrArg vertices path.last
  consecutive := path.consecutive

/-- The part of a simple path between two specified positions. -/
def Graph.SimplePath.segment {G : Graph n} {a b : Fin n}
    (P : G.SimplePath d a b) (start finish : Fin (d + 1)) (h : start.val ≤ finish.val) :
    G.SimplePath (finish.val - start.val) (P.vertex start) (P.vertex finish) where
  vertex i := P.vertex ⟨start.val + i.val, by have := i.isLt; have := finish.isLt; omega⟩
  injective := fun i j heq => Fin.ext (by
    have hval := congrArg Fin.val (P.injective heq)
    change start.val + i.val = start.val + j.val at hval
    omega)
  first := congrArg P.vertex (Fin.ext (Nat.add_zero _))
  last := congrArg P.vertex (Fin.ext (by
    change start.val + (finish.val - start.val) = finish.val
    omega))
  consecutive i := by
    exact P.consecutive ⟨start.val + i.val, by have := i.isLt; have := finish.isLt; omega⟩

def Graph.SimplePath.single (G : Graph n) (x : Fin n) : G.SimplePath 0 x x :=
  ⟨fun _ => x, fun i j _ => Fin.ext (by have := i.isLt; have := j.isLt; omega),
    rfl, rfl, Fin.elim0⟩

def Graph.SimplePath.one {G : Graph n} {x y : Fin n} (h : G.Adj x y) :
    G.SimplePath 1 x y where
  vertex i := if i.val = 0 then x else y
  injective i j heq := by
    have hx : x ≠ y := fun he => G.loopless x (he ▸ h)
    apply Fin.ext
    have hi := i.isLt
    have hj := j.isLt
    by_cases h₁ : i.val = 0 <;> by_cases h₂ : j.val = 0
    · omega
    · exact False.elim (hx (by simpa [h₁, h₂] using heq))
    · exact False.elim (hx (by simpa [h₁, h₂] using heq.symm))
    · omega
  first := rfl
  last := rfl
  consecutive i := by
    have hi : i.val = 0 := by have := i.isLt; omega
    change G.Adj (if i.val = 0 then x else y) (if i.val + 1 = 0 then x else y)
    simpa [hi] using h

/-- Concatenate two simple paths whose intersection is their common endpoint. -/
def Graph.SimplePath.join {G : Graph n} {a b c : Fin n}
    (P : G.SimplePath d a b) (Q : G.SimplePath e b c)
    (h : ∀ i j, P.vertex i = Q.vertex j → P.vertex i = b) : G.SimplePath (d + e) a c := by
  let v (i : Fin (d + e + 1)) :=
    if hi : i.val < d then P.vertex ⟨i.val, by omega⟩ else Q.vertex ⟨i.val - d, by omega⟩
  have hp (i : Fin (d + e + 1)) (hi : i.val < d) :
      v i = P.vertex ⟨i.val, by omega⟩ := dite_eq_left hi
  have hq (i : Fin (d + e + 1)) (hi : d ≤ i.val) :
      v i = Q.vertex ⟨i.val - d, by omega⟩ := dite_eq_right (by omega)
  refine ⟨v, ?_, ?_, ?_, ?_⟩
  · intro i j heq
    have hi' := i.isLt
    have hj' := j.isLt
    apply Fin.ext
    by_cases hi : i.val < d <;> by_cases hj : j.val < d
    · rw [hp _ hi, hp _ hj] at heq
      exact congrArg (fun j : Fin (d + 1) => j.val) (P.injective heq)
    · rw [hp _ hi, hq _ (by omega)] at heq
      have hlast := congrArg Fin.val (P.injective ((h _ _ heq).trans P.last.symm))
      exact False.elim (by change i.val = d at hlast; omega)
    · rw [hq _ (by omega), hp _ hj] at heq
      have hlast := congrArg Fin.val (P.injective ((h _ _ heq.symm).trans P.last.symm))
      exact False.elim (by change j.val = d at hlast; omega)
    · rw [hq _ (by omega), hq _ (by omega)] at heq
      have he := congrArg Fin.val (Q.injective heq)
      change i.val - d = j.val - d at he
      omega
  · by_cases hd : 0 < d
    · rw [hp _ hd]
      exact P.first
    · rw [hq _ (by change d ≤ 0; omega)]
      have he : (⟨0, Nat.succ_pos d⟩ : Fin (d + 1)) = Fin.last d := Fin.ext (by
        change 0 = d
        omega)
      have hz : (⟨0 - d, by omega⟩ : Fin (e + 1)) = ⟨0, Nat.succ_pos e⟩ := Fin.ext (Nat.zero_sub d)
      rw [hz]
      exact Q.first.trans (P.last.symm.trans ((congrArg P.vertex he).symm.trans P.first))
  · rw [hq _ (by change d ≤ d + e; omega)]
    refine (congrArg Q.vertex (Fin.ext ?_)).trans Q.last
    change d + e - d = e
    omega
  · intro i
    have hi' := i.isLt
    by_cases hi : i.val < d
    · rw [hp _ hi]
      let j : Fin d := ⟨i.val, hi⟩
      by_cases hborder : i.val + 1 = d
      · rw [hq _ (by change d ≤ i.val + 1; omega)]
        have hj : j.succ = Fin.last d := Fin.ext hborder
        have hz : (⟨i.succ.val - d, by omega⟩ : Fin (e + 1)) = ⟨0, Nat.succ_pos e⟩ :=
          Fin.ext (by change i.val + 1 - d = 0; omega)
        rw [hz, Q.first]
        have he := P.consecutive j
        rw [hj, P.last] at he
        exact he
      · rw [hp _ (by change i.val + 1 < d; omega)]
        exact P.consecutive j
    · rw [hq _ (by change d ≤ i.val; omega), hq _ (by change d ≤ i.val + 1; omega)]
      let j : Fin e := ⟨i.val - d, by omega⟩
      have hj : (⟨i.succ.val - d, by omega⟩ : Fin (e + 1)) = j.succ :=
        Fin.ext (by change i.val + 1 - d = i.val - d + 1; omega)
      rw [hj]
      exact Q.consecutive j

theorem Graph.SimplePath.join_vertex_left {G : Graph n} {a b c : Fin n}
    (P : G.SimplePath d a b) (Q : G.SimplePath e b c)
    (h : ∀ i j, P.vertex i = Q.vertex j → P.vertex i = b)
    (i : Fin (d + e + 1)) (hi : i.val < d) :
    (P.join Q h).vertex i = P.vertex ⟨i.val, by omega⟩ :=
  dite_eq_left hi

theorem Graph.SimplePath.join_vertex_right {G : Graph n} {a b c : Fin n}
    (P : G.SimplePath d a b) (Q : G.SimplePath e b c)
    (h : ∀ i j, P.vertex i = Q.vertex j → P.vertex i = b)
    (i : Fin (d + e + 1)) (hi : d ≤ i.val) :
    (P.join Q h).vertex i = Q.vertex ⟨i.val - d, by omega⟩ :=
  dite_eq_right (by omega)

/-- A graph on at least three vertices is 2-connected if deleting any
one vertex leaves a path between any two of the remaining vertices. -/
def Graph.IsTwoConnected (G : Graph n) : Prop :=
  3 ≤ n ∧ ∀ removed a b, a ≠ removed → b ≠ removed →
    ∃ (length : Nat) (path : G.SimplePath length a b), ∀ i, path.vertex i ≠ removed

/-- Between distinct vertices of a clique, every positive path length below
the clique order is attained using only clique vertices. -/
theorem Graph.clique_paths {G : Graph n} (clique : Fin m → Fin n)
    (hinj : Function.Injective clique) (hedge : ∀ u v, u ≠ v → G.Adj (clique u) (clique v))
    (a b : Fin m) (hne : a ≠ b) (hpositive : 0 < length) (hsmall : length < m) :
    ∃ path : G.SimplePath length (clique a) (clique b),
      ∀ i, ∃ j, path.vertex i = clique j := by
  let pool := (List.finRange m).filter fun x => decide (x ≠ a ∧ x ≠ b)
  have hpool {x} (hx : x ∈ pool) : x ≠ a ∧ x ≠ b :=
    of_decide_eq_true (List.mem_filter.mp hx).2
  have hpoolSize : m ≤ pool.length + 2 := by
    have hsubset : List.finRange m ⊆ a :: b :: pool := by
      intro x hx
      by_cases ha : x = a
      · simp [ha]
      by_cases hb : x = b
      · simp [hb]
      · simp [pool, ha, hb, hx]
    simpa using (List.nodup_finRange m).length_le_of_subset hsubset
  let mid := pool.take (length - 1)
  have hmidSize : mid.length = length - 1 := by
    rw [show mid = pool.take (length - 1) from rfl, List.length_take]
    exact Nat.min_eq_left (by omega)
  let indices := a :: (mid ++ [b])
  have hsize : indices.length = length + 1 := by
    simp only [indices, List.length_cons, List.length_append, hmidSize, List.length_nil]
    omega
  have hnodup : indices.Nodup := by
    have hmidNodup : mid.Nodup :=
      (List.Pairwise.filter _ (List.nodup_finRange m)).take
    refine List.nodup_cons.mpr ⟨?_, List.nodup_append.mpr ⟨hmidNodup, by simp, ?_⟩⟩
    · intro ha
      rcases List.mem_append.mp ha with h | h
      · exact (hpool (List.mem_of_mem_take h)).1 rfl
      · exact hne (by simpa using h)
    · intro x hx y hy
      have hy' : y = b := by simpa using hy
      exact hy' ▸ (hpool (List.mem_of_mem_take hx)).2
  let label (i : Fin (length + 1)) := indices[i.val]'(by rw [hsize]; exact i.isLt)
  have hlabel : Function.Injective label := fun i j heq =>
    Fin.ext (hnodup.eq_of_getElem_eq _ _ heq)
  have hstart : label ⟨0, Nat.succ_pos length⟩ = a := rfl
  have hfinish : label (Fin.last length) = b := by
    have hl : length = mid.length + 1 := by omega
    have hindex : (Fin.last length).val = mid.length + 1 := hl
    simp only [label, hindex, indices, List.getElem_cons_succ]
    rw [List.getElem_append_right (Nat.le_refl _)]
    simp
  let path : G.SimplePath length (clique a) (clique b) :=
    { vertex := clique ∘ label
      injective := fun _ _ heq => hlabel (hinj heq)
      first := congrArg clique hstart
      last := congrArg clique hfinish
      consecutive := fun i => hedge _ _ (fun h => by
        have heq := congrArg Fin.val (hlabel h)
        simp at heq) }
  exact ⟨path, fun i => ⟨label i, rfl⟩⟩

/-- Join two simple paths going in opposite directions between the same endpoints.
The paths with their respective final vertices omitted must be disjoint. -/
theorem Graph.cycle_of_two_paths {G : Graph n} {a b : Fin n} {d e : Nat}
    (left : G.SimplePath d a b) (right : G.SimplePath e b a)
    (hd : 0 < d) (he : 0 < e)
    (hdisjoint : ∀ i j, i.val < d → j.val < e → left.vertex i ≠ right.vertex j) :
    ∃ cycle : Fin (d + e) → Fin n, Function.Injective cycle ∧
      ∀ i, G.Adj (cycle i) (cycle ⟨(i.val + 1) % (d + e), Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)⟩) := by
  let successor (i : Fin (d + e)) : Fin (d + e) :=
    ⟨(i.val + 1) % (d + e), Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)⟩
  let cycle (i : Fin (d + e)) : Fin n :=
    if hi : i.val < d then left.vertex ⟨i.val, by omega⟩
    else right.vertex ⟨i.val - d, by omega⟩
  have leftPart (i : Fin (d + e)) (hi : i.val < d) :
      cycle i = left.vertex ⟨i.val, by omega⟩ := dite_eq_left hi
  have rightPart (i : Fin (d + e)) (hi : d ≤ i.val) :
      cycle i = right.vertex ⟨i.val - d, by omega⟩ := dite_eq_right (by omega)
  have first : cycle ⟨0, by omega⟩ = a :=
    (leftPart _ hd).trans left.first
  refine ⟨cycle, ?_, ?_⟩
  · intro i j hij
    have hi' := i.isLt
    have hj' := j.isLt
    by_cases hi : i.val < d
    · by_cases hj : j.val < d
      · rw [leftPart i hi, leftPart j hj] at hij
        exact Fin.ext (congrArg (fun idx : Fin (d + 1) => idx.val) (left.injective hij))
      · rw [leftPart i hi, rightPart j (by omega)] at hij
        exact False.elim (hdisjoint _ _ hi (by change j.val - d < e; omega) hij)
    · by_cases hj : j.val < d
      · rw [rightPart i (by omega), leftPart j hj] at hij
        exact False.elim (hdisjoint _ _ hj (by change i.val - d < e; omega) hij.symm)
      · rw [rightPart i (by omega), rightPart j (by omega)] at hij
        have heq := congrArg Fin.val (right.injective hij)
        apply Fin.ext
        change i.val - d = j.val - d at heq
        omega
  · intro i
    change G.Adj (cycle i) (cycle (successor i))
    have hi' := i.isLt
    by_cases hclose : i.val + 1 = d + e
    · have hnext : successor i = ⟨0, by omega⟩ :=
        Fin.ext (by simp [successor, hclose])
      have hi : d ≤ i.val := by omega
      rw [hnext, first, rightPart i hi]
      let idx : Fin e := ⟨i.val - d, by omega⟩
      have hlast : idx.succ = Fin.last e := Fin.ext (by
        change i.val - d + 1 = e
        omega)
      have hstep := right.consecutive idx
      rw [hlast, right.last] at hstep
      exact hstep
    · have hnext : (successor i).val = i.val + 1 := by
        exact Nat.mod_eq_of_lt (by omega)
      by_cases hi : i.val < d
      · let idx : Fin d := ⟨i.val, hi⟩
        rw [leftPart i hi]
        by_cases hborder : i.val + 1 = d
        · rw [rightPart (successor i) (by omega)]
          have hr : (⟨(successor i).val - d, by omega⟩ : Fin (e + 1)) = ⟨0, Nat.succ_pos e⟩ :=
            Fin.ext (by simp [hnext, hborder])
          rw [hr, right.first]
          have hl : idx.succ = Fin.last d := Fin.ext hborder
          have hstep := left.consecutive idx
          rw [hl, left.last] at hstep
          exact hstep
        · rw [leftPart (successor i) (by omega)]
          have hl : (⟨(successor i).val, by omega⟩ : Fin (d + 1)) = idx.succ := Fin.ext hnext
          rw [hl]
          exact left.consecutive idx
      · let idx : Fin e := ⟨i.val - d, by omega⟩
        rw [rightPart i (by omega), rightPart (successor i) (by omega)]
        have hr : (⟨(successor i).val - d, by omega⟩ : Fin (e + 1)) = idx.succ := Fin.ext (by
          change (successor i).val - d = i.val - d + 1
          omega)
        rw [hr]
        exact right.consecutive idx

theorem Graph.containsC9_of_two_paths {G : Graph n} {a b : Fin n} {d e : Nat}
    (left : G.SimplePath d a b) (right : G.SimplePath e b a)
    (hd : 0 < d) (he : 0 < e) (hlength : d + e = 9)
    (hdisjoint : ∀ i j, i.val < d → j.val < e → left.vertex i ≠ right.vertex j) :
    G.ContainsC9 := by
  have h := G.cycle_of_two_paths left right hd he hdisjoint
  rw [hlength] at h
  exact h

/-- A vertex outside a seven-edge path cannot attach to both endpoints of
the path in a graph with no 9-cycle. This is the single-profile exclusion
used by the finite clique checkers. -/
theorem Graph.containsC9_of_seven_path {G : Graph n} {a b : Fin n}
    (path : G.SimplePath 7 a b) (outside : Fin n)
    (hfresh : ∀ i, path.vertex i ≠ outside)
    (hstart : G.Adj outside a) (hfinish : G.Adj b outside) : G.ContainsC9 := by
  let cycle (i : Fin 9) : Fin n :=
    if hi : i.val < 8 then path.vertex ⟨i.val, hi⟩ else outside
  have inside (i : Fin 9) (hi : i.val < 8) : cycle i = path.vertex ⟨i.val, hi⟩ := dite_eq_left hi
  have external (i : Fin 9) (hi : ¬ i.val < 8) : cycle i = outside := dite_eq_right hi
  refine ⟨cycle, ?_, ?_⟩
  · intro i j heq
    by_cases hi : i.val < 8
    · by_cases hj : j.val < 8
      · rw [inside i hi, inside j hj] at heq
        exact Fin.ext (congrArg (fun idx : Fin 8 => idx.val) (path.injective heq))
      · rw [inside i hi, external j hj] at heq
        exact False.elim (hfresh _ heq)
    · by_cases hj : j.val < 8
      · rw [external i hi, inside j hj] at heq
        exact False.elim (hfresh _ heq.symm)
      · exact Fin.ext (by omega)
  · intro i
    by_cases hi : i.val < 7
    · have hnext : (next i).val = i.val + 1 := Nat.mod_eq_of_lt (by omega)
      let idx : Fin 7 := ⟨i.val, hi⟩
      rw [inside i (by omega), inside (next i) (by omega)]
      have heq : (⟨(next i).val, by omega⟩ : Fin 8) = idx.succ := Fin.ext hnext
      rw [heq]
      exact path.consecutive idx
    · by_cases heq : i.val = 7
      · have hi' : i = ⟨7, by decide⟩ := Fin.ext heq
        subst i
        change G.Adj (path.vertex (Fin.last 7)) outside
        rwa [path.last]
      · have hi' : i = ⟨8, by decide⟩ := Fin.ext (by change i.val = 8; omega)
        subst i
        change G.Adj outside (path.vertex ⟨0, by decide⟩)
        rwa [path.first]

/-- An outside attachment profile cannot contain both ends of a simple
seven-edge path in the induced core. -/
theorem Graph.not_both_attachments {G : Graph n} (havoid : ¬ G.ContainsC9)
    (core : Fin m → Fin n) (hinj : Function.Injective core) {a b : Fin m}
    (path : (G.induced core).SimplePath 7 a b) (outside : Fin n)
    (hfresh : ∀ i, core i ≠ outside) :
    ¬ (G.Adj outside (core a) ∧ G.Adj outside (core b)) := by
  rintro ⟨hstart, hfinish⟩
  exact havoid (G.containsC9_of_seven_path (path.liftInduced core hinj) outside
    (fun i => hfresh (path.vertex i)) hstart (G.symmetric hfinish))

/-- An ear of length (d) on a clique closes to a 9-cycle whenever the
complementary length (9-d) is positive and smaller than the clique order. -/
theorem Graph.containsC9_of_clique_ear {G : Graph n} (clique : Fin m → Fin n)
    (hinj : Function.Injective clique) (hedge : ∀ u v, u ≠ v → G.Adj (clique u) (clique v))
    {a b : Fin m} (hne : a ≠ b) {d : Nat} (hpositive : 0 < d)
    (hbelow : d < 9) (hlarge : 9 - d < m)
    (ear : G.SimplePath d (clique a) (clique b))
    (hfresh : ∀ i, 0 < i.val → i.val < d → ∀ j, ear.vertex i ≠ clique j) :
    G.ContainsC9 := by
  obtain ⟨inner, hinner⟩ := G.clique_paths clique hinj hedge b a hne.symm (by omega) hlarge
  refine G.containsC9_of_two_paths ear inner hpositive (by omega) (by omega) ?_
  intro i j hi hj heq
  rcases Nat.eq_zero_or_pos i.val with hzero | hipos
  · have hi0 : i = ⟨0, Nat.succ_pos d⟩ := Fin.ext hzero
    rw [hi0, ear.first] at heq
    have hjLast := congrArg Fin.val (inner.injective (inner.last.trans heq))
    simp at hjLast
    omega
  · obtain ⟨k, hk⟩ := hinner j
    exact hfresh i hipos hi k (heq.trans hk)

/-- Interleave distinct representatives with an ordered list of distinct
vertices to obtain a simple alternating path. -/
def Graph.alternatingPath (G : Graph n)
    (outer : Fin (d + 1) → Fin n) (inner : Fin d → Fin n)
    (houter : Function.Injective outer) (hinner : Function.Injective inner)
    (hdisj : ∀ i j, outer i ≠ inner j)
    (hleft : ∀ i, G.Adj (outer i.castSucc) (inner i))
    (hright : ∀ i, G.Adj (inner i) (outer i.succ)) :
    G.SimplePath (2 * d) (outer 0) (outer (Fin.last d)) := by
  let vertex (i : Fin (2 * d + 1)) : Fin n :=
    if hi : i.val % 2 = 0 then outer ⟨i.val / 2, by omega⟩
    else inner ⟨i.val / 2, by omega⟩
  have even (i : Fin (2 * d + 1)) (hi : i.val % 2 = 0) :
      vertex i = outer ⟨i.val / 2, by omega⟩ := dite_eq_left hi
  have odd (i : Fin (2 * d + 1)) (hi : i.val % 2 ≠ 0) :
      vertex i = inner ⟨i.val / 2, by omega⟩ := dite_eq_right hi
  refine ⟨vertex, ?_, ?_, ?_, ?_⟩
  · intro i j heq
    by_cases hi : i.val % 2 = 0 <;> by_cases hj : j.val % 2 = 0
    · have h := congrArg Fin.val (houter ((even i hi).symm.trans (heq.trans (even j hj))))
      exact Fin.ext (by change i.val / 2 = j.val / 2 at h; omega)
    · exact False.elim (hdisj _ _ ((even i hi).symm.trans (heq.trans (odd j hj))))
    · exact False.elim (hdisj _ _ ((even j hj).symm.trans (heq.symm.trans (odd i hi))))
    · have h := congrArg Fin.val (hinner ((odd i hi).symm.trans (heq.trans (odd j hj))))
      exact Fin.ext (by change i.val / 2 = j.val / 2 at h; omega)
  · rw [even _ (by rfl)]
    exact congrArg outer (Fin.ext (by simp))
  · rw [even _ (by change 2 * d % 2 = 0; omega)]
    exact congrArg outer (Fin.ext (by change 2 * d / 2 = d; omega))
  · intro i
    let j : Fin d := ⟨i.val / 2, by omega⟩
    by_cases hi : i.val % 2 = 0
    · have hodd : i.succ.val % 2 ≠ 0 := by change (i.val + 1) % 2 ≠ 0; omega
      have hbound : i.succ.val / 2 < d := by change (i.val + 1) / 2 < d; omega
      rw [even _ hi, odd _ hodd]
      have h : (⟨i.succ.val / 2, hbound⟩ : Fin d) = j := Fin.ext (by
        change (i.val + 1) / 2 = i.val / 2
        omega)
      rw [h]
      exact hleft j
    · rw [odd _ hi, even _ (by change (i.val + 1) % 2 = 0; omega)]
      have h : (⟨i.succ.val / 2, by omega⟩ : Fin (d + 1)) = j.succ := Fin.ext (by
        change (i.val + 1) / 2 = i.val / 2 + 1
        omega)
      rw [h]
      exact hright j

/-- Closing a simple path of eight edges by one edge gives a 9-cycle. -/
theorem Graph.containsC9_of_eight_path {G : Graph n} {a b : Fin n}
    (path : G.SimplePath 8 a b) (hclose : G.Adj b a) : G.ContainsC9 := by
  have hne : b ≠ a := fun h => G.loopless a (h ▸ hclose)
  let edge : G.SimplePath 1 b a :=
    { vertex := fun i => if i.val = 0 then b else a
      injective := by
        intro i j heq
        apply Fin.ext
        by_cases hi : i.val = 0 <;> by_cases hj : j.val = 0
        · omega
        · exact False.elim (hne (by simpa [hi, hj] using heq))
        · exact False.elim (hne (by simpa [hi, hj] using heq.symm))
        · omega
      first := rfl
      last := rfl
      consecutive := by
        intro i
        have hi : i = 0 := Fin.ext (by have := i.isLt; omega)
        subst i
        exact hclose }
  refine G.containsC9_of_two_paths path edge (by decide) (by decide) (by decide) ?_
  intro i j hi hj heq
  have hj0 : j = 0 := Fin.ext (by change j.val = 0; omega)
  have hlast : path.vertex i = path.vertex (Fin.last 8) := by
    rw [hj0] at heq
    exact heq.trans path.last.symm
  have h := congrArg Fin.val (path.injective hlast)
  change i.val = 8 at h
  omega

/-- Connect the endpoints of a six-edge path via two fresh adjacent vertices. -/
theorem Graph.containsC9_of_six_path {G : Graph n} {a b u v : Fin n}
    (path : G.SimplePath 6 a b) (hu : ∀ i, path.vertex i ≠ u)
    (hv : ∀ i, path.vertex i ≠ v) (hau : G.Adj u a) (hbv : G.Adj b v)
    (hvu : G.Adj v u) : G.ContainsC9 := by
  have hba : b ≠ a := by
    intro h
    have heq := path.injective (path.last.trans (h.trans path.first.symm))
    have impossible := congrArg Fin.val heq
    change 6 = 0 at impossible
    omega
  have hb₁ : b ≠ v := path.last ▸ hv (Fin.last 6)
  have hb₂ : b ≠ u := path.last ▸ hu (Fin.last 6)
  have ha₁ : v ≠ a := (path.first ▸ hv 0).symm
  have ha₂ : u ≠ a := (path.first ▸ hu 0).symm
  have hvu' : v ≠ u := fun h => G.loopless u (h ▸ hvu)
  let order := [b, v, u, a]
  let labels (i : Fin 4) := order[i.val]'i.isLt
  have hnodup : order.Nodup := by simp [order, List.nodup_cons, hba, hb₁, hb₂, ha₁, ha₂, hvu']
  let short : G.SimplePath 3 b a :=
    { vertex := labels
      injective := fun _ _ heq => Fin.ext (hnodup.eq_of_getElem_eq _ _ heq)
      first := rfl
      last := rfl
      consecutive := by
        intro i
        have cases : ∀ i : Fin 3, i = 0 ∨ i = 1 ∨ i = 2 := by decide
        rcases cases i with h | h | h
        · subst i; exact hbv
        · subst i; exact hvu
        · subst i; exact hau }
  apply G.containsC9_of_two_paths path short (by decide) (by decide) (by decide)
  intro i j hi hj heq
  have cases : ∀ j : Fin 4, j.val < 3 → j = 0 ∨ j = 1 ∨ j = 2 := by decide
  rcases cases j hj with h | h | h
  · subst j
    have h := congrArg Fin.val (path.injective (heq.trans path.last.symm))
    change i.val = 6 at h
    omega
  · subst j; exact hv i heq
  · subst j; exact hu i heq

#print axioms Graph.containsC9_of_clique_ear
#print axioms Graph.containsC9_of_two_paths
#print axioms Graph.containsC9_of_seven_path
#print axioms Graph.not_both_attachments

end RamseyC9
