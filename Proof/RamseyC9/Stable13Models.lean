module
import all RamseyC9.Paths

namespace RamseyC9

/-- In the first six models, the exceptional vertex is 5 on the
eight-vertex side. In the last model it is 0 on the six-vertex side. -/
def stable13PrimaryEdge (model : Fin 7) (u v : Fin 13) : Bool :=
  let a := min u.val v.val
  let b := max u.val v.val
  if a = b then false else
    if model.val < 6 then
      decide (b < 5 ∨ 5 ≤ a ∨ (a < model.val ∧ b = 5))
    else
      decide (b < 6 ∨ 6 ≤ a ∨ (a = 0 ∧ 6 ≤ b ∧ b < 12))

def stable13SmallSide (model : Fin 7) (i : Fin 5) : Fin 13 :=
  ⟨i.val + (if model.val < 6 then 0 else 1), by split <;> omega⟩

def stable13LargeSide (i : Fin 7) : Fin 13 := ⟨i.val + 6, by omega⟩

def stable13CrossEdge (model : Fin 7) (u v : Fin 13) : Bool :=
  let small (x : Fin 13) := if model.val < 6 then decide (x.val < 5)
    else decide (0 < x.val ∧ x.val < 6)
  (small u && decide (6 ≤ v.val)) || (small v && decide (6 ≤ u.val))

def searchFinitePath (edge : Fin n → Fin n → Bool) (finish : Fin n) :
    Nat → Fin n → List (Fin n) → Option (List (Fin n))
  | 0, start, _ => if edge start finish then some [start, finish] else none
  | k + 1, start, available =>
    available.findSome? fun v =>
      if edge start v then (searchFinitePath edge finish k v (available.erase v)).map (start :: ·)
      else none

def finitePath (edge : Fin m → Fin m → Bool) (a b : Fin m) (d : Nat) :
    List (Fin m) :=
  (searchFinitePath edge b (d - 1) a ((List.finRange m).filter fun v => v != a && v != b)).getD []

def checksPath (edge : Fin m → Fin m → Bool) (a b : Fin m)
    (d : Nat) (vertices : List (Fin m)) : Bool :=
  decide (vertices.length = d + 1) && decide vertices.Nodup &&
    (vertices[0]? == some a) && (vertices[d]? == some b) &&
    (List.finRange d).all (fun i => edge (vertices[i.val]?.getD a) (vertices[i.val + 1]?.getD b))

theorem lift_checked_path {G : Graph n} (vertex : Fin m → Fin n)
    (hinj : Function.Injective vertex) (edge : Fin m → Fin m → Bool)
    (hedge : ∀ i j, edge i j = true → G.Adj (vertex i) (vertex j))
    (labels : List (Fin m)) (a b : Fin m) (d : Nat)
    (checked : checksPath edge a b d labels = true) :
    ∃ path : G.SimplePath d (vertex a) (vertex b), ∀ i, ∃ j, path.vertex i = vertex j := by
  simp only [checksPath, Bool.and_eq_true_iff, decide_eq_true_eq, beq_iff_eq] at checked
  obtain ⟨⟨⟨⟨hlen, hnodup⟩, hstart⟩, hend⟩, he⟩ := checked
  let label (i : Fin (d + 1)) := labels[i.val]'(by rw [hlen]; exact i.isLt)
  have idx : Function.Injective label := fun _ _ heq => Fin.ext (hnodup.eq_of_getElem_eq _ _ heq)
  refine ⟨⟨vertex ∘ label, fun _ _ h => idx (hinj h), ?_, ?_, ?_⟩,
    fun i => ⟨label i, rfl⟩⟩
  · apply congrArg vertex
    simpa only [label, List.getElem?_eq_getElem (by omega : 0 < labels.length),
      Option.some.injEq] using hstart
  · apply congrArg vertex
    change labels[d]'(by omega) = b
    simpa only [List.getElem?_eq_getElem (by omega : d < labels.length),
      Option.some.injEq] using hend
  · intro i
    apply hedge
    have h := List.all_eq_true.mp he i (List.mem_finRange i)
    have hi : i.val < labels.length := by omega
    have hs : i.val + 1 < labels.length := by omega
    change edge (labels[i.val]'hi) (labels[i.val + 1]'hs) = true
    simpa only [List.getElem?_eq_getElem hi, List.getElem?_eq_getElem hs, Option.getD_some] using h

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem blue_path_checks : ∀ (model : Fin 7) (i j : Fin 7), i ≠ j →
    checksPath (stable13PrimaryEdge model) (stable13LargeSide i) (stable13LargeSide j) 7
      (finitePath (stable13PrimaryEdge model) (stable13LargeSide i) (stable13LargeSide j) 7) = true := by
  decide

/-- All primary-colour paths of length seven required on the retained
seven vertices of each of the seven models from `answer-6`. -/
theorem stable13_primary_paths {G : Graph n} (model : Fin 7) (vertices : Fin 13 → Fin n)
    (hinj : Function.Injective vertices)
    (blue : ∀ i j, stable13PrimaryEdge model i j = true → G.Adj (vertices i) (vertices j))
    (i j : Fin 7) (hne : i ≠ j) :
    ∃ path : G.SimplePath 7 (vertices (stable13LargeSide i)) (vertices (stable13LargeSide j)),
      ∀ k, ∃ l, path.vertex k = vertices l :=
  lift_checked_path vertices hinj _ blue _ _ _ _ (blue_path_checks model i j hne)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem cross_path_checks : ∀ (model : Fin 7) (i : Fin 5) (j : Fin 7),
    checksPath (stable13CrossEdge model) (stable13SmallSide model i) (stable13LargeSide j) 7
      (finitePath (stable13CrossEdge model) (stable13SmallSide model i) (stable13LargeSide j) 7) = true := by
  decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem same_side_path_checks : ∀ (model : Fin 7) (i j : Fin 7), i ≠ j →
    checksPath (stable13CrossEdge model) (stable13LargeSide i) (stable13LargeSide j) 6
      (finitePath (stable13CrossEdge model) (stable13LargeSide i) (stable13LargeSide j) 6) = true := by
  decide

/-- The secondary-colour paths in the complete cut remaining in every model. -/
theorem stable13_cross_paths {G : Graph n} (model : Fin 7) (vertices : Fin 13 → Fin n)
    (hinj : Function.Injective vertices)
    (cross : ∀ i j, stable13CrossEdge model i j = true → G.Adj (vertices i) (vertices j)) :
    (∀ i j, ∃ path : G.SimplePath 7 (vertices (stable13SmallSide model i)) (vertices (stable13LargeSide j)),
      ∀ k, ∃ l, path.vertex k = vertices l) ∧
    (∀ i j, i ≠ j → ∃ path : G.SimplePath 6 (vertices (stable13LargeSide i)) (vertices (stable13LargeSide j)),
      ∀ k, ∃ l, path.vertex k = vertices l) :=
  ⟨fun i j => lift_checked_path vertices hinj _ cross _ _ _ _ (cross_path_checks model i j),
    fun i j h => lift_checked_path vertices hinj _ cross _ _ _ _ (same_side_path_checks model i j h)⟩

/-- A vertex outside the model can have at most one primary-colour
neighbour in the retained large side. -/
theorem stable13_primary_attachments {G : Graph n} (havoid : ¬ G.ContainsC9)
    (model : Fin 7) (vertices : Fin 13 → Fin n) (hinj : Function.Injective vertices)
    (blue : ∀ i j, stable13PrimaryEdge model i j = true → G.Adj (vertices i) (vertices j))
    (outside : Fin n) (hfresh : ∀ i, vertices i ≠ outside) (i j : Fin 7)
    (hi : G.Adj outside (vertices (stable13LargeSide i)))
    (hj : G.Adj outside (vertices (stable13LargeSide j))) : i = j := by
  by_cases heq : i = j
  · exact heq
  · obtain ⟨path, hpath⟩ := stable13_primary_paths model vertices hinj blue i j heq
    exact False.elim (havoid (G.containsC9_of_seven_path path outside (fun k => by
      obtain ⟨l, hl⟩ := hpath k
      rw [hl]
      exact hfresh l) hi (G.symmetric hj)))

#print axioms stable13_primary_paths
#print axioms stable13_cross_paths
#print axioms stable13_primary_attachments

end RamseyC9
