module
import all RamseyC9.MinimalDensity

namespace RamseyC9

private def allSelections (extend : α → List α → Bool) (test : List α → Bool)
    (selected : List α) : List α → Bool
  | [] => test selected
  | x :: tail =>
    allSelections extend test selected tail &&
      if extend x selected then allSelections extend test (selected ++ [x]) tail else true

private theorem allSelections_sound (extend : α → List α → Bool) (test present : _)
    (selected options : List α) (chosen : ∀ x ∈ selected, present x = true)
    (compatible : ∀ x, present x = true → ∀ row : List α,
      (∀ y ∈ row, present y = true) → extend x row = true)
    (check : allSelections extend test selected options = true) :
    test (selected ++ options.filter present) = true := by
  induction options generalizing selected with
  | nil => simpa [allSelections] using check
  | cons x tail ih =>
    obtain ⟨off, on⟩ := Bool.and_eq_true_iff.mp check
    cases hx : present x
    · simpa [List.filter_cons, hx] using ih selected chosen off
    · have yes := compatible x hx selected chosen
      have aon : allSelections extend test (selected ++ [x]) tail = true := by
        simpa [yes] using on
      have keep (y : α) (hy : y ∈ selected ++ [x]) : present y = true := by
        rcases List.mem_append.mp hy with h | h
        · exact chosen y h
        · simpa [List.mem_singleton.mp h] using hx
      simpa [List.filter_cons, hx, List.append_assoc] using ih (selected ++ [x]) keep aon

/-- The bounds on contacts apply to every completion of the partial
exterior graph. Possible edges bound its degrees and edge count, while
only chosen edges are used to certify paths. -/
private abbrev ExteriorEdge (r : Nat) := Fin r × Fin r

private def outsideAdj (edges : List (ExteriorEdge r)) (x y : Fin r) : Bool :=
  edges.contains (x,y) || edges.contains (y,x)

private def neededContacts (edges : List (ExteriorEdge r)) (minimum : Nat) (x : Fin r) : Nat :=
  minimum - (List.finRange r).countP (outsideAdj edges x)

private def adjacencyLimits (edges : List (ExteriorEdge r)) : List (Fin r × Fin r × Nat) :=
  edges.flatMap fun (x,y) => [(x,y,1), (y,x,1)]

private def exteriorWalks (edges : List (ExteriorEdge r)) (start : Fin r) :
    Nat → (current : Fin r) → (used : List (Fin r)) → List (Fin r × Fin r × Nat)
  | 0, _, _ => []
  | fuel + 1, current, used =>
    ((List.finRange r).filter fun v => !used.contains v && outsideAdj edges current v).flatMap fun v =>
      (start, v, used.length) :: exteriorWalks edges start fuel v (v :: used)

private def exteriorLimits (edges : List (ExteriorEdge r)) : List (Fin r × Fin r × Nat) :=
  (List.finRange r).flatMap fun start => exteriorWalks edges start (r - 1) start [start]

private def upperContacts (L cap : Nat) (lower : Fin r → Nat)
    (limits : List (Fin r × Fin r × Nat)) (x : Fin r) : Nat :=
  limits.foldl (fun high (a,b,length) =>
      if a == x then min high ((L + 1 - length - lower b) / 2)
      else if b == x then min high (L + 1 - length - 2 * lower a)
      else high) cap

private def insufficientContacts (L cap need edges : Nat) (lower : Fin r → Nat)
    (limits : List (Fin r × Fin r × Nat)) : Bool :=
  let upper := upperContacts L cap lower limits
  (List.finRange r).any (fun x => decide (upper x < lower x)) ||
    decide (edges + ((List.finRange r).map upper).sum < need)

private def exteriorBlocked (L r d cap need : Nat) (chosen options : List (ExteriorEdge r)) : Bool :=
  let possible := chosen ++ options
  let lower := neededContacts possible d
  possible.isEmpty ||
    insufficientContacts L cap need possible.length lower [] ||
    insufficientContacts L cap need possible.length lower (adjacencyLimits chosen) ||
    insufficientContacts L cap need possible.length lower (exteriorLimits chosen)

private def exteriorSearch (L r d cap need : Nat) (chosen : List (ExteriorEdge r)) :
    List (ExteriorEdge r) → Bool
  | [] => exteriorBlocked L r d cap need chosen []
  | e :: options => exteriorBlocked L r d cap need chosen (e :: options) ||
    (exteriorSearch L r d cap need chosen options &&
      exteriorSearch L r d cap need (chosen ++ [e]) options)

private def exteriorCheck (L r d cap need : Nat) : Bool :=
  exteriorSearch L r d cap need [] (edgePairs r)
private theorem orderedPair_mem {x y : Fin r} (small : x < y) :
    (x,y) ∈ edgePairs r :=
  List.mem_flatMap.mpr ⟨x, List.mem_finRange _, List.mem_map.mpr
    ⟨y, List.mem_filter.mpr ⟨List.mem_finRange _, decide_eq_true small⟩, rfl⟩⟩

private noncomputable def chosenExteriorEdges (G : Graph r) : List (ExteriorEdge r) := by
  classical
  exact (edgePairs r).filter fun e => decide (G.Adj e.1 e.2)

private theorem outsideAdj_chosen {G : Graph r} (x y : Fin r) :
    outsideAdj (chosenExteriorEdges G) x y = true ↔ G.Adj x y := by
  classical
  simp only [outsideAdj, Bool.or_eq_true, List.contains_iff_mem, chosenExteriorEdges,
    List.mem_filter, decide_eq_true_eq]
  constructor
  · rintro (⟨_, edge⟩ | ⟨_, edge⟩)
    · exact edge
    · exact G.symmetric edge
  · intro edge
    have ne : x ≠ y := fun eq => G.loopless x (eq ▸ edge)
    have order : x < y ∨ y < x := by
      have neq : x.val ≠ y.val := fun h => ne (Fin.ext h)
      change x.val < y.val ∨ y.val < x.val
      omega
    rcases order with left | right
    · exact Or.inl ⟨orderedPair_mem left, edge⟩
    · exact Or.inr ⟨orderedPair_mem right, G.symmetric edge⟩

private theorem exteriorWalks_sound {G : Graph r} {edges : List (ExteriorEdge r)}
    (sound : ∀ x y, outsideAdj edges x y = true → G.Adj x y)
    {start current : Fin r} {length : Nat} (P : G.SimplePath length start current)
    (used : List (Fin r)) (size : used.length = length + 1)
    (cover : ∀ i, P.vertex i ∈ used) (fuel : Nat) :
    ∀ t ∈ exteriorWalks edges start fuel current used,
      0 < t.2.2 ∧ Nonempty (G.SimplePath t.2.2 t.1 t.2.1) := by
  induction fuel generalizing current length used with
  | zero => simp [exteriorWalks]
  | succ fuel ih =>
    intro t ht
    obtain ⟨v, eligible, hrest⟩ := List.mem_flatMap.mp ht
    obtain ⟨_, ok⟩ := List.mem_filter.mp eligible
    obtain ⟨fresh, edge⟩ := Bool.and_eq_true_iff.mp ok
    have absent : v ∉ used := by simpa [List.contains_iff_mem] using fresh
    let Q := P.snoc v (fun i eq => absent (eq ▸ cover i)) (sound _ _ edge)
    have qCover (i : Fin (length + 2)) : Q.vertex i ∈ v :: used := by
      induction i using Fin.lastCases with
      | last => simp [Q, Graph.SimplePath.snoc]
      | cast j => exact List.mem_cons_of_mem _ (by simpa [Q, Graph.SimplePath.snoc] using cover j)
    rcases List.mem_cons.mp hrest with eq | more
    · subst t
      simp only [size, Nat.zero_lt_succ]
      exact ⟨True.intro, ⟨Q⟩⟩
    · exact ih Q (v :: used) (by simp [size, Nat.add_assoc]) qCover t more

private theorem exteriorLimits_sound {G : Graph r} {edges : List (ExteriorEdge r)}
    (sound : ∀ x y, outsideAdj edges x y = true → G.Adj x y)
    (t : Fin r × Fin r × Nat) (ht : t ∈ exteriorLimits edges) :
    0 < t.2.2 ∧ Nonempty (G.SimplePath t.2.2 t.1 t.2.1) := by
  obtain ⟨start, _, mem⟩ := List.mem_flatMap.mp ht
  exact exteriorWalks_sound sound (Graph.SimplePath.single G start) [start]
    (by simp) (by simp [Graph.SimplePath.single]) _ t mem

private theorem adjacencyLimits_sound {G : Graph r} {edges : List (ExteriorEdge r)}
    (sound : ∀ x y, outsideAdj edges x y = true → G.Adj x y)
    (t : Fin r × Fin r × Nat) (ht : t ∈ adjacencyLimits edges) :
    0 < t.2.2 ∧ Nonempty (G.SimplePath t.2.2 t.1 t.2.1) := by
  obtain ⟨⟨x,y⟩, mem, hm⟩ := List.mem_flatMap.mp ht
  have edge : G.Adj x y := sound x y (Bool.or_eq_true_iff.mpr (Or.inl (List.contains_iff_mem.mpr mem)))
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl
  · exact ⟨Nat.zero_lt_succ 0, ⟨Graph.SimplePath.one edge⟩⟩
  · exact ⟨Nat.zero_lt_succ 0, ⟨Graph.SimplePath.one (G.symmetric edge)⟩⟩

private theorem upperContacts_sound (L cap : Nat) (lower actual : Fin r → Nat)
    (limits : List (Fin r × Fin r × Nat))
    (low : ∀ x, lower x ≤ actual x) (high : ∀ x, actual x ≤ cap)
    (paths : ∀ t ∈ limits, 0 < t.2.2 ∧
      2 * actual t.1 + actual t.2.1 + (t.2.2 - 1) ≤ L) (x : Fin r) :
    actual x ≤ upperContacts L cap lower limits x := by
  have fold_bound (bs : List (Fin r × Fin r × Nat)) (start : Nat)
      (init : actual x ≤ start)
      (spec : ∀ t ∈ bs, 0 < t.2.2 ∧ 2 * actual t.1 + actual t.2.1 + (t.2.2 - 1) ≤ L) :
      actual x ≤ upperContacts L start lower bs x := by
    induction bs generalizing start with
    | nil => exact init
    | cons u us hu =>
      obtain ⟨positive, localBound⟩ := spec u (by simp)
      let B := if u.1 == x then min start ((L + 1 - u.2.2 - lower u.2.1) / 2)
        else if u.2.1 == x then min start (L + 1 - u.2.2 - 2 * lower u.1) else start
      change actual x ≤ upperContacts L B lower us x
      apply hu B _ (fun edge he => spec edge (by simp [he]))
      dsimp [B]
      by_cases h1 : u.1 = x
      · have other := low u.2.1
        rw [h1] at localBound
        simp only [h1, beq_self_eq_true, ite_true]
        exact Nat.le_min.mpr ⟨init, by omega⟩
      · by_cases h2 : u.2.1 = x
        · have other := low u.1
          rw [h2] at localBound
          simp only [beq_eq_false_iff_ne.mpr h1, Bool.false_eq_true, ite_false, h2,
            beq_self_eq_true, ite_true]
          exact Nat.le_min.mpr ⟨init, by omega⟩
        · simpa [h1,h2] using init
  exact fold_bound limits cap (high x) paths

private theorem sum_map_le (xs : List α) (a b : α → Nat) (le : ∀ x, a x ≤ b x) :
    (xs.map a).sum ≤ (xs.map b).sum := by
  induction xs with
  | nil => simp
  | cons x tail h => exact Nat.add_le_add (le x) h

private theorem insufficientContacts_sound (L cap need edges : Nat) (lower actual : Fin r → Nat)
    (limits : List (Fin r × Fin r × Nat))
    (low : ∀ x, lower x ≤ actual x) (high : ∀ x, actual x ≤ cap)
    (paths : ∀ t ∈ limits, 0 < t.2.2 ∧
      2 * actual t.1 + actual t.2.1 + (t.2.2 - 1) ≤ L)
    (budget : need ≤ edges + ((List.finRange r).map actual).sum)
    (blocked : insufficientContacts L cap need edges lower limits = true) : False := by
  have upper := upperContacts_sound L cap lower actual limits low high paths
  rcases Bool.or_eq_true_iff.mp blocked with deficient | few
  · obtain ⟨x, _, hx⟩ := List.any_eq_true.mp deficient
    exact (Nat.not_lt_of_ge (Nat.le_trans (low x) (upper x))) (of_decide_eq_true hx)
  · have floor := sum_map_le (List.finRange r) actual (upperContacts L cap lower limits) upper
    have ceiling : edges + ((List.finRange r).map (upperContacts L cap lower limits)).sum < need :=
      of_decide_eq_true few
    omega

private theorem exteriorBlocked_sound {G : Graph r} (L d cap need : Nat) (actual : Fin r → Nat)
    (degree : ∀ x, d ≤ G.degreeIn (List.finRange r) x + actual x)
    (high : ∀ x, actual x ≤ cap)
    (paths : ∀ length a b, 0 < length → G.SimplePath length a b →
      2 * actual a + actual b + (length - 1) ≤ L)
    (budget : need ≤ G.edgeCount + ((List.finRange r).map actual).sum)
    (chosen options : List (ExteriorEdge r))
    (model : chosenExteriorEdges G = chosen ++ options.filter (fun p => by
      classical exact decide (G.Adj p.1 p.2)))
    (checked : exteriorBlocked L r d cap need chosen options = true) :
    ∀ i j, ¬ G.Adj i j := by
  classical
  let possible := chosen ++ options
  let lower := neededContacts possible d
  have known : chosen ⊆ chosenExteriorEdges G := by
    intro e he
    rw [model]
    exact List.mem_append_left _ he
  have possibleMem : chosenExteriorEdges G ⊆ possible := by
    intro e he
    rw [model] at he
    exact (List.mem_append.mp he).elim (List.mem_append_left _) (fun h =>
      List.mem_append_right _ (List.mem_filter.mp h).1)
  have fromChosen (i j) (edge : outsideAdj chosen i j = true) : G.Adj i j := by
    apply (outsideAdj_chosen _ _).mp
    rcases Bool.or_eq_true_iff.mp edge with a | b
    · exact Bool.or_eq_true_iff.mpr (Or.inl (List.contains_iff_mem.mpr (known (List.contains_iff_mem.mp a))))
    · exact Bool.or_eq_true_iff.mpr (Or.inr (List.contains_iff_mem.mpr (known (List.contains_iff_mem.mp b))))
  have inPossible (i j) (edge : G.Adj i j) : outsideAdj possible i j = true := by
    rcases Bool.or_eq_true_iff.mp ((outsideAdj_chosen i j).mpr edge) with a | b
    · exact Bool.or_eq_true_iff.mpr (Or.inl (List.contains_iff_mem.mpr (possibleMem (List.contains_iff_mem.mp a))))
    · exact Bool.or_eq_true_iff.mpr (Or.inr (List.contains_iff_mem.mpr (possibleMem (List.contains_iff_mem.mp b))))
  have low (x : Fin r) : lower x ≤ actual x := by
    have h : G.degreeIn (List.finRange r) x ≤ (List.finRange r).countP (outsideAdj possible x) := by
      unfold Graph.degreeIn
      simp only [List.countP_eq_length_filter]
      have nd : ((List.finRange r).filter (fun y => decide (G.Adj x y))).Nodup :=
        (List.nodup_finRange r).filter _
      exact nd.length_le_of_subset (fun y hy =>
        List.mem_filter.mpr ⟨(List.mem_filter.mp hy).1, inPossible _ _ (of_decide_eq_true (List.mem_filter.mp hy).2)⟩)
    have floor := degree x
    unfold lower neededContacts
    omega
  have length : (chosenExteriorEdges G).length = G.edgeCount := by
    unfold Graph.edgeCount
    exact (List.countP_eq_length_filter ..).symm
  have bound : G.edgeCount ≤ possible.length := by
    rw [← length, model]
    simp only [possible, List.length_append]
    exact Nat.add_le_add_left (List.length_filter_le _ _) _
  have large : need ≤ possible.length + ((List.finRange r).map actual).sum := by omega
  change (possible.isEmpty || insufficientContacts L cap need possible.length lower [] ||
    insufficientContacts L cap need possible.length lower (adjacencyLimits chosen) ||
    insufficientContacts L cap need possible.length lower (exteriorLimits chosen)) = true at checked
  have excluded (limits) := insufficientContacts_sound L cap need possible.length lower actual limits low high
  rcases Bool.or_eq_true_iff.mp checked with h | allPaths
  · rcases Bool.or_eq_true_iff.mp h with h | adjacent
    · rcases Bool.or_eq_true_iff.mp h with empty | first
      · intro i j edge
        have mem := inPossible i j edge
        have nil : possible = [] := List.isEmpty_iff.mp empty
        simp [nil, outsideAdj] at mem
      · exact (excluded [] (by simp) large first).elim
    · exact (excluded _ (fun e he => by
        obtain ⟨positive, ⟨P⟩⟩ := adjacencyLimits_sound fromChosen e he
        exact ⟨positive, paths _ _ _ positive P⟩) large adjacent).elim
  · exact (excluded _ (fun e he => by
      obtain ⟨positive, ⟨P⟩⟩ := exteriorLimits_sound fromChosen e he
      exact ⟨positive, paths _ _ _ positive P⟩) large allPaths).elim

private theorem degreeContactTable_sound {G : Graph r} (L d cap need : Nat) (actual : Fin r → Nat)
    (degree : ∀ x, d ≤ G.degreeIn (List.finRange r) x + actual x)
    (high : ∀ x, actual x ≤ cap)
    (paths : ∀ length a b, 0 < length → G.SimplePath length a b →
      2 * actual a + actual b + (length - 1) ≤ L)
    (budget : need ≤ G.edgeCount + ((List.finRange r).map actual).sum)
    (check : exteriorCheck L r d cap need = true) :
    ∀ i j, ¬ G.Adj i j := by
  classical
  let present (e : ExteriorEdge r) := decide (G.Adj e.1 e.2)
  have replay (options chosen : List (ExteriorEdge r))
      (model : chosenExteriorEdges G = chosen ++ options.filter present)
      (verified : exteriorSearch L r d cap need chosen options = true) :
      ∀ i j, ¬ G.Adj i j := by
    induction options generalizing chosen with
    | nil =>
      exact exteriorBlocked_sound L d cap need actual degree high paths budget chosen [] model verified
    | cons e rest ih =>
      rcases Bool.or_eq_true_iff.mp verified with blocked | branches
      · exact exteriorBlocked_sound L d cap need actual degree high paths budget chosen (e :: rest) model blocked
      · obtain ⟨left,right⟩ := Bool.and_eq_true_iff.mp branches
        cases h : present e
        · exact ih chosen (by simpa [List.filter_cons,h] using model) left
        · exact ih (chosen ++ [e]) (by simpa [List.filter_cons,h,List.append_assoc] using model) right
  exact replay (edgePairs r) [] rfl check

private def evenChord (jump : Fin L) : Bool :=
  decide (0 < jump.val ∧ jump.val % 2 = 0 ∧ jump.val ≠ 8 ∧ jump.val + 8 ≠ L)

private def wordStep (a b start finish : Fin L) : Bool :=
  decide (cycleStep a 1 = b ∨ cycleStep b 1 = a ∨
    (a = start ∧ b = finish) ∨ (a = finish ∧ b = start))

private def shortChordPath (start finish : Fin L) (contacts word : List (Fin L)) : Bool :=
  if h : word.length = 8 then
    decide word.Nodup &&
    contacts.contains (word[0]'(by omega)) &&
    contacts.contains (word[7]'(by omega)) &&
    (List.finRange 7).all (fun i => wordStep (word[i.val]'(by have := i.isLt; omega))
      (word[i.val+1]'(by have := i.isLt; omega)) start finish)
  else false

private def chordWord (a b : Fin L) (left : Nat) : List (Fin L) :=
  ((List.range (left + 1)).map (fun j => cycleStep a (L - left + j))) ++
    ((List.range (7 - left)).map (fun j => cycleStep b j))

private def certifiedEndpoints (zero jump : Fin L) (word : List (Fin L)) :
    Option (Fin L × Fin L) :=
  if h : word.length = 8 then
    if shortChordPath zero jump (List.finRange L) word then
      some (word[0]'(by omega), word[7]'(by omega))
    else none
  else none

private def chordEndpoints (zero jump : Fin L) : List (Fin L × Fin L) :=
  let candidates := (List.range 7).flatMap (fun left => [chordWord zero jump left, chordWord jump zero left])
  candidates.filterMap (certifiedEndpoints zero jump)

/-- A corner of the table stores exactly the endpoint pairs of the
explicit seven-edge paths certified for one same-parity chord. -/
private def evenContactTable (zero : Fin L) : List (Fin L × List (Fin L × Fin L)) :=
  ((List.finRange L).filter evenChord).map (fun jump => (jump, chordEndpoints zero jump))

private def evenContactTest (d : Nat) (chords : List (Fin L × List (Fin L × Fin L)))
    (contacts : List (Fin L)) : Bool :=
  if d ≤ contacts.length then
    contacts.all (fun i => contacts.all (fun j => i.val % 2 == j.val % 2)) &&
      chords.all (fun chord => chord.2.any fun (i,j) => contacts.contains i && contacts.contains j)
  else true

private def evenContactsCheck (L d : Nat) : Bool :=
  if h : 0 < L then
    allSelections (fun x s => s.all (fun y => !rimContactConflict y x))
      (evenContactTest d (evenContactTable ⟨0,h⟩)) [] (List.finRange L)
  else false

private theorem evenContactTest_on_cycle {G : Graph n} (cycle : Fin L → Fin n) (large : 8 ≤ L)
    (injective : Function.Injective cycle) (rim : ∀ i, G.Adj (cycle i) (cycle (cycleStep i 1)))
    (longest : ¬ G.HasCycleAtLeast (L + 1)) (avoid : ¬ G.ContainsC9)
    (x : Fin n) (fresh : ∀ i, x ≠ cycle i)
    (check : evenContactsCheck L d = true) :
    evenContactTest d (evenContactTable ⟨0,by omega⟩) ((List.finRange L).filter (G.neighbourProfile cycle x)) = true := by
  have positive : 0 < L := by omega
  unfold evenContactsCheck at check
  rw [dite_eq_left positive] at check
  simpa using allSelections_sound (fun i s => s.all (fun j => !rimContactConflict j i))
    (evenContactTest d (evenContactTable ⟨0,positive⟩)) (G.neighbourProfile cycle x) [] (List.finRange L) (by simp)
    (by
      intro i hi row known
      apply List.all_eq_true.mpr
      intro j hj
      have absent : rimContactConflict j i = false := Bool.eq_false_iff.mpr (fun conflict => by
        have bad := G.rimContactConflict_sound cycle large injective rim longest avoid x fresh j i conflict (known j hj)
        rw [bad] at hi
        contradiction)
      simp [absent]) check

private theorem shortChordPath_sound {G : Graph n} (cycle : Fin L → Fin n)
    (injective : Function.Injective cycle) (rim : ∀ i, G.Adj (cycle i) (cycle (cycleStep i 1)))
    (start finish : Fin L) (chord : G.Adj (cycle start) (cycle finish))
    (x : Fin n) (fresh : ∀ i, x ≠ cycle i) (contacts word : List (Fin L))
    (close : ∀ i ∈ contacts, G.Adj x (cycle i))
    (check : shortChordPath start finish contacts word = true) : G.ContainsC9 := by
  classical
  unfold shortChordPath at check
  split at check
  next size =>
    obtain ⟨left, steps⟩ := Bool.and_eq_true_iff.mp check
    obtain ⟨initial, last⟩ := Bool.and_eq_true_iff.mp left
    obtain ⟨distinct, first⟩ := Bool.and_eq_true_iff.mp initial
    let labels (i : Fin 8) : Fin L := word[i.val]'(by have := i.isLt; omega)
    have nd : word.Nodup := of_decide_eq_true distinct
    let P : G.SimplePath 7 (cycle (labels 0)) (cycle (labels (Fin.last 7))) :=
      ⟨cycle ∘ labels,
        fun i j h => Fin.ext (nd.eq_of_getElem_eq _ _ (injective h)),
        rfl, rfl, fun i => by
          have ok := List.all_eq_true.mp steps i (List.mem_finRange i)
          change wordStep (labels i.castSucc) (labels i.succ) start finish = true at ok
          change G.Adj (cycle (labels i.castSucc)) (cycle (labels i.succ))
          obtain h | h | ⟨ha,hb⟩ | ⟨ha,hb⟩ := of_decide_eq_true ok
          · exact h ▸ rim _
          · exact G.symmetric (h ▸ rim _)
          · simpa only [ha,hb] using chord
          · simpa only [ha,hb] using G.symmetric chord⟩
    exact G.containsC9_of_seven_path P x (fun i h => fresh (labels i) h.symm)
      (close _ (List.contains_iff_mem.mp first)) (G.symmetric (close _ (List.contains_iff_mem.mp last)))
  next _ => contradiction

private theorem chordEndpoints_sound (zero jump : Fin L) (contacts : List (Fin L))
    (e : Fin L × Fin L) (he : e ∈ chordEndpoints zero jump)
    (first : contacts.contains e.1 = true) (last : contacts.contains e.2 = true) :
    ∃ word, shortChordPath zero jump contacts word = true := by
  unfold chordEndpoints at he
  obtain ⟨word, _, hw⟩ := List.mem_filterMap.mp he
  unfold certifiedEndpoints at hw
  split at hw
  next size =>
    split at hw
    next valid =>
      obtain rfl := Option.some.inj hw
      unfold shortChordPath at valid ⊢
      rw [dite_eq_left size] at valid
      refine ⟨word, ?_⟩
      rw [dite_eq_left size]
      exact Bool.and_eq_true_iff.mpr
        ⟨Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr
          ⟨(Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp valid).1).1).1, first⟩, last⟩,
          (Bool.and_eq_true_iff.mp valid).2⟩
    next _ => contradiction
  next _ => contradiction

private theorem rotated_cycle_permutation (cycle : Fin L → Fin n)
    (inj : Function.Injective cycle) (start : Fin L) :
    ((List.finRange L).map (cycle ∘ fun i : Fin L => cycleStep start i.val)).Perm
      ((List.finRange L).map cycle) := by
  have nd := List.nodup_finRange L
  apply (List.perm_ext_iff_of_nodup
    (nd.map _ (fun _ _ ne eq => ne ((inj.comp (cycleRotation_injective start)) eq)))
    (nd.map _ (fun _ _ ne eq => ne (inj eq)))).mpr
  intro v
  constructor
  · intro hv
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp hv
    exact List.mem_map.mpr ⟨cycleStep start i.val, List.mem_finRange _, rfl⟩
  · intro hv
    obtain ⟨k, _, rfl⟩ := List.mem_map.mp hv
    let t : Fin L := ⟨if start.val ≤ k.val then k.val - start.val else L + k.val - start.val,
      by split <;> have := start.isLt <;> have := k.isLt <;> omega⟩
    have turn : cycleStep start t.val = k := by
      apply Fin.ext
      change (start.val + t.val) % L = k.val
      dsimp [t]
      split <;> rename_i hh
      · rw [show start.val + (k.val - start.val) = k.val by omega, Nat.mod_eq_of_lt k.isLt]
      · rw [show start.val + (L + k.val - start.val) = k.val + L by
          have := start.isLt
          omega, Nat.add_mod_right, Nat.mod_eq_of_lt k.isLt]
    exact List.mem_map.mpr ⟨t, List.mem_finRange _, congrArg cycle turn⟩

private theorem stable_even_exterior {G : Graph n} (cycle : Fin L → Fin n) (large : 14 ≤ L)
    (even : L % 2 = 0) (injective : Function.Injective cycle)
    (rim : ∀ i, G.Adj (cycle i) (cycle (cycleStep i 1)))
    (longest : ¬ G.HasCycleAtLeast (L + 1)) (avoid : ¬ G.ContainsC9)
    (notBipartite : ¬ G.Bipartite) (missing : L < n) (room : n - L ≤ d)
    (minimum : ∀ v, d ≤ G.degreeIn (List.finRange n) v)
    (stable : ∀ x y, (∀ i, x ≠ cycle i) → (∀ i, y ≠ cycle i) → ¬ G.Adj x y)
    (degree : ∀ x, (∀ i, x ≠ cycle i) → d ≤ G.neighbourCountOn cycle x)
    (check : evenContactsCheck L d = true) : False := by
  classical
  have testContacts (x : Fin n) (fresh : ∀ i, x ≠ cycle i) :=
    evenContactTest_on_cycle cycle (by omega : 8 ≤ L) injective rim longest avoid x fresh check
  have allSame (x : Fin n) (fresh : ∀ i, x ≠ cycle i) (i j : Fin L)
      (one : G.Adj x (cycle i)) (two : G.Adj x (cycle j)) : i.val % 2 = j.val % 2 := by
    let contacts := (List.finRange L).filter (G.neighbourProfile cycle x)
    have len : d ≤ contacts.length := by
      simpa only [contacts, Graph.neighbourCountOn_eq_countP, List.countP_eq_length_filter] using degree x fresh
    have tst := testContacts x fresh
    change evenContactTest d _ contacts = true at tst
    unfold evenContactTest at tst
    rw [ite_eq_left len] at tst
    have mono := (Bool.and_eq_true_iff.mp tst).1
    have mem (k) (adj : G.Adj x (cycle k)) : k ∈ contacts :=
      List.mem_filter.mpr ⟨List.mem_finRange _, decide_eq_true adj⟩
    exact beq_iff_eq.mp (List.all_eq_true.mp (List.all_eq_true.mp mono i (mem i one)) j (mem j two))
  obtain h | ⟨x, fresh, i, j, ne, a, b⟩ | ⟨x, y, fx, fy, edge, _⟩ :=
    G.even_cycle_parity_obstruction cycle injective notBipartite minimum room
  · obtain ⟨i,j,same,edge⟩ := h
    have ne : i ≠ j := fun h => G.loopless _ (h ▸ edge)
    obtain ⟨a,b,small,par,chord⟩ : ∃ a b : Fin L, a.val < b.val ∧
        a.val % 2 = b.val % 2 ∧ G.Adj (cycle a) (cycle b) := by
      by_cases lt : i.val < j.val
      · exact ⟨i,j,lt,same,edge⟩
      · have neq : i.val ≠ j.val := fun h => ne (Fin.ext h)
        exact ⟨j,i,by omega,same.symm,G.symmetric edge⟩
    let jump : Fin L := ⟨b.val-a.val, by have := b.isLt; omega⟩
    let rotated := cycle ∘ (fun i : Fin L => cycleStep a i.val)
    have rInj := injective.comp (cycleRotation_injective a)
    have rEdges (i : Fin L) : G.Adj (rotated i) (rotated (cycleStep i 1)) := by
      change G.Adj (cycle (cycleStep a i.val)) (cycle (cycleStep a ((i.val + 1) % L)))
      have eq : cycleStep a ((i.val + 1) % L) = cycleStep (cycleStep a i.val) 1 := by
        apply Fin.ext
        change (a.val + (i.val + 1) % L) % L = ((a.val + i.val) % L + 1) % L
        rw [Nat.add_mod_mod, Nat.mod_add_mod, Nat.add_assoc]
      rw [eq]
      exact rim _
    have zero : rotated ⟨0,by omega⟩ = cycle a :=
      congrArg cycle (Fin.ext (Nat.mod_eq_of_lt a.isLt))
    have dest : rotated jump = cycle b := by
      apply congrArg cycle
      apply Fin.ext
      change (a.val + (b.val-a.val)) % L = b.val
      rw [show a.val + (b.val - a.val) = b.val by omega, Nat.mod_eq_of_lt b.isLt]
    have edge' : G.Adj (rotated ⟨0,by omega⟩) (rotated jump) := by rwa [zero,dest]
    have abs8 (i : Fin L) : ¬G.Adj (rotated i) (rotated (cycleStep i 8)) := by
      intro adj
      exact avoid (G.containsC9_of_eight_path (G.path_along_cycle rotated rInj rEdges i
        (l := 8) (by omega)) (G.symmetric adj))
    have valid : evenChord jump = true := by
      apply decide_eq_true
      refine ⟨by dsimp [jump]; omega, by dsimp [jump]; omega, ?_, ?_⟩
      · intro eq
        apply abs8 ⟨0,by omega⟩
        have same : cycleStep (⟨0,by omega⟩ : Fin L) 8 = jump :=
          Fin.ext (by change (0 + 8) % L = jump.val; rw [eq]; exact Nat.mod_eq_of_lt (by omega))
        exact same ▸ edge'
      · intro eq
        apply abs8 jump
        have same : cycleStep jump 8 = (⟨0,by omega⟩ : Fin L) :=
          Fin.ext (by change (jump.val + 8) % L = 0; rw [eq,Nat.mod_self])
        exact same ▸ G.symmetric edge'
    obtain ⟨out, nd, outside, _, _, size⟩ := Graph.partition_around cycle injective
    obtain ⟨x,hx,_⟩ := find_outside (used := []) nd (by simp; omega)
    have fresh (i : Fin L) : x ≠ rotated i := outside x hx _
    have degree' : d ≤ G.neighbourCountOn rotated x := by
      have same : G.neighbourCountOn rotated x = G.neighbourCountOn cycle x := by
        rw [← G.cycle_degree_eq_contacts, ← G.cycle_degree_eq_contacts]
        unfold Graph.degreeIn
        exact (rotated_cycle_permutation cycle injective a).countP_eq _
      rw [same]
      exact degree x (outside x hx)
    let contacts := (List.finRange L).filter (G.neighbourProfile rotated x)
    have len : d ≤ contacts.length := by
      simpa only [contacts, Graph.neighbourCountOn_eq_countP, List.countP_eq_length_filter] using degree'
    have tst := evenContactTest_on_cycle rotated (by omega) rInj rEdges longest avoid x fresh check
    change evenContactTest d _ contacts = true at tst
    unfold evenContactTest at tst
    rw [ite_eq_left len] at tst
    have mem : (jump, chordEndpoints ⟨0,by omega⟩ jump) ∈ evenContactTable ⟨0,by omega⟩ :=
      List.mem_map.mpr ⟨jump, List.mem_filter.mpr ⟨List.mem_finRange _,valid⟩, rfl⟩
    have good := List.all_eq_true.mp (Bool.and_eq_true_iff.mp tst).2 _ mem
    obtain ⟨pair, pairMem, present⟩ := List.any_eq_true.mp good
    obtain ⟨one,two⟩ := Bool.and_eq_true_iff.mp present
    obtain ⟨word, checked⟩ := chordEndpoints_sound ⟨0,by omega⟩ jump contacts pair pairMem one two
    have close (i) (hi : i ∈ contacts) : G.Adj x (rotated i) :=
      of_decide_eq_true (List.mem_filter.mp hi).2
    exact avoid (shortChordPath_sound rotated rInj rEdges _ _ edge' x fresh contacts word close checked)
  · exact ne (allSame x fresh i j a b)
  · exact stable x y fx fy edge

private def smallMinimum (n : Nat) := if n = 17 then 7 else 8

private def contactCap (L : Nat) := if L % 2 = 0 then L / 2 else min 7 ((L - 5) / 2)

private def incidentFloor (n L : Nat) :=
  if 16 ≤ L then 7 * (n - L) + (if L = 16 then 0 else 1) else 0

private def orderExteriorCheck (n L : Nat) :=
  exteriorCheck L (n - L) (smallMinimum n) (contactCap L) (incidentFloor n L)

private theorem outside_list_map (xs : List α) :
    (List.finRange xs.length).map (inList xs) = xs := by
  apply List.ext_getElem
  · simp
  · intro i hi hj
    simp [inList]

/-- A certificate for the degree-and-cut relaxation eliminates every
nonspanning longest-cycle case in the hereditary reduction at orders 17–22. -/
private theorem Graph.no_nonspanning_small_cycle_of_checks {G : Graph n} (cycle : Fin L → Fin n)
    (lower : 17 ≤ n) (upper : n ≤ 22)
    (size : 2 * smallMinimum n ≤ L) (proper : L < n)
    (injective : Function.Injective cycle) (rim : ∀ i, G.Adj (cycle i) (cycle (cycleStep i 1)))
    (longest : ¬ G.HasCycleAtLeast (L + 1)) (avoid : ¬ G.ContainsC9)
    (notBipartite : ¬ G.Bipartite) (dense : densityBound n < G.edgeCount)
    (minimum : ∀ v, smallMinimum n ≤ G.degreeIn (List.finRange n) v)
    (minimal : ∀ (k : Nat) (f : Fin k → Fin n), 16 ≤ k → k < n → Function.Injective f →
      (G.induced f).edgeCount ≤ densityBound k)
    (checked : orderExteriorCheck n L = true)
    (evenCheck : L % 2 = 0 → evenContactsCheck L (smallMinimum n) = true) : False := by
  classical
  have dRange : n = 17 ∧ smallMinimum n = 7 ∨ 18 ≤ n ∧ smallMinimum n = 8 := by
    unfold smallMinimum
    split
    · simp [*]
    · exact Or.inr ⟨by omega,rfl⟩
  have rcap : n - L ≤ 6 := by omega
  have room : n - L ≤ smallMinimum n := by omega
  obtain ⟨out, nd, fresh, complete, permutation, partition⟩ := Graph.partition_around cycle injective
  let H := G.induced (inList out)
  let contacts (i : Fin out.length) := G.neighbourCountOn cycle (inList out i)
  have contactCap_bound (v : Fin n) (hv : ∀ i, v ≠ cycle i) :
      G.neighbourCountOn cycle v ≤ contactCap L := by
    unfold contactCap
    split
    · exact G.cycle_contacts_le_half cycle (by omega) injective rim longest hv
    · exact G.longest_odd_cycle_contacts_bound cycle (by omega) injective rim longest avoid v hv
  have outsideDegree (i : Fin out.length) :
      G.degreeIn (List.finRange n) (inList out i) =
        H.degreeIn (List.finRange out.length) i + contacts i := by
    have same : G.degreeIn (List.finRange n) (inList out i) =
        G.degreeIn (out ++ (List.finRange L).map cycle) (inList out i) := by
      unfold Graph.degreeIn
      exact permutation.countP_eq _
    rw [same, G.degreeIn_append, G.cycle_degree_eq_contacts]
    have internal : H.degreeIn (List.finRange out.length) i = G.degreeIn out (inList out i) := by
      rw [Graph.degreeIn_induced, outside_list_map]
    rw [internal]
  have need (i : Fin out.length) :
      smallMinimum n ≤ H.degreeIn (List.finRange out.length) i + contacts i :=
    outsideDegree i ▸ minimum (inList out i)
  have positive (i : Fin out.length) : 1 ≤ contacts i := by
    have room := G.degreeIn_le_pred_length (inList_mem out i)
    have internal : H.degreeIn (List.finRange out.length) i = G.degreeIn out (inList out i) := by
      rw [Graph.degreeIn_induced, outside_list_map]
    have floor := need i
    rw [internal] at floor
    omega
  have paths (length : Nat) (a b : Fin out.length) (hlen : 0 < length)
      (P : H.SimplePath length a b) :
      2 * contacts a + contacts b + (length - 1) ≤ L := by
    have cap : length + 1 ≤ out.length := VertexSubset.order_le ⟨_,P.vertex,P.injective⟩
    let lift := P.liftInduced (inList out) (inList_injective out nd)
    exact G.exterior_path_contacts_bound cycle (by omega) injective rim longest lift hlen (by omega)
      (fun i j => fresh _ (inList_mem out (P.vertex i)) j) (positive a) (positive b)
  have budget : incidentFloor n L ≤ H.edgeCount + ((List.finRange out.length).map contacts).sum := by
    unfold incidentFloor
    by_cases enough : 16 ≤ L
    · rw [ite_eq_left enough]
      let rimList := (List.finRange L).map cycle
      have len : rimList.length = L := by simp [rimList]
      have rn : rimList.Nodup :=
        (List.nodup_finRange L).map _ (fun _ _ h e => h (injective e))
      have loss := G.density_loss_lower_bound dense minimal rimList rn (by rwa [len]) (by rwa [len])
      rw [len] at loss
      have total : G.edgeCount = G.edgeCountIn out + G.edgeCountIn rimList +
          (out.map (G.degreeIn rimList)).sum := by
        rw [← G.edgeCountIn_finRange, G.edgeCountIn_perm permutation, G.edgeCountIn_append]
      have exteriorEdges : H.edgeCount = G.edgeCountIn out := by
        rw [← H.edgeCountIn_finRange, Graph.edgeCountIn_induced, outside_list_map]
      have contactsSum : ((List.finRange out.length).map contacts).sum =
          (out.map (G.degreeIn rimList)).sum := by
        calc
          _ = (((List.finRange out.length).map (inList out)).map (G.degreeIn rimList)).sum := by
            rw [List.map_map]
            apply congrArg List.sum
            apply List.map_congr_left
            intro i _
            exact (G.cycle_degree_eq_contacts cycle _).symm
          _ = _ := by rw [outside_list_map]
      rw [total, ← exteriorEdges, ← contactsSum] at loss
      omega
    · simp [enough]
  have rsize : n - L = out.length := by omega
  have checked' : exteriorCheck L out.length (smallMinimum n) (contactCap L) (incidentFloor n L) = true := by
    unfold orderExteriorCheck at checked
    rwa [rsize] at checked
  have indep := degreeContactTable_sound L (smallMinimum n) (contactCap L) (incidentFloor n L)
    contacts need (fun i => contactCap_bound _ (fresh _ (inList_mem out i))) paths budget checked' (G := H)
  have stable (x y : Fin n) (hx : ∀ i, x ≠ cycle i)
      (hy : ∀ i, y ≠ cycle i) : ¬ G.Adj x y := by
    obtain ⟨i,hi⟩ := exists_inList_of_mem (complete x hx)
    obtain ⟨j,hj⟩ := exists_inList_of_mem (complete y hy)
    rw [← hi, ← hj]
    exact indep i j
  have exteriorMin (x : Fin n) (hx : ∀ i, x ≠ cycle i) :
      smallMinimum n ≤ G.neighbourCountOn cycle x := by
    obtain ⟨i,hi⟩ := exists_inList_of_mem (complete x hx)
    have empty : H.degreeIn (List.finRange out.length) i = 0 := by
      unfold Graph.degreeIn
      apply List.countP_eq_zero.mpr
      intro j _ edge
      exact indep i j (of_decide_eq_true edge)
    have d := need i
    rw [empty, Nat.zero_add] at d
    simpa only [contacts,hi] using d
  by_cases even : L % 2 = 0
  · exact stable_even_exterior (d := smallMinimum n) cycle (by omega) even injective rim longest avoid
      notBipartite proper room minimum stable exteriorMin (evenCheck even)
  obtain ⟨x,hx,_⟩ := find_outside (used := []) nd (by simp; omega)
  have a := exteriorMin x (fresh x hx)
  have b := contactCap_bound x (fresh x hx)
  unfold contactCap at b
  rw [ite_eq_right even] at b
  have h17 : n = 17 → smallMinimum n = 7 := by intro h; simp [smallMinimum,h]
  have h8 : n ≠ 17 → smallMinimum n = 8 := by intro h; simp [smallMinimum,h]
  by_cases n17 : n = 17
  · have h := h17 n17
    omega
  · have h := h8 n17
    omega

section

set_option maxRecDepth 24000
set_option maxHeartbeats 0

private theorem exterior17_14 : orderExteriorCheck 17 14 = true := by decide +kernel
private theorem exterior17_15 : orderExteriorCheck 17 15 = true := by decide +kernel
private theorem exterior17_16 : orderExteriorCheck 17 16 = true := by decide +kernel

private theorem exterior18_16 : orderExteriorCheck 18 16 = true := by decide +kernel
private theorem exterior18_17 : orderExteriorCheck 18 17 = true := by decide +kernel

private theorem exterior19_16 : orderExteriorCheck 19 16 = true := by decide +kernel
private theorem exterior19_17 : orderExteriorCheck 19 17 = true := by decide +kernel
private theorem exterior19_18 : orderExteriorCheck 19 18 = true := by decide +kernel

private theorem exterior20_16 : orderExteriorCheck 20 16 = true := by decide +kernel
private theorem exterior20_17 : orderExteriorCheck 20 17 = true := by decide +kernel
private theorem exterior20_18 : orderExteriorCheck 20 18 = true := by decide +kernel
private theorem exterior20_19 : orderExteriorCheck 20 19 = true := by decide +kernel

private theorem exterior21_16 : orderExteriorCheck 21 16 = true := by decide +kernel
private theorem exterior21_17 : orderExteriorCheck 21 17 = true := by decide +kernel
private theorem exterior21_18 : orderExteriorCheck 21 18 = true := by decide +kernel
private theorem exterior21_19 : orderExteriorCheck 21 19 = true := by decide +kernel
private theorem exterior21_20 : orderExteriorCheck 21 20 = true := by decide +kernel

private theorem exterior22_16 : orderExteriorCheck 22 16 = true := by decide +kernel
private theorem exterior22_17 : orderExteriorCheck 22 17 = true := by decide +kernel
private theorem exterior22_18 : orderExteriorCheck 22 18 = true := by decide +kernel
private theorem exterior22_19 : orderExteriorCheck 22 19 = true := by decide +kernel
private theorem exterior22_20 : orderExteriorCheck 22 20 = true := by decide +kernel
private theorem exterior22_21 : orderExteriorCheck 22 21 = true := by decide +kernel

private theorem stable14_7 : evenContactsCheck 14 7 = true := by decide +kernel
private theorem stable16_7 : evenContactsCheck 16 7 = true := by decide +kernel
private theorem stable16_8 : evenContactsCheck 16 8 = true := by decide +kernel
private theorem stable18_8 : evenContactsCheck 18 8 = true := by decide +kernel
private theorem stable20_8 : evenContactsCheck 20 8 = true := by decide +kernel

end

private theorem checked_exterior (n L : Nat) (lower : 17 ≤ n) (upper : n ≤ 22)
    (size : 2 * smallMinimum n ≤ L) (proper : L < n) : orderExteriorCheck n L = true := by
  have ns : n = 17 ∨ n = 18 ∨ n = 19 ∨ n = 20 ∨ n = 21 ∨ n = 22 := by omega
  rcases ns with rfl | rfl | rfl | rfl | rfl | rfl
  · have low : 14 ≤ L := size
    have ms : L = 14 ∨ L = 15 ∨ L = 16 := by omega
    rcases ms with rfl | rfl | rfl
    · exact exterior17_14
    · exact exterior17_15
    · exact exterior17_16
  · have low : 16 ≤ L := size
    have ms : L = 16 ∨ L = 17 := by omega
    rcases ms with rfl | rfl
    · exact exterior18_16
    · exact exterior18_17
  · have low : 16 ≤ L := size
    have ms : L = 16 ∨ L = 17 ∨ L = 18 := by omega
    rcases ms with rfl | rfl | rfl
    · exact exterior19_16
    · exact exterior19_17
    · exact exterior19_18
  · have low : 16 ≤ L := size
    have ms : L = 16 ∨ L = 17 ∨ L = 18 ∨ L = 19 := by omega
    rcases ms with rfl | rfl | rfl | rfl
    · exact exterior20_16
    · exact exterior20_17
    · exact exterior20_18
    · exact exterior20_19
  · have low : 16 ≤ L := size
    have ms : L = 16 ∨ L = 17 ∨ L = 18 ∨ L = 19 ∨ L = 20 := by omega
    rcases ms with rfl | rfl | rfl | rfl | rfl
    · exact exterior21_16
    · exact exterior21_17
    · exact exterior21_18
    · exact exterior21_19
    · exact exterior21_20
  · have low : 16 ≤ L := size
    have ms : L = 16 ∨ L = 17 ∨ L = 18 ∨ L = 19 ∨ L = 20 ∨ L = 21 := by omega
    rcases ms with rfl | rfl | rfl | rfl | rfl | rfl
    · exact exterior22_16
    · exact exterior22_17
    · exact exterior22_18
    · exact exterior22_19
    · exact exterior22_20
    · exact exterior22_21

private theorem checked_stable (n L : Nat) (lower : 17 ≤ n) (upper : n ≤ 22)
    (size : 2 * smallMinimum n ≤ L) (proper : L < n) (even : L % 2 = 0) :
    evenContactsCheck L (smallMinimum n) = true := by
  by_cases n17 : n = 17
  · subst n
    have low : 14 ≤ L := size
    have ms : L = 14 ∨ L = 16 := by omega
    rcases ms with rfl | rfl
    · exact stable14_7
    · exact stable16_7
  · have d : smallMinimum n = 8 := by simp [smallMinimum,n17]
    rw [d] at size ⊢
    have ms : L = 16 ∨ L = 18 ∨ L = 20 := by omega
    rcases ms with rfl | rfl | rfl
    · exact stable16_8
    · exact stable18_8
    · exact stable20_8

/-- The small nonspanning cases of the hereditary density reduction.
The kernel checks the exterior degree and edge budgets and all stable
attachment profiles on the remaining even cycles. -/
theorem Graph.no_nonspanning_small_cycle {G : Graph n} (cycle : Fin L → Fin n)
    (lower : 17 ≤ n) (upper : n ≤ 22)
    (size : 2 * (if n = 17 then 7 else 8) ≤ L) (proper : L < n)
    (injective : Function.Injective cycle) (rim : ∀ i, G.Adj (cycle i) (cycle (cycleStep i 1)))
    (longest : ¬ G.HasCycleAtLeast (L + 1)) (avoid : ¬ G.ContainsC9)
    (notBipartite : ¬ G.Bipartite) (dense : densityBound n < G.edgeCount)
    (minimum : ∀ v, (if n = 17 then 7 else 8) ≤ G.degreeIn (List.finRange n) v)
    (minimal : ∀ (k : Nat) (f : Fin k → Fin n), 16 ≤ k → k < n → Function.Injective f →
      (G.induced f).edgeCount ≤ densityBound k) : False :=
  G.no_nonspanning_small_cycle_of_checks cycle lower upper size proper injective rim longest
    avoid notBipartite dense minimum minimal (checked_exterior n L lower upper size proper)
    (checked_stable n L lower upper size proper)

#print axioms Graph.no_nonspanning_small_cycle

end RamseyC9
