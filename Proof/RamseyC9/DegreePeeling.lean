module
import all RamseyC9.BlockDecomposition

namespace RamseyC9

/-- Count the neighbours of a vertex in an enumerated set. -/
noncomputable def Graph.degreeIn (G : Graph n) (xs : List (Fin n)) (x : Fin n) : Nat := by
  classical
  exact xs.countP fun y => decide (G.Adj x y)

/-- Count edges by orienting them toward the later vertex in the list. -/
noncomputable def Graph.edgeCountIn (G : Graph n) : List (Fin n) → Nat
  | [] => 0
  | x :: xs => G.degreeIn xs x + G.edgeCountIn xs

theorem Graph.degreeIn_le_of_subset (G : Graph n) {xs ys : List (Fin n)}
    (hxs : xs.Nodup) (hsub : xs ⊆ ys) (x : Fin n) : G.degreeIn xs x ≤ G.degreeIn ys x := by
  classical
  unfold Graph.degreeIn
  simp only [List.countP_eq_length_filter]
  have hnodup : (xs.filter fun y => decide (G.Adj x y)).Nodup := hxs.filter _
  exact hnodup.length_le_of_subset fun _ ha =>
    List.mem_filter.mpr ⟨hsub (List.mem_filter.mp ha).1, (List.mem_filter.mp ha).2⟩

private theorem Graph.degreeIn_le (G : Graph n) (xs : List (Fin n)) (x : Fin n) :
    G.degreeIn xs x ≤ xs.length := by
  classical
  exact List.countP_le_length

theorem Graph.degreeIn_le_pred_length (G : Graph n) {xs : List (Fin n)}
    {x : Fin n} (hx : x ∈ xs) : G.degreeIn xs x ≤ xs.length - 1 := by
  classical
  have hl := G.degreeIn_le (xs.erase x) x
  have h := (List.perm_cons_erase hx).countP_eq (fun y => decide (G.Adj x y))
  simp only [List.countP_cons, decide_eq_true_eq, G.loopless x, ite_false] at h
  rw [List.length_erase_of_mem hx] at hl
  unfold Graph.degreeIn
  rw [h]
  exact hl

theorem Graph.degreeIn_append (G : Graph n) (xs ys : List (Fin n)) (x : Fin n) :
    G.degreeIn (xs ++ ys) x = G.degreeIn xs x + G.degreeIn ys x := by
  classical
  simp only [Graph.degreeIn, List.countP_append]

theorem Graph.edgeCountIn_append (G : Graph n) (xs ys : List (Fin n)) :
    G.edgeCountIn (xs ++ ys) =
      G.edgeCountIn xs + G.edgeCountIn ys + (xs.map (G.degreeIn ys)).sum := by
  induction xs with
  | nil => simp [Graph.edgeCountIn]
  | cons x xs ih =>
    simp only [List.cons_append, Graph.edgeCountIn, G.degreeIn_append, ih, List.map_cons, List.sum_cons]
    omega

theorem Graph.edgeCountIn_perm (G : Graph n) {xs ys : List (Fin n)} (h : xs.Perm ys) :
    G.edgeCountIn xs = G.edgeCountIn ys := by
  classical
  induction h with
  | nil => rfl
  | cons x h ih =>
    unfold Graph.edgeCountIn
    rw [ih]
    exact congrArg (· + _) (h.countP_eq _)
  | swap x y l =>
    have hsym : G.Adj x y ↔ G.Adj y x := ⟨G.symmetric, G.symmetric⟩
    simp only [Graph.edgeCountIn, Graph.degreeIn, List.countP_cons, decide_eq_true_eq, hsym]
    omega
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂

theorem Graph.edgeCountIn_erase (G : Graph n) {xs : List (Fin n)}
    {x : Fin n} (hx : x ∈ xs) :
    G.edgeCountIn xs = G.edgeCountIn (xs.erase x) + G.degreeIn xs x := by
  classical
  have perm := List.perm_cons_erase hx
  have hd := perm.countP_eq (fun y => decide (G.Adj x y))
  simp only [List.countP_cons, decide_eq_true_eq, G.loopless x, ite_false] at hd
  rw [G.edgeCountIn_perm perm]
  change G.degreeIn (xs.erase x) x + G.edgeCountIn (xs.erase x) =
    G.edgeCountIn (xs.erase x) + G.degreeIn xs x
  unfold Graph.degreeIn
  rw [hd]
  omega

theorem Graph.edgeCountIn_finRange (G : Graph n) :
    G.edgeCountIn (List.finRange n) = G.edgeCount := by
  classical
  let row (xs : List (Fin n)) (u : Fin n) :=
    ((xs.filter fun v => decide (u < v)).map fun v => (u, v)).countP
      (fun e => decide (G.Adj e.1 e.2))
  have rows (xs : List (Fin n)) (hxs : xs.Pairwise (· < ·)) :
      G.edgeCountIn xs = (xs.map (row xs)).sum := by
    induction xs with
    | nil => rfl
    | cons u rest ih =>
      obtain ⟨hu, hn⟩ := List.pairwise_cons.mp hxs
      have hrow : row (u :: rest) u = G.degreeIn rest u := by
        unfold row Graph.degreeIn
        rw [List.filter_cons_of_neg (by simp), List.countP_map]
        have hrest : (rest.filter fun v => decide (u < v)) = rest :=
          List.filter_eq_self.mpr fun v hv => decide_eq_true (hu v hv)
        rw [hrest]
        rfl
      have hrows : rest.map (row (u :: rest)) = rest.map (row rest) := by
        apply List.map_congr_left
        intro v hv
        unfold row
        rw [List.filter_cons_of_neg (by
          exact fun h => Nat.lt_asymm (hu v hv) (of_decide_eq_true h))]
      simp only [Graph.edgeCountIn, List.map_cons, List.sum_cons, hrow, hrows, ih hn]
  simpa [row, Graph.edgeCount, edgePairs, List.countP_flatMap, Function.comp_def] using
    rows (List.finRange n) (List.pairwise_lt_finRange n)

/-- Upper bound from repeatedly spending at most `cutoff` edges per deletion.
The last vertices can only spend their number of remaining neighbours. -/
def deletionBudget (cutoff : Nat) : Nat → Nat
  | 0 => 0
  | m + 1 => deletionBudget cutoff m + min cutoff m

theorem deletionBudget_four {m : Nat} (hm : 4 ≤ m) :
    deletionBudget 4 m = 4 * m - 10 := by
  induction m with
  | zero => omega
  | succ m ih =>
    by_cases h : 4 ≤ m
    · rw [deletionBudget, Nat.min_eq_left h, ih h]
      omega
    · have he : m = 3 := by omega
      subst m
      decide

/-- The vertices left by peeling. Every induced subgraph of minimum degree
strictly above the cutoff survives, and the deletion budget records the cost. -/
structure Graph.DegreeCore (G : Graph n) (cutoff : Nat) (host : List (Fin n)) where
  vertices : List (Fin n)
  nodup : vertices.Nodup
  subset : vertices ⊆ host
  min_degree : ∀ x ∈ vertices, cutoff < G.degreeIn vertices x
  keeps : ∀ xs : List (Fin n), xs.Nodup → xs ⊆ host →
    (∀ x ∈ xs, cutoff < G.degreeIn xs x) → xs ⊆ vertices
  budget : G.edgeCountIn host ≤ G.edgeCountIn vertices + cutoff * (host.length - vertices.length)
  refined_budget : G.edgeCountIn host + deletionBudget cutoff vertices.length ≤
    G.edgeCountIn vertices + deletionBudget cutoff host.length

theorem Graph.exists_degreeCore (G : Graph n) (cutoff : Nat) (host : List (Fin n))
    (hn : host.Nodup) : Nonempty (G.DegreeCore cutoff host) := by
  classical
  suffices h : ∀ m (xs : List (Fin n)), xs.length = m → xs.Nodup →
      Nonempty (G.DegreeCore cutoff xs) from h _ host rfl hn
  intro m
  induction m using Nat.strongRecOn with
  | ind m ih =>
    intro xs hlen hxs
    by_cases hlow : ∃ x ∈ xs, G.degreeIn xs x ≤ cutoff
    · obtain ⟨x, hx, hd⟩ := hlow
      let ys := xs.erase x
      have hs : ys ⊆ xs := List.erase_sublist.subset
      have hn : ys.Nodup := hxs.sublist List.erase_sublist
      have hstep : ys.length + 1 = xs.length := by
        have h := (List.perm_cons_erase hx).length_eq
        simpa [ys] using h.symm
      obtain ⟨old⟩ := ih ys.length (by omega) ys rfl hn
      have hcard := old.nodup.length_le_of_subset old.subset
      have hcount := G.edgeCountIn_erase hx
      change G.edgeCountIn xs = G.edgeCountIn ys + G.degreeIn xs x at hcount
      refine ⟨{
        vertices := old.vertices
        nodup := old.nodup
        subset := fun _ h => hs (old.subset h)
        min_degree := old.min_degree
        keeps := ?_
        budget := ?_
        refined_budget := ?_
      }⟩
      · intro U hU hsub hdeg u hu
        refine old.keeps U hU (fun a ha => hxs.mem_erase_iff.mpr ⟨?_, hsub ha⟩) hdeg hu
        intro he
        subst a
        have dle := G.degreeIn_le_of_subset hU hsub x
        have gt := hdeg x ha
        omega
      · have hl := old.budget
        have he : xs.length - old.vertices.length = ys.length - old.vertices.length + 1 := by omega
        rw [hcount, he, Nat.mul_add, Nat.mul_one]
        omega
      · have hdeg := G.degreeIn_le_pred_length hx
        have hbound : G.degreeIn xs x ≤ min cutoff ys.length := Nat.le_min.mpr ⟨hd, by omega⟩
        have hl := old.refined_budget
        rw [hcount, ← hstep, deletionBudget]
        omega
    · refine ⟨{
        vertices := xs
        nodup := hxs
        subset := fun _ h => h
        min_degree := fun x hx => Nat.lt_of_not_ge (fun h => hlow ⟨x, hx, h⟩)
        keeps := fun _ _ h _ => h
        budget := by simp
        refined_budget := Nat.le_refl _
      }⟩

theorem Graph.DegreeCore.edgeCount_le_of_empty {G : Graph n}
    (core : G.DegreeCore 4 (List.finRange n)) (hempty : core.vertices = []) (hn : 4 ≤ n) :
    G.edgeCount ≤ 4 * n - 10 := by
  have h := core.refined_budget
  simpa [hempty, Graph.edgeCountIn, List.length_finRange, deletionBudget, deletionBudget_four hn,
    G.edgeCountIn_finRange] using h

/-- A deletion order records the degree of each vertex among the vertices
that come after it. An empty core supplies such an order on every subset. -/
def Graph.IsPeelingOrder (G : Graph n) (cutoff : Nat) : List (Fin n) → Prop
  | [] => True
  | x :: xs => G.degreeIn xs x ≤ cutoff ∧ G.IsPeelingOrder cutoff xs

theorem Graph.IsPeelingOrder.tail_bound {G : Graph n} {cutoff : Nat} {order : List (Fin n)}
    (h : G.IsPeelingOrder cutoff order) (removed : Nat) :
    G.edgeCountIn order ≤ G.edgeCountIn (order.drop removed) + cutoff * removed := by
  induction removed generalizing order with
  | zero => simp
  | succ removed ih =>
    cases order with
    | nil => simp [Graph.edgeCountIn]
    | cons x xs =>
      obtain ⟨hd, ht⟩ := h
      have hb := ih ht
      simp only [Graph.edgeCountIn, List.drop_succ_cons, Nat.mul_succ]
      omega

theorem Graph.IsPeelingOrder.edge_bound {G : Graph n} {cutoff : Nat} {order : List (Fin n)}
    (h : G.IsPeelingOrder cutoff order) (hn : order.Nodup) :
    G.edgeCountIn order ≤ deletionBudget cutoff order.length := by
  induction order with
  | nil => simp [Graph.edgeCountIn, deletionBudget]
  | cons x xs ih =>
    obtain ⟨hd, ht⟩ := h
    have hcard := G.degreeIn_le xs x
    have hrest := ih ht (List.nodup_cons.mp hn).2
    simp only [Graph.edgeCountIn, List.length_cons, deletionBudget]
    have hb := Nat.le_min.mpr ⟨hd, hcard⟩
    omega

theorem Graph.DegreeCore.exists_peeling_order {G : Graph n}
    {cutoff : Nat} {host : List (Fin n)} (core : G.DegreeCore cutoff host)
    (hempty : core.vertices = []) (xs : List (Fin n)) (hxs : xs.Nodup) (hsub : xs ⊆ host) :
    ∃ order, xs.Perm order ∧ G.IsPeelingOrder cutoff order := by
  classical
  induction hl : xs.length using Nat.strongRecOn generalizing xs with
  | ind size ih =>
    by_cases hn : xs = []
    · subst xs
      exact ⟨[], List.Perm.nil, trivial⟩
    have hlow : ∃ x ∈ xs, G.degreeIn xs x ≤ cutoff := by
      apply Classical.byContradiction
      intro h
      have ht := core.keeps xs hxs hsub
        (fun x hx => Nat.lt_of_not_ge (fun hd => h ⟨x, hx, hd⟩))
      cases xs with
      | nil => exact hn rfl
      | cons x rest => simpa [hempty] using ht (show x ∈ x :: rest by simp)
    obtain ⟨x, hx, hd⟩ := hlow
    have hlen : (xs.erase x).length + 1 = xs.length := by
      simpa using (List.perm_cons_erase hx).length_eq.symm
    obtain ⟨tail, htail, ht⟩ := ih (xs.erase x).length (by omega) (xs.erase x)
      (hxs.sublist List.erase_sublist) (fun _ h => hsub (List.erase_sublist.subset h)) rfl
    refine ⟨x :: tail, (List.perm_cons_erase hx).trans (htail.cons x), ?_, ht⟩
    have hdegree := ((List.perm_cons_erase hx).trans (htail.cons x)).countP_eq
      (fun y => decide (G.Adj x y))
    have he : G.degreeIn xs x = G.degreeIn tail x := by
      simpa only [Graph.degreeIn, List.countP_cons, decide_eq_true_eq, G.loopless, ite_false,
        Nat.add_zero] using hdegree
    exact he ▸ hd

theorem Graph.degree_sum (G : Graph n) (xs : List (Fin n)) :
    (xs.map (G.degreeIn xs)).sum = 2 * G.edgeCountIn xs := by
  classical
  induction xs with
  | nil => simp [Graph.edgeCountIn]
  | cons x xs ih =>
    have hcol (l : List (Fin n)) :
        (l.map (G.degreeIn (x :: xs))).sum = (l.map (G.degreeIn xs)).sum + G.degreeIn l x := by
      induction l with
      | nil => simp [Graph.degreeIn]
      | cons y ys ih' =>
        simp only [List.map_cons, List.sum_cons, ih']
        have hs : G.Adj y x ↔ G.Adj x y := ⟨G.symmetric, G.symmetric⟩
        have hy : G.degreeIn (x :: xs) y = G.degreeIn xs y + (if G.Adj x y then 1 else 0) := by
          simp only [Graph.degreeIn, List.countP_cons, decide_eq_true_eq, hs]
        have hx : G.degreeIn (y :: ys) x = G.degreeIn ys x + (if G.Adj x y then 1 else 0) := by
          simp only [Graph.degreeIn, List.countP_cons, decide_eq_true_eq]
        rw [hy, hx]
        omega
    have hself : G.degreeIn (x :: xs) x = G.degreeIn xs x := by
      simp [Graph.degreeIn, G.loopless]
    simp only [List.map_cons, List.sum_cons, Graph.edgeCountIn, hself, hcol xs, ih]
    omega

theorem Graph.edgeCountIn_induced (G : Graph n) (f : Fin m → Fin n) (xs : List (Fin m)) :
    (G.induced f).edgeCountIn xs = G.edgeCountIn (xs.map f) := by
  classical
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.map_cons, Graph.edgeCountIn, ih, Graph.degreeIn, List.countP_map]
    rfl

theorem Graph.DegreeCore.exists_dense_subset {G : Graph n}
    (core : G.DegreeCore 4 (List.finRange n)) (hempty : core.vertices = [])
    (m : Nat) (hm : m ≤ n) :
    ∃ f : Fin m → Fin n, Function.Injective f ∧
      G.edgeCount ≤ (G.induced f).edgeCount + 4 * (n - m) := by
  obtain ⟨order, hperm, horder⟩ := core.exists_peeling_order hempty _ (List.nodup_finRange _) (fun _ h => h)
  have hlen : order.length = n := by simpa using hperm.length_eq.symm
  let remaining := order.drop (n - m)
  have hsize : remaining.length = m := by
    simp only [remaining, List.length_drop, hlen]
    omega
  let f (i : Fin m) := remaining[i.val]'(by rw [hsize]; exact i.isLt)
  have hnodup : remaining.Nodup := (hperm.nodup_iff.mp (List.nodup_finRange _)).sublist (List.drop_sublist _ _)
  have hmap : (List.finRange m).map f = remaining := by
    apply List.ext_getElem
    · simpa using hsize.symm
    · intro i hi hj
      simp [f]
  have hcount : (G.induced f).edgeCount = G.edgeCountIn remaining := by
    rw [← Graph.edgeCountIn_finRange, Graph.edgeCountIn_induced, hmap]
  refine ⟨f, fun _ _ h => Fin.ext (hnodup.eq_of_getElem_eq _ _ h), ?_⟩
  rw [hcount, ← G.edgeCountIn_finRange, G.edgeCountIn_perm hperm]
  exact horder.tail_bound _

theorem Graph.DegreeCore.edgeCountIn_le_budget {G : Graph n} {host : List (Fin n)}
    (core : G.DegreeCore 4 host) (hempty : core.vertices = []) {xs : List (Fin n)}
    (hxs : xs.Nodup) (hsub : xs ⊆ host) : G.edgeCountIn xs ≤ deletionBudget 4 xs.length := by
  obtain ⟨order, hperm, ho⟩ := core.exists_peeling_order hempty xs hxs hsub
  rw [G.edgeCountIn_perm hperm, hperm.length_eq]
  exact ho.edge_bound (hperm.nodup_iff.mp hxs)

theorem Graph.degreeIn_induced (G : Graph n) (f : Fin m → Fin n) (xs : List (Fin m)) (x : Fin m) :
    (G.induced f).degreeIn xs x = G.degreeIn (xs.map f) (f x) := by
  classical
  simp only [Graph.degreeIn, List.countP_map]
  rfl

theorem Graph.DegreeCore.induced_empty {G : Graph n} {cutoff : Nat}
    (core : G.DegreeCore cutoff (List.finRange n)) (hempty : core.vertices = [])
    (f : Fin m → Fin n) (hinj : Function.Injective f)
    (inducedCore : (G.induced f).DegreeCore cutoff (List.finRange m)) :
    inducedCore.vertices = [] := by
  let xs := inducedCore.vertices.map f
  have hn : xs.Nodup := inducedCore.nodup.map _ (fun _ _ h he => h (hinj he))
  have hkeep := core.keeps xs hn (fun _ _ => List.mem_finRange _) (by
    intro x hx
    obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hx
    change cutoff < G.degreeIn (inducedCore.vertices.map f) (f u)
    rw [← Graph.degreeIn_induced]
    exact inducedCore.min_degree u hu)
  apply List.eq_nil_iff_forall_not_mem.mpr
  intro x hx
  have hmem := hkeep (List.mem_map.mpr ⟨x, hx, rfl⟩ : f x ∈ xs)
  simp [hempty] at hmem

#print axioms Graph.edgeCountIn_finRange
#print axioms Graph.exists_degreeCore
#print axioms Graph.DegreeCore.edgeCount_le_of_empty
#print axioms Graph.DegreeCore.exists_peeling_order

end RamseyC9
