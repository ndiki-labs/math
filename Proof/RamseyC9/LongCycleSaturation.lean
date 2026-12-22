module
import all RamseyC9.LongCycleBlocks13

namespace RamseyC9

def Graph.SimplePath.reverse {G : Graph n} {a b : Fin n} (path : G.SimplePath d a b) :
    G.SimplePath d b a where
  vertex i := path.vertex i.rev
  injective := fun i j h => by simpa using congrArg Fin.rev (path.injective h)
  first := by
    change path.vertex (Fin.rev (0 : Fin (d + 1))) = b
    rw [Fin.rev_zero, path.last]
  last := by
    simp only [Fin.rev_last]
    exact path.first
  consecutive i := by
    rw [Fin.rev_castSucc, Fin.rev_succ]
    exact G.symmetric (path.consecutive i.rev)

theorem Graph.cycle_embedding_of_closed_path {G : Graph n} {a b : Fin n}
    (path : G.SimplePath d a b) (hclose : G.Adj b a) :
    ∀ i, G.Adj (path.vertex i) (path.vertex (cycleStep i 1)) := by
  intro i
  induction i using Fin.lastCases with
  | last =>
    have h : cycleStep (Fin.last d) 1 = (0 : Fin (d + 1)) := by
      apply Fin.ext
      exact Nat.mod_self _
    rw [h, path.last]
    exact path.first.symm ▸ hclose
  | cast j =>
    have h : cycleStep j.castSucc 1 = j.succ := by
      apply Fin.ext
      exact Nat.mod_eq_of_lt j.succ.isLt
    rw [h]
    exact path.consecutive j

theorem Graph.longCycle_of_closed_path {G : Graph n} {a b : Fin n}
    (path : G.SimplePath d a b) (hlen : 8 ≤ d) (hclose : G.Adj b a) :
    G.HasLongCycle :=
  ⟨d + 1, by omega, path.vertex, path.injective, G.cycle_embedding_of_closed_path path hclose⟩

/-- Cut a cycle at the one available extra edge to recover a path in the
original graph. -/
private theorem Graph.long_path_of_cycle_with_edge {G : Graph n} {a b : Fin n}
    (hcycle : ∃ length, 9 ≤ length ∧ ∃ vertices : Fin length → Fin n, Function.Injective vertices ∧
      ∀ i, G.Adj (vertices i) (vertices (cycleStep i 1)) ∨
        (vertices i = a ∧ vertices (cycleStep i 1) = b) ∨
        (vertices i = b ∧ vertices (cycleStep i 1) = a))
    (hno : ¬ G.HasLongCycle) : ∃ d, 8 ≤ d ∧ Nonempty (G.SimplePath d a b) := by
  classical
  obtain ⟨length, h₉, cycle, hinj, hadj⟩ := hcycle
  have hcut : ∃ i, ¬ G.Adj (cycle i) (cycle (cycleStep i 1)) := by
    apply Classical.byContradiction
    intro h
    exact hno ⟨length, h₉, cycle, hinj, fun i =>
      Classical.byContradiction fun hn => h ⟨i, hn⟩⟩
  obtain ⟨i, hi⟩ := hcut
  cases length with
  | zero => omega
  | succ d =>
    let start := cycleStep i 1
    let label (j : Fin (d + 1)) := cycleStep start j.val
    have hfirst : label 0 = start := by
      apply Fin.ext
      exact Nat.mod_eq_of_lt start.isLt
    have hlast : label (Fin.last d) = i := by
      change cycleStep (cycleStep i 1) d = i
      rw [cycleStep_add, show 1 + d = d + 1 by omega]
      exact cycleStep_period i
    have hin : Function.Injective label := cycleRotation_injective start
    have hn : ∀ j : Fin d, cycleStep (label j.castSucc) 1 = label j.succ := by
      intro j
      exact cycleStep_add start j.val 1
    have hpath (x y : Fin n) (hx : cycle start = x) (hy : cycle i = y)
        (hother : ∀ j, (cycle j = x ∧ cycle (cycleStep j 1) = y) ∨
          (cycle j = y ∧ cycle (cycleStep j 1) = x) ∨
          G.Adj (cycle j) (cycle (cycleStep j 1))) : G.SimplePath d x y := by
      refine ⟨cycle ∘ label, hinj.comp hin, ?_,
        by simpa only [Function.comp_apply, hlast] using hy, ?_⟩
      · change cycle (label 0) = x
        rw [hfirst]
        exact hx
      intro j
      have h := hother (label j.castSucc)
      rw [hn] at h
      rcases h with ⟨h₁, h₂⟩ | ⟨h₁, _⟩ | h
      · have hstart := congrArg Fin.val (hin ((hinj (h₁.trans hx.symm)).trans hfirst.symm))
        have hfinish := congrArg Fin.val (hin ((hinj (h₂.trans hy.symm)).trans hlast.symm))
        change j.val = 0 at hstart
        change j.val + 1 = d at hfinish
        omega
      · have hfinish := congrArg Fin.val (hin ((hinj (h₁.trans hy.symm)).trans hlast.symm))
        change j.val = d at hfinish
        have := j.isLt
        omega
      · exact h
    rcases (hadj i).resolve_left hi with ⟨ha, hb⟩ | ⟨hb, ha⟩
    · refine ⟨d, by omega, ⟨(hpath b a hb ha fun j => ?_).reverse⟩⟩
      rcases hadj j with h | h | h
      · exact Or.inr (Or.inr h)
      · exact Or.inr (Or.inl h)
      · exact Or.inl h
    · refine ⟨d, by omega, ⟨hpath a b ha hb fun j => ?_⟩⟩
      rcases hadj j with h | h | h
      · exact Or.inr (Or.inr h)
      · exact Or.inl h
      · exact Or.inr (Or.inl h)

def Graph.IsLongCycleSaturated (G : Graph n) : Prop :=
  ∀ x y, x ≠ y → ¬ G.Adj x y → ∃ d, 8 ≤ d ∧ Nonempty (G.SimplePath d x y)

private def Graph.withEdge (G : Graph n) (a b : Fin n) (hne : a ≠ b) : Graph n where
  Adj x y := G.Adj x y ∨ (x = a ∧ y = b) ∨ (x = b ∧ y = a)
  symmetric := fun h => h.elim (fun h => Or.inl (G.symmetric h))
    (fun h => h.elim (fun ⟨h₁, h₂⟩ => Or.inr (Or.inr ⟨h₂, h₁⟩))
      (fun ⟨h₁, h₂⟩ => Or.inr (Or.inl ⟨h₂, h₁⟩)))
  loopless x h := h.elim (G.loopless x)
    (fun h => h.elim (fun ⟨h₁, h₂⟩ => hne (h₁.symm.trans h₂))
      (fun ⟨h₁, h₂⟩ => hne (h₂.symm.trans h₁)))

theorem Graph.edgeCount_le_of_edge_subset {G H : Graph n}
    (sub : ∀ x y, G.Adj x y → H.Adj x y) : G.edgeCount ≤ H.edgeCount := by
  rw [Graph.edgeCount_eq_length_orderedEdges, Graph.edgeCount_eq_length_orderedEdges]
  exact G.orderedEdges_nodup.length_le_of_subset fun _ hmem =>
    let ⟨hlt, hedge⟩ := Graph.mem_orderedEdges.mp hmem
    Graph.mem_orderedEdges.mpr ⟨hlt, sub _ _ hedge⟩

theorem Graph.edgeCount_lt_of_proper_edge_subset {G H : Graph n}
    (hsub : ∀ a b, G.Adj a b → H.Adj a b) {a b : Fin n}
    (hno : ¬ G.Adj a b) (hnewEdge : H.Adj a b) : G.edgeCount < H.edgeCount := by
  have hne : a ≠ b := fun he => H.loopless b (he ▸ hnewEdge)
  have hnew : ∃ e : Fin n × Fin n, e ∉ G.orderedEdges ∧ e ∈ H.orderedEdges := by
    rcases Nat.lt_or_gt_of_ne (fun h => hne (Fin.ext h)) with h | h
    · exact ⟨(a, b), fun hx => hno (Graph.mem_orderedEdges.mp hx).2,
        Graph.mem_orderedEdges.mpr ⟨h, hnewEdge⟩⟩
    · exact ⟨(b, a), fun hx => hno (G.symmetric (Graph.mem_orderedEdges.mp hx).2),
        Graph.mem_orderedEdges.mpr ⟨h, H.symmetric hnewEdge⟩⟩
  obtain ⟨e, hnon, hyes⟩ := hnew
  have hn : (e :: G.orderedEdges).Nodup := List.nodup_cons.mpr ⟨hnon, G.orderedEdges_nodup⟩
  have hs : e :: G.orderedEdges ⊆ H.orderedEdges := by
    intro x hx
    rcases List.mem_cons.mp hx with rfl | h
    · exact hyes
    · obtain ⟨hlt, hadj⟩ := Graph.mem_orderedEdges.mp h
      exact Graph.mem_orderedEdges.mpr ⟨hlt, hsub _ _ hadj⟩
  have h := hn.length_le_of_subset hs
  rw [Graph.edgeCount_eq_length_orderedEdges, Graph.edgeCount_eq_length_orderedEdges]
  simp only [List.length_cons] at h
  omega

private theorem Graph.edgeCount_lt_withEdge {G : Graph n} {a b : Fin n}
    (hne : a ≠ b) (hno : ¬ G.Adj a b) : G.edgeCount < (G.withEdge a b hne).edgeCount :=
  Graph.edgeCount_lt_of_proper_edge_subset (fun _ _ h => Or.inl h) hno (Or.inr (Or.inl ⟨rfl, rfl⟩))

/-- Choose a largest integer satisfying a nonempty bounded predicate. -/
theorem exists_maximal_nat_of_bound (p : Nat → Prop) (bound : Nat)
    (hex : ∃ i, p i) (hbound : ∀ i, p i → i ≤ bound) :
    ∃ i, p i ∧ ∀ j, p j → j ≤ i := by
  classical
  induction bound with
  | zero =>
    obtain ⟨i, hi⟩ := hex
    exact ⟨i, hi, fun j hj => by have := hbound j hj; omega⟩
  | succ u ih =>
    by_cases hu : p (u + 1)
    · exact ⟨_, hu, hbound⟩
    · exact ih (fun j hj => by
        have h := hbound j hj
        have hh : j ≠ u + 1 := fun he => hu (he ▸ hj)
        omega)

theorem Graph.exists_longCycleSaturated_superset (G : Graph n) (hno : ¬ G.HasLongCycle) :
    ∃ H : Graph n, (∀ x y, G.Adj x y → H.Adj x y) ∧ ¬ H.HasLongCycle ∧ H.IsLongCycleSaturated := by
  let p (e : Nat) := ∃ H : Graph n, (∀ x y, G.Adj x y → H.Adj x y) ∧
    ¬ H.HasLongCycle ∧ H.edgeCount = e
  have hp : ∃ e, p e := ⟨G.edgeCount, G, fun _ _ h => h, hno, rfl⟩
  obtain ⟨e, he, hmax⟩ := exists_maximal_nat_of_bound p (edgePairs n).length hp (by
    intro t ht
    obtain ⟨H, _, _, rfl⟩ := ht
    classical
    exact List.countP_le_length)
  obtain ⟨H, hsub, havoid, hcount⟩ := he
  refine ⟨H, hsub, havoid, ?_⟩
  intro x y hne hny
  let J := H.withEdge x y hne
  have hcycle : J.HasLongCycle := by
    apply Classical.byContradiction
    intro hj
    have hsup : p J.edgeCount := ⟨J, fun u v h => Or.inl (hsub u v h), hj, rfl⟩
    have hlt : H.edgeCount < J.edgeCount := H.edgeCount_lt_withEdge hne hny
    have hh := hmax _ hsup
    omega
  exact H.long_path_of_cycle_with_edge hcycle havoid

#print axioms Graph.longCycle_of_closed_path
#print axioms Graph.exists_longCycleSaturated_superset

end RamseyC9
