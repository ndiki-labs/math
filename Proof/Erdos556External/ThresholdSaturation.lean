module
import all RamseyC9.KopylovNine

/-! Private #556, Christian Hissibini.
Generic threshold version of the maximal-supergraph step used by Kopylov
1977 (Theorem4), and Luo arXiv:1701.07472v2, Section2. Port the private
cycle-opening construction from the accepted C9 LongCycleSaturation;
reuse its public maximal-integer and edge-monotonicity proofs unchanged.
Named consumer: odd-threshold Kopylov core argument, still OPEN. No new
edge or path witness is assumed. Threshold k is arbitrary, not fixed9.
-/
namespace Erdos556External.ThresholdSaturation

open RamseyC9
set_option autoImplicit false
variable {n k : Nat}

private theorem long_path_of_added_edge {G : Graph n} (three : 3 ≤ k) {a b : Fin n}
    (hcycle : ∃ length, k ≤ length ∧ ∃ vertices : Fin length → Fin n, Function.Injective vertices ∧
      ∀ i, G.Adj (vertices i) (vertices (cycleStep i 1)) ∨
        (vertices i = a ∧ vertices (cycleStep i 1) = b) ∨
        (vertices i = b ∧ vertices (cycleStep i 1) = a))
    (hno : ¬ G.HasCycleAtLeast k) : ∃ d, k-1 ≤ d ∧ Nonempty (G.SimplePath d a b) := by
  classical
  obtain ⟨length, threshold, cycle, hinj, hadj⟩ := hcycle
  have hcut : ∃ i, ¬ G.Adj (cycle i) (cycle (cycleStep i 1)) := by
    apply Classical.byContradiction
    intro h
    exact hno ⟨length, threshold, cycle, hinj, fun i =>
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

private def withEdge (G : Graph n) (a b : Fin n) (hne : a ≠ b) : Graph n where
  Adj x y := G.Adj x y ∨ (x = a ∧ y = b) ∨ (x = b ∧ y = a)
  symmetric := fun h => h.elim (fun h => Or.inl (G.symmetric h))
    (fun h => h.elim (fun ⟨h₁, h₂⟩ => Or.inr (Or.inr ⟨h₂, h₁⟩))
      (fun ⟨h₁, h₂⟩ => Or.inr (Or.inl ⟨h₂, h₁⟩)))
  loopless x h := h.elim (G.loopless x)
    (fun h => h.elim (fun ⟨h₁, h₂⟩ => hne (h₁.symm.trans h₂))
      (fun ⟨h₁, h₂⟩ => hne (h₂.symm.trans h₁)))


def Saturated (G : Graph n) (k : Nat) : Prop :=
  ∀ x y,x ≠ y → ¬ G.Adj x y → ∃ d,k-1 ≤ d ∧ Nonempty (G.SimplePath d x y)

private theorem connected_of_subset {G H : Graph n}
    (sub : ∀ x y,G.Adj x y → H.Adj x y) (connected : G.IsTwoConnected) : H.IsTwoConnected := by
  refine ⟨connected.1,?_⟩
  intro removed x y hx hy
  obtain ⟨d,path,avoid⟩ := connected.2 removed x y hx hy
  exact ⟨d,⟨path.vertex,path.injective,path.first,path.last,fun i => sub _ _ (path.consecutive i)⟩,avoid⟩

/-- Saturate on the same actual labelled vertices, preserving connectivity,
cycle avoidance and all original edges, and produce long paths for every
missing edge. No graph extension or saturation premise is supplied. -/
theorem exists_two_connected_saturated_extension (G : Graph n) (three : 3 ≤ k)
    (connected : G.IsTwoConnected) (avoid : ¬ G.HasCycleAtLeast k) :
    ∃ H : Graph n,(∀ x y,G.Adj x y → H.Adj x y) ∧ G.edgeCount ≤ H.edgeCount ∧
      H.IsTwoConnected ∧ ¬ H.HasCycleAtLeast k ∧ Saturated H k := by
  let p (e : Nat) := ∃ H : Graph n,(∀ x y,G.Adj x y → H.Adj x y) ∧
    ¬ H.HasCycleAtLeast k ∧ H.edgeCount=e
  have inhabited : ∃ e,p e := ⟨G.edgeCount,G,fun _ _ h => h,avoid,rfl⟩
  obtain ⟨e,witness,maximal⟩ := exists_maximal_nat_of_bound p (edgePairs n).length inhabited (by
    intro t ht
    obtain ⟨H,_,_,rfl⟩ := ht
    classical
    exact List.countP_le_length)
  obtain ⟨H,sub,noCycle,count⟩ := witness
  refine ⟨H,sub,Graph.edgeCount_le_of_edge_subset sub,connected_of_subset sub connected,noCycle,?_⟩
  intro x y different missing
  let J := withEdge H x y different
  have newCycle : J.HasCycleAtLeast k := by
    apply Classical.byContradiction
    intro stillFree
    have newWitness : p J.edgeCount := ⟨J,fun a b edge => Or.inl (sub a b edge),stillFree,rfl⟩
    have strictlyLarger : H.edgeCount < J.edgeCount :=
      Graph.edgeCount_lt_of_proper_edge_subset (fun _ _ h => Or.inl h) missing (Or.inr (Or.inl ⟨rfl,rfl⟩))
    have bound := maximal _ newWitness
    omega
  exact long_path_of_added_edge three newCycle noCycle

#check exists_two_connected_saturated_extension
#print axioms exists_two_connected_saturated_extension

end Erdos556External.ThresholdSaturation
