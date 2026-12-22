module
import all Erdos556External.C6IsolatedBlockEdges
import Mathlib.Order.Preorder.Finite

/-! Christian Hissibini. Extend a genuine square to a maximal cyclic
biclique in the ambient finite graph, then derive the square closure of
an isolated maximal biclique used by the half-subgraph proof. -/
namespace Erdos556External.C6MaximalBicliques

open C6IsolatedBlock C6IsolatedBlockEdges C6ShortCyclePaths SimpleGraph
set_option autoImplicit false
universe u

private def across {V : Type u} (L R : Set V) (v w : V) : Prop :=
  (v ∈ L ∧ w ∈ R) ∨ (w ∈ L ∧ v ∈ R)

private def completeAcross {V : Type u} (L R : Set V) (disjoint : Disjoint L R) :
    SimpleGraph V where
  Adj := across L R
  symm := ⟨fun _ _ edge => edge.symm⟩
  loopless := ⟨fun _ edge => by
    have both := edge.elim id id
    exact Set.disjoint_left.1 disjoint both.1 both.2⟩

/-- A complete bipartite subgraph containing a square, on the ambient vertex type. -/
def CyclicBiclique {V : Type u} (G K : SimpleGraph V) : Prop :=
  K ≤ G ∧ ∃ L R : Set V, Disjoint L R ∧ L.Nontrivial ∧ R.Nontrivial ∧
    ∀ v w, K.Adj v w ↔ across L R v w

/-- Isolation refers to sharing an edge with a distinct maximal cyclic biclique. -/
def Isolated {V : Type u} (G B : SimpleGraph V) : Prop :=
  Maximal (CyclicBiclique G) B ∧
    ∀ K : SimpleGraph V, Maximal (CyclicBiclique G) K →
      ∀ {v w}, B.Adj v w → K.Adj v w → K = B

/-- An actual square extends to a maximal cyclic biclique containing all four edges. -/
theorem square_extension {V : Type u} [Finite V] {G : SimpleGraph V} {v w x y : V}
    (vw : G.Adj v w) (wx : G.Adj w x) (xy : G.Adj x y) (yv : G.Adj y v)
    (vx : v ≠ x) (wy : w ≠ y) :
    ∃ K : SimpleGraph V, Maximal (CyclicBiclique G) K ∧
      K.Adj v w ∧ K.Adj w x ∧ K.Adj x y ∧ K.Adj y v := by
  classical
  let L : Set V := {v, x}
  let R : Set V := {w, y}
  have apart : Disjoint L R := by
    rw [Set.disjoint_left]
    intro z hz
    simp only [L,R,Set.mem_insert_iff,Set.mem_singleton_iff] at hz ⊢
    rcases hz with rfl | rfl
    · exact fun h => h.elim vw.ne yv.ne'
    · exact fun h => h.elim wx.ne' xy.ne
  let Q := completeAcross L R apart
  have cross (s t : V) (left : s ∈ L) (right : t ∈ R) : G.Adj s t := by
    simp only [L,R,Set.mem_insert_iff,Set.mem_singleton_iff] at left right
    rcases left with rfl | rfl <;> rcases right with rfl | rfl
    · exact vw
    · exact yv.symm
    · exact wx.symm
    · exact xy
  have seed : CyclicBiclique G Q := by
    refine ⟨?_, L, R, apart, ⟨v, ?_, x, ?_, vx⟩, ⟨w, ?_, y, ?_, wy⟩, fun _ _ => Iff.rfl⟩
    · intro s t edges
      rcases edges with ⟨left, right⟩ | ⟨left, right⟩
      · exact cross s t left right
      · exact (cross t s left right).symm
    · simp [L]
    · simp [L]
    · simp [R]
    · simp [R]
  let pool : Set (SimpleGraph V) := {K | CyclicBiclique G K}
  obtain ⟨K, contain, maximal⟩ := pool.toFinite.exists_le_maximal (show Q ∈ pool from seed)
  have vL : v ∈ L := by simp [L]
  have xL : x ∈ L := by simp [L]
  have wR : w ∈ R := by simp [R]
  have yR : y ∈ R := by simp [R]
  exact ⟨K,maximal,contain (.inl ⟨vL,wR⟩),contain (.inr ⟨xL,wR⟩),
    contain (.inl ⟨xL,yR⟩),contain (.inr ⟨vL,yR⟩)⟩

private theorem from_two_anchors {V : Type u} {G K : SimpleGraph V} {L R : Set V}
    (maximal : Maximal (CyclicBiclique G) K)
    (shape : ∀ v w, K.Adj v w ↔ across L R v w)
    {a b : V} (ha : a ∈ L) (hb : b ∈ L) (ab : a ≠ b) (two : R.Nontrivial)
    (onlyAnchors : ∀ z ∈ L, z = a ∨ z = b) :
    K = full G a b ∧ (∀ x : Leaf G a b, ∃ y : Leaf G a b, x.val ≠ y.val) := by
  let anchors : Set V := {a, b}
  let leaves : Set V := {v | G.Adj a v ∧ G.Adj b v}
  have common {v : V} (hv : v ∈ R) : v ∈ leaves :=
    ⟨maximal.1.1 ((shape a v).2 (.inl ⟨ha, hv⟩)),
      maximal.1.1 ((shape b v).2 (.inl ⟨hb, hv⟩))⟩
  obtain ⟨x, hx, y, hy, xy⟩ := two
  let first : Leaf G a b := ⟨x, common hx⟩
  let second : Leaf G a b := ⟨y, common hy⟩
  have apart : Disjoint anchors leaves := by
    rw [Set.disjoint_left]
    intro v hv adjacent
    have side : v = a ∨ v = b := by simpa [anchors] using hv
    rcases side with side|side
    · exact G.irrefl (show G.Adj a a from side ▸ adjacent.1)
    · exact G.irrefl (show G.Adj b b from side ▸ adjacent.2)
  have above : K ≤ full G a b := by
    intro v w edge
    rcases (shape v w).1 edge with ⟨hl, hr⟩ | ⟨hl, hr⟩
    · exact full_adj.2 (.inl ⟨onlyAnchors _ hl, common hr⟩)
    · exact full_adj.2 (.inr ⟨onlyAnchors _ hl, common hr⟩)
  have eligible : CyclicBiclique G (full G a b) := by
    refine ⟨?_, anchors, leaves, apart, ⟨a, by simp [anchors], b, by simp [anchors], ab⟩,
      ⟨x, common hx, y, common hy, xy⟩, ?_⟩
    · intro v w adjacent
      rcases full_adj.1 adjacent with ⟨anchor, leaf⟩ | ⟨anchor, leaf⟩
      · rcases anchor with rfl | rfl
        · exact leaf.1
        · exact leaf.2
      · rcases anchor with rfl | rfl
        · exact leaf.1.symm
        · exact leaf.2.symm
    · intro v w
      simp only [full_adj, Incidence, across, anchors, leaves, Set.mem_insert_iff,
        Set.mem_singleton_iff, Set.mem_setOf_eq]
  refine ⟨le_antisymm above (maximal.2 eligible above), ?_⟩
  intro z
  by_cases zx : z.val = x
  · exact ⟨second, fun h => xy (zx.symm.trans h)⟩
  · exact ⟨first, zx⟩

/-- Every maximal cyclic biclique of a hexagon-free graph has two anchors
and the full common neighbourhood of those anchors. -/
theorem normalise {V : Type u} {G K : SimpleGraph V} (no6 : ¬ HasCycle G 6)
    (maximal : Maximal (CyclicBiclique G) K) :
    ∃ a b : V, a ≠ b ∧ K = full G a b ∧
      (∀ x : Leaf G a b, ∃ y : Leaf G a b, x.val ≠ y.val) := by
  classical
  obtain ⟨_, L, R, apart, leftNontrivial, rightNontrivial, shape⟩ := maximal.1
  obtain ⟨a, ha, b, hb, ab⟩ := leftNontrivial
  obtain ⟨x, hx, y, hy, xy⟩ := rightNontrivial
  by_cases pairLeft : ∀ c ∈ L, c = a ∨ c = b
  · obtain ⟨same, another⟩ :=
      from_two_anchors maximal shape ha hb ab ⟨x, hx, y, hy, xy⟩ pairLeft
    exact ⟨a, b, ab, same, another⟩
  have pairRight : ∀ z ∈ R, z = x ∨ z = y := by
    intro z hz
    by_contra neither
    obtain ⟨c, failed⟩ := Classical.not_forall.mp pairLeft
    obtain ⟨hc, third⟩ := Classical.not_imp.mp failed
    have different (u v : V) (hu : u ∈ L) (hv : v ∈ R) : u ≠ v := by
      intro eq
      exact Set.disjoint_left.1 apart hu (eq.symm ▸ hv)
    have cross {u v : V} (hu : u ∈ L) (hv : v ∈ R) : G.Adj u v :=
      maximal.1.1 ((shape u v).2 (.inl ⟨hu, hv⟩))
    have ac : a ≠ c := fun h => third (.inl h.symm)
    have bc : b ≠ c := fun h => third (.inr h.symm)
    have xz : x ≠ z := fun h => neither (.inl h.symm)
    have yz : y ≠ z := fun h => neither (.inr h.symm)
    apply no6
    exact (c6PathFact% Erdos556External.C6ShortCyclePaths.hex)
      (cross ha hx) (cross hb hx).symm (cross hb hy) (cross hc hy).symm
      (cross hc hz) (cross ha hz).symm
      (by simp [List.nodup_cons, different a x ha hx, ab, different a y ha hy, ac,
        different a z ha hz, (different b x hb hx).symm, xy, (different c x hc hx).symm,
        xz, different b y hb hy, bc, different b z hb hz, (different c y hc hy).symm,
        yz, different c z hc hz])
  have swapped (v w : V) : K.Adj v w ↔ across R L v w := by
    rw [shape v w]
    unfold across
    constructor <;> rintro (⟨h₁, h₂⟩ | ⟨h₁, h₂⟩)
    · exact .inr ⟨h₂, h₁⟩
    · exact .inl ⟨h₂, h₁⟩
    · exact .inr ⟨h₂, h₁⟩
    · exact .inl ⟨h₂, h₁⟩
  obtain ⟨same, another⟩ :=
    from_two_anchors maximal swapped hx hy xy ⟨a, ha, b, hb, ab⟩ pairRight
  exact ⟨x, y, xy, same, another⟩

/-- The local hypothesis of the safe-incidence proof follows from actual isolation. -/
theorem square_closed {V : Type u} [Finite V] {G : SimpleGraph V} {a b : V}
    (isolated : Isolated G (full G a b)) : SquareClosed G a b := by
  intro v w x y incidence vw wx xy yv vx wy
  obtain ⟨K, maximal, kvw, kwx, kxy, kyv⟩ := square_extension vw wx xy yv vx wy
  have same := isolated.2 K maximal (full_adj.2 incidence) kvw
  subst K
  exact ⟨full_adj.1 kwx, full_adj.1 kxy, full_adj.1 kyv⟩

/-- No triangle or quadrilateral of the assembled graph can traverse an edge of a block. -/
def AvoidsShortCyclesOn {V : Type u} (H B : SimpleGraph V) : Prop :=
  (∀ {v w x : V}, B.Adj v w → H.Adj v w → H.Adj w x → H.Adj x v → False) ∧
  (∀ {v w x y : V}, B.Adj v w → H.Adj v w → H.Adj w x → H.Adj x y → H.Adj y v →
    v ≠ x → w ≠ y → False)

/-- A normalized isolated maximal block contributes exactly half its edges
and remains safe when its contribution is combined with the other pieces. -/
theorem retain_isolated {V : Type u} [Finite V] {G : SimpleGraph V} {a b : V}
    (no6 : ¬ HasCycle G 6) (ab : a ≠ b) (isolated : Isolated G (full G a b))
    (another : ∀ x : Leaf G a b, ∃ y : Leaf G a b, x.val ≠ y.val) :
    ∃ J : SimpleGraph V, J ≤ full G a b ∧
      2 * Nat.card J.edgeSet = Nat.card (full G a b).edgeSet ∧
      ∀ H : SimpleGraph V, H ≤ G → H ⊓ full G a b ≤ J → AvoidsShortCyclesOn H (full G a b) := by
  have closed : SquareClosed G a b := square_closed isolated
  obtain ⟨f, chosenAnchor, separated⟩ := select_anchors no6 ab closed another
  obtain ⟨below, _, count, agrees⟩ := chosen_subgraph ab f (fun x => (chosenAnchor x).1)
  refine ⟨chosen f, below, count, fun H sub respect => ?_⟩
  have retained (x : Leaf G a b) (v : V) (anchor : v = a ∨ v = b)
      (edge : H.Adj v x.val) : f x = v :=
    agrees x v (respect ⟨edge, full_adj.2 (.inl ⟨anchor, x.property⟩)⟩)
  obtain ⟨triangle, quad⟩ :=
    excludes_short_cycles_at_incidence closed sub f (fun x => (chosenAnchor x).2) separated retained
  constructor
  · intro v w x block vw wx xv
    rcases full_adj.1 block with ⟨anchor, leaf⟩ | ⟨anchor, leaf⟩
    · exact triangle ⟨w, leaf⟩ anchor vw wx xv
    · exact triangle ⟨v, leaf⟩ anchor vw.symm xv.symm wx.symm
  · intro v w x y block vw wx xy yv vx wy
    rcases full_adj.1 block with ⟨anchor, leaf⟩ | ⟨anchor, leaf⟩
    · exact quad ⟨w, leaf⟩ anchor vw wx xy yv vx wy
    · exact quad ⟨v, leaf⟩ anchor vw.symm yv.symm xy.symm wx.symm wy vx

/-- The isolated part of the half-edge reduction, starting with a real maximal block. -/
theorem retain_half_of_isolated {V : Type u} [Finite V] {G B : SimpleGraph V}
    (no6 : ¬ HasCycle G 6) (isolated : Isolated G B) :
    ∃ J : SimpleGraph V, J ≤ B ∧ 2 * Nat.card J.edgeSet = Nat.card B.edgeSet ∧
      ∀ H : SimpleGraph V, H ≤ G → H ⊓ B ≤ J → AvoidsShortCyclesOn H B := by
  obtain ⟨a, b, ab, same, another⟩ := normalise no6 isolated.1
  subst B
  exact retain_isolated no6 ab isolated another

#check retain_half_of_isolated
#print axioms retain_half_of_isolated

end Erdos556External.C6MaximalBicliques
