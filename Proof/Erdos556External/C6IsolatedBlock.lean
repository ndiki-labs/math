module
import all Erdos556External.C6AttachmentCap

/-! Christian Hissibini. Local edge choices for the isolated block in the
half-subgraph reduction. A retained incidence must avoid external triangles.
The isolation premise on outside common neighbours follows from the fact that
every quadrilateral sharing a block edge lies entirely in that block. -/
namespace Erdos556External.C6IsolatedBlock

open C6ShortCyclePaths Erdos556.OddWindows
set_option autoImplicit false
universe u

/-- The full common neighbourhood of the two anchors. -/
abbrev Leaf {V : Type u} (G : SimpleGraph V) (a b : V) :=
  {x : V // G.Adj a x ∧ G.Adj b x}

/-- A vertex outside the two anchors and their full common neighbourhood. -/
def Outside {V : Type u} (G : SimpleGraph V) (a b z : V) : Prop :=
  z ≠ a ∧ z ≠ b ∧ ¬ (G.Adj a z ∧ G.Adj b z)

/-- The chosen incidence has no triangle through a vertex outside the block. -/
def Safe {V : Type u} (G : SimpleGraph V) (a b anchor leaf : V) : Prop :=
  ¬ ∃ z, Outside G a b z ∧ G.Adj anchor z ∧ G.Adj z leaf

/-- Either orientation of an edge of the complete bipartite block. -/
def Incidence {V : Type u} (G : SimpleGraph V) (a b v w : V) : Prop :=
  ((v = a ∨ v = b) ∧ G.Adj a w ∧ G.Adj b w) ∨
    ((w = a ∨ w = b) ∧ G.Adj a v ∧ G.Adj b v)

/-- The square of an isolated maximal block cannot leave the block across an incidence. -/
def SquareClosed {V : Type u} (G : SimpleGraph V) (a b : V) : Prop :=
  ∀ {v w x y : V}, Incidence G a b v w →
    G.Adj v w → G.Adj w x → G.Adj x y → G.Adj y v → v ≠ x → w ≠ y →
    Incidence G a b w x ∧ Incidence G a b x y ∧ Incidence G a b y v

private theorem outside_ne_leaf {V : Type u} {G : SimpleGraph V} {a b z : V}
    (hz : Outside G a b z) (x : Leaf G a b) : z ≠ x.val := by
  intro eq
  exact hz.2.2 (eq.symm ▸ x.property)

private theorem no_double_contact {V : Type u} {G : SimpleGraph V} {a b : V}
    (closed : SquareClosed G a b) (x y : Leaf G a b) (xy : x.val ≠ y.val)
    (z : V) (hz : Outside G a b z) : ¬ (G.Adj z x.val ∧ G.Adj z y.val) := by
  intro contacts
  obtain ⟨incidence, _, _⟩ := closed (.inl ⟨.inl rfl, x.property⟩) x.property.1
    contacts.1.symm contacts.2 y.property.1.symm hz.1.symm xy
  rcases incidence with ⟨left, _⟩ | ⟨right, _⟩
  · exact left.elim x.property.1.ne' x.property.2.ne'
  · exact right.elim hz.1 hz.2.1

private theorem no_adjacent_chords {V : Type u} {G : SimpleGraph V} {a b : V}
    (closed : SquareClosed G a b) (x y z : Leaf G a b)
    (xy : G.Adj x.val y.val) (yz : G.Adj y.val z.val) (xz : x.val ≠ z.val) : False := by
  have leaves := (closed (.inl ⟨.inl rfl, x.property⟩)
    x.property.1 xy yz z.property.1.symm y.property.1.ne xz).1
  rcases leaves with ⟨left, _⟩ | ⟨right, _⟩
  · exact left.elim x.property.1.ne' x.property.2.ne'
  · exact right.elim y.property.1.ne' y.property.2.ne'

/-- Chords on the leaf side of an isolated block have at most one unordered edge. -/
theorem unique_chord {V : Type u} {G : SimpleGraph V} {a b : V} (no6 : ¬ HasCycle G 6)
    (ab : a ≠ b) (closed : SquareClosed G a b) (x y z w : Leaf G a b)
    (xy : G.Adj x.val y.val) (zw : G.Adj z.val w.val) :
    (x = z ∧ y = w) ∨ (x = w ∧ y = z) := by
  classical
  by_cases xz : x = z
  · subst z
    by_cases yw : y = w
    · exact .inl ⟨rfl, yw⟩
    exact False.elim (no_adjacent_chords closed y x w xy.symm zw (fun h => yw (Subtype.ext h)))
  by_cases xw : x = w
  · subst w
    by_cases yz : y = z
    · exact .inr ⟨rfl, yz⟩
    exact False.elim (no_adjacent_chords closed y x z xy.symm zw.symm (fun h => yz (Subtype.ext h)))
  by_cases yz : y = z
  · subst z
    exact False.elim (no_adjacent_chords closed x y w xy zw (fun h => xw (Subtype.ext h)))
  by_cases yw : y = w
  · subst w
    exact False.elim (no_adjacent_chords closed x y z xy zw.symm (fun h => xz (Subtype.ext h)))
  have unequal (v w : Leaf G a b) (ne : v ≠ w) : v.val ≠ w.val :=
    fun h => ne (Subtype.ext h)
  exfalso
  exact no6 ((c6PathFact% Erdos556External.C6ShortCyclePaths.hex)
    x.property.1 xy y.property.2.symm z.property.2 zw w.property.1.symm
    (by simp [List.nodup_cons, x.property.1.ne, y.property.1.ne, ab, z.property.1.ne,
      w.property.1.ne, xy.ne, x.property.2.ne', unequal x z xz, unequal x w xw,
      y.property.2.ne', unequal y z yz, unequal y w yw, z.property.2.ne, w.property.2.ne, zw.ne]))

/-- A leaf with a second leaf in the same block has at least one safe anchor. -/
theorem leaf_safe_side {V : Type u} {G : SimpleGraph V} {a b : V}
    (no6 : ¬ HasCycle G 6) (ab : a ≠ b) (x y : Leaf G a b) (xy : x.val ≠ y.val) :
    Safe G a b a x.val ∨ Safe G a b b x.val := by
  classical
  by_contra neither
  have badA : ¬ Safe G a b a x.val := fun good => neither (.inl good)
  have badB : ¬ Safe G a b b x.val := fun good => neither (.inr good)
  obtain ⟨p, hp, ap, px⟩ := Classical.not_not.mp badA
  obtain ⟨q, hq, bq, qx⟩ := Classical.not_not.mp badB
  have pq : p ≠ q := by
    intro equal
    exact hp.2.2 ⟨ap, equal.symm ▸ bq⟩
  let path : Path G.Adj 6 := Erdos556.IndexedPaths.ofList [a,p,x.val,q,b,y.val]
    ⟨by simp [List.nodup_cons, ap.ne, x.property.1.ne, hq.1.symm, ab, y.property.1.ne,
      px.ne, pq, hp.2.1, outside_ne_leaf hp y, qx.ne', x.property.2.ne', xy,
      hq.2.1, outside_ne_leaf hq y, y.property.2.ne],
      .cons ap (.cons px (.cons qx.symm (.cons bq.symm (.cons y.property.2 (.single _)))))⟩ rfl
  exact no6 ((c6PathFact% Erdos556External.C6ShortCyclePaths.close) path (by decide) y.property.1.symm)

private theorem left_safe_on_one_leaf {V : Type u} {G : SimpleGraph V} {a b : V}
    (no6 : ¬ HasCycle G 6)
    (isolated : ∀ (x y : Leaf G a b), x.val ≠ y.val →
      ∀ z, Outside G a b z → ¬ (G.Adj z x.val ∧ G.Adj z y.val))
    (ab : a ≠ b) (x y : Leaf G a b) (xy : x.val ≠ y.val) :
    Safe G a b a x.val ∨ Safe G a b a y.val := by
  classical
  by_contra neither
  have badX : ¬ Safe G a b a x.val := fun good => neither (.inl good)
  have badY : ¬ Safe G a b a y.val := fun good => neither (.inr good)
  obtain ⟨p, hp, ap, px⟩ := Classical.not_not.mp badX
  obtain ⟨q, hq, aq, qy⟩ := Classical.not_not.mp badY
  have pq : p ≠ q := by
    intro equal
    exact isolated x y xy p hp ⟨px, equal.symm ▸ qy⟩
  let path : Path G.Adj 6 := Erdos556.IndexedPaths.ofList [a,p,x.val,b,y.val,q]
    ⟨by simp [List.nodup_cons, ap.ne, x.property.1.ne, ab, y.property.1.ne, aq.ne,
      px.ne, hp.2.1, outside_ne_leaf hp y, pq, x.property.2.ne', xy,
      (outside_ne_leaf hq x).symm, y.property.2.ne, hq.2.1.symm, qy.ne'],
      .cons ap (.cons px (.cons x.property.2.symm (.cons y.property.2 (.cons qy.symm (.single _)))))⟩ rfl
  exact no6 ((c6PathFact% Erdos556External.C6ShortCyclePaths.close) path (by decide) aq.symm)

/-- Two distinct leaves can be assigned separate anchors with no external triangle. -/
theorem separated_anchors {V : Type u} {G : SimpleGraph V} {a b : V}
    (no6 : ¬ HasCycle G 6) (closed : SquareClosed G a b)
    (ab : a ≠ b) (x y : Leaf G a b) (xy : x.val ≠ y.val) :
    (Safe G a b a x.val ∧ Safe G a b b y.val) ∨
    (Safe G a b b x.val ∧ Safe G a b a y.val) := by
  have isolated := no_double_contact closed
  have left := left_safe_on_one_leaf no6 isolated ab x y xy
  let swap (z : Leaf G a b) : Leaf G b a := ⟨z.val, z.property.2, z.property.1⟩
  have swapOutside (z : V) : Outside G b a z ↔ Outside G a b z := by
    unfold Outside
    constructor <;> rintro ⟨h₁, h₂, h₃⟩ <;>
      exact ⟨h₂, h₁, fun h => h₃ ⟨h.2, h.1⟩⟩
  have originalSafe (z : V) : Safe G b a b z → Safe G a b b z := by
    rintro safe ⟨p, hp, bp, pz⟩
    exact safe ⟨p, (swapOutside p).2 hp, bp, pz⟩
  have swappedIsolation (v w : Leaf G b a) (different : v.val ≠ w.val)
      (z : V) (outside : Outside G b a z) : ¬ (G.Adj z v.val ∧ G.Adj z w.val) :=
    isolated ⟨v.val, v.property.2, v.property.1⟩ ⟨w.val, w.property.2, w.property.1⟩
      different z ((swapOutside z).1 outside)
  have right := (left_safe_on_one_leaf no6 swappedIsolation ab.symm (swap x) (swap y) xy).imp
    (originalSafe x.val) (originalSafe y.val)
  have xSafe := leaf_safe_side no6 ab x y xy
  have ySafe := leaf_safe_side no6 ab y x xy.symm
  rcases left with xa | ya <;> rcases right with xb | yb
  · exact ySafe.elim (fun ya => .inr ⟨xb, ya⟩) (fun yb => .inl ⟨xa, yb⟩)
  · exact .inl ⟨xa, yb⟩
  · exact .inr ⟨xb, ya⟩
  · exact xSafe.elim (fun xa => .inl ⟨xa, yb⟩) (fun xb => .inr ⟨xb, ya⟩)

/-- Keep one safe incidence per leaf, separating the endpoints of every leaf-side chord. -/
theorem select_anchors {V : Type u} {G : SimpleGraph V} {a b : V}
    (no6 : ¬ HasCycle G 6) (ab : a ≠ b) (closed : SquareClosed G a b)
    (another : ∀ x : Leaf G a b, ∃ y : Leaf G a b, x.val ≠ y.val) :
    ∃ f : Leaf G a b → V,
      (∀ x, (f x = a ∨ f x = b) ∧ Safe G a b (f x) x.val) ∧
      (∀ x y, G.Adj x.val y.val → f x ≠ f y) := by
  classical
  let good (x : Leaf G a b) (v : V) := (v = a ∨ v = b) ∧ Safe G a b v x.val
  let fallback (x : Leaf G a b) := if Safe G a b a x.val then a else b
  have fallbackGood (x : Leaf G a b) : good x (fallback x) := by
    obtain ⟨y, different⟩ := another x
    by_cases left : Safe G a b a x.val
    · simpa only [fallback, if_pos left] using
        (show good x a from ⟨.inl rfl, left⟩)
    · simpa only [fallback, if_neg left] using
        (show good x b from ⟨.inr rfl, (leaf_safe_side no6 ab x y different).resolve_left left⟩)
  by_cases chord : ∃ x y : Leaf G a b, G.Adj x.val y.val
  · obtain ⟨x, y, xy⟩ := chord
    have different : x ≠ y := fun h => xy.ne (congrArg Subtype.val h)
    have extend {u v : V} (hu : good x u) (hv : good y v) (differentAnchors : u ≠ v) :
        ∃ f : Leaf G a b → V, (∀ z, good z (f z)) ∧
          (∀ z w, G.Adj z.val w.val → f z ≠ f w) := by
      let f (z : Leaf G a b) := if z = x then u else if z = y then v else fallback z
      have fx : f x = u := by simp [f]
      have fy : f y = v := by simp [f, different.symm]
      refine ⟨f, ?_, ?_⟩
      · intro z
        by_cases zx : z = x
        · subst z
          simpa only [fx] using hu
        by_cases zy : z = y
        · subst z
          simpa only [fy] using hv
        simpa only [f, if_neg zx, if_neg zy] using fallbackGood z
      · intro z w zw
        rcases unique_chord no6 ab closed x y z w xy zw with ⟨zx, wy⟩ | ⟨wx, zy⟩
        · subst z
          subst w
          simpa only [fx, fy] using differentAnchors
        · subst z
          subst w
          simpa only [fx, fy] using differentAnchors.symm
    rcases separated_anchors no6 closed ab x y xy.ne with ⟨xa, yb⟩ | ⟨xb, ya⟩
    · exact extend ⟨.inl rfl, xa⟩ ⟨.inr rfl, yb⟩ ab
    · exact extend ⟨.inr rfl, xb⟩ ⟨.inl rfl, ya⟩ ab.symm
  · exact ⟨fallback, fallbackGood, fun x y xy => False.elim (chord ⟨x, y, xy⟩)⟩

/-- No triangle or quadrilateral in a proposed global subgraph can use a
retained incidence of this isolated block. -/
theorem excludes_short_cycles_at_incidence {V : Type u} {G H : SimpleGraph V} {a b : V}
    (closed : SquareClosed G a b) (sub : H ≤ G) (f : Leaf G a b → V)
    (safe : ∀ x, Safe G a b (f x) x.val)
    (separated : ∀ x y, G.Adj x.val y.val → f x ≠ f y)
    (retained : ∀ (x : Leaf G a b) (v : V), (v = a ∨ v = b) → H.Adj v x.val → f x = v) :
    (∀ (x : Leaf G a b) {v w : V}, (v = a ∨ v = b) →
      H.Adj v x.val → H.Adj x.val w → H.Adj w v → False) ∧
    (∀ (x : Leaf G a b) {v w z : V}, (v = a ∨ v = b) →
      H.Adj v x.val → H.Adj x.val w → H.Adj w z → H.Adj z v → v ≠ w → x.val ≠ z → False) := by
  refine ⟨?_, ?_⟩
  · intro x v w anchor vx xw wv
    have selected := retained x v anchor vx
    by_cases base : w = a ∨ w = b
    · exact wv.ne (selected.symm.trans (retained x w base xw.symm)).symm
    by_cases leaf : G.Adj a w ∧ G.Adj b w
    · let y : Leaf G a b := ⟨w, leaf⟩
      exact separated x y (sub xw) (selected.trans (retained y v anchor wv.symm).symm)
    have outside : Outside G a b w := ⟨fun h => base (.inl h), fun h => base (.inr h), leaf⟩
    exact safe x ⟨w, outside, selected.symm ▸ sub wv.symm, sub xw.symm⟩
  · intro x v w z anchor vx xw wz zv vw xz
    have incidence : Incidence G a b x.val w :=
      (closed (.inl ⟨anchor, x.property⟩) (sub vx) (sub xw) (sub wz) (sub zv) vw xz).1
    have base : w = a ∨ w = b := by
      rcases incidence with ⟨left, _⟩ | ⟨right, _⟩
      · exact False.elim (left.elim x.property.1.ne' x.property.2.ne')
      · exact right
    exact vw ((retained x v anchor vx).symm.trans (retained x w base xw.symm))

#check select_anchors
#print axioms select_anchors
#check excludes_short_cycles_at_incidence
#print axioms excludes_short_cycles_at_incidence

end Erdos556External.C6IsolatedBlock
