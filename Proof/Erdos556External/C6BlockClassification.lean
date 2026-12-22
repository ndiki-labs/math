module
import all Erdos556External.C6BicliquePairSeed

/-! Christian Hissibini. Exhaust the orientations of the common edge
of two distinct members of the same maximal intersecting family. -/
namespace Erdos556External.C6BlockClassification

open C6BicliquePairSeed C6SquareBlocks C6MaximalBicliques C6IsolatedBlock C6IsolatedBlockEdges
open C6ShortCyclePaths SimpleGraph
open C6TriangleSeed (LocalResult)
set_option autoImplicit false
universe u

private theorem shared_third {V : Type u} [Fintype V] {G : SimpleGraph V}
    (no6 : ¬ HasCycle G 6) (family : Block G) (L R : Biclique G)
    (lMem : L ∈ family.val) (rMem : R ∈ family.val)
    {x y a : V} (l : Oriented L x y a) (r : Oriented R y x a) : LocalResult G family := by
  have xy : (graph family).Adj x y := l.in_block family lMem (.inl rfl) ⟨l.first,l.second⟩
  have ax : (graph family).Adj a x := r.in_block family rMem (.inr rfl) ⟨r.first,r.second⟩
  have ay : (graph family).Adj a y := l.in_block family lMem (.inr rfl) ⟨l.first,l.second⟩
  rcases C6SharedAnchorOpposite.leaf_overlap no6 l.first.ne l.anchors r.anchors with separate | overlap
  · obtain ⟨u,uy⟩ := l.another
    obtain ⟨v,vx⟩ := r.another
    have data : C6TriangleSeed.Seed G a x y := by
      refine ⟨r.second,l.second,l.first,?_,⟨u.val,u.property.2,u.property.1,uy⟩,
        ⟨v.val,v.property.2,v.property.1,vx⟩⟩
      apply Set.disjoint_left.2
      intro z left right
      exact separate ⟨z,left.2.1,left.1⟩ ⟨z,right.2.1,right.1⟩ left.2.2 right.2.2 rfl
    exact C6TriangleSeed.retain_pair no6 family data L R lMem rMem
      (l.shape.trans (full_comm G x a)) (r.shape.trans (full_comm G y a))
  obtain ⟨c,yc,shape⟩ := overlap
  let xEdge {z : V} (xz : G.Adj x z) (az : G.Adj a z) : (graph family).Adj x z :=
    l.in_block family lMem (.inl rfl) ⟨xz,az⟩
  let yEdge {z : V} (yz : G.Adj y z) (az : G.Adj a z) : (graph family).Adj y z :=
    r.in_block family rMem (.inl rfl) ⟨yz,az⟩
  let aEdge {z : V} (xz : G.Adj x z) (az : G.Adj a z) : (graph family).Adj a z :=
    l.in_block family lMem (.inr rfl) ⟨xz,az⟩
  have clique : C6CliqueSeed.Clique (graph family) x y a c.val :=
    ⟨xy,ax.symm,xEdge c.property.1 c.property.2,ay.symm,yEdge yc c.property.2,
      aEdge c.property.1 c.property.2⟩
  have xCore : x ∈ C6CliqueSeed.core x y a c.val := C6CliqueSeed.core_cases.2 (.inl rfl)
  have yCore : y ∈ C6CliqueSeed.core x y a c.val := C6CliqueSeed.core_cases.2 (.inr (.inl rfl))
  have aCore : a ∈ C6CliqueSeed.core x y a c.val := C6CliqueSeed.core_cases.2 (.inr (.inr (.inl rfl)))
  have cCore : c.val ∈ C6CliqueSeed.core x y a c.val := C6CliqueSeed.core_cases.2 (.inr (.inr (.inr rfl)))
  rcases shape with left | right | ⟨d,_,dc,yd,left,_⟩
  · apply from_four no6 family L lMem clique
    exact l.support_in xCore aCore (fun z => (left z).elim (fun eq => eq.symm ▸ yCore) (fun eq => eq.symm ▸ cCore))
  · apply from_four no6 family R rMem clique
    exact r.support_in yCore aCore (fun z => (right z).elim (fun eq => eq.symm ▸ xCore) (fun eq => eq.symm ▸ cCore))
  · apply from_five no6 family L lMem (p := c.val) (q := d.val) (a := x) (b := y) (c := a) dc.symm
      (xEdge c.property.1 c.property.2).symm (yEdge yc c.property.2).symm
      (aEdge c.property.1 c.property.2).symm (xEdge d.property.1 d.property.2).symm
      (yEdge yd d.property.2).symm (aEdge d.property.1 d.property.2).symm
      xy.ne ax.symm ay.symm
    let T : Set V := {z | z = c.val ∨ z = d.val ∨ z = x ∨ z = y ∨ z = a}
    have inside : L.val.support ⊆ T := l.support_in (.inr (.inr (.inl rfl)))
      (.inr (.inr (.inr (.inr rfl)))) (fun z => by
        rcases left z with atY | atC | atD
        · exact .inr (.inr (.inr (.inl atY)))
        · exact .inl atC
        · exact .inr (.inl atD))
    exact fun _ belongs => inside belongs

private theorem same_orientation {V : Type u} [Fintype V] {G : SimpleGraph V}
    (no6 : ¬ HasCycle G 6) (family : Block G) (L R : Biclique G)
    (lMem : L ∈ family.val) (rMem : R ∈ family.val) (different : L ≠ R)
    {x y a b : V} (l : Oriented L x y a) (r : Oriented R x y b) : LocalResult G family := by
  classical
  have ab : a ≠ b := by
    intro equal
    exact different (Subtype.ext (l.shape.trans (equal.symm ▸ r.shape.symm)))
  have ordered {L R : Biclique G} (lMem : L ∈ family.val) (rMem : R ∈ family.val)
      {a b : V} (l : Oriented L x y a) (r : Oriented R x y b) (ab : a ≠ b)
      (crossA : G.Adj x a ∧ G.Adj b a) : LocalResult G family := by
    by_cases crossB : G.Adj x b ∧ G.Adj a b
    · rcases C6SameAnchorBicliques.leaf_sides_of_two_crossings no6 l.first l.second r.second
        l.anchors r.anchors ab with smallL | smallR | ⟨z,zy,_,zR,left,_⟩
      · exact shared_third no6 family R L rMem lMem r
          (l.rotate crossB.1 crossB.2 r.second.ne' smallL)
      · exact shared_third no6 family L R lMem rMem l
          (r.rotate crossA.1 crossA.2 l.second.ne' smallR)
      · let A {u v : V} (root : u = x ∨ u = a) (leaves : G.Adj x v ∧ G.Adj a v) :=
          l.in_block family lMem root leaves
        let B {u v : V} (root : u = x ∨ u = b) (leaves : G.Adj x v ∧ G.Adj b v) :=
          r.in_block family rMem root leaves
        apply from_five no6 family L lMem (p := y) (q := z.val) (a := x) (b := a) (c := b) zy.symm
          (A (.inl rfl) ⟨l.first,l.second⟩).symm (A (.inr rfl) ⟨l.first,l.second⟩).symm
          (B (.inr rfl) ⟨r.first,r.second⟩).symm (A (.inl rfl) z.property).symm
          (A (.inr rfl) z.property).symm (B (.inr rfl) zR).symm l.anchors
          (A (.inl rfl) crossB) (A (.inr rfl) crossB)
        let T : Set V := {u | u = y ∨ u = z.val ∨ u = x ∨ u = a ∨ u = b}
        have inside : L.val.support ⊆ T := l.support_in (.inr (.inr (.inl rfl)))
          (.inr (.inr (.inr (.inl rfl)))) (fun t => by
            rcases left t with atY | atB | atZ
            · exact .inl atY
            · exact .inr (.inr (.inr (.inr atB)))
            · exact .inr (.inl atZ))
        exact fun _ belongs => inside belongs
    obtain ⟨q,qy⟩ := l.another
    have maximal : Maximal (CyclicBiclique G) (full G x a) := l.shape ▸ L.property
    have smaller := C6SameAnchorBicliques.leaf_side_of_one_crossing no6 l.first l.second r.second
      l.anchors r.anchors ab maximal crossA crossB q qy
    exact shared_third no6 family L R lMem rMem l
      (r.rotate crossA.1 crossA.2 l.second.ne' (fun t => (smaller t.val).1 t.property))
  obtain ⟨u,uy⟩ := l.another
  obtain ⟨v,vy⟩ := r.another
  have maximal : Maximal (CyclicBiclique G) (full G x a) := l.shape ▸ L.property
  rcases C6SameAnchorBicliques.crossing_anchor no6 l.first l.second r.second l.anchors r.anchors ab
      maximal u v uy vy with first | second
  · exact ordered lMem rMem l r ab first
  · exact ordered rMem lMem r l ab.symm second

private theorem square_or_large {V : Type u} {G : SimpleGraph V} {K : Biclique G}
    {x y a : V} (side : Oriented K x y a) :
    (∃ s, Oriented K y x s) ∨
      (∃ u v : Leaf G x a, u.val ≠ y ∧ v.val ≠ y ∧ u.val ≠ v.val) := by
  classical
  by_cases large : ∃ u v : Leaf G x a, u.val ≠ y ∧ v.val ≠ y ∧ u.val ≠ v.val
  · exact .inr large
  obtain ⟨s,sy⟩ := side.another
  have only (u : Leaf G x a) : u.val = y ∨ u.val = s.val := by
    by_cases atY : u.val = y
    · exact .inl atY
    · exact .inr (by by_contra atS; exact large ⟨u,s,atY,sy,atS⟩)
  exact .inl ⟨s.val,side.rotate s.property.1 s.property.2 sy.symm only⟩

private theorem opposite_orientation {V : Type u} [Fintype V] {G : SimpleGraph V}
    (no6 : ¬ HasCycle G 6) (family : Block G) (L R : Biclique G)
    (lMem : L ∈ family.val) (rMem : R ∈ family.val) (different : L ≠ R)
    {x y a b : V} (l : Oriented L x y a) (r : Oriented R y x b) : LocalResult G family := by
  classical
  by_cases same : a = b
  · subst b
    exact shared_third no6 family L R lMem rMem l r
  rcases square_or_large l with rotatedL | largeL
  · obtain ⟨s,rotated⟩ := rotatedL
    exact same_orientation no6 family L R lMem rMem different rotated r
  rcases square_or_large r with rotatedR | largeR
  · obtain ⟨s,rotated⟩ := rotatedR
    exact same_orientation no6 family L R lMem rMem different l rotated
  exact C6FiveVertexSeed.of_opposite_bicliques no6 family L R lMem rMem l.shape r.shape
    l.first l.second r.second l.anchors r.anchors same largeL largeR

/-- Any two distinct actual constituents recruit the local conclusion
for their whole maximal family. -/
theorem nonsingleton {V : Type u} [Fintype V] {G : SimpleGraph V} (no6 : ¬ HasCycle G 6)
    (family : Block G) (L R : Biclique G) (lMem : L ∈ family.val) (rMem : R ∈ family.val)
    (different : L ≠ R) : LocalResult G family := by
  obtain ⟨edge,hL,hR⟩ := family.property.1.2 lMem rMem different
  revert hL hR
  refine Sym2.ind (fun x y => ?_) edge
  intro hL hR
  rcases orient no6 L ((mem_edgeSet L.val).1 hL) with ⟨a,l⟩ | ⟨a,l⟩ <;>
    rcases orient no6 R ((mem_edgeSet R.val).1 hR) with ⟨b,r⟩ | ⟨b,r⟩
  · exact same_orientation no6 family L R lMem rMem different l r
  · exact opposite_orientation no6 family L R lMem rMem different l r
  · exact opposite_orientation no6 family R L rMem lMem different.symm r l
  · exact same_orientation no6 family L R lMem rMem different l r

#check nonsingleton
#print axioms nonsingleton

end Erdos556External.C6BlockClassification

