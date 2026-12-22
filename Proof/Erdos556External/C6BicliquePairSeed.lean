module
import all Erdos556External.C6CliqueBlockSeed
import all Erdos556External.C6SharedAnchorOpposite
import all Erdos556External.C6SameAnchorBicliques

/-! Christian Hissibini. Orient a normalized biclique at a specified
actual edge. The four- and five-vertex seeds below use that exact edge,
and keep an actual constituent as the starting point for propagation. -/
namespace Erdos556External.C6BicliquePairSeed

open C6SquareBlocks C6MaximalBicliques C6IsolatedBlock C6IsolatedBlockEdges
open C6ShortCyclePaths
open C6TriangleSeed (LocalResult)
open SimpleGraph
set_option autoImplicit false
universe u

structure Oriented {V : Type u} {G : SimpleGraph V} (K : Biclique G) (x y a : V) : Prop where
  shape : K.val = full G x a
  anchors : x ≠ a
  first : G.Adj x y
  second : G.Adj a y
  another : ∃ l : Leaf G x a, l.val ≠ y

theorem full_comm {V : Type u} (G : SimpleGraph V) (a b : V) : full G a b = full G b a := by
  ext x y
  simp only [full_adj,Incidence]
  tauto

theorem orient {V : Type u} {G : SimpleGraph V} (no6 : ¬ HasCycle G 6)
    (K : Biclique G) {x y : V} (edge : K.val.Adj x y) :
    (∃ a, Oriented K x y a) ∨ (∃ a, Oriented K y x a) := by
  obtain ⟨a,b,ab,shape,another⟩ := normalise no6 K.property
  have pick {u v : V} (uA : u = a ∨ u = b) (vLeaf : G.Adj a v ∧ G.Adj b v) :
      ∃ c, Oriented K u v c := by
    obtain ⟨l,ne⟩ := another ⟨v,vLeaf⟩
    rcases uA with here|here
    · rw [here]
      exact ⟨b,shape,ab,vLeaf.1,vLeaf.2,⟨l,ne.symm⟩⟩
    · rw [here]
      exact ⟨a,shape.trans (full_comm G a b),ab.symm,vLeaf.2,vLeaf.1,
        ⟨⟨l.val,l.property.2,l.property.1⟩,ne.symm⟩⟩
  rcases full_adj.1 (shape ▸ edge) with ⟨xAnchor,yLeaf⟩ | ⟨yAnchor,xLeaf⟩
  · exact .inl (pick xAnchor yLeaf)
  · exact .inr (pick yAnchor xLeaf)

theorem Oriented.in_block {V : Type u} {G : SimpleGraph V} {K : Biclique G}
    {x y a : V} (oriented : Oriented K x y a) (family : Block G) (member : K ∈ family.val)
    {u v : V} (roots : u = x ∨ u = a) (leaves : G.Adj x v ∧ G.Adj a v) :
    (graph family).Adj u v :=
  iSup_adj.2 ⟨⟨K,member⟩,oriented.shape.symm ▸ (full_adj.2 (.inl ⟨roots,leaves⟩))⟩

theorem Oriented.support_in {V : Type u} {G : SimpleGraph V} {K : Biclique G}
    {x y a : V} (oriented : Oriented K x y a) {T : Set V} (hx : x ∈ T) (ha : a ∈ T)
    (leaves : ∀ v : Leaf G x a, v.val ∈ T) : K.val.support ⊆ T := by
  intro v hv
  obtain ⟨w,e⟩ := (mem_support K.val).1 hv
  rcases full_adj.1 (oriented.shape ▸ e) with ⟨root,_⟩ | ⟨_,leaf⟩
  · exact root.elim (fun eq => eq.symm ▸ hx) (fun eq => eq.symm ▸ ha)
  · exact leaves ⟨v,leaf⟩

theorem Oriented.rotate {V : Type u} {G : SimpleGraph V} {K : Biclique G} {x y a s : V}
    (oriented : Oriented K x y a) (xs : G.Adj x s) (as' : G.Adj a s) (ys : y ≠ s)
    (only : ∀ t : Leaf G x a, t.val = y ∨ t.val = s) : Oriented K y x s := by
  have maximal : Maximal (CyclicBiclique G) (full G x a) := oriented.shape ▸ K.property
  exact ⟨oriented.shape.trans (C6SameAnchorBicliques.rotate_square maximal
    oriented.first oriented.second xs as' oriented.anchors ys only),
    ys,oriented.first.symm,xs.symm,⟨⟨a,oriented.second.symm,as'.symm⟩,oriented.anchors.symm⟩⟩

private def labels4 {V : Type u} (a b c d : V) (distinct : [a,b,c,d].Nodup) : Fin 4 ↪ V where
  toFun i := [a,b,c,d][i.val]'(i.isLt)
  inj' := by
    intro i j equal
    exact Fin.ext (distinct.eq_of_getElem_eq i.isLt j.isLt equal)

private def labels5 {V : Type u} (a b c d e : V) (distinct : [a,b,c,d,e].Nodup) : Fin 5 ↪ V where
  toFun i := [a,b,c,d,e][i.val]'(i.isLt)
  inj' := by
    intro i j equal
    exact Fin.ext (distinct.eq_of_getElem_eq i.isLt j.isLt equal)

theorem from_four {V : Type u} [Fintype V] {G : SimpleGraph V} (no6 : ¬ HasCycle G 6) (family : Block G)
    (seed : Biclique G) (member : seed ∈ family.val) {a b c d : V}
    (h : C6CliqueSeed.Clique (graph family) a b c d)
    (support : seed.val.support ⊆ C6CliqueSeed.core a b c d) : LocalResult G family := by
  let f := labels4 a b c d (by simp [List.nodup_cons,h.ab.ne,h.ac.ne,h.ad.ne,h.bc.ne,h.bd.ne,h.cd.ne])
  have inside : seed.val.support ⊆ Set.range f := by
    intro x hx
    rcases C6CliqueSeed.core_cases.1 (support hx) with rfl | rfl | rfl | rfl
    · exact ⟨0,rfl⟩
    · exact ⟨1,rfl⟩
    · exact ⟨2,rfl⟩
    · exact ⟨3,rfl⟩
  apply C6CliqueBlockSeed.retain no6 family seed member f inside
  intro i j ne
  fin_cases i <;> fin_cases j <;> first
    | exact h.ab
    | exact h.ac
    | exact h.ad
    | exact h.bc
    | exact h.bd
    | exact h.cd
    | exact h.ab.symm
    | exact h.ac.symm
    | exact h.ad.symm
    | exact h.bc.symm
    | exact h.bd.symm
    | exact h.cd.symm
    | exact (ne rfl).elim

/-- Two vertices joined to each of three core vertices, with two edges
on the core, contain the fixed template with its two disjoint missing pairs. -/
theorem from_five {V : Type u} [Fintype V] {G : SimpleGraph V} (no6 : ¬ HasCycle G 6) (family : Block G)
    (seed : Biclique G) (member : seed ∈ family.val) {p q a b c : V}
    (pq : p ≠ q) (pa : (graph family).Adj p a) (pb : (graph family).Adj p b)
    (pc : (graph family).Adj p c) (qa : (graph family).Adj q a)
    (qb : (graph family).Adj q b) (qc : (graph family).Adj q c)
    (ab : a ≠ b) (ac : (graph family).Adj a c) (bc : (graph family).Adj b c)
    (support : ∀ v ∈ seed.val.support, v = p ∨ v = q ∨ v = a ∨ v = b ∨ v = c) :
    LocalResult G family := by
  let f := labels5 p q a b c (by simp [List.nodup_cons,pq,pa.ne,pb.ne,pc.ne,qa.ne,qb.ne,qc.ne,ab,ac.ne,bc.ne])
  have inside : seed.val.support ⊆ Set.range f := by
    intro v hv
    rcases support v hv with rfl | rfl | rfl | rfl | rfl
    · exact ⟨0,rfl⟩
    · exact ⟨1,rfl⟩
    · exact ⟨2,rfl⟩
    · exact ⟨3,rfl⟩
    · exact ⟨4,rfl⟩
  apply C6FiveVertexSeed.block_of_seed no6 family seed member f inside
  intro i j edge
  fin_cases i <;> fin_cases j <;> first
    | exact pa
    | exact pb
    | exact pc
    | exact qa
    | exact qb
    | exact qc
    | exact ac
    | exact bc
    | exact pa.symm
    | exact pb.symm
    | exact pc.symm
    | exact qa.symm
    | exact qb.symm
    | exact qc.symm
    | exact ac.symm
    | exact bc.symm
    | exact (by decide : ¬ C6FiveVertexTemplate.adj _ _) edge |>.elim

#check orient
#check from_four
#check from_five
#print axioms orient
#print axioms from_four
#print axioms from_five

end Erdos556External.C6BicliquePairSeed

