module
import all Erdos556External.C6CliqueRecruitment

/-! Christian Hissibini. The local cut and adjacent-endpoint geometry
of a block seeded by an actual K4. The ambient support determines whether
the fan is empty, has all its expected edges, or extends to the dense core. -/
namespace Erdos556External.C6CliqueBlockSeed

open C6CliqueSeed C6SquareBlocks C6ShortCyclePaths C6MaximalBicliques C6IsolatedBlockEdges SimpleGraph
open C6TriangleSeed (LocalResult)
set_option autoImplicit false
universe u

private theorem shape_result {V : Type u} [Fintype V] {G : SimpleGraph V}
    (no6 : ¬ HasCycle G 6) (family : Block G) {a b c d : V}
    (h : Clique G a b c d) (same : graph family = raw G a b c d) : LocalResult G family := by
  have matched {B : SimpleGraph V} (equal : graph family = B) (H : C6FanEdgePaths.Fans B)
      (hb : b ∈ H.core) (hc : c ∈ H.core) (hd : d ∈ H.core)
      (ab : H.hub ≠ b) (ac : H.hub ≠ c) (ad : H.hub ≠ d)
      (only : ∀ v ∈ H.core, v = H.hub ∨ v = b ∨ v = c ∨ v = d)
      (attach : ∀ l, H.other l = b) : LocalResult G family := by
    subst B
    exact C6CliqueFanBlock.retain family H no6 hb hc hd ab ac ad h.bc.ne h.bd.ne h.cd.ne only attach
  exact matched same (view h) (core_cases.2 (.inr (.inl rfl)))
    (core_cases.2 (.inr (.inr (.inl rfl)))) (core_cases.2 (.inr (.inr (.inr rfl))))
    h.ab.ne h.ac.ne h.ad.ne (fun _ place => core_cases.1 place) (fun _ => rfl)

private theorem ambient_core {V : Type u} {G : SimpleGraph V} (family : Block G) {a b c d : V}
    (h : Clique (graph family) a b c d) : Clique G a b c d := by
  have sub := (graph_le_allSquares family).trans (allSquares_le G)
  exact ⟨sub h.ab,sub h.ac,sub h.ad,sub h.bc,sub h.bd,sub h.cd⟩

private def labels {V : Type u} (x y z w t : V) (nodup : [x,y,z,w,t].Nodup) : Fin 5 ↪ V where
  toFun i := [x,y,z,w,t][i.val]'(i.isLt)
  inj' := by
    intro i j equal
    exact Fin.ext (nodup.eq_of_getElem_eq i.isLt j.isLt equal)

private theorem dense_after_extra_edge {V : Type u} [Fintype V] {G : SimpleGraph V}
    (no6 : ¬ HasCycle G 6) (family : Block G) (seed : Biclique G) (mem : seed ∈ family.val)
    {a b c d x : V} (h : Clique (graph family) a b c d)
    (within : seed.val.support ⊆ core a b c d) (included : raw G a b c d ≤ graph family)
    (leaf : x ∈ leafSet G a b c d) (edge : (graph family).Adj x c) : LocalResult G family := by
  let f := labels x d a b c (by
    simp [List.nodup_cons, C6CliqueRecruitment.avoids_core leaf
        (core_cases.2 (.inr (.inr (.inr rfl)))),leaf.1.ne',leaf.2.1.ne',edge.ne,
      h.ad.ne',h.bd.ne',h.cd.ne',h.ab.ne,h.ac.ne,h.bc.ne])
  have seedIn : seed.val.support ⊆ Set.range f := by
    intro y hy
    rcases core_cases.1 (within hy) with rfl | rfl | rfl | rfl
    · exact ⟨2,rfl⟩
    · exact ⟨3,rfl⟩
    · exact ⟨4,rfl⟩
    · exact ⟨1,rfl⟩
  have xa : (graph family).Adj x a := included (.inr (full_adj.2 (.inr ⟨.inl rfl,leaf.1,leaf.2.1⟩)))
  have xb : (graph family).Adj x b := included (.inr (full_adj.2 (.inr ⟨.inr rfl,leaf.1,leaf.2.1⟩)))
  apply C6FiveVertexSeed.block_of_seed no6 family seed mem f seedIn
  intro i j hj
  fin_cases i <;> fin_cases j <;> first
    | exact xa
    | exact xb
    | exact edge
    | exact h.ad
    | exact h.bd
    | exact h.cd
    | exact h.ac
    | exact h.bc
    | exact xa.symm
    | exact xb.symm
    | exact edge.symm
    | exact h.ad.symm
    | exact h.bd.symm
    | exact h.cd.symm
    | exact h.ac.symm
    | exact h.bc.symm
    | exact (by decide : ¬ C6FiveVertexTemplate.adj _ _) hj |>.elim

private theorem swap_core {V : Type u} {a b c d x : V} :
    x ∈ core a b c d ↔ x ∈ core a b d c := by
  simp only [core_cases]; tauto

private theorem swap_raw {V : Type u} {G : SimpleGraph V} {a b c d : V} :
    raw G a b c d = raw G a b d c := by
  ext x y
  change (x ∈ core a b c d ∧ y ∈ core a b c d ∧ x ≠ y) ∨ (full G a b).Adj x y ↔
    (x ∈ core a b d c ∧ y ∈ core a b d c ∧ x ≠ y) ∨ (full G a b).Adj x y
  rw [swap_core (x := x),swap_core (x := y)]

private theorem from_oriented_core {V : Type u} [Fintype V] {G : SimpleGraph V}
    (no6 : ¬ HasCycle G 6) (family : Block G) (seed : Biclique G) (mem : seed ∈ family.val)
    {a b c d : V} (h : Clique (graph family) a b c d) (within : seed.val.support ⊆ core a b c d)
    (emptyCase : (leafSet G a b c d = ∅) → ∀ {x y z : V},
      x ∈ core a b c d → y ∈ core a b c d → x ≠ y →
      G.Adj x z → G.Adj y z → z ∈ core a b c d) : LocalResult G family := by
  classical
  have g := ambient_core family h
  have allSupported := contains_block no6 family seed mem g within emptyCase
  have included : raw G a b c d ≤ graph family :=
    sup_le (fun _ _ edge => core_adj h edge.1 edge.2.1 edge.2.2)
      (C6CliqueRecruitment.recruit no6 family g allSupported)
  by_cases contained : graph family ≤ raw G a b c d
  · exact shape_result no6 family g (le_antisymm contained included)
  obtain ⟨u,v,edge,extra⟩ : ∃ u v : V, (graph family).Adj u v ∧ ¬ (raw G a b c d).Adj u v := by
    by_contra impossible
    apply contained
    intro u v edge
    by_contra missing
    exact impossible ⟨u,v,edge,missing⟩
  have transfer := (graph_le_allSquares family).trans (allSquares_le G)
  have reduce {x y : V} (leaf : x ∈ leafSet G a b c d) (coreY : y ∈ core a b c d)
      (adjacent : (graph family).Adj x y) (newEdge : ¬ (raw G a b c d).Adj x y) :
      LocalResult G family := by
    rcases core_cases.1 coreY with rfl | rfl | rfl | rfl
    · exact (newEdge (.inr (full_adj.2 (.inr ⟨.inl rfl,leaf.1,leaf.2.1⟩)))).elim
    · exact (newEdge (.inr (full_adj.2 (.inr ⟨.inr rfl,leaf.1,leaf.2.1⟩)))).elim
    · exact dense_after_extra_edge no6 family seed mem h within included leaf adjacent
    · exact dense_after_extra_edge no6 family seed mem
        (C6CliqueRecruitment.swap_tail h) (by intro w hw; exact swap_core.1 (within hw))
        (swap_raw ▸ included) (C6CliqueRecruitment.swap_leaf leaf) adjacent
  rcases C6TriangleFanBlock.support_cases (view g) (allSupported edge.mem_support_left) with uCore | uLeaf <;>
    rcases C6TriangleFanBlock.support_cases (view g) (allSupported edge.symm.mem_support_left) with vCore | vLeaf
  · exact (extra (.inl ⟨uCore,vCore,edge.ne⟩)).elim
  · exact reduce vLeaf uCore edge.symm (fun h => extra h.symm)
  · exact reduce uLeaf vCore edge extra
  · exact (C6CliqueRecruitment.leaf_chord no6 g uLeaf vLeaf (transfer edge)).elim

private theorem range_eq_core {V : Type u} (f : Fin 4 ↪ V) {i j k l : Fin 4}
    (complete : ∀ t : Fin 4, t = i ∨ t = j ∨ t = k ∨ t = l) :
    Set.range f = core (f i) (f j) (f k) (f l) := by
  ext y
  rw [core_cases]
  constructor
  · rintro ⟨t,rfl⟩
    rcases complete t with rfl | rfl | rfl | rfl <;> simp
  · rintro (rfl | rfl | rfl | rfl)
    · exact ⟨i,rfl⟩
    · exact ⟨j,rfl⟩
    · exact ⟨k,rfl⟩
    · exact ⟨l,rfl⟩

/-- A clique in the actual block, containing one constituent on its four
vertices, supplies the full local conclusion. -/
theorem retain {V : Type u} [Fintype V] {G : SimpleGraph V} (no6 : ¬ HasCycle G 6) (family : Block G)
    (seed : Biclique G) (mem : seed ∈ family.val) (f : Fin 4 ↪ V)
    (within : seed.val.support ⊆ Set.range f)
    (allEdges : ∀ i j : Fin 4, i ≠ j → (graph family).Adj (f i) (f j)) : LocalResult G family := by
  classical
  have extend : ∀ i j : Fin 4, i ≠ j → ∃ k l : Fin 4,
      i ≠ k ∧ i ≠ l ∧ j ≠ k ∧ j ≠ l ∧ k ≠ l ∧
      ∀ t : Fin 4, t = i ∨ t = j ∨ t = k ∨ t = l := by decide
  by_cases outside : ∃ i j : Fin 4, i ≠ j ∧ ∃ z, G.Adj (f i) z ∧ G.Adj (f j) z ∧ z ∉ Set.range f
  · obtain ⟨i,j,ne,z,iz,jz,away⟩ := outside
    obtain ⟨k,l,ik,il,jk,jl,kl,complete⟩ := extend i j ne
    have range := range_eq_core f complete
    apply from_oriented_core no6 family seed mem
      ⟨allEdges _ _ ne,allEdges _ _ ik,allEdges _ _ il,allEdges _ _ jk,allEdges _ _ jl,allEdges _ _ kl⟩
      (range ▸ within)
    intro empty
    have leaf : z ∈ leafSet G (f i) (f j) (f k) (f l) := ⟨iz,jz,range ▸ away⟩
    rw [empty] at leaf
    exact leaf.elim
  have complete : ∀ t : Fin 4, t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 := by decide
  have range := range_eq_core f complete
  apply from_oriented_core no6 family seed mem
    ⟨allEdges 0 1 (by decide),allEdges 0 2 (by decide),allEdges 0 3 (by decide),
      allEdges 1 2 (by decide),allEdges 1 3 (by decide),allEdges 2 3 (by decide)⟩ (range ▸ within)
  intro _ x y z hx hy ne xz yz
  by_contra away
  obtain ⟨i,rfl⟩ := (range.symm ▸ hx : x ∈ Set.range f)
  obtain ⟨j,rfl⟩ := (range.symm ▸ hy : y ∈ Set.range f)
  exact outside ⟨i,j,fun eq => ne (congrArg f eq),z,xz,yz,range.symm ▸ away⟩

#check retain
#print axioms retain

end Erdos556External.C6CliqueBlockSeed

