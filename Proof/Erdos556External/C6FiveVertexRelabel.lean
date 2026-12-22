module
import all Erdos556External.C6FiveVertexTemplate
import all Erdos556External.C6StrongInduction
import Mathlib.Combinatorics.SimpleGraph.DegreeSum

/-! Christian Hissibini. Relabel the missing-edge matching of a
five-vertex minimum-degree-three graph into the two omitted template
pairs. The relabelling extends an injective list of prescribed labels. -/
namespace Erdos556External.C6FiveVertexRelabel

open C6ShortCyclePaths C6StrongInduction SimpleGraph Erdos556.OddWindows
open scoped BigOperators
set_option autoImplicit false

/-- Extend a partial injective labelling of five vertices to a permutation. -/
theorem extend_labels (pairs : List (Fin 5 × Fin 5))
    (sources : (pairs.map Prod.fst).Nodup) (targets : (pairs.map Prod.snd).Nodup) :
    ∃ p : Equiv.Perm (Fin 5), ∀ q ∈ pairs, p q.1 = q.2 := by
  induction pairs with
  | nil => exact ⟨Equiv.refl _, by simp⟩
  | cons first rest ih =>
    obtain ⟨unusedSource, distinctSources⟩ := List.nodup_cons.1 sources
    obtain ⟨unusedTarget, distinctTargets⟩ := List.nodup_cons.1 targets
    obtain ⟨p, old⟩ := ih distinctSources distinctTargets
    let next := p.trans (Equiv.swap (p first.1) first.2)
    refine ⟨next, ?_⟩
    intro q member
    rcases List.mem_cons.1 member with rfl | inRest
    · exact Equiv.swap_apply_left _ _
    have source : p q.1 ≠ p first.1 := by
      intro equal
      exact unusedSource (List.mem_map.2 ⟨q, inRest, p.injective equal⟩)
    have target : p q.1 ≠ first.2 := by
      intro equal
      exact unusedTarget (List.mem_map.2 ⟨q, inRest, (old q inRest).symm.trans equal⟩)
    exact (Equiv.swap_apply_of_ne_of_ne source target).trans (old q inRest)

private theorem separate_edges (Q : SimpleGraph (Fin 5)) [DecidableRel Q.Adj]
    (matching : ∀ v, Q.degree v ≤ 1) {a b c d : Fin 5}
    (ab : Q.Adj a b) (cd : Q.Adj c d) (different : s(a,b) ≠ s(c,d)) :
    a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d := by
  classical
  have one {u v w : Fin 5} (uv : Q.Adj u v) (uw : Q.Adj u w) : v = w := by
    have card : Fintype.card (Q.neighborSet u) ≤ 1 := by
      rw [Q.card_neighborSet_eq_degree]
      exact matching u
    exact congrArg Subtype.val (Fintype.card_le_one_iff.1 card ⟨v, uv⟩ ⟨w, uw⟩)
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro eq
    subst c
    exact different (Sym2.eq_iff.2 (.inl ⟨rfl, one ab cd⟩))
  · intro eq
    subst d
    exact different (Sym2.eq_iff.2 (.inr ⟨rfl, one ab cd.symm⟩))
  · intro eq
    subst c
    exact different (Sym2.eq_iff.2 (.inr ⟨one ab.symm cd, rfl⟩))
  · intro eq
    subst d
    exact different (Sym2.eq_iff.2 (.inl ⟨one ab.symm cd.symm, rfl⟩))

private theorem label_matching (Q : SimpleGraph (Fin 5)) [DecidableRel Q.Adj]
    (matching : ∀ v, Q.degree v ≤ 1) :
    ∃ p : Equiv.Perm (Fin 5), ∀ e ∈ Q.edgeFinset, e = s(p 0,p 1) ∨ e = s(p 2,p 3) := by
  classical
  have sum : (∑ v : Fin 5, Q.degree v) ≤ ∑ _v : Fin 5, (1 : Nat) :=
    Finset.sum_le_sum (fun v _ => matching v)
  have twice : 2 * Q.edgeFinset.card ≤ 5 := by
    simpa [Q.sum_degrees_eq_twice_card_edges, Finset.sum_const, Nat.nsmul_eq_mul] using sum
  by_cases empty : Q.edgeFinset.card = 0
  · refine ⟨Equiv.refl _, ?_⟩
    intro e member
    rw [Finset.card_eq_zero.1 empty] at member
    exact (Finset.notMem_empty _ member).elim
  by_cases single : Q.edgeFinset.card = 1
  · obtain ⟨e, only⟩ := Finset.card_eq_one.1 single
    obtain ⟨⟨a,b⟩, rfl⟩ := Sym2.mk_surjective e
    have edge : Q.Adj a b := (mem_edgeSet Q).1 (mem_edgeFinset.1 (by rw [only]; simp))
    obtain ⟨p, places⟩ := extend_labels [(0,a),(1,b)] (by simp)
      (by simp [List.nodup_cons, edge.ne])
    have pa : p 0 = a := places (0,a) (by simp)
    have pb : p 1 = b := places (1,b) (by simp)
    refine ⟨p, fun e member => .inl ?_⟩
    simpa only [only, Finset.mem_singleton, pa, pb, Function.uncurry] using member
  have two : Q.edgeFinset.card = 2 := by omega
  obtain ⟨e, f, different, exactly⟩ := Finset.card_eq_two.1 two
  obtain ⟨⟨a,b⟩, rfl⟩ := Sym2.mk_surjective e
  obtain ⟨⟨c,d⟩, rfl⟩ := Sym2.mk_surjective f
  have ab : Q.Adj a b := (mem_edgeSet Q).1 (mem_edgeFinset.1 (by rw [exactly]; simp))
  have cd : Q.Adj c d := (mem_edgeSet Q).1 (mem_edgeFinset.1 (by rw [exactly]; simp))
  obtain ⟨ac, ad, bc, bd⟩ := separate_edges Q matching ab cd different
  obtain ⟨p, places⟩ := extend_labels [(0,a),(1,b),(2,c),(3,d)] (by simp)
    (by simp [List.nodup_cons, ab.ne, ac, ad, bc, bd, cd.ne])
  have pa : p 0 = a := places (0,a) (by simp)
  have pb : p 1 = b := places (1,b) (by simp)
  have pc : p 2 = c := places (2,c) (by simp)
  have pd : p 3 = d := places (3,d) (by simp)
  refine ⟨p, fun e member => ?_⟩
  simpa only [exactly, Finset.mem_insert, Finset.mem_singleton, pa, pb, pc, pd, Function.uncurry] using member

/-- Every five-vertex graph of minimum degree three contains the template
under a relabelling of its actual vertices. -/
theorem contains_template (G : SimpleGraph (Fin 5)) [DecidableRel G.Adj]
    (minimum : ∀ v, 3 ≤ G.degree v) :
    ∃ p : Equiv.Perm (Fin 5), ∀ a b, C6FiveVertexTemplate.adj a b → G.Adj (p a) (p b) := by
  classical
  have missing (v : Fin 5) : Gᶜ.degree v ≤ 1 := by
    rw [G.degree_compl v, Fintype.card_fin]
    have lower := minimum v
    omega
  obtain ⟨p, covers⟩ := label_matching Gᶜ missing
  refine ⟨p, ?_⟩
  intro a b adjacent
  by_contra absent
  have extra : Gᶜ.Adj (p a) (p b) := (G.compl_adj _ _).2 ⟨p.injective.ne adjacent.1, absent⟩
  have listed := covers s(p a,p b) (mem_edgeFinset.2 ((mem_edgeSet Gᶜ).2 extra))
  rcases listed with first | second
  · rcases Sym2.eq_iff.1 first with ⟨ha, hb⟩ | ⟨ha, hb⟩
    · exact adjacent.2 (.inl ⟨p.injective ha, p.injective hb⟩)
    · exact adjacent.2 (.inr (.inl ⟨p.injective ha, p.injective hb⟩))
  · rcases Sym2.eq_iff.1 second with ⟨ha, hb⟩ | ⟨ha, hb⟩
    · exact adjacent.2 (.inr (.inr (.inl ⟨p.injective ha, p.injective hb⟩)))
    · exact adjacent.2 (.inr (.inr (.inr ⟨p.injective ha, p.injective hb⟩)))

universe u

private theorem labelled {V : Type u} (G : SimpleGraph V) [DecidableRel G.Adj]
    (f : Fin 5 ↪ V) (inside : G.support ⊆ Set.range f)
    (minimum : ∀ i, 3 ≤ (G.comap f).degree i) :
    ∃ g : Fin 5 ↪ V, G.support ⊆ Set.range g ∧
      ∀ a b, C6FiveVertexTemplate.adj a b → G.Adj (g a) (g b) := by
  obtain ⟨p, keep⟩ := contains_template (G.comap f) minimum
  let g := p.toEmbedding.trans f
  refine ⟨g, ?_, fun a b edge => keep a b edge⟩
  intro v hv
  obtain ⟨i, equal⟩ := inside hv
  exact ⟨p.symm i, by simpa [g] using equal⟩

/-- A local half-edge choice on a five-vertex block with its actual graph. -/
theorem retain {V : Type u} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (f : Fin 5 ↪ V) (inside : G.support ⊆ Set.range f)
    (minimum : ∀ i, 3 ≤ (G.comap f).degree i) :
    ∃ J : SimpleGraph V, J ≤ G ∧ ¬ HasCycle J 3 ∧ ¬ HasCycle J 4 ∧
      Nat.card G.edgeSet ≤ 2 * Nat.card J.edgeSet := by
  obtain ⟨g, covered, edges⟩ := labelled G f inside minimum
  exact C6FiveVertexTemplate.retain G g covered edges

/-- The four-edge template path passes through every labelled vertex
and in particular through any specified third supported vertex. -/
theorem through_third {V : Type u} (G : SimpleGraph V) [DecidableRel G.Adj]
    (f : Fin 5 ↪ V) (inside : G.support ⊆ Set.range f)
    (minimum : ∀ i, 3 ≤ (G.comap f).degree i) :
    ShortPathsThroughThird G := by
  classical
  obtain ⟨g, covered, edges⟩ := labelled G f inside minimum
  intro x y z hx hy hz xy _ _
  obtain ⟨a, ha⟩ := covered hx
  obtain ⟨b, hb⟩ := covered hy
  obtain ⟨c, hc⟩ := covered hz
  have different : a ≠ b := fun h => xy (ha.symm.trans ((congrArg g h).trans hb))
  obtain ⟨path, first, last, labels⟩ :=
    C6FiveVertexTemplate.paths G g edges a b different (2 : Fin 3)
  let k (i : Fin 5) := Classical.choose (labels i)
  have atIndex (i : Fin 5) : path.vertex i = g (k i) := Classical.choose_spec (labels i)
  have injective : Function.Injective k := by
    intro i j same
    exact path.injective ((atIndex i).trans ((congrArg g same).trans (atIndex j).symm))
  have surjective : Function.Surjective k := Finite.injective_iff_surjective.1 injective
  obtain ⟨i, loc⟩ := surjective c
  exact ⟨4, path, by decide, first.trans ha, last.trans hb, i,
    (atIndex i).trans ((congrArg g loc).trans hc)⟩

theorem complementary_paths {V : Type u} (G : SimpleGraph V) [DecidableRel G.Adj]
    (f : Fin 5 ↪ V) (inside : G.support ⊆ Set.range f)
    (minimum : ∀ i, 3 ≤ (G.comap f).degree i) : ComplementaryPaths G := by
  obtain ⟨g, covered, edges⟩ := labelled G f inside minimum
  intro n lower upper x y hx hy xy
  obtain ⟨a, ha⟩ := covered hx
  obtain ⟨b, hb⟩ := covered hy
  have different : a ≠ b := fun eq => xy (ha.symm.trans ((congrArg g eq).trans hb))
  let k : Fin 3 := ⟨4-n, by omega⟩
  obtain ⟨p, first, last, _⟩ := C6FiveVertexTemplate.paths G g edges a b different k
  have size : k.val+3 = (6-n)+1 := by dsimp only [k]; omega
  let q : Path G.Adj ((6-n)+1) :=
    { vertex := fun i => p.vertex ⟨i.val, by omega⟩
      injective := by
        intro i j equal
        have fromP := p.injective equal
        exact Fin.ext (congrArg (fun t : Fin (k.val+3)=>t.val) fromP)
      step := fun i => p.step ⟨i.val, by omega⟩ }
  refine ⟨q, first.trans ha, ?_⟩
  have index : (⟨6-n, by omega⟩ : Fin (k.val+3)) = ⟨k.val+3-1, by omega⟩ :=
    Fin.ext (by change 6-n=k.val+3-1;omega)
  change p.vertex ⟨6-n, by omega⟩ = y
  rw [index]
  exact last.trans hb

/-- The five-vertex block supplies its complete local half-edge contract
once the ambient graph induces the block on those five vertices. -/
theorem retain_induced {V : Type u} [Fintype V] {ambient B : SimpleGraph V} [DecidableRel B.Adj]
    (no6 : ¬ HasCycle ambient 6) (sub : B ≤ ambient)
    (induced : ∀ {x y : V}, x ∈ B.support → y ∈ B.support → ambient.Adj x y → B.Adj x y)
    (f : Fin 5 ↪ V) (inside : B.support ⊆ Set.range f)
    (minimum : ∀ i, 3 ≤ (B.comap f).degree i) :
    ∃ J : SimpleGraph V, J ≤ B ∧ Nat.card B.edgeSet ≤ 2 * Nat.card J.edgeSet ∧
      ∀ X : SimpleGraph V, X ≤ ambient → X ⊓ B ≤ J →
        C6MaximalBicliques.AvoidsShortCyclesOn X B := by
  obtain ⟨J, subset, no3, no4, half⟩ := retain B f inside minimum
  have closed := of_complementary_paths no6 sub induced (complementary_paths B f inside minimum)
  exact ⟨J, subset, half, safe_choice closed no3 no4⟩

#check contains_template
#check retain
#check through_third
#check retain_induced
#print axioms contains_template
#print axioms retain
#print axioms through_third
#print axioms retain_induced

end Erdos556External.C6FiveVertexRelabel
