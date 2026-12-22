module
import all Erdos556External.HamiltonPathGap
import Mathlib.Data.Fintype.EquivFin

/-! Christian Hissibini, private. The Ore degree-sum criterion for
Hamilton-connectedness. Add a missing edge, use fewer missing edges,
and remove that edge from the Hamilton order by the two real chords. -/
namespace Erdos556External.HamiltonConnectedOre

open SimpleGraph
open scoped Classical
set_option autoImplicit false
set_option warningAsError true
universe u

structure HamiltonOrder {V : Type u} [Fintype V] (G : SimpleGraph V) (x y : V)
    (size : 2≤Fintype.card V) where
  vertex : Fin (Fintype.card V) ≃ V
  starts : vertex ⟨0,by omega⟩=x
  ends : vertex ⟨Fintype.card V-1,by omega⟩=y
  edge : ∀ i : Nat,∀ hi : i+1<Fintype.card V,
    G.Adj (vertex ⟨i,by omega⟩) (vertex ⟨i+1,hi⟩)

private theorem complete_order {V : Type u} [Fintype V] (G : SimpleGraph V)
    (full : ∀ u v : V,u≠v → G.Adj u v) (x y : V)
    (different : x≠y) (size : 2≤Fintype.card V) : Nonempty (HamiltonOrder G x y size) := by
  classical
  let f := (Fintype.equivFin V).symm
  let first : Fin (Fintype.card V) := ⟨0,by omega⟩
  let last : Fin (Fintype.card V) := ⟨Fintype.card V-1,by omega⟩
  let p := f.trans (Equiv.swap (f first) x)
  have start : p first=x := Equiv.swap_apply_left _ _
  have distinct : last≠first := by
    intro equality
    have h := congrArg Fin.val equality
    dsimp only [last,first] at h
    omega
  have fixed : x≠p last := by
    intro same
    exact distinct (p.injective (same.symm.trans start.symm))
  let g := p.trans (Equiv.swap (p last) y)
  have starts : g first=x := by
    change Equiv.swap (p last) y (p first)=x
    rw [start]
    exact Equiv.swap_apply_of_ne_of_ne fixed different
  have ends : g last=y := Equiv.swap_apply_left _ _
  refine ⟨⟨g,starts,ends,?_⟩⟩
  intro i hi
  apply full
  intro equality
  have eq := congrArg Fin.val (g.injective equality)
  change i=i+1 at eq
  omega

private def addLink {V : Type u} (G : SimpleGraph V) {u v : V} (unequal : u≠v) : SimpleGraph V where
  Adj a b := G.Adj a b ∨ (a=u ∧ b=v) ∨ (a=v ∧ b=u)
  symm := by
    constructor
    rintro a b (edge | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩)
    · exact Or.inl edge.symm
    · exact Or.inr (Or.inr ⟨rfl,rfl⟩)
    · exact Or.inr (Or.inl ⟨rfl,rfl⟩)
  loopless := by
    constructor
    rintro a (edge | ⟨one,two⟩ | ⟨one,two⟩)
    · exact G.irrefl edge
    · exact unequal (one.symm.trans two)
    · exact unequal (two.symm.trans one)

theorem prescribed {V : Type u} [Fintype V] (G : SimpleGraph V)
    (size : 2≤Fintype.card V) (x y : V) (different : x≠y)
    (ore : ∀ a b : V,a≠b → ¬G.Adj a b →
      Fintype.card V+1≤G.degree a+G.degree b) :
    Nonempty (HamiltonOrder G x y size) := by
  classical
  let top := (⊤ : SimpleGraph V).edgeFinset.card
  have inductionStep : ∀ k,∀ J : SimpleGraph V, top-J.edgeFinset.card=k →
      (∀ a b : V,a≠b → ¬J.Adj a b → Fintype.card V+1≤J.degree a+J.degree b) →
      Nonempty (HamiltonOrder J x y size) := by
    intro k
    induction k using Nat.strongRecOn with
    | ind k ih =>
      intro J distance rule
      by_cases full : ∀ a b : V,a≠b → J.Adj a b
      · exact complete_order J full x y different size
      push Not at full
      obtain ⟨u,v,unequal,missing⟩ := full
      let H := addLink J unequal
      have sub : J≤H := fun _ _ old=>Or.inl old
      have newEdge : H.Adj u v := Or.inr (Or.inl ⟨rfl,rfl⟩)
      have strictly : J<H := lt_of_le_not_ge sub (fun reverse => missing (reverse newEdge))
      have grew := Finset.card_lt_card (edgeFinset_strict_mono strictly)
      have cap : H.edgeFinset.card≤top := Finset.card_le_card (edgeFinset_mono le_top)
      have closer : top-H.edgeFinset.card<k := by omega
      have sameRule : ∀ a b : V,a≠b → ¬H.Adj a b →
          Fintype.card V+1≤H.degree a+H.degree b := by
        intro a b unequal absent
        have before := rule a b unequal (fun old => absent (sub old))
        exact before.trans (Nat.add_le_add (J.degree_le_of_le sub) (J.degree_le_of_le sub))
      obtain ⟨path⟩ := ih (top-H.edgeFinset.card) closer H rfl sameRule
      let f := path.vertex
      by_cases already : ∀ i : Nat,∀ hi : i+1<Fintype.card V,
          J.Adj (f ⟨i,by omega⟩) (f ⟨i+1,hi⟩)
      · exact ⟨⟨f,path.starts,path.ends,already⟩⟩
      push Not at already
      obtain ⟨gap,gapRoom,absent⟩ := already
      have unique (i : Nat) (hi : i+1<Fintype.card V) (also : ¬J.Adj (f ⟨i,by omega⟩) (f ⟨i+1,hi⟩)) :
          i=gap := by
        have added (j : Nat) (hj : j+1<Fintype.card V)
            (no : ¬J.Adj (f ⟨j,by omega⟩) (f ⟨j+1,hj⟩)) :
            (f ⟨j,by omega⟩=u ∧ f ⟨j+1,hj⟩=v) ∨
              (f ⟨j,by omega⟩=v ∧ f ⟨j+1,hj⟩=u) := by
          have native := path.edge j hj
          change J.Adj (f ⟨j,by omega⟩) (f ⟨j+1,hj⟩) ∨ _ at native
          exact native.resolve_left no
        rcases added i hi also with straight | reverse <;>
          rcases added gap gapRoom absent with gapStraight | gapReverse
        · exact congrArg Fin.val (f.injective (straight.1.trans gapStraight.1.symm))
        · have eq1 := congrArg Fin.val (f.injective (straight.1.trans gapReverse.2.symm))
          have eq2 := congrArg Fin.val (f.injective (straight.2.trans gapReverse.1.symm))
          change i=gap+1 at eq1
          change i+1=gap at eq2
          omega
        · have eq1 := congrArg Fin.val (f.injective (reverse.1.trans gapStraight.2.symm))
          have eq2 := congrArg Fin.val (f.injective (reverse.2.trans gapStraight.1.symm))
          change i=gap+1 at eq1
          change i+1=gap at eq2
          omega
        · exact congrArg Fin.val (f.injective (reverse.1.trans gapReverse.1.symm))
      have good : ∀ i : Nat,∀ hi : i+1<Fintype.card V,i≠gap →
          J.Adj (f ⟨i,by omega⟩) (f ⟨i+1,hi⟩) :=
        fun i hi unequal => not_not.mp (fun no => unequal (unique i hi no))
      have gDifferent : f ⟨gap,by omega⟩≠f ⟨gap+1,gapRoom⟩ := by
        intro eq
        have indices := congrArg Fin.val (f.injective eq)
        change gap=gap+1 at indices
        omega
      have together := rule _ _ gDifferent absent
      obtain ⟨fixed,start,last,along⟩ := HamiltonPathGap.repair J f gapRoom together good
      exact ⟨⟨fixed,start.trans path.starts,last.trans path.ends,along⟩⟩
  exact inductionStep (top-G.edgeFinset.card) G rfl ore

#print axioms prescribed

end Erdos556External.HamiltonConnectedOre
