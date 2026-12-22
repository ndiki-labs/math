module
import all C13CliqueEar
import Mathlib.Combinatorics.Hall.Finite
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases

/-! Christian Hissibini, private. Four exterior vertices with six
anchors each cannot include a vertex with eight anchors at a nine-clique.
Hall recruits the eight distinct anchors used by the actual cycle. -/
namespace Erdos556External.C13CliqueNineAnchorHall

open RamseyC12 C12CliqueExteriorPaths
set_option autoImplicit false
set_option maxRecDepth 16384

private def owner (i : Fin 8) : Fin 4 := ⟨i.val/2,by have := i.isLt;omega⟩

private def word : Fin 13→Fin 9⊕Fin 4 :=
  ![.inl 0,.inr 0,.inl 1,.inl 2,.inr 1,.inl 3,.inl 4,.inr 2,.inl 5,
    .inl 6,.inr 3,.inl 7,.inl 8]

private theorem once_word : Function.Injective word := by decide +kernel

private theorem neighbors_in_word : ∀ i : Fin 13,
    (∃ a b : Fin 9,a≠b ∧ word i=.inl a ∧ word (Erdos556.next i)=.inl b) ∨
    (∃ a : Fin 8,word i=.inl a.castSucc ∧ word (Erdos556.next i)=.inr (owner a)) ∨
    (∃ b : Fin 8,word i=.inr (owner b) ∧ word (Erdos556.next i)=.inl b.castSucc) := by
  decide +kernel

private theorem hall {n : Nat} (G : Graph n) (f : Fin 9 ↪ Fin n) (x : Fin 4→Fin n)
    (many : ∀ i,6≤(attachments G f (x i)).card) (large : 8≤(attachments G f (x 0)).card) :
    ∃ e : Fin 8 ↪ Fin 9,∀ i,e i∈attachments G f (x (owner i)) := by
  classical
  let family (i : Fin 8) := attachments G f (x (owner i))
  have condition (S : Finset (Fin 8)) : S.card≤(S.biUnion family).card := by
    by_cases s0 : S=∅
    · simp [s0]
    have supports (i : Fin 8) (hi : i∈S) : (family i).card≤(S.biUnion family).card :=
      Finset.card_le_card (fun j hj=>Finset.mem_biUnion.mpr ⟨i,hi,hj⟩)
    by_cases small : S.card≤6
    · obtain ⟨i,hi⟩ := Finset.nonempty_iff_ne_empty.mpr s0
      exact small.trans ((many (owner i)).trans (supports i hi))
    have pair : ∃ i∈S,owner i=0 := by
      by_contra! absent
      have included : S⊆Finset.univ.filter (fun i : Fin 8=>owner i≠0) := by
        intro i hi
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,absent i hi⟩
      have cap := Finset.card_le_card included
      have count : ((Finset.univ : Finset (Fin 8)).filter (fun i=>owner i≠0)).card=6 := by decide +kernel
      rw [count] at cap
      omega
    obtain ⟨i,hi,first⟩ := pair
    have stock : S.card≤8 := by simpa using Finset.card_le_univ S
    have paid := supports i hi
    change (attachments G f (x (owner i))).card≤_ at paid
    rw [first] at paid
    exact stock.trans (large.trans paid)
  obtain ⟨e,once,membership⟩ := (Finset.all_card_le_biUnion_card_iff_existsInjective' family).mp condition
  exact ⟨⟨e,once⟩,membership⟩

theorem closes {n : Nat} (G : Graph n) (f : Fin 9 ↪ Fin n)
    (clique : ∀ i j,i≠j→G.adj (f i) (f j)=true)
    (x : Fin 4 ↪ Fin n) (outside : ∀ i,x i∉Set.range f)
    (many : ∀ i,6≤(attachments G f (x i)).card) (large : 8≤(attachments G f (x 0)).card) :
    G.ContainsCycle 13 := by
  classical
  obtain ⟨e,rows⟩ := hall G f x many large
  have some : ∃ aj : Fin 9,aj∉Set.range e := by
    by_contra! all
    have le := Fintype.card_le_of_surjective e all
    simp at le
  obtain ⟨a,fresh⟩ := some
  let label : Fin 9→Fin 9 := Fin.lastCases a e
  have last : label (Fin.last 8)=a := by change Fin.lastCases a (⇑e) (Fin.last 8)=a;rw [Fin.lastCases_last]
  have cast (b : Fin 8) : label b.castSucc=e b := by simp [label]
  have once : Function.Injective label := by
    intro i j eq
    induction i using Fin.lastCases with
    | last =>
      induction j using Fin.lastCases with
      | last => rfl
      | cast j => rw [last,cast] at eq;exact (fresh ⟨j,eq.symm⟩).elim
    | cast i =>
      induction j using Fin.lastCases with
      | last => rw [last,cast] at eq;exact (fresh ⟨i,eq⟩).elim
      | cast j => rw [cast,cast] at eq;exact congrArg Fin.castSucc (e.injective eq)
  let map : Fin 9⊕Fin 4→Fin n := Sum.elim (f∘label) x
  have sep : Function.Injective map := by
    intro u v eq
    cases u with
    | inl a =>
      cases v with
      | inl b => exact congrArg Sum.inl (once (f.injective eq))
      | inr j => exact (outside j ⟨label a,eq⟩).elim
    | inr i =>
      cases v with
      | inl b => exact (outside i ⟨label b,eq.symm⟩).elim
      | inr j => exact congrArg Sum.inr (x.injective eq)
  refine ⟨map∘word,sep.comp once_word,?_⟩
  intro i j next
  have atJ : Erdos556.next i=j := Fin.ext next.symm
  subst j
  change G.adj (map (word i)) (map (word (Erdos556.next i)))=true
  rcases neighbors_in_word i with ⟨a,b,ne,first,second⟩|⟨j,first,second⟩|⟨j,first,second⟩
  · rw [first,second]
    exact clique _ _ (fun eq=>ne (once eq))
  · rw [first,second]
    change G.adj (f (label j.castSucc)) (x (owner j))=true
    rw [cast,G.symm]
    exact attached (rows j)
  rw [first,second]
  change G.adj (x (owner j)) (f (label j.castSucc))=true
  rw [cast]
  exact attached (rows j)

#print axioms closes
end Erdos556External.C13CliqueNineAnchorHall
