module
public meta import Lean.PrivateName
import all Erdos556External.ThresholdSaturation
import all Erdos556External.DominantColourDensity
import all Erdos556External.ExteriorBlockReduction
import Lean.PrivateName

/-! Christian Hissibini, private candidate. The extremal-colouring
reduction in Yang–Rowlinson, Section 2, needs a single saturated
colour graph. Maximize that colour among supergraphs and recolour
only the added edges. The other colours lose edges. -/
namespace Erdos556External.ExactColourSaturation

open Erdos556 RamseyC9
open ExteriorBlockReduction (ContainsExact)
set_option autoImplicit false

macro "oneEdgeGraph%" : term => pure (Lean.mkIdent
  (Lean.mkPrivateNameCore `Erdos556External.ThresholdSaturation
    `Erdos556External.ThresholdSaturation.withEdge))

def withEdge {N : Nat} (G : Graph N) (a b : Fin N) (different : a≠b) : Graph N :=
  oneEdgeGraph% G a b different

def Saturated {N : Nat} (G : Graph N) (n : Nat) : Prop :=
  ∀ a b (different : a≠b), ¬G.Adj a b → ContainsExact (withEdge G a b different) n

theorem exists_extension {N n : Nat} (G : Graph N) (cycleFree : ¬ContainsExact G n) :
    ∃ H : Graph N, (∀ a b, G.Adj a b → H.Adj a b) ∧ ¬ContainsExact H n ∧ Saturated H n := by
  classical
  let P (e : Nat) := ∃ H : Graph N, (∀ a b, G.Adj a b → H.Adj a b) ∧
    ¬ContainsExact H n ∧ H.edgeCount=e
  have inhabited : ∃ e, P e := ⟨G.edgeCount,G,fun _ _ edge => edge,cycleFree,rfl⟩
  obtain ⟨e,witness,maximal⟩ := exists_maximal_nat_of_bound P (edgePairs N).length inhabited (by
    intro t ht
    obtain ⟨H,_,_,rfl⟩ := ht
    exact List.countP_le_length)
  obtain ⟨H,sub,absence,count⟩ := witness
  refine ⟨H,sub,absence,?_⟩
  intro a b different missing
  apply Classical.byContradiction
  intro stillFree
  let J := withEdge H a b different
  have included (x y : Fin N) (edge : H.Adj x y) : J.Adj x y := Or.inl edge
  have added : J.Adj a b := Or.inr (Or.inl ⟨rfl,rfl⟩)
  have newWitness : P J.edgeCount :=
    ⟨J,fun x y edge => included x y (sub x y edge),stillFree,rfl⟩
  have grew : H.edgeCount<J.edgeCount :=
    Graph.edgeCount_lt_of_proper_edge_subset included missing added
  have atMost := maximal _ newWitness
  omega

noncomputable def fill {N : Nat} (colour : Erdos556.EdgeColouring N) (c : Fin 3)
    (H : Graph N) : Erdos556.EdgeColouring N := by
  classical
  exact fun a b => if H.Adj a b then c else colour a b

theorem fill_symmetric {N : Nat} {colour : Erdos556.EdgeColouring N} (sym : ∀ a b, colour a b=colour b a)
    (c : Fin 3) (H : Graph N) :
    ∀ a b, fill colour c H a b=fill colour c H b a := by
  classical
  intro a b
  by_cases edge : H.Adj a b
  · simp only [fill,ite_eq_left edge,ite_eq_left (H.symmetric edge)]
  have reverse : ¬H.Adj b a := fun e => edge (H.symmetric e)
  simpa only [fill,ite_eq_right edge,ite_eq_right reverse] using sym a b

private theorem filled_edges {N : Nat} {colour : Erdos556.EdgeColouring N}
    (sym : ∀ a b, colour a b=colour b a) (c : Fin 3) (H : Graph N)
    (sub : ∀ a b, (colourGraph colour sym c).Adj a b → H.Adj a b) (a b : Fin N) :
    (colourGraph (fill colour c H) (fill_symmetric sym c H) c).Adj a b ↔ H.Adj a b := by
  classical
  change (a≠b ∧ fill colour c H a b=c) ↔ H.Adj a b
  constructor
  · rintro ⟨different, selected⟩
    by_cases edge : H.Adj a b
    · exact edge
    have same : colour a b=c := by simpa only [fill,ite_eq_right edge] using selected
    exact sub a b ⟨different,same⟩
  · intro edge
    have distinct : a≠b := fun same => H.loopless b (same ▸ edge)
    exact ⟨distinct,by simp only [fill,ite_eq_left edge]⟩

theorem recruit {N n : Nat} (two : 2≤n) (colour : Erdos556.EdgeColouring N)
    (sym : ∀ a b, colour a b=colour b a) (cycleFree : ¬MonochromaticCycle n colour) (c : Fin 3) :
    ∃ filled : Erdos556.EdgeColouring N, ∃ symmetric : ∀ a b, filled a b=filled b a,
      ¬MonochromaticCycle n filled ∧
        (colourGraph colour sym c).edgeCount≤(colourGraph filled symmetric c).edgeCount ∧
          Saturated (colourGraph filled symmetric c) n := by
  let G := colourGraph colour sym c
  have avoid : ¬ContainsExact G n := by
    rintro ⟨vertices, distinct, edges⟩
    exact cycleFree ⟨vertices,distinct,c,fun i => (edges i).2⟩
  obtain ⟨H,sub,free,saturated⟩ := exists_extension G avoid
  let filled := fill colour c H
  have symFilled := fill_symmetric sym c H
  let J := colourGraph filled symFilled c
  have identical (a b : Fin N) : J.Adj a b ↔ H.Adj a b := filled_edges sym c H sub a b
  have absent : ¬MonochromaticCycle n filled := by
    rintro ⟨vertices,distinct,d,edges⟩
    by_cases selected : d=c
    · subst d
      apply free
      exact ⟨vertices,distinct,fun i => (identical _ _).mp
        ⟨fun same => next_ne two i (distinct same),edges i⟩⟩
    apply cycleFree
    refine ⟨vertices,distinct,d,?_⟩
    intro i
    have changed := edges i
    by_cases edge : H.Adj (vertices i) (vertices (next i))
    · have eq : c=d := by simpa only [filled,fill,ite_eq_left edge] using changed
      exact False.elim (selected eq.symm)
    simpa only [filled,fill,ite_eq_right edge] using changed
  have bigger : G.edgeCount≤J.edgeCount :=
    Graph.edgeCount_le_of_edge_subset (fun a b edge => (identical a b).mpr (sub a b edge))
  refine ⟨filled,symFilled,absent,bigger,?_⟩
  intro a b different missing
  have without : ¬H.Adj a b := fun edge => missing ((identical a b).mpr edge)
  obtain ⟨vertices,distinct,edges⟩ := saturated a b different without
  refine ⟨vertices,distinct,?_⟩
  intro i
  rcases edges i with old | fresh
  · exact Or.inl ((identical _ _).mpr old)
  · exact Or.inr fresh

theorem path_after_adding {N n : Nat} {G : Graph N} (three : 3≤n)
    (hno : ¬ContainsExact G n) {a b : Fin N} (different : a≠b)
    (hcycle : ContainsExact (withEdge G a b different) n) :
    Nonempty (G.SimplePath (n-1) a b) := by
  classical
  obtain ⟨cycle, hinj, hadj⟩ := hcycle
  have hcut : ∃ i, ¬ G.Adj (cycle i) (cycle (cycleStep i 1)) := by
    apply Classical.byContradiction
    intro h
    exact hno ⟨cycle, hinj, fun i =>
      Classical.byContradiction fun hn => h ⟨i, hn⟩⟩
  obtain ⟨i, hi⟩ := hcut
  cases n with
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
    have hpath (x y : Fin N) (hx : cycle start = x) (hy : cycle i = y)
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
    · refine ⟨(hpath b a hb ha fun j => ?_).reverse⟩
      rcases hadj j with h | h | h
      · exact Or.inr (Or.inr h)
      · exact Or.inr (Or.inl h)
      · exact Or.inl h
    · refine ⟨hpath a b ha hb fun j => ?_⟩
      rcases hadj j with h | h | h
      · exact Or.inr (Or.inr h)
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
theorem bipartite_c5_complete {N : Nat} (G : Graph N) (part : Fin N → Bool)
    (proper : ∀ a b, G.Adj a b → part a≠part b)
    (cycleFree : ¬ContainsExact G 5) (saturated : Saturated G 5)
    {a b : Fin N} (opposite : part a≠part b) : G.Adj a b := by
  apply Classical.byContradiction
  intro missing
  have different : a≠b := fun same => opposite (congrArg part same)
  obtain ⟨P⟩ := path_after_adding (by decide : 3≤5) cycleFree different
    (saturated a b different missing)
  have flip (i : Fin 4) : part (P.vertex i.castSucc)= !(part (P.vertex i.succ)) := by
    have edge := proper _ _ (P.consecutive i)
    cases first : part (P.vertex i.castSucc) <;> cases last : part (P.vertex i.succ) <;>
      simp_all
  have h0 : part (P.vertex 0)= !(part (P.vertex 1)) := flip 0
  have h1 : part (P.vertex 1)= !(part (P.vertex 2)) := flip 1
  have h2 : part (P.vertex 2)= !(part (P.vertex 3)) := flip 2
  have h3 : part (P.vertex 3)= !(part (P.vertex (Fin.last 4))) := flip 3
  have start : P.vertex (0 : Fin 5)=a := P.first
  have finish : P.vertex (Fin.last 4)=b := P.last
  rw [h1,h2,h3,start,finish] at h0
  exact opposite (by simpa only [Bool.not_not] using h0)

theorem recruit_c5 (colour : Erdos556.EdgeColouring 17)
    (sym : ∀ a b, colour a b=colour b a) (cycleFree : ¬MonochromaticCycle 5 colour) :
    ∃ filled : Erdos556.EdgeColouring 17, ∃ symmetric : ∀ a b, filled a b=filled b a,
      ∃ c : Fin 3, ¬MonochromaticCycle 5 filled ∧
        46≤(colourGraph filled symmetric c).edgeCount ∧
          ∀ a b, a≠b → ¬(colourGraph filled symmetric c).Adj a b →
            Nonempty ((colourGraph filled symmetric c).SimplePath 4 a b) := by
  let G (c : Fin 3) := colourGraph colour sym c
  have partition := DominantColourDensity.actual_edge_partition colour sym
  change 2*((G 0).edgeCount+(G 1).edgeCount+(G 2).edgeCount)=272 at partition
  have dense : ∃ c, 46≤(G c).edgeCount := by
    by_cases zero : 46≤(G 0).edgeCount
    · exact ⟨0,zero⟩
    by_cases one : 46≤(G 1).edgeCount
    · exact ⟨1,one⟩
    exact ⟨2,by omega⟩
  obtain ⟨c,atLeast⟩ := dense
  obtain ⟨filled,symmetric,absence,grew,saturated⟩ :=
    recruit (by decide : 2≤5) colour sym cycleFree c
  let H := colourGraph filled symmetric c
  have noC5 : ¬ContainsExact H 5 := by
    rintro ⟨vertices,distinct,rim⟩
    exact absence ⟨vertices,distinct,c,fun i => (rim i).2⟩
  refine ⟨filled,symmetric,c,absence,Nat.le_trans atLeast grew,?_⟩
  intro a b different missing
  exact path_after_adding (by decide : 3≤5) noC5 different (saturated a b different missing)

#print axioms exists_extension
#print axioms recruit
#print axioms path_after_adding
#print axioms bipartite_c5_complete
#print axioms recruit_c5

end Erdos556External.ExactColourSaturation
