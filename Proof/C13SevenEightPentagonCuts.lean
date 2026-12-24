module
public meta import Lean.PrivateName
import all C13PentagonCutRows

/-! Christian Hissibini, private. Interpret usable edges of a labelled
pentagon cut as five-edge ears in the original graph. -/
namespace Erdos556External.C13SevenEightPentagonCuts

open RamseyC12 C12RostaFrame C12RostaRed C13ShortestOddRim C13RimExterior
open C12ShortCircumference (relation)
open C13PentagonCutMatching (count symmetric)
open C13PentagonAlignment (pair)
open C13PentagonCutRows
open RamseyC9 (cycleStep)
open scoped BigOperators
set_option autoImplicit false
set_option maxRecDepth 16384

macro "localPentagon%" name:ident : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `C13NineEdgePentagonCuts name.getId))

macro "localContact%" name:ident : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `C13PentagonEightContacts name.getId))

private theorem from_marks {n : Nat} (G : Graph n) (R S : Rim G 5) (i : Fin 5)
    {a b : Fin 5} (first : a∈touches S (R.vertices i))
    (last : b∈touches S (R.vertices (cycleStep i 1)))
    (usable : cycleStep a 3=b ∨ cycleStep b 3=a) :
    ∃ E : C13TwoPentagonEars.Ear R i,Set.range E.inside⊆Set.range S.vertices := by
  let along := (localPentagon% Erdos556External.C13NineEdgePentagonCuts.along)
  have build (j : Fin 5) (rev : Bool)
      (left : along j rev 0∈touches S (R.vertices i))
      (right : along j rev 3∈touches S (R.vertices (cycleStep i 1))) :
      ∃ E : C13TwoPentagonEars.Ear R i,Set.range E.inside⊆Set.range S.vertices := by
    have once := (localPentagon% Erdos556External.C13NineEdgePentagonCuts.once) j rev
    let road : Fin 4 ↪ Fin n := ⟨S.vertices ∘ along j rev,S.vertices.injective.comp once⟩
    have initial : (relation G).Adj (R.vertices i) (road 0) :=
      (relation G).symmetric ((touches_iff S _ _).mp left)
    have finish : (relation G).Adj (road 3) (R.vertices (cycleStep i 1)) :=
      (touches_iff S _ _).mp right
    have move (k : Fin 3) : (relation G).Adj (road k.castSucc) (road k.succ) :=
      (localPentagon% Erdos556External.C13NineEdgePentagonCuts.edge) S
        ((localPentagon% Erdos556External.C13NineEdgePentagonCuts.steps) j rev k)
    let E : C13TwoPentagonEars.Ear R i := ⟨road,initial,move,finish⟩
    refine ⟨E,?_⟩
    intro x hx
    obtain ⟨k,equal⟩ := hx
    exact ⟨along j rev k,equal⟩
  rcases usable with forward | backward
  · obtain ⟨h0,h3⟩ := (localPentagon% Erdos556External.C13NineEdgePentagonCuts.forwardEnds) a
    apply build a false
    · change (localPentagon% Erdos556External.C13NineEdgePentagonCuts.along) a false 0∈_
      rwa [h0]
    change (localPentagon% Erdos556External.C13NineEdgePentagonCuts.along) a false 3∈_
    rwa [h3,forward]
  obtain ⟨h0,h3⟩ := (localPentagon% Erdos556External.C13NineEdgePentagonCuts.reverseEnds) b
  apply build b true
  · change (localPentagon% Erdos556External.C13NineEdgePentagonCuts.along) b true 0∈_
    rwa [h0,backward]
  change (localPentagon% Erdos556External.C13NineEdgePentagonCuts.along) b true 3∈_
  rwa [h3]

theorem options_in_graph {n : Nat} (G : Graph n) (R S : Rim G 5)
    (shorter : MissingShorterOdd G 5) (apart : Disjoint (Set.range R.vertices) (Set.range S.vertices)) :
    ∃ chosen : Finset (Fin 5),
      (7≤count R S → 1≤chosen.card) ∧ (8≤count R S → 2≤chosen.card) ∧
      ∀ i∈chosen,∃ E : C13TwoPentagonEars.Ear R i,Set.range E.inside⊆Set.range S.vertices := by
  classical
  let T (i : Fin 5) := touches S (R.vertices i)
  have fresh (i : Fin 5) : outside S (R.vertices i) := fun j equal=>
    Set.disjoint_left.mp apart.symm ⟨j,equal⟩ ⟨i,rfl⟩
  have cases (i : Fin 5) : ∃ j : Fin 11,row j=T i := by
    have cap : (T i).card≤2 := at_most_two_contacts G S (by decide) (by decide) shorter _ (fresh i)
    have choices : (T i).card=0 ∨ (T i).card=1 ∨ (T i).card=2 := by omega
    rcases choices with none|one|two
    · exact ⟨0,C13PentagonCutRows.empty.trans (Finset.card_eq_zero.mp none).symm⟩
    · obtain ⟨a,ha⟩ := Finset.card_eq_one.mp one
      obtain ⟨j,hj⟩ := singleton a
      exact ⟨j,hj.trans ha.symm⟩
    obtain ⟨a,ha⟩ := (localContact% Erdos556External.C13PentagonEightContacts.row_pair)
      G S shorter (fresh i) two
    obtain ⟨j,hj⟩ := double a
    exact ⟨j,hj.trans ha⟩
  choose F shape using cases
  have adjacent (i : Fin 5) : Disjoint (row (F i)) (row (F (cycleStep i 1))) := by
    rw [shape,shape]
    apply Finset.disjoint_left.mpr
    intro a first second
    have one := (touches_iff S _ _).mp first
    have two := (touches_iff S _ _).mp second
    have between := R.follows i (cycleStep i 1) rfl
    have tri := C13OddRimBudget.triangle_free_of_no_three G (shorter 3 (by decide) (by decide))
    change G.adj (S.vertices a) (R.vertices i)=true at one
    change G.adj (S.vertices a) (R.vertices (cycleStep i 1))=true at two
    have none := tri _ _ _ one between
    have reverse := (G.symm (R.vertices (cycleStep i 1)) (S.vertices a)).trans two
    exact Bool.false_ne_true (none.symm.trans reverse)
  have number : (∑ i,(row (F i)).card)=count R S := by
    rw [symmetric R S]
    unfold C13PentagonCutMatching.count
    exact Finset.sum_congr rfl (fun i _=>congrArg Finset.card (shape i))
  obtain ⟨seven,eight⟩ := budgets F adjacent
  rw [number] at seven eight
  refine ⟨options F,seven,eight,?_⟩
  intro i hi
  obtain ⟨a,ha,b,hb,arc⟩ := (Finset.mem_filter.mp hi).2
  rw [shape] at ha hb
  exact from_marks G R S i ha hb arc

theorem screened {n t : Nat} (G : Graph n) (family : Fin t→Rim G 5)
    (shorter : MissingShorterOdd G 5) (avoid : ¬G.ContainsCycle 13)
    (separate : ∀ {i j},i≠j → Disjoint (Set.range (family i).vertices) (Set.range (family j).vertices))
    {i j k : Fin t} (ij : i≠j) (ik : i≠k)
    (wideJ : 8≤count (family i) (family j)) (wideK : 7≤count (family i) (family k)) : j=k := by
  by_contra different
  obtain ⟨L,_,strong,pickL⟩ := options_in_graph G (family i) (family j) shorter (separate ij)
  obtain ⟨Q,weak,_,pickQ⟩ := options_in_graph G (family i) (family k) shorter (separate ik)
  obtain ⟨z,zAt⟩ := Finset.card_pos.mp (by have h:=weak wideK;omega : 0<Q.card)
  obtain ⟨a,ha,b,hb,ab⟩ := Finset.one_lt_card.mp (by have h:=strong wideJ;omega : 1<L.card)
  obtain ⟨B,insideB⟩ := pickQ z zAt
  have use {x : Fin 5} (differentEdges : x≠z) (atX : x∈L) : False := by
    obtain ⟨A,insideA⟩ := pickL x atX
    exact avoid (C13TwoPentagonEars.closes G (family i) differentEdges A B
      ((separate ij).mono_right insideA) ((separate ik).mono_right insideB)
      ((separate different).mono insideA insideB))
  by_cases eq : a=z
  · exact use (fun equal=>ab (eq.trans equal.symm)) hb
  exact use eq ha

#print axioms screened
end Erdos556External.C13SevenEightPentagonCuts
