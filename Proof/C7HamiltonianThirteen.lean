module
public meta import Lean.PrivateName
import all C7HamiltonianSmall
import all C7HamiltonianThirteenTables

/-! The Hamiltonian case at order thirteen. Long chords are excluded
by a rooted catalogue, leaving cyclic distances at most three. Seven
three-step chords supply three disjoint shortcuts of the Hamiltonian rim. -/
namespace Erdos556External.C7HamiltonianThirteen

open RamseyC9 ExteriorBlockReduction C7HamiltonianCatalogue C7HamiltonianThirteenTables
set_option autoImplicit false
set_option maxRecDepth 32768
set_option maxHeartbeats 0

private def spaced (a b : Fin 13) : Bool :=
  let d := (b.val+13-a.val)%13
  decide (3≤d ∧ d≤10)

private def triple (a b c : Fin 13) : Bool := spaced a b && spaced a c && spaced b c

private def triple_in (S : List (Fin 13)) : Bool :=
  S.any (fun a=>S.any (fun b=>S.any (triple a b)))

private theorem seven_positions : ((List.finRange 13).sublistsLen 7).all triple_in=true := by
  decide +kernel

private def kept (a b c : Fin 13) : Word 13 :=
  (List.finRange 13).filter (fun i=>decide
    (i≠cycleStep a 1 ∧ i≠cycleStep a 2 ∧ i≠cycleStep b 1 ∧ i≠cycleStep b 2 ∧
      i≠cycleStep c 1 ∧ i≠cycleStep c 2))

private def shortcut (a : Fin 13) : Edge 13 := canon a (cycleStep a 3)

private theorem routed : ∀ a b c : Fin 13, triple a b c=true →
    Seven (kept a b c) (shortcut a :: shortcut b :: shortcut c :: rim) := by decide +kernel

private noncomputable def three_steps (G : Graph 13) : Finset (Fin 13) := by
  classical
  exact Finset.univ.filter fun i=>G.Adj i (cycleStep i 3)

private theorem few_three_steps (G : Graph 13) (edges : ∀ i,G.Adj i (cycleStep i 1))
    (absent : ¬ContainsExact G 7) :
    (three_steps G).card≤6 := by
  classical
  let S := three_steps G
  by_contra! long
  change 6<S.card at long
  obtain ⟨T,subset,size⟩ := Finset.exists_subset_card_eq (show 7≤S.card by omega)
  let L := (List.finRange 13).filter fun i=>decide (i∈T)
  have exact : L.toFinset=T := by ext i;simp [L]
  have nodup : L.Nodup := List.filter_sublist.nodup (List.nodup_finRange _)
  have length : L.length=7 := by rw [←List.toFinset_card_of_nodup nodup,exact,size]
  have inList : L∈(List.finRange 13).sublistsLen 7 :=
    List.mem_sublistsLen.mpr ⟨List.filter_sublist,length⟩
  have shape := (List.all_eq_true.mp seven_positions) L inList
  obtain ⟨a,ha,rest⟩ := List.any_eq_true.mp shape
  obtain ⟨b,hb,rest⟩ := List.any_eq_true.mp rest
  obtain ⟨c,hc,verify⟩ := List.any_eq_true.mp rest
  have mark (i : Fin 13) (hi : i∈L) : EdgePresent G (shortcut i) := by
    have inT : i∈T := exact ▸ List.mem_toFinset.mpr hi
    have use := (Finset.mem_filter.mp (subset inT)).2
    unfold shortcut canon EdgePresent
    split
    · exact use
    exact G.symmetric use
  apply absent (realise G (routed a b c verify) ?_)
  intro e he
  simp only [List.mem_cons] at he
  rcases he with rfl|rfl|rfl|other
  · exact mark a ha
  · exact mark b hb
  · exact mark c hc
  exact rim_present G edges _ other

macro "rimFact%" name:ident : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `C7HamiltonianSmall name.getId))

private theorem distances : ∀ a b : Fin 13,a≠b→
    ∃ x : Fin 13,∃ d : Fin 6,
      (a=x ∧ b=cycleStep x (d.val+1)) ∨ (b=x ∧ a=cycleStep x (d.val+1)) := by decide +kernel

private theorem rotate : ∀ a : Fin 13,cycleStep a 0=a ∧
    Function.Injective (fun i : Fin 13=>cycleStep a i.val) ∧
    ∀ i : Fin 13,cycleStep a (cycleStep i 1).val=cycleStep (cycleStep a i.val) 1 := by
  decide +kernel

private theorem not_six (G : Graph 13) (edges : ∀ i,G.Adj i (cycleStep i 1))
    (absent : ¬ContainsExact G 7) (x : Fin 13) : ¬G.Adj x (cycleStep x 6) := by
  intro chord
  let f (i : Fin 7) := cycleStep x i.val
  have distinct := (rotate x).2.1
  have layout : ∀ (a : Fin 13) (i : Fin 7),
      (i=6 ∧ cycleStep a (cycleStep i 1).val=a) ∨
      cycleStep a (cycleStep i 1).val=cycleStep (cycleStep a i.val) 1 := by decide +kernel
  apply absent
  refine ⟨f,?_,?_⟩
  · intro i j same
    let p (i : Fin 7) : Fin 13 := ⟨i.val,by have := i.isLt;omega⟩
    have eq : p i=p j := distinct same
    exact Fin.ext (show i.val=j.val from congrArg (fun z : Fin 13=>z.val) eq)
  intro i
  rcases layout x i with ⟨rfl,last⟩|h
  · change G.Adj (cycleStep x 6) (cycleStep x (cycleStep (6 : Fin 7) 1).val)
    rw [last]
    exact G.symmetric chord
  change G.Adj (f i) (cycleStep x (cycleStep i 1).val)
  rw [h]
  exact edges (f i)

private theorem when_shifted (G : Graph 13) (edges : ∀ i,G.Adj i (cycleStep i 1))
    (absent : ¬ContainsExact G 7) (x d : Fin 13)
    (use : G.Adj x (cycleStep x d.val))
    (bound : ∀ H : Graph 13,(∀ i,H.Adj i (cycleStep i 1))→¬ContainsExact H 7→H.Adj 0 d→H.edgeCount≤32) :
    G.edgeCount≤32 := by
  let f (i : Fin 13) := cycleStep x i.val
  let H := G.induced f
  have n := (rotate x).2.1
  have first (i : Fin 13) : H.Adj i (cycleStep i 1) := by
    change G.Adj (f i) (cycleStep x (cycleStep i 1).val)
    rw [(rotate x).2.2]
    exact edges (f i)
  have forbidden : ¬ContainsExact H 7 := fun found=>absent (exact_cycle_of_induced G f n found)
  have chosen : H.Adj 0 d := by
    change G.Adj (cycleStep x 0) (cycleStep x d.val)
    rw [(rotate x).1]
    exact use
  exact ((rimFact% Erdos556External.C7HamiltonianSmall.edges_preserved) G f n) ▸ bound H first forbidden chosen

private theorem admits_only_short (G : Graph 13) (edges : ∀ i,G.Adj i (cycleStep i 1))
    (absent : ¬ContainsExact G 7) (large : 32<G.edgeCount) :
    ∀ a b,G.Adj a b→∃ x : Fin 13,∃ l : Fin 3,canon a b=canon x (cycleStep x (l.val+1)) := by
  intro a b ab
  have ne : a≠b := fun eq=>G.loopless b (eq ▸ ab)
  obtain ⟨x,k,dir⟩ := distances a b ne
  have cComm : ∀ a b : Fin 13,canon a b=canon b a := by decide +kernel
  have pair : canon a b=canon x (cycleStep x (k.val+1)) := by
    rcases dir with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · rfl
    exact cComm _ _
  have actual : G.Adj x (cycleStep x (k.val+1)) := by
    rcases dir with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact ab
    exact G.symmetric ab
  fin_cases k
  · exact ⟨x,0,pair⟩
  · exact ⟨x,1,pair⟩
  · exact ⟨x,2,pair⟩
  · exact (Nat.not_lt_of_ge (when_shifted G edges absent x 4 actual
      (fun H e no a=> (with_chord4 H e no a).trans (by decide))) large).elim
  · exact (Nat.not_lt_of_ge (when_shifted G edges absent x 5 actual
      (fun H e no a=> (with_chord5 H e no a).trans (by decide))) large).elim
  exact (not_six G edges absent x actual).elim

theorem hamiltonian_cap (G : Graph 13) (cycle : ContainsExact G 13)
    (absent : ¬ContainsExact G 7) : G.edgeCount≤32 := by
  classical
  obtain ⟨f,inj,cycle⟩ := cycle
  let H := G.induced f
  have edges : ∀ i,H.Adj i (cycleStep i 1) := cycle
  have cross : ¬ContainsExact H 7 := fun found=>absent (exact_cycle_of_induced G f inj found)
  have tally := (rimFact% Erdos556External.C7HamiltonianSmall.edges_preserved) G f inj
  rw [←tally]
  by_contra! excess
  let S := three_steps H
  let A := (Finset.univ : Finset (Fin 13)).image fun i=>canon i (cycleStep i 1)
  let B := (Finset.univ : Finset (Fin 13)).image fun i=>canon i (cycleStep i 2)
  let C := S.image fun i=>canon i (cycleStep i 3)
  have sBudget : S.card≤6 := few_three_steps H edges cross
  have aBudget : A.card≤13 := by
    change ((Finset.univ : Finset (Fin 13)).image _).card≤13
    exact Finset.card_image_le.trans (by simp)
  have bBudget : B.card≤13 := by
    change ((Finset.univ : Finset (Fin 13)).image _).card≤13
    exact Finset.card_image_le.trans (by simp)
  have cBudget : C.card≤6 := Finset.card_image_le.trans sBudget
  let F := (edgePairs 13).filter (fun p=>decide (H.Adj p.1 p.2))
  have noDup : F.Nodup := List.filter_sublist.nodup (by decide +kernel)
  have count : H.edgeCount=F.toFinset.card := by
    unfold Graph.edgeCount
    rw [List.countP_eq_length_filter,List.toFinset_card_of_nodup noDup]
  have belongs : F.toFinset⊆(A∪B)∪C := by
    intro e he
    obtain ⟨inPairs,edge⟩ := List.mem_filter.mp (List.mem_toFinset.mp he)
    have correct : canon e.1 e.2=e := by
      have ordered := (edgePairs_lt_of_mem inPairs).le
      rw [canon,ite_eq_left ordered]
    obtain ⟨i,k,same⟩ := admits_only_short H edges cross excess e.1 e.2 (of_decide_eq_true edge)
    rw [correct] at same
    fin_cases k
    · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_image.mpr ⟨i,Finset.mem_univ _,same.symm⟩))
    · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨i,Finset.mem_univ _,same.symm⟩))
    refine Finset.mem_union_right _ (Finset.mem_image.mpr ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩,same.symm⟩)
    have hit : EdgePresent H (canon i (cycleStep i 3)) := same ▸ (of_decide_eq_true edge : EdgePresent H e)
    unfold canon EdgePresent at hit
    split at hit
    · exact hit
    exact H.symmetric hit
  have cap := ((Finset.card_union_le A B).trans (Nat.add_le_add aBudget bBudget))
  have paid := (Finset.card_le_card belongs).trans ((Finset.card_union_le _ _).trans (Nat.add_le_add cap cBudget))
  rw [←count] at paid
  exact (Nat.not_lt_of_ge paid) excess

#print axioms hamiltonian_cap
end Erdos556External.C7HamiltonianThirteen
