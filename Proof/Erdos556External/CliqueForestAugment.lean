module
import all Erdos556External.CliqueWitnessForest

/-! Private #556, Christian Hissibini. Necessary actual augmentation
for the bounded maximal insertion forest. Two different component heads
and a fresh eligible exterior vertex are joined into one component.
All clique vertices and old witnesses are retained. No graph enumeration.
-/
namespace Erdos556External.CliqueForestAugment
open Erdos556 Erdos556Splices CliqueWitnessForest
set_option autoImplicit false

theorem select_two {N : Nat} (chunks : List (List (Fin N))) (p q : List (Fin N))
    (pIn : p∈chunks) (qIn : q∈chunks) (different : p≠q) :
    ∃ rest : List (List (Fin N)),chunks.Perm (p::q::rest) := by
  classical
  have qRemaining : q∈chunks.erase p := (List.mem_erase_of_ne different.symm).mpr qIn
  exact ⟨(chunks.erase p).erase q,
    (List.perm_cons_erase pIn).trans ((List.perm_cons_erase qRemaining).cons p)⟩

theorem augment {N j : Nat} (colour : EdgeColouring N)
    (symmetric : ∀ x y,colour x y=colour y x) (c : Fin 3)
    (C eligible : List (Fin N)) (F : Forest colour c C eligible j)
    (p q : List (Fin N)) (pIn : p∈F.components) (qIn : q∈F.components)
    (x y w : Fin N) (pHead : p.head?=some x) (qHead : q.head?=some y) (xy : x≠y)
    (wEligible : w∈eligible) (wOutside : w∉C) (wFresh : w∉F.witnesses)
    (first : colour w x=c) (last : colour w y=c) :
    Nonempty (Forest colour c C eligible (j+1)) := by
  classical
  have different : p≠q := by
    intro same
    subst q
    exact xy (Option.some.inj (pHead.symm.trans qHead))
  obtain ⟨rest,reorder⟩ := select_two F.components p q pIn qIn different
  have restIn : ∀ r∈rest,r∈F.components := by
    intro r hr
    exact reorder.mem_iff.mpr (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hr))
  have pNE := F.nonempty p pIn
  have qNE := F.nonempty q qIn
  let whole := p.reverse++[w]++q
  have reverseGood := reverse_chain
    (fun a b (h : colour a b=c) => (symmetric b a).trans h) p (F.chains p pIn)
  have reverseLast : p.reverse.getLast?=some x := by simpa only [List.getLast?_reverse] using pHead
  have start := joinChain reverseGood (.single w) reverseLast rfl ((symmetric x w).trans first)
  have endOfStart : (p.reverse++[w]).getLast?=some w := by rw [List.getLast?_append];rfl
  have wholeChain : Chain (fun a b => colour a b=c) whole :=
    joinChain start (F.chains q qIn) endOfStart qHead last
  have wholeNE : whole≠[] := by
    intro empty
    have h:=congrArg List.length empty
    simp only [whole,List.length_append,List.length_cons,List.length_nil] at h
    omega
  let a := p.getLast pNE
  let b := q.getLast qNE
  have pLast : p.getLast?=some a := List.getLast?_eq_some_getLast _
  have qLast : q.getLast?=some b := List.getLast?_eq_some_getLast _
  have wholeFirst : whole.head?=some a := by
    simp only [whole,List.head?_append,List.head?_reverse,pLast,Option.some_or]
  have wholeLast : whole.getLast?=some b := by
    rw [List.getLast?_append,qLast]
    rfl
  have aIn : a∈C := F.endpoints p pIn a (Or.inr pLast)
  have bIn : b∈C := F.endpoints q qIn b (Or.inr qLast)
  have moved : (whole++rest.flatten).Perm ((p++q++rest.flatten)++[w]) := by
    have aa : (whole++rest.flatten).Perm (p++([w]++(q++rest.flatten))) := by
      simpa only [whole,List.append_assoc] using (List.reverse_perm p).append_right ([w]++q++rest.flatten)
    have bb : (p++([w]++(q++rest.flatten))).Perm ((p++q++rest.flatten)++[w]) := by
      simpa only [List.append_assoc] using (List.perm_append_comm (l₁:=[w]) (l₂:=q++rest.flatten)).append_left p
    exact aa.trans bb
  have reorderedFlat : F.components.flatten.Perm (p++q++rest.flatten) := by
    simpa only [List.flatten_cons,List.append_assoc] using reorder.flatten
  have allVertices : (whole::rest).flatten.Perm (C++(F.witnesses++[w])) := by
    have h:=moved.trans ((reorderedFlat.symm.trans F.vertices).append_right [w])
    simpa only [List.flatten_cons,List.append_assoc] using h
  have fresh : w∉C++F.witnesses := by
    intro member
    exact (List.mem_append.mp member).elim wOutside wFresh
  have allND : (C++(F.witnesses++[w])).Nodup := by
    have apart : Disjoint (C++F.witnesses) [w] := by
      intro z hz v hv same
      have value : v=w := by simpa using hv
      exact fresh ((same.trans value) ▸ hz)
    have nd : ((C++F.witnesses)++[w]).Nodup := List.nodup_append.mpr ⟨F.distinct,by simp,apart⟩
    simpa only [List.append_assoc] using nd
  have componentCount := F.componentOrder
  have oldCount:=reorder.length_eq
  simp only [List.length_cons] at oldCount
  refine ⟨{
    witnesses := F.witnesses++[w]
    witnessOrder := by simp only [List.length_append,List.length_singleton,F.witnessOrder]
    witnessEligible := ?_
    distinct := allND
    components := whole::rest
    nonempty := ?_
    chains := ?_
    endpoints := ?_
    vertices := allVertices
    componentOrder := by simp only [List.length_cons];omega }⟩
  · intro z hz
    rcases List.mem_append.mp hz with old|new
    · exact F.witnessEligible old
    · have value : z=w := by simpa using new
      simpa only [value] using wEligible
  · intro r hr
    rcases List.mem_cons.mp hr with same|later
    · exact same ▸ wholeNE
    · exact F.nonempty r (restIn r later)
  · intro r hr
    rcases List.mem_cons.mp hr with same|later
    · exact same ▸ wholeChain
    · exact F.chains r (restIn r later)
  · intro r hr z hz
    rcases List.mem_cons.mp hr with same|later
    · subst r
      rcases hz with head|tail
      · have equal : a=z := Option.some.inj (wholeFirst.symm.trans head)
        exact equal ▸ aIn
      · have equal : b=z := Option.some.inj (wholeLast.symm.trans tail)
        exact equal ▸ bIn
    · exact F.endpoints r (restIn r later) z hz

#print axioms Erdos556External.CliqueForestAugment.select_two
#print axioms Erdos556External.CliqueForestAugment.augment
end Erdos556External.CliqueForestAugment
