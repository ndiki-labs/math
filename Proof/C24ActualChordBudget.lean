module
public meta import Lean.PrivateName
import all C24Q5ChordBudget
import all C24Q6ChordBudget
import all C32SparseFanScore

namespace Erdos556External.C24ActualChordBudget
open SimpleGraph Erdos556.OddWindows TwoPathExtension
open PathDoubleSweep (contacts)
open ThreeSegmentFan (Exterior)
open C24ChordBudgetData
open scoped Classical BigOperators
set_option autoImplicit false
universe u

macro "c24Index%" : term => pure (Lean.mkIdent (Lean.mkPrivateNameCore
  `C24ChordBudgetData `Erdos556External.C24ChordBudgetData.index))

private theorem index_sound {q k : Nat} (chords : Chords q) (i j : Fin (q+1))
    (hit : (c24Index%) chords i j=some k) :
    ∃ valid : k<chords.length,
      ((chords[k].1=i ∧ chords[k].2=j) ∨ (chords[k].1=j ∧ chords[k].2=i)) := by
  let check (edge : (Fin (q+1)×Fin (q+1))×Nat) : Bool :=
    decide ((edge.1.1=i ∧ edge.1.2=j) ∨ (edge.1.1=j ∧ edge.1.2=i))
  change ((chords.zipIdx.find? check).map Prod.snd)=some k at hit
  cases found : chords.zipIdx.find? check with
  | none => simp [found] at hit
  | some edge =>
    simp only [found,Option.map_some,Option.some.injEq] at hit
    obtain ⟨pair,pos⟩ := edge
    change pos=k at hit
    subst pos
    have mem := List.mem_of_find?_eq_some found
    obtain ⟨_,within,edge⟩ := List.mem_zipIdx mem
    have yes : check (pair,k)=true := List.find?_some found
    have correct : (pair.1=i ∧ pair.2=j) ∨ (pair.1=j ∧ pair.2=i) := by
      unfold check at yes
      exact of_decide_eq_true yes
    have limit : k<chords.length := by simpa only [Nat.zero_add] using within
    refine ⟨limit,?_⟩
    have aligned : pair=chords[k] := by simpa only [Nat.sub_zero] using edge
    change (pair.1=i ∧ pair.2=j) ∨ (pair.1=j ∧ pair.2=i) at correct
    rwa [aligned] at correct

private def encode {m : Nat} (flags : Fin m→Bool) : Nat :=
  ∑ i : Fin m, if flags i then 2^i.val else 0

private theorem encode5 (flags : Fin 5→Bool) : encode flags<32 ∧ ∀ i,(encode flags).testBit i.val=flags i := by
  revert flags
  decide +kernel

private theorem encode2 (flags : Fin 2→Bool) : encode flags<4 ∧ ∀ i,(encode flags).testBit i.val=flags i := by
  revert flags
  decide +kernel

private theorem agreement {V : Type u} {q mask : Nat} (G : SimpleGraph V) (Q : Path G.Adj (q+1))
    (chords : Chords q) (bits : ∀ t : Fin chords.length,
      mask.testBit t.val=decide (G.Adj (Q.vertex chords[t.val].1) (Q.vertex chords[t.val].2)))
    (i j : Fin (q+1)) {k : Nat} (hit : (c24Index%) chords i j=some k) :
    mask.testBit k=decide (G.Adj (Q.vertex i) (Q.vertex j)) := by
  obtain ⟨valid,directed⟩ := index_sound chords i j hit
  have encoded := bits ⟨k,valid⟩
  change mask.testBit k=decide (G.Adj (Q.vertex chords[k].1) (Q.vertex chords[k].2)) at encoded
  rcases directed with same|reverse
  · simpa only [same.1,same.2] using encoded
  have exchange : G.Adj (Q.vertex j) (Q.vertex i) ↔ G.Adj (Q.vertex i) (Q.vertex j) := ⟨fun e=>e.symm,fun e=>e.symm⟩
  simpa only [reverse.1,reverse.2,exchange] using encoded

private theorem real_edges {V : Type u} {q mask : Nat} (G : SimpleGraph V) (Q : Path G.Adj (q+1))
    (chords : Chords q) (bits : ∀ t : Fin chords.length,
      mask.testBit t.val=decide (G.Adj (Q.vertex chords[t.val].1) (Q.vertex chords[t.val].2))) :
    ∀ i j, known chords mask i j=true → G.Adj (Q.vertex i) (Q.vertex j) := by
  have step (i j : Fin (q+1)) (next : i.val+1=j.val) : G.Adj (Q.vertex i) (Q.vertex j) := by
    let k : Fin q := ⟨i.val,by have last:=j.isLt;omega⟩
    have left : k.castSucc=i := Fin.ext rfl
    have right : k.succ=j := Fin.ext next
    have edge := Q.step k
    change G.Adj (Q.vertex k.castSucc) (Q.vertex k.succ) at edge
    rwa [left,right] at edge
  intro i j fact
  unfold known at fact
  rcases Bool.or_eq_true_iff.mp fact with adjacent|observed
  · rcases of_decide_eq_true adjacent with forward|backward
    · exact step i j forward
    exact (step j i backward).symm
  cases lookup : (c24Index%) chords i j with
  | none => simp [lookup] at observed
  | some k =>
    have selected : mask.testBit k=true := by simpa only [lookup,Option.map_some,Option.getD_some] using observed
    exact of_decide_eq_true ((agreement G Q chords bits i j lookup).symm.trans selected)

private theorem possible_edges {V : Type u} {q mask : Nat} (G : SimpleGraph V) (Q : Path G.Adj (q+1))
    (chords : Chords q) (bits : ∀ t : Fin chords.length,
      mask.testBit t.val=decide (G.Adj (Q.vertex chords[t.val].1) (Q.vertex chords[t.val].2))) :
    ∀ i j, G.Adj (Q.vertex i) (Q.vertex j) → possible chords mask i j=true := by
  intro i j edge
  have separate : i≠j := fun same=>G.irrefl (same ▸ edge)
  unfold possible
  refine Bool.and_eq_true_iff.mpr ⟨decide_eq_true separate,?_⟩
  cases lookup : (c24Index%) chords i j with
  | none => simp [lookup]
  | some k =>
    have measured := (agreement G Q chords bits i j lookup).trans (decide_eq_true edge)
    simpa only [lookup,Option.map_some,Option.getD_some] using measured

theorem control {V : Type u} [Fintype V] {p q mask bound : Nat} (G : SimpleGraph V)
    (P : Path G.Adj (p+1)) (Q : Path G.Adj (q+1)) (apart : ∀ i j,P.vertex i≠Q.vertex j)
    (qPositive : 0<q) (detour : ¬OutsideExtension P Q) (chords : Chords q) (rules : Routes q)
    (bits : ∀ t : Fin chords.length,
      mask.testBit t.val=decide (G.Adj (Q.vertex chords[t.val].1) (Q.vertex chords[t.val].2)))
    (bill : Charge chords rules mask bound) (certified : ∀ i j, Valid chords rules mask i j)
    (unique : ∀ (i j : Fin q),i<j → ∀ (x y : Exterior P Q apart),
      G.Adj (Q.vertex i.castSucc) x.val.val → G.Adj (Q.vertex j.castSucc) x.val.val →
      G.Adj (Q.vertex i.castSucc) y.val.val → G.Adj (Q.vertex j.castSucc) y.val.val → x=y) :
    (∑ i : Fin q, contacts Q (Q.vertex i.castSucc)) +
      (∑ i : Fin q,Fintype.card {x : Exterior P Q apart // G.Adj (Q.vertex i.castSucc) x.val.val}) ≤
      Fintype.card (Exterior P Q apart)+bound := by
  classical
  let Z := Exterior P Q apart
  let line (i : Fin q) (x : Z) := G.Adj (Q.vertex i.castSucc) x.val.val
  let keep (ij : Fin q×Fin q) := decide (ij.1.val+1 < ij.2.val) && (route rules mask ij.1 ij.2).isNone
  have pair (i j : Fin q) (before : i<j) (x : Z) (left : line i x) (right : line j x) : keep (i,j)=true := by
    have apartFromNext : i.val+1<j.val := by
      change i.val<j.val at before
      by_contra! near
      exact ShortWindowDetours.no_lifted_extension P Q apart detour
        (CommonNeighborExtension.consecutive (edge:=outsideEdge P) (fun _ _ e=>e.symm)
          (liftOutside P Q apart) x.val x.property i.castSucc j.castSucc
          (by change i.val+1=j.val;omega) left.symm right.symm)
    apply Bool.and_eq_true_iff.mpr
    refine ⟨decide_eq_true apartFromNext,?_⟩
    change (route rules mask i j).isNone=true
    cases evidence : route rules mask i j with
    | none => rfl
    | some routeBits =>
      have checked := certified i j
      unfold Valid at checked
      rw [evidence] at checked
      exact (C28LongChordRoute.excludes_attach G P Q apart (known chords mask)
        (real_edges G Q chords bits) (i.castSucc,j.castSucc) checked detour x ⟨left,right⟩).elim
  have sumOutside := C32SparseFanScore.score qPositive line keep pair unique
  have individual (i : Fin q) : contacts Q (Q.vertex i.castSucc)≤
      Fintype.card {j : Fin (q+1) // possible chords mask i.castSucc j=true} := by
    let map (j : {j : Fin (q+1) // G.Adj (Q.vertex i.castSucc) (Q.vertex j)}) :
        {j : Fin (q+1) // possible chords mask i.castSucc j=true} :=
      ⟨j.val,possible_edges G Q chords bits _ _ j.property⟩
    change Fintype.card {j : Fin (q+1) // G.Adj (Q.vertex i.castSucc) (Q.vertex j)}≤_
    apply Fintype.card_le_of_injective map
    intro a b same
    apply Subtype.ext
    exact congrArg (fun x : {j : Fin (q+1) // possible chords mask i.castSucc j=true}=>x.val) same
  have sumInside := Finset.sum_le_sum (s:=(Finset.univ : Finset (Fin q))) (fun i _=>individual i)
  have agreementCount : Fintype.card {ij : Fin q×Fin q // ij.1 < ij.2 ∧ keep ij=true} =
      Fintype.card {ij : Fin q×Fin q // ij.1.val + 1 < ij.2.val ∧ (route rules mask ij.1 ij.2).isNone} := by
    apply Fintype.card_congr
    apply Equiv.subtypeEquivRight
    intro ij
    simp only [keep,Bool.and_eq_true_iff,decide_eq_true_eq]
    constructor
    · exact fun proof=>proof.2
    rintro ⟨before,present⟩
    refine ⟨?_,before,present⟩
    change ij.1.val < ij.2.val
    omega
  rw [agreementCount] at sumOutside
  dsimp only [line,Z] at sumOutside
  unfold Charge at bill
  omega

theorem five {V : Type u} [Fintype V] {p : Nat} (G : SimpleGraph V)
    (P : Path G.Adj (p+1)) (Q : Path G.Adj 6) (apart : ∀ i j,P.vertex i≠Q.vertex j)
    (detour : ¬OutsideExtension P Q)
    (unique : ∀ (i j : Fin 5),i<j → ∀ (x y : Exterior P Q apart),
      G.Adj (Q.vertex i.castSucc) x.val.val → G.Adj (Q.vertex j.castSucc) x.val.val →
      G.Adj (Q.vertex i.castSucc) y.val.val → G.Adj (Q.vertex j.castSucc) y.val.val → x=y) :
    (∑ i : Fin 5, contacts Q (Q.vertex i.castSucc)) +
      (∑ i : Fin 5,Fintype.card {x : Exterior P Q apart // G.Adj (Q.vertex i.castSucc) x.val.val}) ≤
      Fintype.card (Exterior P Q apart)+25 := by
  classical
  let flags (i : Fin 5) := decide (G.Adj (Q.vertex (chords5.get i).1) (Q.vertex (chords5.get i).2))
  obtain ⟨guard,knownBits⟩ := encode5 flags
  let mask : Fin 32 := ⟨encode flags,guard⟩
  exact control G P Q apart (by decide) detour chords5 rules5 knownBits (budget5 mask) (routes5 mask) unique

theorem six {V : Type u} [Fintype V] {p : Nat} (G : SimpleGraph V)
    (P : Path G.Adj (p+1)) (Q : Path G.Adj 7) (apart : ∀ i j,P.vertex i≠Q.vertex j)
    (detour : ¬OutsideExtension P Q)
    (unique : ∀ (i j : Fin 6),i<j → ∀ (x y : Exterior P Q apart),
      G.Adj (Q.vertex i.castSucc) x.val.val → G.Adj (Q.vertex j.castSucc) x.val.val →
      G.Adj (Q.vertex i.castSucc) y.val.val → G.Adj (Q.vertex j.castSucc) y.val.val → x=y) :
    (∑ i : Fin 6, contacts Q (Q.vertex i.castSucc)) +
      (∑ i : Fin 6,Fintype.card {x : Exterior P Q apart // G.Adj (Q.vertex i.castSucc) x.val.val}) ≤
      Fintype.card (Exterior P Q apart)+42 := by
  classical
  let flags (i : Fin 2) := decide (G.Adj (Q.vertex (chords6.get i).1) (Q.vertex (chords6.get i).2))
  obtain ⟨guard,knownBits⟩ := encode2 flags
  let mask : Fin 4 := ⟨encode flags,guard⟩
  exact control G P Q apart (by decide) detour chords6 rules6 knownBits (budget6 mask) (routes6 mask) unique

#print axioms five
#print axioms six
end Erdos556External.C24ActualChordBudget
