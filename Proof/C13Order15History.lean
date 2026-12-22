module
public meta import Lean.PrivateName
import all C13ShortContraction
import all C13Order15DeletionBudget

/-! Christian Hissibini, private. Two low-degree vertices at the end
of the two selected contractions give the forbidden deletion budget
on the original graph of order fifteen. -/
namespace Erdos556External.C13Order15History

open SimpleGraph RamseyC9 C13StabilityRecruitment C13ShortContraction
open C13ContractibleEdge (contracted)
open ActualOddBase (labelled)
open scoped Classical
set_option autoImplicit false

private theorem row_le {V W : Type} [Fintype V] [Fintype W]
    (G : SimpleGraph V) (H : SimpleGraph W) (f : W ↪ V)
    (preserves : ∀ x y,G.Adj (f x) (f y) → H.Adj x y)
    (host : List (Fin (Fintype.card V))) (once : host.Nodup)
    (hosted : ∀ i∈host,∃ x : W,f x=(Fintype.equivFin V).symm i) (v : W) :
    (labelled G).degreeIn host ((Fintype.equivFin V) (f v))≤(H.neighborSet v).ncard := by
  classical
  let e := Fintype.equivFin V
  let key := e (f v)
  let S := (host.filter (fun i=>decide ((labelled G).Adj key i))).toFinset
  have witness (i : ↥S) : ∃ x : W,f x=e.symm i.val :=
    hosted i.val (by
      have mem := List.mem_toFinset.mp i.property
      exact (List.mem_filter.mp mem).1)
  let h (i : ↥S) : W := Classical.choose (witness i)
  have matchLabel (i : ↥S) : f (h i)=e.symm i.val := Classical.choose_spec (witness i)
  let raised (i : ↥S) : ↥(H.neighborFinset v) := by
    have mem := List.mem_toFinset.mp i.property
    have edge := of_decide_eq_true (List.mem_filter.mp mem).2
    have physical : G.Adj (f v) (f (h i)) := by
      rw [matchLabel]
      change G.Adj (e.symm (e (f v))) (e.symm i.val) at edge
      rwa [Equiv.symm_apply_apply] at edge
    exact ⟨h i,(H.mem_neighborFinset _ _).mpr (preserves v (h i) physical)⟩
  have injective : Function.Injective raised := by
    intro i j same
    have physical : h i=h j := congrArg Subtype.val same
    exact Subtype.ext (e.symm.injective ((matchLabel i).symm.trans ((congrArg f physical).trans (matchLabel j))))
  have count := Fintype.card_le_of_injective raised injective
  rw [Fintype.card_coe,Fintype.card_coe] at count
  unfold S at count
  rw [List.toFinset_card_of_nodup (once.filter _),←List.countP_eq_length_filter,←H.coe_neighborFinset,
    Set.ncard_coe_finset] at *
  exact count

macro "historyLabel%" name:ident : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `C13LabelledRim name.getId))

private theorem indexed_contradiction {n : Nat} (order : n=15) (G : Graph n)
    (connected : G.IsTwoConnected) (ceiling : ¬G.HasCycleAtLeast 13) (dense : 63<G.edgeCount)
    (a b c d : Fin n) (da : G.degreeIn (List.finRange n) a≤5)
    (db : G.degreeIn ((List.finRange n).erase a) b≤4)
    (dc : G.degreeIn (((List.finRange n).erase a).erase b) c≤3)
    (dd : G.degreeIn ((((List.finRange n).erase a).erase b).erase c) d≤3)
    (bFree : b≠a) (cFree : c≠a ∧ c≠b) (dFree : d≠a ∧ d≠b ∧ d≠c) : False := by
  subst n
  exact C13Order15DeletionBudget.excludes_low_history G connected ceiling dense a b c d da db dc dd bFree cFree dFree

theorem excludes {V : Type} [Fintype V] (G : SimpleGraph V) (order : Fintype.card V=15)
    (connected : DeletionConnected G) (ceiling : CycleCeiling G) (dense : 63<G.edgeSet.ncard)
    (one : Step G) (two : Step (contracted G one.removed one.anchor))
    (c d : ↥({two.removed}ᶜ : Set ↥({one.removed}ᶜ : Set V))) (distinct : c≠d)
    (lowC : ((contracted (contracted G one.removed one.anchor) two.removed two.anchor).neighborSet c).ncard≤3)
    (lowD : ((contracted (contracted G one.removed one.anchor) two.removed two.anchor).neighborSet d).ncard≤3) :
    False := by
  classical
  let W := ↥({one.removed}ᶜ : Set V)
  let U := ↥({two.removed}ᶜ : Set W)
  let H := contracted G one.removed one.anchor
  let J := contracted H two.removed two.anchor
  let e := Fintype.equivFin V
  let a := e one.removed
  let b := e two.removed.val
  let p := e c.val.val
  let q := e d.val.val
  let L := List.finRange (Fintype.card V)
  let L₁ := L.erase a
  let L₂ := L₁.erase b
  let L₃ := L₂.erase p
  let first : W ↪ V := ⟨Subtype.val,Subtype.val_injective⟩
  let second : U ↪ V := ⟨fun w=>w.val.val,Subtype.val_injective.comp Subtype.val_injective⟩
  have preserveOne (x y : W) (edge : G.Adj (first x) (first y)) : H.Adj x y :=
    ⟨fun same=>edge.ne (congrArg Subtype.val same),Or.inl edge⟩
  have preserveTwo (x y : U) (edge : G.Adj (second x) (second y)) : J.Adj x y :=
    ⟨fun same=>edge.ne (congrArg (fun w : U=>w.val.val) same),Or.inl (preserveOne x.val y.val edge)⟩
  have row1 (i : Fin (Fintype.card V)) (mem : i∈L₁) : ∃ v : W,first v=e.symm i := by
    have ne := ((List.nodup_finRange _).mem_erase_iff.mp mem).1
    exact ⟨⟨e.symm i,fun same=>ne (by simpa [a,e] using congrArg e same)⟩,rfl⟩
  have row2 (i : Fin (Fintype.card V)) (mem : i∈L₂) : ∃ v : U,second v=e.symm i := by
    have data := (((List.nodup_finRange _).erase a).mem_erase_iff.mp mem)
    obtain ⟨u,same⟩ := row1 i data.2
    refine ⟨⟨u,?_⟩,same⟩
    intro eq
    change u.val=e.symm i at same
    have labels := congrArg e ((congrArg Subtype.val eq).symm.trans same)
    exact data.1 (by simpa [b,e] using labels.symm)
  have cInH : (H.neighborSet c.val).ncard≤4 := by
    have count := C13ContractionDegree.retained H two.removed two.anchor c
    change (H.neighborSet c.val).ncard≤(J.neighborSet c).ncard+1 at count
    change (J.neighborSet c).ncard≤3 at lowC
    omega
  have cInG : (G.neighborSet c.val.val).ncard≤5 := by
    have count := C13ContractionDegree.retained G one.removed one.anchor c.val
    change (G.neighborSet c.val.val).ncard≤(H.neighborSet c.val).ncard+1 at count
    omega
  have firstLow := (one.least_when_low ⟨c.val.val,cInG⟩ c.val.val).trans cInG
  have secondLeast (w : W) : (H.neighborSet two.removed).ncard≤(H.neighborSet w).ncard :=
    two.least_when_low ⟨c.val,by change (H.neighborSet c.val).ncard≤5;omega⟩ w
  have secondLow := (secondLeast c.val).trans cInH
  have firstRow : (labelled G).degreeIn L a≤5 := by
    calc
      _ = TwoPathExtension.degree G.Adj (e.symm a) := ActualOddBase.labelled_degree G a
      _ = (G.neighborSet one.removed).ncard := by
        rw [show e.symm a=one.removed from e.symm_apply_apply _,TwoPathExtension.degree]
        exact Nat.card_eq_fintype_card.symm
      _ ≤ 5 := firstLow
  have secondRow := (row_le G H first preserveOne L₁ ((List.nodup_finRange _).erase a) row1
    two.removed).trans secondLow
  have thirdRow := (row_le G J second preserveTwo L₂ (((List.nodup_finRange _).erase a).erase b) row2 c).trans lowC
  have fourthRow := (row_le G J second preserveTwo L₃ ((((List.nodup_finRange _).erase a).erase b).erase p)
    (fun i mem=>row2 i (List.erase_subset mem)) d).trans lowD
  have enough := SelectedDegreeBudget.labelled_edges G
  rw [←coe_edgeFinset,Set.ncard_coe_finset] at dense
  exact indexed_contradiction order (labelled G)
    ((historyLabel% Erdos556External.C13LabelledRim.two_connected) G (by omega) connected)
    ((historyLabel% Erdos556External.C13LabelledRim.no_long_cycle) G ceiling)
    (enough.symm ▸ dense) a b p q firstRow secondRow thirdRow fourthRow
    (fun eq=>two.removed.property (e.injective eq))
    ⟨fun eq=>c.val.property (e.injective eq),fun eq=>c.property (Subtype.ext (e.injective eq))⟩
    ⟨fun eq=>d.val.property (e.injective eq),fun eq=>d.property (Subtype.ext (e.injective eq)),
      fun eq=>distinct (Subtype.ext (Subtype.ext (e.injective eq.symm)))⟩

#print axioms excludes
end Erdos556External.C13Order15History
