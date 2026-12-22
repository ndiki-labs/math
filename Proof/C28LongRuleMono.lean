module
import all C28LongTree

namespace Erdos556External.C28LongRuleMono
open C28LongChordRoute (Chords Pair)
open C28LongRuleData C28LongTree
open C28ChordBounds (chord)
set_option autoImplicit false
universe u

private theorem route {q a d bits : Nat} {full small : Chords q} {attach : Fin a→Pair q}
    (sub : ∀ i j,small i j=true→full i j=true)
    (valid : C28LongChordRoute.Valid d bits small attach) :
    C28LongChordRoute.Valid d bits full attach := by
  refine ⟨valid.1,valid.2.1,valid.2.2.1,?_⟩
  intro j
  have old := valid.2.2.2 j
  generalize _left : C28LongChordRoute.orderSlot q a bits j.val=x at old ⊢
  generalize _right : C28LongChordRoute.orderSlot q a bits (j.val+1)=y at old ⊢
  rcases x with x|x <;> rcases y with y|y
  · exact sub x y old
  · exact old
  · exact old
  exact old

private theorem order {q bits : Nat} {full small : Chords q}
    (sub : ∀ i j,small i j=true→full i j=true)
    (valid : C28LongReorder.Valid bits small) : C28LongReorder.Valid bits full :=
  ⟨valid.1,valid.2.1,valid.2.2.1,fun j=>sub _ _ (valid.2.2.2 j)⟩

private theorem cluster {q : Nat} {full small : Chords q}
    (sub : ∀ i j,small i j=true→full i j=true)
    (C : Cluster q) (checked : C.valid small=true) : C.valid full=true := by
  simp only [Cluster.valid,Bool.and_eq_true,and_assoc] at checked ⊢
  obtain ⟨few,paid,clash,cover⟩ := checked
  refine ⟨few,?_,?_,cover⟩
  · apply List.all_eq_true.mpr
    intro e mem
    have h : C28LongReorder.Valid e.order small ∧
        C28LongReorder.NearPair e.order e.edge e.first e.last :=
      of_decide_eq_true (List.all_eq_true.mp paid e mem)
    exact decide_eq_true ⟨order sub h.1,h.2⟩
  apply List.all_eq_true.mpr
  intro e mem
  have h := of_decide_eq_true (List.all_eq_true.mp clash e mem)
  exact decide_eq_true ⟨h.1,h.2.1,route sub h.2.2⟩

theorem valid {q : Nat} {full small : Chords q} (sub : ∀ i j,small i j=true→full i j=true)
    (R : Rule q) (checked : R.valid small=true) : R.valid full=true := by
  simp only [Rule.valid,Bool.and_eq_true,and_assoc] at checked ⊢
  obtain ⟨sort,blocked,clusters,patterns⟩ := checked
  refine ⟨?_,?_,?_,patterns⟩
  · obtain ⟨o,strict,left,right,rows⟩ := of_decide_eq_true sort
    exact decide_eq_true ⟨order sub o,strict,left,right,rows⟩
  · apply List.all_eq_true.mpr
    intro e mem
    exact decide_eq_true (route sub (of_decide_eq_true (List.all_eq_true.mp blocked e mem)))
  apply List.all_eq_true.mpr
  intro C mem
  exact cluster sub C (List.all_eq_true.mp clusters C mem)

theorem from_mask {q required present : Nat} (R : Rule q)
    (checked : R.valid (chord required)=true) (sub : required &&& present=required) :
    R.valid (chord present)=true := by
  apply valid _ R checked
  intro i j old
  have both := Bool.and_eq_true_iff.mp old
  have needed := congrArg (fun mask : Nat=>mask.testBit (C28ChordBounds.index i j)) sub
  simp only [Nat.testBit_and] at needed
  have actual : present.testBit (C28ChordBounds.index i j)=true := by
    rwa [both.2,Bool.true_and] at needed
  exact Bool.and_eq_true_iff.mpr ⟨both.1,actual⟩

theorem basic_cached {q required present possible : Nat} (R : Rule q)
    (checked : R.valid (chord required)=true) (sub : required &&& present=required)
    (numeric : Numbers q possible R R.basicPCap) : Target.{u} q present possible :=
  of_basic R (from_mask R checked sub) numeric

#print axioms from_mask
#print axioms basic_cached
end Erdos556External.C28LongRuleMono
