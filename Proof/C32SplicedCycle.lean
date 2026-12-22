module
import all C32SpliceFans
import all C32PartialCycleClosure

namespace Erdos556External.C32SplicedCycle
open SimpleGraph C32SpliceFans
set_option autoImplicit false
universe u

def Shape (q r k : Nat) : Prop :=
  (q=14 ∧ r=16 ∧ k=2) ∨ (q=15 ∧ r=15 ∧ k=2) ∨
    (q=16 ∧ r=14 ∧ k=2) ∨ (q=15 ∧ r=16 ∧ k=1) ∨
    (q=16 ∧ r=15 ∧ k=1) ∨ (q=17 ∧ r=14 ∧ k=1)

instance (q r k : Nat) : Decidable (Shape q r k) := by unfold Shape; infer_instance

theorem total {q r k : Nat} (shape : Shape q r k) : q+r+k=32 := by
  rcases shape with h|h|h|h|h|h <;> omega

theorem insert_count {q r k : Nat} (shape : Shape q r k) : k=1 ∨ k=2 := by
  rcases shape with h|h|h|h|h|h <;> omega

private def path (q r k : Nat) (shared : Bool) : List Nat :=
  let joins := if shared then [[q,q+r,q+1,q+r+1,q+2]]
    else (List.range k).map (fun i=>[q+2*i,q+r+i,q+2*i+1])
  let used := if shared then 3 else 2*k
  let single := (List.range (r-used)).map (fun i=>[q+used+i])
  let blocks := joins++single
  (blocks.zipIdx.flatMap fun (block,i)=>i::block) ++
    ((List.range (q-blocks.length)).map fun i=>blocks.length+i)

private def rim (q r k : Nat) (shared : Bool) (i : Fin 32) : Fin 32 :=
  ⟨((path q r k shared)[i.val]?.getD 0)%32, Nat.mod_lt _ (by decide)⟩

private def attachment (q r k : Nat) (shared : Bool) (i j : Fin 32) : Prop :=
  ∃ z : Fin k, i.val=q+r+z.val ∧ (j.val=q+slot shared z.val ∨ j.val=q+slot shared z.val+1)

private instance (q r k : Nat) (shared : Bool) (i j : Fin 32) : Decidable (attachment q r k shared i j) := by
  unfold attachment
  infer_instance

private def Allowed (q r k : Nat) (shared : Bool) (i j : Fin 32) : Prop :=
  (i.val<q ∧ j.val<q ∧ i≠j) ∨ (i.val<q ∧ q ≤ j.val ∧ j.val<q+r) ∨
    (j.val<q ∧ q ≤ i.val ∧ i.val<q+r) ∨ attachment q r k shared i j ∨ attachment q r k shared j i

private instance (q r k : Nat) (shared : Bool) (i j : Fin 32) : Decidable (Allowed q r k shared i j) := by
  unfold Allowed
  infer_instance

private def Verified (q r k : Nat) (shared : Bool) : Prop :=
  (∀ i j : Fin 32,rim q r k shared i=rim q r k shared j → i=j) ∧
    (∀ i : Fin 32, Allowed q r k shared (rim q r k shared i) (rim q r k shared (i+1)))

private instance (q r k : Nat) (shared : Bool) : Decidable (Verified q r k shared) := by
  unfold Verified
  infer_instance

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem verified {q r k : Nat} {shared : Bool} (shape : Shape q r k)
    (sharedOnly : shared=true → k=2) : Verified q r k shared := by
  rcases shape with ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩ <;>
    cases shared <;> first | exact (by have := sharedOnly rfl;omega) | decide +kernel

theorem cycle {V : Type u} {shared : Bool} (G : SimpleGraph V) (A S B : List V)
    (shape : Shape A.length S.length B.length) (once : (A++S++B).Nodup)
    (inside : ∀ a∈A,∀ b∈A,a≠b → G.Adj a b)
    (cross : ∀ a∈A,∀ b∈S,G.Adj a b)
    (room : 2*B.length ≤ S.length)
    (sharedOnly : shared=true → B.length=2)
    (fans : ∀ b : Fin B.length,
      G.Adj B[b.val] (S[slot shared b.val]'(by have h:=b.isLt;cases shared <;> simp [slot] <;> omega)) ∧
      G.Adj B[b.val] (S[slot shared b.val+1]'(by have h:=b.isLt;cases shared <;> simp [slot] <;> omega))) : C32PartialCycleClosure.CycleOrder G := by
  let q := A.length
  let r := S.length
  let k := B.length
  have count : q+r+k=32 := total shape
  let L := A++S++B
  have mass : L.length=32 := by simpa only [L,List.length_append] using total shape
  let point (i : Fin 32) := L[i.val]'(by rw [mass]; exact i.isLt)
  have point_inj : Function.Injective point := by
    intro i j same
    exact Fin.ext (once.eq_of_getElem_eq (by rw [mass]; exact i.isLt) (by rw [mass]; exact j.isLt) same)
  have pointA (i : Fin 32) (left : i.val<q) : point i=A[i.val] := by
    dsimp [point,L]
    rw [List.getElem_append_left (by rw [List.length_append]; omega),List.getElem_append_left left]
  have pointS (i : Fin 32) (left : q ≤ i.val) (right : i.val<q+r) :
      point i=S[i.val-q]'(by omega) := by
    dsimp [point,L]
    rw [List.getElem_append_left (by rw [List.length_append]; exact right),List.getElem_append_right left]
  have pointB (i : Fin 32) (left : q+r ≤ i.val) : point i=B[i.val-(q+r)]'(by have hi := i.isLt; omega) := by
    dsimp [point,L]
    rw [List.getElem_append_right (by rw [List.length_append]; exact left)]
    simp only [List.length_append,q,r]
  obtain ⟨onceRim,edge⟩ := verified shape sharedOnly
  refine ⟨point ∘ rim q r k shared,point_inj.comp onceRim,?_⟩
  have actual (i j : Fin 32) (link : Allowed q r k shared i j) : G.Adj (point i) (point j) := by
    have joined (i j : Fin 32) (link : attachment q r k shared i j) : G.Adj (point i) (point j) := by
      obtain ⟨z,zi,zj⟩ := link
      have range := z.isLt
      have slotFit : slot shared z.val+1<r := by
        change z.val<B.length at range
        change slot shared z.val+1<S.length
        cases shared <;> simp [slot] <;> omega
      have atB : point i=B[z.val] := by
        rw [pointB i (by omega)]
        congr 1
        omega
      rw [atB]
      rcases zj with first|second
      · have atS : point j=S[slot shared z.val]'(by cases shared <;> simp [slot] <;> omega) := by
          rw [pointS j (by omega) (by omega)]
          congr 1
          omega
        rw [atS]
        exact (fans z).1
      have atS : point j=S[slot shared z.val+1]'(by cases shared <;> simp [slot] <;> omega) := by
        rw [pointS j (by omega) (by omega)]
        congr 1
        omega
      rw [atS]
      exact (fans z).2
    rcases link with ⟨hi,hj,apart⟩|⟨hi,hj,hjr⟩|⟨hj,hi,hir⟩|link|link
    · have ne : point i≠point j := fun same=>apart (point_inj same)
      rw [pointA i hi,pointA j hj] at ne ⊢
      exact inside _ (List.getElem_mem _) _ (List.getElem_mem _) ne
    · rw [pointA i hi,pointS j hj hjr]
      exact cross _ (List.getElem_mem _) _ (List.getElem_mem _)
    · rw [pointA j hj,pointS i hi hir]
      exact (cross _ (List.getElem_mem _) _ (List.getElem_mem _)).symm
    · exact joined i j link
    exact (joined j i link).symm
  exact fun i=>actual _ _ (edge i)

#print axioms cycle
end Erdos556External.C32SplicedCycle
