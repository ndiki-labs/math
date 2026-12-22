module
import all C14Tally
import all C14GeomBase

namespace Erdos556External.C14NetworkInnerA
open SimpleGraph Erdos556.OddWindows PathExtension TwoPathExtension
open ThreeSegmentFan (Exterior)
open PathDoubleSweep (contacts)
open C14Route C14Tally
open scoped BigOperators
set_option autoImplicit false
set_option maxHeartbeats 15000000
set_option maxRecDepth 32768
set_option synthInstance.maxSize 4096
universe u

def rows : Fin 6→Fin 7 := C14GeomBase.Center13.take
private def chord (k : Fin 5) : Fin 6 × Fin 6 :=
  match k.val with
  | 0 => (0, 2)
  | 1 => (0, 3)
  | 2 => (0, 4)
  | 3 => (1, 4)
  | _ => (1, 5)
private def known (mask : Fin 32) (i j : Fin 7) : Bool := decide (
  ((i=0 ∧ j=1) ∨ (i=1 ∧ j=0)) ∨
  ((i=1 ∧ j=2) ∨ (i=2 ∧ j=1)) ∨
  ((i=1 ∧ j=3) ∨ (i=3 ∧ j=1)) ∨
  ((i=2 ∧ j=3) ∨ (i=3 ∧ j=2)) ∨
  ((i=2 ∧ j=6) ∨ (i=6 ∧ j=2)) ∨
  ((i=3 ∧ j=4) ∨ (i=4 ∧ j=3)) ∨
  ((i=4 ∧ j=5) ∨ (i=5 ∧ j=4)) ∨
  (mask.val.testBit 0=true ∧ ((i=0 ∧ j=2) ∨ (i=2 ∧ j=0))) ∨
  (mask.val.testBit 1=true ∧ ((i=0 ∧ j=3) ∨ (i=3 ∧ j=0))) ∨
  (mask.val.testBit 2=true ∧ ((i=0 ∧ j=4) ∨ (i=4 ∧ j=0))) ∨
  (mask.val.testBit 3=true ∧ ((i=1 ∧ j=4) ∨ (i=4 ∧ j=1))) ∨
  (mask.val.testBit 4=true ∧ ((i=1 ∧ j=5) ∨ (i=5 ∧ j=1))))
private def permit (mask : Fin 32) (r : Fin 6) (s : Fin 6) : Bool :=
  let i := (rows r).val
  let j := s.val
  decide (i≠j ∧
    (i<6 ∨ (i=6 ∧ j=2)) ∧
    (((i=0 ∧ j=2) ∨ (i=2 ∧ j=0))→mask.val.testBit 0=true) ∧
    (((i=0 ∧ j=3) ∨ (i=3 ∧ j=0))→mask.val.testBit 1=true) ∧
    (((i=0 ∧ j=4) ∨ (i=4 ∧ j=0))→mask.val.testBit 2=true) ∧
    (((i=1 ∧ j=4) ∨ (i=4 ∧ j=1))→mask.val.testBit 3=true) ∧
    (((i=1 ∧ j=5) ∨ (i=5 ∧ j=1))→mask.val.testBit 4=true))
private def rules (mask : Fin 32) (i j : Fin 6) : Nat :=
  #[
    #[0,353142209,0,0,0,5650028994,0,0,0,0,0,5650357314,0,0,0,354207809,0,5651662914,0,0,0,0,366004289,354256961,0,0,0,0,0,366513217,0,0,0,0,0,0],
    #[0,353142209,0,0,0,5650028994,0,0,353223809,354176129,0,5650357314,0,0,0,354207809,0,5651662914,0,0,0,0,366004289,354256961,0,0,0,0,0,366513217,0,0,0,0,0,0],
    #[0,353142209,0,0,0,5650028994,0,0,0,354175169,0,5650357314,0,0,0,354207809,0,5651662914,0,0,0,0,366004289,354256961,0,0,0,0,0,366513217,0,0,0,0,0,0],
    #[0,353142209,0,0,0,5650028994,0,0,353223809,354176129,0,5650357314,0,0,0,354207809,0,5651662914,0,0,0,0,366004289,354256961,0,0,0,0,0,366513217,0,0,0,0,0,0],
    #[0,353142209,0,0,0,5650028994,0,0,0,0,365202689,5650357314,0,0,0,354207809,0,5651662914,0,0,0,0,366004289,354256961,0,0,0,0,0,366513217,0,0,0,0,0,0],
    #[0,353142209,0,0,0,5650028994,0,0,353223809,354176129,365202689,5650357314,0,0,0,354207809,0,5651662914,0,0,0,0,366004289,354256961,0,0,0,0,0,366513217,0,0,0,0,0,0],
    #[0,353142209,0,0,0,5650028994,0,0,0,354175169,365202689,5650357314,0,0,0,354207809,0,5651662914,0,0,0,0,366004289,354256961,0,0,0,0,0,366513217,0,0,0,0,0,0],
    #[0,353142209,0,0,0,5650028994,0,0,353223809,354176129,365202689,5650357314,0,0,0,354207809,0,5651662914,0,0,0,0,366004289,354256961,0,0,0,0,0,366513217,0,0,0,0,0,0],
    #[0,353142209,352619969,0,0,5650028994,0,0,0,0,0,5650357314,0,0,0,354207809,0,5651662914,0,0,0,0,366004289,354256961,0,0,0,0,0,366513217,0,0,0,0,0,0],
    #[0,353142209,352619969,0,0,5650028994,0,0,353223809,354176129,365235329,5650357314,0,0,0,354207809,365757569,5651662914,0,0,0,0,366004289,354256961,0,0,0,0,0,366513217,0,0,0,0,0,0],
    #[0,353142209,352619969,0,0,5650028994,0,0,0,354175169,0,5650357314,0,0,0,354207809,0,5651662914,0,0,0,0,366004289,354256961,0,0,0,0,0,366513217,0,0,0,0,0,0],
    #[0,353142209,352619969,0,0,5650028994,0,0,353223809,354176129,365235329,5650357314,0,0,0,354207809,365757569,5651662914,0,0,0,0,366004289,354256961,0,0,0,0,0,366513217,0,0,0,0,0,0],
    #[0,353142209,352619969,0,0,5650028994,0,0,0,0,365202689,5650357314,0,0,0,354207809,365724929,5651662914,0,0,0,0,366004289,354256961,0,0,0,0,0,366513217,0,0,0,0,0,0],
    #[0,353142209,352619969,0,0,5650028994,0,0,353223809,354176129,365235329,5650357314,0,0,0,354207809,365757569,5651662914,0,0,0,0,366004289,354256961,0,0,0,0,0,366513217,0,0,0,0,0,0],
    #[0,353142209,352619969,0,0,5650028994,0,0,0,354175169,365202689,5650357314,0,0,0,354207809,365724929,5651662914,0,0,0,0,366004289,354256961,0,0,0,0,0,366513217,0,0,0,0,0,0],
    #[0,353142209,352619969,0,0,5650028994,0,0,353223809,354176129,365235329,5650357314,0,0,0,354207809,365757569,5651662914,0,0,0,0,366004289,354256961,0,0,0,0,0,366513217,0,0,0,0,0,0],
    #[0,353142209,0,340316609,0,5650028994,0,0,0,0,0,5650357314,0,0,0,354207809,0,5651662914,0,0,0,0,366004289,354256961,0,0,0,0,0,366513217,0,0,0,0,0,0],
    #[0,353142209,0,340316609,0,5650028994,0,0,353223809,354176129,0,5650357314,0,0,0,354207809,0,5651662914,0,0,0,0,366004289,354256961,0,0,0,0,0,366513217,0,0,0,0,0,0],
    #[0,353142209,0,340316609,0,5650028994,0,0,0,354175169,0,5650357314,0,0,0,354207809,0,5651662914,0,0,0,0,366004289,354256961,0,0,0,0,0,366513217,0,0,0,0,0,0],
    #[0,353142209,0,340316609,0,5650028994,0,0,353223809,354176129,0,5650357314,0,0,0,354207809,0,5651662914,0,0,0,0,366004289,354256961,0,0,0,0,0,366513217,0,0,0,0,0,0],
    #[0,353142209,0,340316609,0,5650028994,0,0,0,0,365202689,5650357314,0,0,0,354207809,0,5651662914,0,0,0,0,366004289,354256961,0,0,0,0,0,366513217,0,0,0,0,0,0],
    #[0,353142209,0,340316609,0,5650028994,0,0,353223809,354176129,365202689,5650357314,0,0,0,354207809,0,5651662914,0,0,0,0,366004289,354256961,0,0,0,0,0,366513217,0,0,0,0,0,0],
    #[0,353142209,0,340316609,0,5650028994,0,0,0,354175169,365202689,5650357314,0,0,0,354207809,0,5651662914,0,0,0,0,366004289,354256961,0,0,0,0,0,366513217,0,0,0,0,0,0],
    #[0,353142209,0,340316609,0,5650028994,0,0,353223809,354176129,365202689,5650357314,0,0,0,354207809,0,5651662914,0,0,0,0,366004289,354256961,0,0,0,0,0,366513217,0,0,0,0,0,0],
    #[0,353142209,352619969,340316609,0,5650028994,0,0,0,0,0,5650357314,0,0,0,354207809,0,5651662914,0,0,0,0,366004289,354256961,0,0,0,0,0,366513217,0,0,0,0,0,0],
    #[0,353142209,352619969,340316609,0,5650028994,0,0,353223809,354176129,365235329,5650357314,0,0,0,354207809,365757569,5651662914,0,0,0,0,366004289,354256961,0,0,0,0,0,366513217,0,0,0,0,0,0],
    #[0,353142209,352619969,340316609,0,5650028994,0,0,0,354175169,0,5650357314,0,0,0,354207809,0,5651662914,0,0,0,0,366004289,354256961,0,0,0,0,0,366513217,0,0,0,0,0,0],
    #[0,353142209,352619969,340316609,0,5650028994,0,0,353223809,354176129,365235329,5650357314,0,0,0,354207809,365757569,5651662914,0,0,0,0,366004289,354256961,0,0,0,0,0,366513217,0,0,0,0,0,0],
    #[0,353142209,352619969,340316609,0,5650028994,0,0,0,0,365202689,5650357314,0,0,0,354207809,365724929,5651662914,0,0,0,0,366004289,354256961,0,0,0,0,0,366513217,0,0,0,0,0,0],
    #[0,353142209,352619969,340316609,0,5650028994,0,0,353223809,354176129,365235329,5650357314,0,0,0,354207809,365757569,5651662914,0,0,0,0,366004289,354256961,0,0,0,0,0,366513217,0,0,0,0,0,0],
    #[0,353142209,352619969,340316609,0,5650028994,0,0,0,354175169,365202689,5650357314,0,0,0,354207809,365724929,5651662914,0,0,0,0,366004289,354256961,0,0,0,0,0,366513217,0,0,0,0,0,0],
    #[0,353142209,352619969,340316609,0,5650028994,0,0,353223809,354176129,365235329,5650357314,0,0,0,354207809,365757569,5651662914,0,0,0,0,366004289,354256961,0,0,0,0,0,366513217,0,0,0,0,0,0]
  ][mask.val]?.bind (fun r=>r[6*i.val+j.val]?) |>.getD 0

private theorem valid : ∀ mask : Fin 32,ValidTable rows (known mask) (rules mask) := by
  decide +kernel
private theorem charge : ∀ mask : Fin 32,Affordable rows (permit mask) (rules mask) 26 := by
  decide +kernel

open scoped Classical
theorem bill {V : Type u} [Fintype V] {δ : Nat} (G : SimpleGraph V)
    (minimum : ∀ x,δ≤degree G.Adj x)
    (P : Path G.Adj 12) (Q : Path G.Adj 6) (apart : ∀ i j,P.vertex i≠Q.vertex j)
    (absent : ¬OutsideExtension P Q) (missing : ¬C16Shift.Target (G:=G) P Q apart)
    (v : Fin 7→V) (once : Function.Injective v)
    (base : ∀ (i : Fin 7) (j : Fin 6),i.val=j.val→v i=Q.vertex j)
    (out : ∀ i j,P.vertex i≠v j)
    (active : Exterior P Q apart→Prop)
    (used : ∀ i (z : Exterior P Q apart),G.Adj (v (rows i)) z.val.val → active z)
    (fresh : ∀ z : Exterior P Q apart,active z→∀ i,v i≠z.val.val)
    (ready : ∀ z : Exterior P Q apart, ∃ a : Fin 6,∀ i,G.Adj (v (rows i)) z.val.val →
      G.Adj (v (rows a)) z.val.val ∧ (a < i → eligible rows a i) ∧ (i<a → eligible rows i a))
    (yes13 : G.Adj (v 1) (v 3))
    (yes26 : G.Adj (v 2) (v 6))
    (clean : ∀ (a : Fin 7) (b : Fin 6),G.Adj (v a) (Q.vertex b)→(a.val<6 ∨ (a.val=6 ∧ b.val=2)))
    : 6*δ ≤ (∑ i : Fin 6,contacts P (v (rows i)))+
      Fintype.card {z : Exterior P Q apart // active z}+26 := by
  let flags (i : Fin 5) := decide (G.Adj (Q.vertex (chord i).1) (Q.vertex (chord i).2))
  obtain ⟨mask,bits⟩ := options (by decide) flags
  have sound (i j : Fin 7) (hit : known mask i j=true) : G.Adj (v i) (v j) := by
    rcases of_decide_eq_true hit with (⟨rfl,rfl⟩|⟨rfl,rfl⟩)|(⟨rfl,rfl⟩|⟨rfl,rfl⟩)|(⟨rfl,rfl⟩|⟨rfl,rfl⟩)|(⟨rfl,rfl⟩|⟨rfl,rfl⟩)|(⟨rfl,rfl⟩|⟨rfl,rfl⟩)|(⟨rfl,rfl⟩|⟨rfl,rfl⟩)|(⟨rfl,rfl⟩|⟨rfl,rfl⟩)|⟨bit,which⟩|⟨bit,which⟩|⟨bit,which⟩|⟨bit,which⟩|⟨bit,which⟩
    · rw [base 0 0 rfl,base 1 1 rfl]
      exact C16Rows.forward Q _ _ rfl
    · rw [base 0 0 rfl,base 1 1 rfl]
      exact (C16Rows.forward Q 0 1 rfl).symm
    · rw [base 1 1 rfl,base 2 2 rfl]
      exact C16Rows.forward Q _ _ rfl
    · rw [base 1 1 rfl,base 2 2 rfl]
      exact (C16Rows.forward Q 1 2 rfl).symm
    · exact yes13
    · exact yes13.symm
    · rw [base 2 2 rfl,base 3 3 rfl]
      exact C16Rows.forward Q _ _ rfl
    · rw [base 2 2 rfl,base 3 3 rfl]
      exact (C16Rows.forward Q 2 3 rfl).symm
    · exact yes26
    · exact yes26.symm
    · rw [base 3 3 rfl,base 4 4 rfl]
      exact C16Rows.forward Q _ _ rfl
    · rw [base 3 3 rfl,base 4 4 rfl]
      exact (C16Rows.forward Q 3 4 rfl).symm
    · rw [base 4 4 rfl,base 5 5 rfl]
      exact C16Rows.forward Q _ _ rfl
    · rw [base 4 4 rfl,base 5 5 rfl]
      exact (C16Rows.forward Q 4 5 rfl).symm
    · have matched : mask.val.testBit 0=decide (G.Adj (Q.vertex 0) (Q.vertex 2)) := bits 0
      have edge : G.Adj (Q.vertex 0) (Q.vertex 2) := of_decide_eq_true (matched.symm.trans bit)
      rcases which with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
      · rw [base 0 0 rfl,base 2 2 rfl];exact edge
      rw [base 0 0 rfl,base 2 2 rfl];exact edge.symm
    · have matched : mask.val.testBit 1=decide (G.Adj (Q.vertex 0) (Q.vertex 3)) := bits 1
      have edge : G.Adj (Q.vertex 0) (Q.vertex 3) := of_decide_eq_true (matched.symm.trans bit)
      rcases which with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
      · rw [base 0 0 rfl,base 3 3 rfl];exact edge
      rw [base 0 0 rfl,base 3 3 rfl];exact edge.symm
    · have matched : mask.val.testBit 2=decide (G.Adj (Q.vertex 0) (Q.vertex 4)) := bits 2
      have edge : G.Adj (Q.vertex 0) (Q.vertex 4) := of_decide_eq_true (matched.symm.trans bit)
      rcases which with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
      · rw [base 0 0 rfl,base 4 4 rfl];exact edge
      rw [base 0 0 rfl,base 4 4 rfl];exact edge.symm
    · have matched : mask.val.testBit 3=decide (G.Adj (Q.vertex 1) (Q.vertex 4)) := bits 3
      have edge : G.Adj (Q.vertex 1) (Q.vertex 4) := of_decide_eq_true (matched.symm.trans bit)
      rcases which with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
      · rw [base 1 1 rfl,base 4 4 rfl];exact edge
      rw [base 1 1 rfl,base 4 4 rfl];exact edge.symm
    · have matched : mask.val.testBit 4=decide (G.Adj (Q.vertex 1) (Q.vertex 5)) := bits 4
      have edge : G.Adj (Q.vertex 1) (Q.vertex 5) := of_decide_eq_true (matched.symm.trans bit)
      rcases which with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
      · rw [base 1 1 rfl,base 5 5 rfl];exact edge
      rw [base 1 1 rfl,base 5 5 rfl];exact edge.symm
  have possible (r : Fin 6) (s : Fin 6) (hit : G.Adj (v (rows r)) (Q.vertex s)) :
      permit mask r s=true := by
    have rel (a b : Fin 6)
        (eq : ((rows r).val=a.val ∧ s.val=b.val) ∨ ((rows r).val=b.val ∧ s.val=a.val)) :
        G.Adj (Q.vertex a) (Q.vertex b) := by
      rcases eq with ⟨left,right⟩|⟨left,right⟩
      · rw [base _ _ left,show s=b from Fin.ext right] at hit
        exact hit
      rw [base _ _ left,show s=a from Fin.ext right] at hit
      exact hit.symm
    apply decide_eq_true
    refine ⟨?_,clean _ _ hit,?_,?_,?_,?_,?_⟩
    · intro same
      rw [base _ _ same] at hit
      exact G.irrefl hit
    · intro which
      have matched : mask.val.testBit 0=decide (G.Adj (Q.vertex 0) (Q.vertex 2)) := bits 0
      exact matched.trans (decide_eq_true (rel 0 2 which))
    · intro which
      have matched : mask.val.testBit 1=decide (G.Adj (Q.vertex 0) (Q.vertex 3)) := bits 1
      exact matched.trans (decide_eq_true (rel 0 3 which))
    · intro which
      have matched : mask.val.testBit 2=decide (G.Adj (Q.vertex 0) (Q.vertex 4)) := bits 2
      exact matched.trans (decide_eq_true (rel 0 4 which))
    · intro which
      have matched : mask.val.testBit 3=decide (G.Adj (Q.vertex 1) (Q.vertex 4)) := bits 3
      exact matched.trans (decide_eq_true (rel 1 4 which))
    · intro which
      have matched : mask.val.testBit 4=decide (G.Adj (Q.vertex 1) (Q.vertex 5)) := bits 4
      exact matched.trans (decide_eq_true (rel 1 5 which))
  exact C14Tally.score G minimum P Q apart absent missing (by decide) v once base out rows
    (known mask) (permit mask) (rules mask) sound possible (valid mask) (charge mask) active used fresh ready

#print axioms bill
end Erdos556External.C14NetworkInnerA
