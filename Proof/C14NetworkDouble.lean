module
import all C14Tally
import all C14GeomPair

namespace Erdos556External.C14NetworkDouble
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

def rows : Fin 5→Fin 8 := C14GeomPair.Both.take
private def chord (k : Fin 2) : Fin 6 × Fin 6 :=
  match k.val with
  | 0 => (0, 3)
  | _ => (2, 4)
private def known (mask : Fin 4) (i j : Fin 8) : Bool := decide (
  ((i=0 ∧ j=1) ∨ (i=1 ∧ j=0)) ∨
  ((i=0 ∧ j=6) ∨ (i=6 ∧ j=0)) ∨
  ((i=1 ∧ j=2) ∨ (i=2 ∧ j=1)) ∨
  ((i=2 ∧ j=3) ∨ (i=3 ∧ j=2)) ∨
  ((i=2 ∧ j=7) ∨ (i=7 ∧ j=2)) ∨
  ((i=3 ∧ j=4) ∨ (i=4 ∧ j=3)) ∨
  ((i=4 ∧ j=5) ∨ (i=5 ∧ j=4)) ∨
  ((i=5 ∧ j=6) ∨ (i=6 ∧ j=5)) ∨
  (mask.val.testBit 0=true ∧ ((i=0 ∧ j=3) ∨ (i=3 ∧ j=0))) ∨
  (mask.val.testBit 1=true ∧ ((i=2 ∧ j=4) ∨ (i=4 ∧ j=2))))
private def permit (mask : Fin 4) (r : Fin 5) (s : Fin 6) : Bool :=
  let i := (rows r).val
  let j := s.val
  decide (i≠j ∧
    (i<6 ∨ (i=6 ∧ (j=0 ∨ j=5)) ∨ (i=7 ∧ j=2)) ∧
    (((i=0 ∧ j=3) ∨ (i=3 ∧ j=0))→mask.val.testBit 0=true) ∧
    (((i=2 ∧ j=4) ∨ (i=4 ∧ j=2))→mask.val.testBit 1=true))
private def rules (mask : Fin 4) (i j : Fin 5) : Nat :=
  #[
    #[0,0,0,5650276738,5650374722,0,0,354469953,362858561,5651941442,0,0,0,5806016578,354535489,0,0,0,0,362924097,0,0,0,0,0],
    #[0,0,354437313,362825921,5650374722,0,0,354469953,362858561,5651941442,0,0,0,5806016578,354535489,0,0,0,0,362924097,0,0,0,0,0],
    #[0,352903233,0,5650276738,5650374722,0,0,354469953,362858561,5651941442,0,0,0,5806016578,354535489,0,0,0,0,362924097,0,0,0,0,0],
    #[0,352903233,354437313,362825921,5650374722,0,0,354469953,362858561,5651941442,0,0,0,5806016578,354535489,0,0,0,0,362924097,0,0,0,0,0]
  ][mask.val]?.bind (fun r=>r[5*i.val+j.val]?) |>.getD 0

private theorem valid : ∀ mask : Fin 4,ValidTable rows (known mask) (rules mask) := by
  decide +kernel
private theorem charge : ∀ mask : Fin 4,Affordable rows (permit mask) (rules mask) 18 := by
  decide +kernel

open scoped Classical
theorem bill {V : Type u} [Fintype V] {δ : Nat} (G : SimpleGraph V)
    (minimum : ∀ x,δ≤degree G.Adj x)
    (P : Path G.Adj 12) (Q : Path G.Adj 6) (apart : ∀ i j,P.vertex i≠Q.vertex j)
    (absent : ¬OutsideExtension P Q) (missing : ¬C16Shift.Target (G:=G) P Q apart)
    (v : Fin 8→V) (once : Function.Injective v)
    (base : ∀ (i : Fin 8) (j : Fin 6),i.val=j.val→v i=Q.vertex j)
    (out : ∀ i j,P.vertex i≠v j)
    (active : Exterior P Q apart→Prop)
    (used : ∀ i (z : Exterior P Q apart),G.Adj (v (rows i)) z.val.val → active z)
    (fresh : ∀ z : Exterior P Q apart,active z→∀ i,v i≠z.val.val)
    (ready : ∀ z : Exterior P Q apart, ∃ a : Fin 5,∀ i,G.Adj (v (rows i)) z.val.val →
      G.Adj (v (rows a)) z.val.val ∧ (a < i → eligible rows a i) ∧ (i<a → eligible rows i a))
    (yes06 : G.Adj (v 0) (v 6))
    (yes27 : G.Adj (v 2) (v 7))
    (yes56 : G.Adj (v 5) (v 6))
    (clean : ∀ (a : Fin 8) (b : Fin 6),G.Adj (v a) (Q.vertex b)→(a.val<6 ∨ (a.val=6 ∧ (b.val=0 ∨ b.val=5)) ∨ (a.val=7 ∧ b.val=2)))
    : 5*δ ≤ (∑ i : Fin 5,contacts P (v (rows i)))+
      Fintype.card {z : Exterior P Q apart // active z}+18 := by
  let flags (i : Fin 2) := decide (G.Adj (Q.vertex (chord i).1) (Q.vertex (chord i).2))
  obtain ⟨mask,bits⟩ := options (by decide) flags
  have sound (i j : Fin 8) (hit : known mask i j=true) : G.Adj (v i) (v j) := by
    rcases of_decide_eq_true hit with (⟨rfl,rfl⟩|⟨rfl,rfl⟩)|(⟨rfl,rfl⟩|⟨rfl,rfl⟩)|(⟨rfl,rfl⟩|⟨rfl,rfl⟩)|(⟨rfl,rfl⟩|⟨rfl,rfl⟩)|(⟨rfl,rfl⟩|⟨rfl,rfl⟩)|(⟨rfl,rfl⟩|⟨rfl,rfl⟩)|(⟨rfl,rfl⟩|⟨rfl,rfl⟩)|(⟨rfl,rfl⟩|⟨rfl,rfl⟩)|⟨bit,which⟩|⟨bit,which⟩
    · rw [base 0 0 rfl,base 1 1 rfl]
      exact C16Rows.forward Q _ _ rfl
    · rw [base 0 0 rfl,base 1 1 rfl]
      exact (C16Rows.forward Q 0 1 rfl).symm
    · exact yes06
    · exact yes06.symm
    · rw [base 1 1 rfl,base 2 2 rfl]
      exact C16Rows.forward Q _ _ rfl
    · rw [base 1 1 rfl,base 2 2 rfl]
      exact (C16Rows.forward Q 1 2 rfl).symm
    · rw [base 2 2 rfl,base 3 3 rfl]
      exact C16Rows.forward Q _ _ rfl
    · rw [base 2 2 rfl,base 3 3 rfl]
      exact (C16Rows.forward Q 2 3 rfl).symm
    · exact yes27
    · exact yes27.symm
    · rw [base 3 3 rfl,base 4 4 rfl]
      exact C16Rows.forward Q _ _ rfl
    · rw [base 3 3 rfl,base 4 4 rfl]
      exact (C16Rows.forward Q 3 4 rfl).symm
    · rw [base 4 4 rfl,base 5 5 rfl]
      exact C16Rows.forward Q _ _ rfl
    · rw [base 4 4 rfl,base 5 5 rfl]
      exact (C16Rows.forward Q 4 5 rfl).symm
    · exact yes56
    · exact yes56.symm
    · have matched : mask.val.testBit 0=decide (G.Adj (Q.vertex 0) (Q.vertex 3)) := bits 0
      have edge : G.Adj (Q.vertex 0) (Q.vertex 3) := of_decide_eq_true (matched.symm.trans bit)
      rcases which with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
      · rw [base 0 0 rfl,base 3 3 rfl];exact edge
      rw [base 0 0 rfl,base 3 3 rfl];exact edge.symm
    · have matched : mask.val.testBit 1=decide (G.Adj (Q.vertex 2) (Q.vertex 4)) := bits 1
      have edge : G.Adj (Q.vertex 2) (Q.vertex 4) := of_decide_eq_true (matched.symm.trans bit)
      rcases which with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
      · rw [base 2 2 rfl,base 4 4 rfl];exact edge
      rw [base 2 2 rfl,base 4 4 rfl];exact edge.symm
  have possible (r : Fin 5) (s : Fin 6) (hit : G.Adj (v (rows r)) (Q.vertex s)) :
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
    refine ⟨?_,clean _ _ hit,?_,?_⟩
    · intro same
      rw [base _ _ same] at hit
      exact G.irrefl hit
    · intro which
      have matched : mask.val.testBit 0=decide (G.Adj (Q.vertex 0) (Q.vertex 3)) := bits 0
      exact matched.trans (decide_eq_true (rel 0 3 which))
    · intro which
      have matched : mask.val.testBit 1=decide (G.Adj (Q.vertex 2) (Q.vertex 4)) := bits 1
      exact matched.trans (decide_eq_true (rel 2 4 which))
  exact C14Tally.score G minimum P Q apart absent missing (by decide) v once base out rows
    (known mask) (permit mask) (rules mask) sound possible (valid mask) (charge mask) active used fresh ready

#print axioms bill
end Erdos556External.C14NetworkDouble
