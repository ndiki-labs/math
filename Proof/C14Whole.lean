module
import all C14GeomBase
import all C14NetworkSparse
import all C14NetworkLoop
import all C16Ring5Data
namespace Erdos556External.C14Whole
open SimpleGraph Erdos556.OddWindows PathExtension TwoPathExtension Even47DetourIncidence
open ThreeSegmentFan (Exterior)
open PathDoubleSweep (contacts)
open C14Tally
open scoped Classical BigOperators
set_option autoImplicit false
set_option maxHeartbeats 2200000
universe u
private def live {Z : Type u} (_ : Z) : Prop := True

theorem eliminate {V : Type u} [Fintype V] {δ surplus : Nat} (G : SimpleGraph V)
    (minimum : ∀ x,δ≤degree G.Adj x) (margin : Fintype.card V+surplus≤4*δ)
    (heavy : 23≤2*δ+surplus)
    (P : Path G.Adj 12) (Q : Path G.Adj 6) (apart : ∀ i j,P.vertex i≠Q.vertex j)
    (standard : ¬Extends P) (detour : ¬OutsideExtension P Q)
    (missing : ¬C16Shift.Target (G:=G) P Q apart)
    (none : ¬∃ z : Exterior P Q apart,C16Shift.Pure z)
    (no13 : ¬G.Adj (Q.vertex 1) (Q.vertex 3)) (no14 : ¬G.Adj (Q.vertex 1) (Q.vertex 4)) :
    False := by
  classical
  let Z := Exterior P Q apart
  let active := live (Z:=Z)
  have base (i j : Fin 6) (eq : i.val=j.val) : Q.vertex i=Q.vertex j :=
    congrArg Q.vertex (Fin.ext eq)
  have used (i : Fin 6) (x : Z) (_ : G.Adj (Q.vertex i) x.val.val) : active x := True.intro
  have fresh (x : Z) (_ : active x) (i : Fin 6) : Q.vertex i≠x.val.val := C16Rows.distinct x i
  have ready (x : Z) : ∃ a : Fin 6,∀ i,G.Adj (Q.vertex i) x.val.val →
      G.Adj (Q.vertex a) x.val.val ∧ (a < i → eligible id a i) ∧ (i<a → eligible id i a) := by
    let line (i : Fin 6) := G.Adj (Q.vertex i) x.val.val
    by_cases interior : ∃ i : Fin 6,0 < i.val ∧ i.val < 5 ∧ line i
    · obtain ⟨a,first,last,hit⟩ := interior
      exact ⟨a,fun i _=>⟨hit,fun _=>Or.inl (Nat.ne_of_gt first),fun _=>Or.inr (Nat.ne_of_lt last)⟩⟩
    have ok (i j : Fin 6) (left : line i) (right : line j) : eligible id i j := by
      change i.val≠0 ∨ j.val≠5
      by_contra! both
      rw [show i=0 from Fin.ext both.1] at left
      rw [show j=5 from Fin.ext both.2] at right
      exact none ⟨x,left,right,fun k pos lt hit=>interior ⟨k,pos,lt,hit⟩⟩
    by_cases some : ∃ i,line i
    · obtain ⟨a,hit⟩ := some
      exact ⟨a,fun i h=>⟨hit,fun _=>ok _ _ hit h,fun _=>ok _ _ h hit⟩⟩
    exact ⟨0,fun i e=>(some ⟨i,e⟩).elim⟩
  have count := Fintype.card_le_of_injective (fun x : {z : Exterior P Q apart // active z}=>x.val)
    (fun _ _ e=>Subtype.ext e)
  have order := split_order G P Q apart
  change Fintype.card V=18+Fintype.card (Exterior P Q apart) at order
  have hard (cap : (∑ i : Fin 6,contacts P (Q.vertex i))≤12) : False := by
    have pay := C14NetworkLoop.bill G minimum P Q apart detour missing Q.vertex Q.injective
      base apart active used fresh ready no13 no14
    change 6*δ≤(∑ i : Fin 6,contacts P (Q.vertex i))+
        Fintype.card {z : Exterior P Q apart // active z}+28 at pay
    omega
  have idt : C14GeomBase.Triangle.take=id := funext (by decide)
  by_cases e04 : G.Adj (Q.vertex 0) (Q.vertex 4)
  · have cap := C14GeomBase.Triangle.cap G P standard Q.vertex Q.injective apart
      (Q.step 0) e04 (Q.step 1) (Q.step 2) (Q.step 3) (Q.step 4)
    rw [idt] at cap
    exact hard cap
  by_cases e05 : G.Adj (Q.vertex 0) (Q.vertex 5)
  · exact hard (C16Ring5Data.Whole.cap G (by decide) P Q apart standard standard e05)
  by_cases e15 : G.Adj (Q.vertex 1) (Q.vertex 5)
  · have cap := C14GeomBase.Triangle.cap G P standard (fun i : Fin 6=>Q.vertex i.rev)
      (Q.injective.comp Fin.rev_injective) (fun i j=>apart i j.rev)
      (Q.step 4).symm e15.symm (Q.step 3).symm (Q.step 2).symm (Q.step 1).symm (Q.step 0).symm
    rw [idt] at cap
    have eq := Fintype.sum_equiv (⟨Fin.rev,Fin.rev,Fin.rev_rev,Fin.rev_rev⟩ : Fin 6 ≃ Fin 6)
      (fun i=>contacts P (Q.vertex i.rev)) (fun i=>contacts P (Q.vertex i)) (fun _=>rfl)
    apply hard
    rw [←eq]
    exact cap
  have pay := C14NetworkSparse.bill G minimum P Q apart detour missing Q.vertex Q.injective
    base apart active used fresh ready e04 e05 no13 no14 e15
  change 6*δ≤(∑ i : Fin 6,contacts P (Q.vertex i))+
      Fintype.card {z : Exterior P Q apart // active z}+25 at pay
  have cap := CroppedUnorderedGapBudget.selected_injective G P Q apart standard id (fun _ _ same=>same)
  change (∑ i : Fin 6,contacts P (Q.vertex i))+2≤17 at cap
  omega

#print axioms eliminate
end Erdos556External.C14Whole
