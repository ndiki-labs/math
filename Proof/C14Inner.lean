module
import all C14NetworkInnerA
import all C14NetworkInnerB
namespace Erdos556External.C14Inner
open SimpleGraph Erdos556.OddWindows PathExtension TwoPathExtension Even47DetourIncidence
open ThreeSegmentFan (Exterior)
open PathDoubleSweep (contacts)
open C14Tally C14Center C14NetworkInnerA
open scoped Classical BigOperators
set_option autoImplicit false
set_option maxHeartbeats 2300000
universe u
private def live {Z : Type u} (y x : Z) : Prop := x≠y

theorem eliminate {V : Type u} [Fintype V] {δ surplus : Nat} (G : SimpleGraph V)
    (minimum : ∀ x,δ≤degree G.Adj x) (margin : Fintype.card V+surplus≤4*δ)
    (heavy : 23≤2*δ+surplus)
    (P : Path G.Adj 12) (Q : Path G.Adj 6) (apart : ∀ i j,P.vertex i≠Q.vertex j)
    (standard : ¬Extends P) (detour : ¬OutsideExtension P Q)
    (missing : ¬C16Shift.Target (G:=G) P Q apart)
    (y : Exterior P Q apart) (single : Single y 2)
    (none : ¬∃ z : Exterior P Q apart,C16Shift.Pure z)
    (chord : G.Adj (Q.vertex 1) (Q.vertex 3) ∨ G.Adj (Q.vertex 1) (Q.vertex 4)) : False := by
  classical
  let Z := Exterior P Q apart
  let v := C16Rows.vertex y
  let active := live y
  have base (i : Fin 7) (j : Fin 6) (eq : i.val=j.val) : v i=Q.vertex j := by
    rw [show i=j.castSucc from Fin.ext eq]
    exact C16Rows.base y j
  have clear (a : Fin 7) (b : Fin 6) (hit : G.Adj (v a) (Q.vertex b)) :
      a.val<6 ∨ (a.val=6 ∧ b.val=2) := by
    by_cases early : a.val<6
    · exact Or.inl early
    have eq : a=6 := Fin.ext (show a.val=6 by have:=a.isLt;omega)
    subst a
    exact Or.inr ⟨rfl,congrArg Fin.val (single.2 b hit.symm)⟩
  have used (i : Fin 6) (x : Z) (hit : G.Adj (v (rows i)) x.val.val) : active x := by
    intro eq
    subst x
    by_cases short : (rows i).val<6
    · let j : Fin 6 := ⟨(rows i).val,short⟩
      rw [base _ j rfl] at hit
      have skip : ∀ i,(rows i).val≠2 := by decide
      exact skip i (congrArg Fin.val (single.2 j hit))
    have eq : rows i=6 := Fin.ext (show (rows i).val=6 by have:=(rows i).isLt;omega)
    rw [eq] at hit
    exact G.irrefl hit
  have fresh (x : Z) (ok : active x) (i : Fin 7) : v i≠x.val.val := by
    intro eq
    by_cases early : i.val<6
    · rw [base i ⟨i.val,early⟩ rfl] at eq
      exact C16Rows.distinct x _ eq
    rw [show i=6 from Fin.ext (show i.val=6 by have:=i.isLt;omega)] at eq
    exact ok (Subtype.ext (Subtype.ext eq.symm))
  have ready (x : Z) : ∃ a : Fin 6,∀ i,G.Adj (v (rows i)) x.val.val →
      G.Adj (v (rows a)) x.val.val ∧ (a < i → eligible rows a i) ∧ (i<a → eligible rows i a) := by
    let line (i : Fin 6) := G.Adj (v (rows i)) x.val.val
    by_cases interior : ∃ i,(rows i).val≠0 ∧ (rows i).val≠5 ∧ line i
    · obtain ⟨a,first,last,hit⟩ := interior
      exact ⟨a,fun i _=>⟨hit,fun _=>Or.inl first,fun _=>Or.inr last⟩⟩
    have ok (i j : Fin 6) (left : G.Adj (v (rows i)) x.val.val)
        (right : G.Adj (v (rows j)) x.val.val) : eligible rows i j := by
      unfold eligible
      by_contra! both
      rw [base _ 0 both.1] at left
      rw [base _ 5 both.2] at right
      apply none
      refine ⟨x,left,right,?_⟩
      intro a pos lt hit
      have cases : ∀ a : Fin 6,0 < a.val→a.val<5→a=1 ∨ a=2 ∨ a=3 ∨ a=4 := by decide
      rcases cases a pos lt with rfl|rfl|rfl|rfl
      · exact interior ⟨1,by decide,by decide,hit⟩
      · rcases chord with h|h
        · exact C16Shift.charged (by decide) (by decide) detour 0 2 (by decide) x left hit h
        exact C16Shift.charged (by decide) (by decide) detour 2 5 (by decide) x hit right h.symm
      · exact interior ⟨2,by decide,by decide,hit⟩
      exact interior ⟨3,by decide,by decide,hit⟩
    by_cases some : ∃ i,line i
    · obtain ⟨a,hit⟩ := some
      exact ⟨a,fun i h=>⟨hit,fun _=>ok _ _ hit h,fun _=>ok _ _ h hit⟩⟩
    exact ⟨0,fun i e=>(some ⟨i,e⟩).elim⟩
  have once := C16Rows.once y
  have out := C16Rows.outside y
  have pay : 6*δ ≤ (∑ i : Fin 6,contacts P (v (rows i)))+
      Fintype.card {z : Exterior P Q apart // active z}+26 := by
    rcases chord with e|e
    · exact C14NetworkInnerA.bill G minimum P Q apart detour missing v once base out active
        used fresh ready e single.1 clear
    exact C14NetworkInnerB.bill G minimum P Q apart detour missing v once base out active
      used fresh ready e single.1 clear
  have cap : (∑ i : Fin 6,contacts P (v (rows i)))≤14 := by
    rcases chord with e|e
    · exact C14GeomBase.Center13.cap G P standard v once out
        (Q.step 0) (Q.step 1) e (Q.step 2) single.1 (Q.step 3) (Q.step 4)
    exact C14GeomBase.Center14.cap G P standard v once out
      (Q.step 0) (Q.step 1) e (Q.step 2) single.1 (Q.step 3) (Q.step 4)
  have count := Fintype.card_le_of_injective (fun x : {z : Exterior P Q apart // active z}=>x.val)
    (fun _ _ e=>Subtype.ext e)
  have order := split_order G P Q apart
  change Fintype.card V=18+Fintype.card (Exterior P Q apart) at order
  omega

#print axioms eliminate
end Erdos556External.C14Inner
