module
import all C14NetworkDouble
import all C16Attach
namespace Erdos556External.C14Pair
open SimpleGraph Erdos556.OddWindows PathExtension TwoPathExtension Even47DetourIncidence
open ThreeSegmentFan (Exterior)
open PathDoubleSweep (contacts)
open C14Tally C14Center C14NetworkDouble
open scoped Classical BigOperators
set_option autoImplicit false
set_option maxHeartbeats 2400000
universe u

private theorem two_left {Z : Type u} [Fintype Z] (z y : Z) (ne : z≠y) (active : Z→Prop)
    (distinct : ∀ x,active x→x≠z ∧ x≠y) :
    Fintype.card {x : Z // active x}+2≤Fintype.card Z := by
  classical
  let send : {x : Z // active x} ⊕ Bool→Z := Sum.elim Subtype.val (fun b=>if b then z else y)
  have inj : Function.Injective send := by
    intro i j eq
    rcases i with x|b <;> rcases j with a|c
    · exact congrArg Sum.inl (Subtype.ext eq)
    · cases c
      · exact ((distinct x.val x.property).2 eq).elim
      exact ((distinct x.val x.property).1 eq).elim
    · cases b
      · exact ((distinct a.val a.property).2 eq.symm).elim
      exact ((distinct a.val a.property).1 eq.symm).elim
    cases b <;> cases c <;> first | rfl | exact (ne eq).elim | exact (ne eq.symm).elim
  have count := Fintype.card_le_of_injective send inj
  rwa [Fintype.card_sum,Fintype.card_bool] at count

theorem eliminate {V : Type u} [Fintype V] {δ surplus : Nat} (G : SimpleGraph V)
    (minimum : ∀ x,δ≤degree G.Adj x) (margin : Fintype.card V+surplus≤4*δ)
    (credit : 12≤δ+surplus)
    (P : Path G.Adj 12) (Q : Path G.Adj 6) (apart : ∀ i j,P.vertex i≠Q.vertex j)
    (standard : ¬Extends P) (detour : ¬OutsideExtension P Q)
    (missing : ¬C16Shift.Target (G:=G) P Q apart)
    (z y : Exterior P Q apart) (clean : C16Shift.Pure z) (single : Single y 2) : False := by
  classical
  let Z := Exterior P Q apart
  let v (i : Fin 8) := if h:i.val<6 then Q.vertex ⟨i.val,h⟩ else
    if i.val=6 then z.val.val else y.val.val
  have yz : z.val.val≠y.val.val := by
    intro eq
    have edge := single.1
    rw [←eq] at edge
    exact clean.2.2 2 (by decide) (by decide) edge
  have ne : z≠y := fun eq=>yz (congrArg (fun a : Z=>a.val.val) eq)
  have apartZY : ¬G.Adj z.val.val y.val.val :=
    C16Attach.separate G P Q apart detour z y clean 2 0 1 (by decide) (by decide)
      (by decide) (Q.step 0) single.1
  have base (i : Fin 8) (j : Fin 6) (eq : i.val=j.val) : v i=Q.vertex j := by
    unfold v
    rw [dite_eq_left (show i.val<6 by have:=j.isLt;omega)]
    exact congrArg Q.vertex (Fin.ext eq)
  have out (i j) : P.vertex i≠v j := by
    unfold v
    split
    · exact apart _ _
    split
    · exact z.val.property _
    exact y.val.property _
  have once : Function.Injective v := by
    intro i j eq
    have := i.isLt
    have := j.isLt
    unfold v at eq
    split_ifs at eq <;> first
      | exact Fin.ext (congrArg (fun t : Fin 6=>t.val) (Q.injective eq))
      | exact (C16Rows.distinct z _ eq).elim
      | exact (C16Rows.distinct z _ eq.symm).elim
      | exact (C16Rows.distinct y _ eq).elim
      | exact (C16Rows.distinct y _ eq.symm).elim
      | exact (yz eq).elim
      | exact (yz eq.symm).elim
      | exact Fin.ext (by omega)
  have clear (a : Fin 8) (b : Fin 6) (hit : G.Adj (v a) (Q.vertex b)) :
      a.val<6 ∨ (a.val=6 ∧ (b.val=0 ∨ b.val=5)) ∨ (a.val=7 ∧ b.val=2) := by
    by_cases early : a.val<6
    · exact Or.inl early
    right
    have := a.isLt
    by_cases middle : a.val=6
    · left
      refine ⟨middle,?_⟩
      by_contra! interior
      rw [show a=6 from Fin.ext middle] at hit
      exact clean.2.2 b (by omega) (by have:=b.isLt;omega) hit.symm
    have endpos : a=7 := Fin.ext (show a.val=7 by omega)
    subst a
    right
    exact ⟨rfl,congrArg Fin.val (single.2 b hit.symm)⟩
  let active (x : Z) := x≠z ∧ x≠y
  have used (i : Fin 5) (x : Z) (hit : G.Adj (v (rows i)) x.val.val) : active x := by
    have shape : ∀ i,rows i=1 ∨ rows i=3 ∨ rows i=4 ∨ rows i=6 ∨ rows i=7 := by decide
    constructor
    · intro eq
      subst x
      rcases shape i with e|e|e|e|e <;> rw [e] at hit
      · exact clean.2.2 1 (by decide) (by decide) hit
      · exact clean.2.2 3 (by decide) (by decide) hit
      · exact clean.2.2 4 (by decide) (by decide) hit
      · exact G.irrefl hit
      exact apartZY hit.symm
    intro eq
    subst x
    rcases shape i with e|e|e|e|e <;> rw [e] at hit
    · exact (show (1:Fin 6)≠2 by decide) (single.2 1 hit)
    · exact (show (3:Fin 6)≠2 by decide) (single.2 3 hit)
    · exact (show (4:Fin 6)≠2 by decide) (single.2 4 hit)
    · exact apartZY hit
    exact G.irrefl hit
  have fresh (x : Z) (ok : active x) (i : Fin 8) : v i≠x.val.val := by
    intro eq
    unfold v at eq
    split_ifs at eq
    · exact C16Rows.distinct x _ eq
    · exact ok.1 (Subtype.ext (Subtype.ext eq.symm))
    exact ok.2 (Subtype.ext (Subtype.ext eq.symm))
  have ready (x : Z) : ∃ a : Fin 5,∀ i,G.Adj (v (rows i)) x.val.val →
      G.Adj (v (rows a)) x.val.val ∧ (a < i → eligible rows a i) ∧ (i<a → eligible rows i a) := by
    have all : ∀ a b,eligible rows a b := by decide
    by_cases some : ∃ i,G.Adj (v (rows i)) x.val.val
    · obtain ⟨a,hit⟩ := some
      exact ⟨a,fun i _=>⟨hit,fun _=>all _ _,fun _=>all _ _⟩⟩
    exact ⟨0,fun i e=>(some ⟨i,e⟩).elim⟩
  have pay := C14NetworkDouble.bill G minimum P Q apart detour missing v once base out active
    used fresh ready clean.1 single.1 clean.2.1 clear
  have cap := C14GeomPair.Both.cap G P standard v once out
    (Q.step 0) clean.1 (Q.step 1) (Q.step 2) single.1 (Q.step 3) (Q.step 4) clean.2.1
  change (∑ i : Fin 5,contacts P (v (rows i)))≤13 at cap
  have count := two_left z y ne active (fun _ h=>h)
  have order := split_order G P Q apart
  change Fintype.card V=18+Fintype.card (Exterior P Q apart) at order
  omega

#print axioms eliminate
end Erdos556External.C14Pair
