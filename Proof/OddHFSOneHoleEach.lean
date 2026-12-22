module
public meta import Lean.PrivateName

import all OddHFSMaxContact

/-! Private Erdős #556 collaboration under Christian Hissibini.
Alternating contact shores with one missing contact on each side. -/
namespace Erdos556External.OddHFSOneHoleEach

open RamseyC12 C12RostaFrame C12ShortCircumference
open RamseyC9 (cycleStep cycleStep_add cycleStep_period)
open OddHFSMaxContact (contacts noShort)
open Finset
set_option autoImplicit false

macro "oddHFSContactFact%" name:ident : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `OddHFSMaxContact name.getId))

private theorem hit {n m : Nat} {G : Graph n} {R : Rim G m} {a : Fin n} {i : Fin m} :
    i∈contacts G R a ↔ (relation G).Adj a (R.vertices i) :=
  (oddHFSContactFact% Erdos556External.OddHFSMaxContact.contacts_iff)

private def nx {m : Nat} (i : Fin m) : Fin m := cycleStep i 1
private def pv {m : Nat} (i : Fin m) : Fin m := cycleStep i (m-1)

private theorem nx_pv {m : Nat} (i : Fin m) : nx (pv i)=i := by
  have pos := i.isLt
  dsimp only [nx,pv]
  rw [cycleStep_add,show m-1+1=m by omega,cycleStep_period]

private theorem pv_nx {m : Nat} (i : Fin m) : pv (nx i)=i := by
  have pos := i.isLt
  dsimp only [nx,pv]
  rw [cycleStep_add,show 1+(m-1)=m by omega,cycleStep_period]

private theorem nx_inj {m : Nat} : Function.Injective (@nx m) :=
  fun i j eq=>(pv_nx i).symm.trans ((congrArg pv eq).trans (pv_nx j))

private theorem pv_inj {m : Nat} : Function.Injective (@pv m) :=
  fun i j eq=>(nx_pv i).symm.trans ((congrArg nx eq).trans (nx_pv j))

private theorem pv2 {m : Nat} (large : 2≤m) (i : Fin m) : pv (pv i)=cycleStep i (m-2) := by
  dsimp only [pv]
  rw [cycleStep_add,show m-1+(m-1)=(m-2)+m by omega,←cycleStep_add,cycleStep_period]

private theorem nx2 {m : Nat} (i : Fin m) : nx (nx i)=cycleStep i 2 := cycleStep_add i 1 1

private theorem first_distinct {m : Nat} (size : 10≤m) (i : Fin m) : pv i≠nx i := by
  intro eq
  have h := congrArg nx eq
  rw [nx_pv,nx2] at h
  exact noShort i 2 (by omega) (by omega) h.symm

private theorem second_distinct {m : Nat} (size : 10≤m) (i : Fin m) :
    pv (pv i)≠nx (nx i) := by
  intro eq
  have h := congrArg (fun x=>nx (nx x)) eq
  rw [nx_pv,nx_pv] at h
  change i=cycleStep (cycleStep (cycleStep (cycleStep i 1) 1) 1) 1 at h
  simp only [cycleStep_add] at h
  exact noShort i 4 (by omega) (by omega) h.symm

private theorem incompatible {m : Nat} (size : 10≤m) (i j : Fin m)
    (eq : pv (pv i)=nx (nx j)) : pv j≠nx i ∧ nx j≠pv i := by
  have h := congrArg (fun x=>nx (nx x)) eq
  rw [nx_pv,nx_pv] at h
  constructor
  · intro cross
    have t := congrArg nx cross
    rw [nx_pv] at t
    rw [t] at h
    change i=cycleStep (cycleStep (cycleStep (cycleStep (cycleStep (cycleStep i 1) 1) 1) 1) 1) 1 at h
    simp only [cycleStep_add] at h
    exact noShort i 6 (by omega) (by omega) h.symm
  intro cross
  have t := congrArg nx cross
  rw [nx_pv] at t
  rw [t,nx2] at h
  exact noShort i 2 (by omega) (by omega) h.symm

private theorem four_choices {m : Nat} (size : 10≤m) (i j : Fin m) (ne : i≠j)
    (U W : Finset (Fin m)) (uCap : U.card≤1) (wCap : W.card≤1)
    (f1 : pv (pv i)∈U ∨ pv j∈W) (f2 : nx (nx i)∈U ∨ nx j∈W)
    (f3 : pv (pv j)∈U ∨ pv i∈W) (f4 : nx (nx j)∈U ∨ nx i∈W) : False := by
  have oneU := Finset.card_le_one.mp uCap
  have oneW := Finset.card_le_one.mp wCap
  have a12 : pv (pv i)≠nx (nx i) := second_distinct size i
  have a13 : pv (pv i)≠pv (pv j) := fun eq=>ne (pv_inj (pv_inj eq))
  have a24 : nx (nx i)≠nx (nx j) := fun eq=>ne (nx_inj (nx_inj eq))
  have a34 : pv (pv j)≠nx (nx j) := second_distinct size j
  have b12 : pv j≠nx j := first_distinct size j
  have b13 : pv j≠pv i := fun eq=>ne (pv_inj eq).symm
  have b24 : nx j≠nx i := fun eq=>ne (nx_inj eq).symm
  have b34 : pv i≠nx i := first_distinct size i
  rcases f1 with a1|b1 <;> rcases f2 with a2|b2 <;>
    rcases f3 with a3|b3 <;> rcases f4 with a4|b4
  all_goals
    first
    | exact a12 (oneU _ a1 _ a2)
    | exact a13 (oneU _ a1 _ a3)
    | exact a24 (oneU _ a2 _ a4)
    | exact a34 (oneU _ a3 _ a4)
    | exact b12 (oneW _ b1 _ b2)
    | exact b13 (oneW _ b1 _ b3)
    | exact b24 (oneW _ b2 _ b4)
    | exact b34 (oneW _ b3 _ b4)
    | exact (incompatible size i j (oneU _ a1 _ a4)).2 (oneW _ b2 _ b3)
    | exact (incompatible size j i (oneU _ a3 _ a2)).2 (oneW _ b4 _ b1)

private theorem opposite_flip {m : Nat} (S : Finset (Fin m))
    (flip : ∀ i,i∈S↔nx i∉S) : ∀ i,i∈Sᶜ↔nx i∉Sᶜ := by
  intro i
  simp only [Finset.mem_compl,not_not]
  have h := flip i
  tauto

private theorem no_chord {n m : Nat} (G : Graph n) (R : Rim G m) (size : 10≤m)
    (a b : Fin n) (aOff : a∉Set.range R.vertices) (bOff : b∉Set.range R.vertices)
    (ab : (relation G).Adj a b) (absent : ¬G.ContainsCycle (m+1))
    (S : Finset (Fin m)) (flip : ∀ i,i∈S↔nx i∉S)
    (aFew : (S\contacts G R a).card≤1) (bFew : (Sᶜ\contacts G R b).card≤1)
    {i j : Fin m} (iS : i∈S) (jS : j∈S)
    (edge : (relation G).Adj (R.vertices i) (R.vertices j)) : False := by
  classical
  let H := relation G
  let U := S\contacts G R a
  let W := Sᶜ\contacts G R b
  have ne : i≠j := fun eq=>H.loopless (R.vertices i) (eq.symm ▸ edge)
  have after (i : Fin m) : nx i∈S↔i∉S := by
    have h := flip i
    tauto
  have before (i : Fin m) : pv i∈S↔i∉S := by simpa only [nx_pv] using flip (pv i)
  have p2in (u : Fin m) (hu : u∈S) : pv (pv u)∈S := (before _).mpr (fun h=>(before _).mp h hu)
  have n2in (u : Fin m) (hu : u∈S) : nx (nx u)∈S := (after _).mpr (fun h=>(after _).mp h hu)
  have prevout (u : Fin m) (hu : u∈S) : pv u∈Sᶜ := mem_compl.mpr (fun h=>(before _).mp h hu)
  have nextout (u : Fin m) (hu : u∈S) : nx u∈Sᶜ := mem_compl.mpr (fun h=>(after _).mp h hu)
  have pFails (u v : Fin m) (uS : u∈S) (vS : v∈S)
      (e : H.Adj (R.vertices u) (R.vertices v)) : pv (pv u)∈U ∨ pv v∈W := by
    by_cases ca : pv (pv u)∈contacts G R a
    · right
      refine mem_sdiff.mpr ⟨prevout v vS,fun cb=>?_⟩
      have first := hit.mp ca
      rw [pv2 (by omega)] at first
      exact absent (OddHFSChordSplice.predecessor G R (by omega) u v
        (fun eq=>H.loopless (R.vertices u) (eq.symm ▸ e))
        (fun eq=>(flip v).mp vS ((show nx v=u from eq).symm ▸ uS)) e a b aOff bOff ab first (hit.mp cb))
    exact Or.inl (mem_sdiff.mpr ⟨p2in u uS,ca⟩)
  have nFails (u v : Fin m) (uS : u∈S) (vS : v∈S)
      (e : H.Adj (R.vertices u) (R.vertices v)) : nx (nx u)∈U ∨ nx v∈W := by
    by_cases ca : nx (nx u)∈contacts G R a
    · right
      refine mem_sdiff.mpr ⟨nextout v vS,fun cb=>?_⟩
      have first := hit.mp ca
      rw [nx2] at first
      exact absent (OddHFSChordSplice.successor G R (by omega) u v
        (fun eq=>H.loopless (R.vertices u) (eq.symm ▸ e))
        (fun eq=>(flip u).mp uS ((show nx u=v from eq).symm ▸ vS)) e a b aOff bOff ab first (hit.mp cb))
    exact Or.inl (mem_sdiff.mpr ⟨n2in u uS,ca⟩)
  exact four_choices size i j ne U W aFew bFew
    (pFails i j iS jS edge) (nFails i j iS jS edge)
    (pFails j i jS iS (H.symmetric edge)) (nFails j i jS iS (H.symmetric edge))

theorem bipartite {n m : Nat} (G : Graph n) (R : Rim G m) (order : n=m+2) (size : 10≤m)
    (a b : Fin n) (distinct : a≠b) (aOff : a∉Set.range R.vertices) (bOff : b∉Set.range R.vertices)
    (ab : (relation G).Adj a b) (absent : ¬G.ContainsCycle (m+1))
    (S : Finset (Fin m)) (flip : ∀ i,i∈S↔cycleStep i 1∉S)
    (aSide : contacts G R a⊆S) (bSide : contacts G R b⊆Sᶜ)
    (aFew : (S\contacts G R a).card≤1) (bFew : (Sᶜ\contacts G R b).card≤1) :
    (relation G).Bipartite := by
  classical
  have iB : Disjoint S (contacts G R b) := disjoint_left.mpr
    (fun _ s b=>(mem_compl.mp (bSide b)) s)
  refine OddHFSMaxContact.of_rim_labels G R order a b distinct aOff bOff S aSide iB ?_
  intro i j edge same
  by_cases inside : i∈S
  · exact no_chord G R size a b aOff bOff ab absent S flip aFew bFew inside (same.mp inside) edge
  have switched := opposite_flip S flip
  have aFew' : ((Sᶜ)ᶜ\contacts G R a).card≤1 := by simpa only [compl_compl] using aFew
  exact no_chord G R size b a bOff aOff ((relation G).symmetric ab) absent Sᶜ switched
    bFew aFew' (mem_compl.mpr inside) (mem_compl.mpr fun h=>inside (same.mpr h)) edge

#print axioms bipartite
end Erdos556External.OddHFSOneHoleEach
