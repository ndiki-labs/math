module
public meta import Lean.PrivateName

import all OddHFSInsert
import all OddHFSMaxContact
import all C13HamiltonianPredecessors

/-! Private Erdős #556 collaboration under Christian Hissibini.
Every retained rim edge persists in a Hamiltonian insertion. -/
namespace Erdos556External.Odd19HFSGeneralBound

open RamseyC12 C12RostaFrame C12ShortCircumference
open RamseyC9 (cycleStep cycleStep_add cycleStep_period cycleRotation_injective)
open OddHFSMaxContact (contacts)
open Finset
set_option autoImplicit false

macro "odd19HFSBoundContact%" name:ident : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `OddHFSMaxContact name.getId))

macro "odd19HFSBoundPairFact%" name:ident : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `C13HamiltonianOutsidePair name.getId))

private theorem hit {n m : Nat} {G : Graph n} {R : Rim G m} {a : Fin n} {i : Fin m} :
    i∈contacts G R a ↔ (relation G).Adj a (R.vertices i) :=
  (odd19HFSBoundContact% Erdos556External.OddHFSMaxContact.contacts_iff)

private def nextEmb (m : Nat) : Fin m↪Fin m :=
  ⟨fun i=>cycleStep i 1,fun a b eq=>by
    have pos := a.isLt
    let one : Fin m := ⟨1%m,Nat.mod_lt _ (by omega)⟩
    have t (i : Fin m) : cycleStep i 1=cycleStep one i.val := Fin.ext (by
      change (i.val+1)%m=((1%m)+i.val)%m
      rw [Nat.mod_add_mod,Nat.add_comm])
    exact cycleRotation_injective one ((t a).symm.trans (eq.trans (t b)))⟩

theorem same_edge {n m : Nat} (G : Graph n) (R : Rim G m) (order : n=m+2) (room : 6≤n)
    (avoid : ¬G.ContainsCycle (n-1)) (W : Rim G n) (i j : Fin m) (a b : Fin n)
    (hw : ∀ k,W.vertices k=OddHFSInsert.labels G R j a b k) (gap : j≠i) :
    (relation G).degreeIn (List.finRange n) (R.vertices i)+
      (relation G).degreeIn (List.finRange n) (R.vertices (cycleStep i 1))≤n := by
  let pivot := cycleStep j 1
  have perm : Function.Bijective (fun v : Fin m=>cycleStep pivot v.val) :=
    Finite.injective_iff_bijective.mp (cycleRotation_injective pivot)
  obtain ⟨k,left⟩ := perm.2 i
  change cycleStep pivot k.val=i at left
  have fit : k.val<m-1 := by
    have hi := k.isLt
    by_contra! bad
    have eq : k.val=m-1 := by omega
    apply gap
    rw [←left,eq]
    change j=cycleStep (cycleStep j 1) (m-1)
    rw [cycleStep_add,show 1+(m-1)=m by omega,cycleStep_period]
  let s : Fin n := ⟨k.val+1,by omega⟩
  let t : Fin n := ⟨k.val,by omega⟩
  have previous : cycleStep s (n-1)=t := Fin.ext (by
    change (k.val+1+(n-1))%n=k.val
    rw [show k.val+1+(n-1)=k.val+n by omega,Nat.add_mod_right,Nat.mod_eq_of_lt (by omega)])
  have wLeft : W.vertices t=R.vertices i := by
    rw [hw]
    have small : t.val<m := by change k.val<m;omega
    rw [OddHFSInsert.labels,ite_eq_left small]
    change R.vertices (cycleStep pivot k.val)=_
    rw [left]
  have wRight : W.vertices s=R.vertices (cycleStep i 1) := by
    rw [hw]
    have small : s.val<m := by change k.val+1<m;omega
    rw [OddHFSInsert.labels,ite_eq_left small]
    change R.vertices (cycleStep pivot (k.val+1))=_
    rw [←cycleStep_add,left]
  have cap := (OddHFSInsert.rim_degree G W room avoid s).1
  rw [previous,wLeft,wRight] at cap
  exact cap

theorem general {n : Nat} (G : Graph n) (P : C13HamiltonianPredecessors.Two G)
    (room : 20≤n) (avoid : ¬G.ContainsCycle (n-1))
    (mass : n-5≤(contacts G P.retained P.first).card+(contacts G P.retained P.second).card)
    (i : Fin (n-2)) :
    (relation G).degreeIn (List.finRange n) (P.retained.vertices i)+
      (relation G).degreeIn (List.finRange n) (P.retained.vertices (cycleStep i 1))≤n := by
  classical
  let m := n-2
  let A := contacts G P.retained P.first
  let B := contacts G P.retained P.second
  let E := nextEmb m
  let J := A.map E∩B
  have avoid' : ¬G.ContainsCycle (m+1) := by
    rw [show m+1=n-1 by dsimp [m];omega]
    exact avoid
  have noA := (odd19HFSBoundPairFact% Erdos556External.C13HamiltonianOutsidePair.noNext)
    G P.retained (by omega) P.first P.freshFirst avoid'
  have noB := (odd19HFSBoundPairFact% Erdos556External.C13HamiltonianOutsidePair.noNext)
    G P.retained (by omega) P.second P.freshSecond avoid'
  have noAB := (odd19HFSBoundPairFact% Erdos556External.C13HamiltonianOutsidePair.noTwo)
    G P.retained (by omega) P.first P.second P.different P.freshFirst P.freshSecond P.edge avoid'
  have sepA : Disjoint (A.map E) ((A.map E).map E) := by
    rw [disjoint_left]
    intro u h hg
    obtain ⟨x,hx,ex⟩ := mem_map.mp h
    obtain ⟨y,hy,ey⟩ := mem_map.mp hg
    have eq := E.injective (ex.trans ey.symm)
    subst y
    obtain ⟨v,hv,ev⟩ := mem_map.mp hy
    have belongs : E v∈A := ev.symm ▸ hx
    exact noA v hv belongs
  have sepAB : Disjoint ((A.map E).map E) B := by
    rw [disjoint_left]
    intro u h hb
    obtain ⟨x,hx,rfl⟩ := mem_map.mp h
    obtain ⟨y,hy,rfl⟩ := mem_map.mp hx
    have hop : E (E y)=cycleStep y 2 := cycleStep_add y 1 1
    exact noAB y hy (hop ▸ hb)
  have unionBound : A.map E∪B ⊆ ((A.map E).map E)ᶜ := by
    intro w h
    rw [mem_union] at h
    exact mem_compl.mpr (fun bad=>h.elim (fun yes=>(disjoint_left.mp sepA yes) bad)
      (fun yes=>(disjoint_left.mp sepAB bad) yes))
  have lower := card_le_card unionBound
  rw [card_compl,card_map,card_map,Fintype.card_fin] at lower
  have withInter := card_union_add_card_inter (A.map E) B
  rw [card_map] at withInter
  have Bbound := ((odd19HFSBoundPairFact% Erdos556External.C13HamiltonianOutsidePair.shift_count)
    B (show 0<m by dsimp [m];omega) noB).1
  change n-5≤A.card+B.card at mass
  have existsSlot : ∃ j∈J,j≠cycleStep i 1 := by
    by_contra! all
    have sub : J⊆{cycleStep i 1} := fun j hj=>mem_singleton.mpr (all j hj)
    have unique := card_le_card sub
    rw [card_singleton] at unique
    change (A.map E∩B).card≤1 at unique
    dsimp [m] at lower Bbound
    omega
  obtain ⟨target,inSlot,notTarget⟩ := existsSlot
  obtain ⟨inA,inB⟩ := mem_inter.mp inSlot
  obtain ⟨j,hj,rfl⟩ := mem_map.mp inA
  have distinct : j≠i := fun eq=>notTarget (eq ▸ rfl)
  obtain ⟨W,hw⟩ := OddHFSInsert.insert G P.retained (by omega) j P.first P.second
    P.different P.freshFirst P.freshSecond P.edge
    ((relation G).symmetric (hit.mp hj)) (hit.mp inB)
  exact same_edge G P.retained (by omega) (by omega) avoid W i j P.first P.second hw distinct

#print axioms same_edge
#print axioms general
end Erdos556External.Odd19HFSGeneralBound
