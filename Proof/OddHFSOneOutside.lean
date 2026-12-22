module
public meta import Lean.PrivateName
import all C13BrandtOutsideDegree
import all C13PathsOnDisjointSets

/-! Christian Hissibini, private. If a rim omits exactly one vertex,
the absence of a target cycle bounds that vertex's whole degree.
The shift accounts for the two closing edges. -/
namespace Erdos556External.OddHFSOneOutside

open RamseyC12 C12RostaFrame C12ShortCircumference
open RamseyC9 (cycleStep cycleRotation_injective)
open C13PathsOnDisjointSets (On)
set_option autoImplicit false

macro "oddHFSOutsideDegreeFact%" name:ident : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `C13BrandtOutsideDegree name.getId))

theorem cap {n m target : Nat} (G : Graph n) (R : Rim G m)
    (all : n=m+1) (atLeast : 3≤target) (length : target-1≤m) (x : Fin n) (fresh : x∉Set.range R.vertices)
    (avoid : ¬G.ContainsCycle target) : 2*G.degreeIn (List.finRange n) x≤m := by
  classical
  let H := relation G
  let S := (Finset.univ : Finset (Fin m)).filter (fun i=>H.Adj x (R.vertices i))
  let p (i : Fin m) := cycleStep i (target-2)
  have perm : Function.Injective p := by
    let a : Fin m := ⟨(target-2),by omega⟩
    have proper (i : Fin m) : p i=cycleStep a i.val := by
      apply Fin.ext
      change (i.val+(target-2))%m=((target-2)+i.val)%m
      rw [Nat.add_comm]
    intro u v eq
    exact cycleRotation_injective a ((proper u).symm.trans (eq.trans (proper v)))
  let E : Fin m↪Fin m := ⟨p,perm⟩
  have rejects (i : Fin m) (hi : i∈S) (hj : p i∈S) : False := by
    obtain ⟨P⟩ := C13PathsOnDisjointSets.rim G R (show (target-2)<m by omega)
      (Or.inl (rfl : cycleStep i (target-2)=p i))
    let U : On H 0 x x {x} :=
      ⟨⟨fun _=>x,fun i j _=>(Fin.eq_zero i).trans (Fin.eq_zero j).symm,rfl,rfl,fun i=>Fin.elim0 i⟩,
       fun _=>rfl⟩
    have dis : Disjoint (Set.range R.vertices) ({x} : Set (Fin n)) :=
      Set.disjoint_left.mpr (fun v hv eq=>fresh (eq ▸ hv))
    have witness := C13PathsOnDisjointSets.closes G
      (C13PathsOnDisjointSets.connect P U dis (H.symmetric (Finset.mem_filter.mp hj).2))
      (Finset.mem_filter.mp hi).2
    have eq : target-2+1+0+1=target := by omega
    exact avoid (eq ▸ witness)
  have separate : Disjoint S (S.map E) := Finset.disjoint_left.mpr (by
    intro y hy image
    obtain ⟨i,hi,rfl⟩ := Finset.mem_map.mp image
    exact rejects i hi hy)
  have card := Finset.card_le_card (Finset.subset_univ (S∪S.map E))
  rw [Finset.card_union_of_disjoint separate,Finset.card_map,Finset.card_univ,Fintype.card_fin] at card
  obtain ⟨T,nd,out,allOut,permutation,size⟩ :=
    RamseyC9.Graph.partition_around R.vertices R.vertices.injective
  have xIn := allOut x (fun i eq=>fresh ⟨i,eq.symm⟩)
  have singleton : T=[x] := by
    cases T with
    | nil => simp at xIn
    | cons y rest =>
      have empty : rest=[] := List.length_eq_zero_iff.mp (by
        change m+(rest.length+1)=n at size
        omega)
      subst rest
      have eq := List.mem_singleton.mp xIn
      rw [eq]
  have full := permutation.countP_eq (fun v=>decide (H.Adj x v))
  change H.degreeIn (List.finRange n) x=H.degreeIn (T++(List.finRange m).map R.vertices) x at full
  rw [singleton,H.degreeIn_append] at full
  have empty : H.degreeIn [x] x=0 := by simp [RamseyC9.Graph.degreeIn,H.loopless]
  rw [empty,Nat.zero_add] at full
  have actual : H.degreeIn ((List.finRange m).map R.vertices) x=S.card := by
    unfold RamseyC9.Graph.degreeIn
    rw [List.countP_map,List.countP_eq_length_filter]
    let p := fun i : Fin m=>decide (H.Adj x (R.vertices i))
    have map := List.toFinset_card_of_nodup ((List.nodup_finRange m).filter p)
    change _=((List.finRange m).filter p).length at map
    change ((List.finRange m).filter p).length=S.card
    rw [←map,List.toFinset_filter,show (List.finRange m).toFinset=Finset.univ by simp]
    simp only [S,p,decide_eq_true_eq]
  rw [actual,(oddHFSOutsideDegreeFact% Erdos556External.C13BrandtOutsideDegree.degree_eq) G x] at full
  omega

#print axioms cap
end Erdos556External.OddHFSOneOutside
