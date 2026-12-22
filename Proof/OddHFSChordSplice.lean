module

import all C13HamiltonianRimChord

/-! Private Erdős #556 collaboration under Christian Hissibini.
A chord of the retained rim can exchange a rim vertex for both exterior vertices. -/
namespace Erdos556External.OddHFSChordSplice

open RamseyC12 C12RostaFrame C12ShortCircumference
open RamseyC9 (cycleStep cycleStep_add cycleStep_period cycleRotation_injective)
open C13PathsOnDisjointSets (On connect closes)
set_option autoImplicit false

private def solo {n : Nat} (G : Graph n) (x : Fin n) : On (relation G) 0 x x {x} :=
  ⟨⟨fun _=>x,fun i j _=>(Fin.eq_zero i).trans (Fin.eq_zero j).symm,rfl,rfl,fun i=>Fin.elim0 i⟩,
    fun _=>rfl⟩

private theorem off_set {n : Nat} {x : Fin n} {S : Set (Fin n)} (fresh : x∉S) :
    Disjoint S ({x} : Set (Fin n)) :=
  Set.disjoint_left.mpr (fun _ member eq=>fresh (eq ▸ member))

theorem predecessor {n m : Nat} (G : Graph n) (R : Rim G m) (large : 3≤m)
    (x y : Fin m) (different : x≠y) (nonconsecutive : cycleStep y 1≠x)
    (chord : (relation G).Adj (R.vertices x) (R.vertices y))
    (a b : Fin n) (ao : a∉Set.range R.vertices) (bo : b∉Set.range R.vertices)
    (edge : (relation G).Adj a b)
    (aContact : (relation G).Adj a (R.vertices (cycleStep x (m-2))))
    (bContact : (relation G).Adj b (R.vertices (cycleStep y (m-1)))) :
    G.ContainsCycle (m+1) := by
  let H := relation G
  have next (j : Fin m) : H.Adj (R.vertices j) (R.vertices (cycleStep j 1)) :=
    R.follows _ _ rfl
  let p (j : Fin m) := cycleStep x j.val
  have perm : Function.Bijective p := Finite.injective_iff_bijective.mp (cycleRotation_injective x)
  obtain ⟨d,atEnd⟩ := perm.2 y
  have atStart : cycleStep x 0=x := Fin.ext (Nat.mod_eq_of_lt x.isLt)
  have pos : 0<d.val := by
    by_contra! zero
    have eq : d.val=0 := by omega
    change cycleStep x d.val=y at atEnd
    rw [eq,atStart] at atEnd
    exact different atEnd
  have fit : d.val≤m-2 := by
    have hi := d.isLt
    by_contra! bad
    have eq : d.val=m-1 := by omega
    change cycleStep x d.val=y at atEnd
    apply nonconsecutive
    rw [←atEnd,cycleStep_add,eq,show m-1+1=m by omega,cycleStep_period]
  have yEnd : cycleStep y (m-2-d.val)=cycleStep x (m-2) := by
    change cycleStep x d.val=y at atEnd
    rw [←atEnd,cycleStep_add,show d.val+(m-2-d.val)=m-2 by omega]
  have yPrev : cycleStep y (m-1)=cycleStep x (d.val-1) := by
    change cycleStep x d.val=y at atEnd
    rw [←atEnd,cycleStep_add,show d.val+(m-1)=(d.val-1)+m by omega,
      ←cycleStep_add,cycleStep_period]
  let side (lo hi : Nat) : Set (Fin n) :=
    {v | ∃ j : Fin m,lo≤j.val ∧ j.val≤hi ∧ v=R.vertices (p j)}
  let X := side d.val (m-2)
  let Y := side 0 (d.val-1)
  let P0 := H.path_along_cycle R.vertices R.vertices.injective next y
    (show m-2-d.val<m by omega)
  let Q0 := H.path_along_cycle R.vertices R.vertices.injective next x
    (show d.val-1<m by omega)
  have inP (i : Fin (m-2-d.val+1)) : P0.vertex i∈X := by
    have hi := i.isLt
    refine ⟨⟨d.val+i.val,by omega⟩,?_,?_,?_⟩
    · change d.val≤d.val+i.val;omega
    · change d.val+i.val≤m-2;omega
    change R.vertices (cycleStep y i.val)=R.vertices (cycleStep x (d.val+i.val))
    change cycleStep x d.val=y at atEnd
    rw [←atEnd,cycleStep_add]
  have inQ (i : Fin (d.val-1+1)) : Q0.vertex i∈Y := by
    have hi := i.isLt
    refine ⟨⟨i.val,by omega⟩,Nat.zero_le _,?_,rfl⟩
    change i.val≤d.val-1
    omega
  let P : On H (m-2-d.val) (R.vertices y) (R.vertices (cycleStep y (m-2-d.val))) X :=
    ⟨P0,inP⟩
  let Q : On H (d.val-1) (R.vertices (cycleStep x (d.val-1))) (R.vertices x) Y :=
    ⟨Q0.reverse,fun i=>inQ i.rev⟩
  have subset (lo hi : Nat) : side lo hi ⊆ Set.range R.vertices := by
    rintro _ ⟨j,_,_,rfl⟩
    exact ⟨p j,rfl⟩
  have aX : a∉X := fun h=>ao (subset _ _ h)
  have bX : b∉X := fun h=>bo (subset _ _ h)
  have aY : a∉Y := fun h=>ao (subset _ _ h)
  have bY : b∉Y := fun h=>bo (subset _ _ h)
  have differ : b≠a := fun eq=>H.loopless a (eq ▸ edge)
  have bXA : b∉(X∪({a} : Set (Fin n))) := fun h=>h.elim bX differ
  have linkA : H.Adj (R.vertices (cycleStep y (m-2-d.val))) a := yEnd.symm ▸ H.symmetric aContact
  let Pa := connect P (solo G a) (off_set aX) linkA
  let Pab := connect Pa (solo G b) (off_set bXA) edge
  have separate : Disjoint ((X∪({a} : Set (Fin n)))∪{b}) Y := by
    apply Set.disjoint_left.mpr
    intro v h hy
    rcases h with (hx|ha)|hb
    · obtain ⟨i,lower,_,eq⟩ := hx
      obtain ⟨j,_,upper,other⟩ := hy
      have same := congrArg Fin.val (perm.1 (R.vertices.injective (eq.symm.trans other)))
      omega
    · exact aY (ha ▸ hy)
    exact bY (hb ▸ hy)
  have link : H.Adj b (R.vertices (cycleStep x (d.val-1))) := yPrev ▸ bContact
  have cycle := closes G (connect Pab Q separate link) chord
  have length : m-2-d.val+1+0+1+0+1+(d.val-1)+1=m+1 := by omega
  exact length ▸ cycle

private theorem reverse_step {m : Nat} (i : Fin m) :
    cycleStep (cycleStep i 1).rev 1=i.rev := by
  apply Fin.ext
  change (m-((i.val+1)%m+1)+1)%m=m-(i.val+1)
  have h := i.isLt
  by_cases small : i.val+1<m
  · rw [Nat.mod_eq_of_lt small,Nat.mod_eq_of_lt (by omega)]
    omega
  rw [show i.val+1=m by omega,Nat.mod_self,show m-(0+1)+1=m by omega,Nat.mod_self]
  omega

private theorem reverse_pred {m : Nat} (i : Fin m) :
    cycleStep i.rev (m-1)=(cycleStep i 1).rev := by
  have pos : 0<m := by have := i.isLt;omega
  rw [←reverse_step i,cycleStep_add,show 1+(m-1)=m by omega,cycleStep_period]

private theorem reverse_pred_two {m : Nat} (i : Fin m) (large : 2≤m) :
    cycleStep i.rev (m-2)=(cycleStep i 2).rev := by
  have twice := reverse_pred (cycleStep i 1)
  rw [←reverse_pred i,cycleStep_add,cycleStep_add,
    show m-1+(m-1)=(m-2)+m by omega,←cycleStep_add,cycleStep_period] at twice
  exact twice

private def revRim {n m : Nat} (G : Graph n) (R : Rim G m) : Rim G m := by
  refine ⟨⟨fun i=>R.vertices i.rev,
    fun i j eq=>Fin.rev_injective (R.vertices.injective eq)⟩,?_⟩
  intro i j h
  have eq : j=cycleStep i 1 := Fin.ext h
  subst j
  have arc : (relation G).Adj (R.vertices (cycleStep i 1).rev)
      (R.vertices (cycleStep (cycleStep i 1).rev 1)) := R.follows _ _ rfl
  rw [reverse_step] at arc
  exact (relation G).symmetric arc

theorem successor {n m : Nat} (G : Graph n) (R : Rim G m) (large : 3≤m)
    (x y : Fin m) (different : x≠y) (nonconsecutive : cycleStep x 1≠y)
    (chord : (relation G).Adj (R.vertices x) (R.vertices y))
    (a b : Fin n) (ao : a∉Set.range R.vertices) (bo : b∉Set.range R.vertices)
    (edge : (relation G).Adj a b)
    (aContact : (relation G).Adj a (R.vertices (cycleStep x 2)))
    (bContact : (relation G).Adj b (R.vertices (cycleStep y 1))) :
    G.ContainsCycle (m+1) := by
  let Q := revRim G R
  have diff : x.rev≠y.rev := fun eq=>different (Fin.rev_injective eq)
  have nc : cycleStep y.rev 1≠x.rev := by
    intro eq
    have g := congrArg (fun j=>cycleStep j (m-1)) eq
    rw [cycleStep_add,show 1+(m-1)=m by omega,cycleStep_period,reverse_pred] at g
    exact nonconsecutive (Fin.rev_injective g.symm)
  have eqQ (i : Fin m) : Q.vertices i=R.vertices i.rev := rfl
  have link : (relation G).Adj (Q.vertices x.rev) (Q.vertices y.rev) := by
    simpa only [eqQ,Fin.rev_rev] using chord
  have aq : a∉Set.range Q.vertices := fun ⟨i,h⟩=>ao ⟨i.rev,h⟩
  have bq : b∉Set.range Q.vertices := fun ⟨i,h⟩=>bo ⟨i.rev,h⟩
  apply predecessor G Q large x.rev y.rev diff nc link a b aq bq edge
  · simpa only [eqQ,reverse_pred_two x (by omega),Fin.rev_rev]
      using aContact
  simpa only [eqQ,reverse_pred,Fin.rev_rev] using bContact

#print axioms predecessor
#print axioms successor

end Erdos556External.OddHFSChordSplice
