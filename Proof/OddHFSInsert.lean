module
public meta import Lean.PrivateName
import all C13HamiltonianPredecessors

/-! Private Erdős #556 collaboration under Christian Hissibini.
A physical Hamiltonian rim by inserting the adjacent exterior pair. -/
namespace Erdos556External.OddHFSInsert

open RamseyC12 C12RostaFrame C12ShortCircumference
open RamseyC9 (cycleStep cycleStep_add cycleStep_period cycleRotation_injective)
open ExteriorBlockReduction (ContainsExact)
set_option autoImplicit false

def labels {n m : Nat} (G : Graph n) (R : Rim G m) (i : Fin m) (a b : Fin n)
    (j : Fin n) : Fin n :=
  if j.val<m then R.vertices (cycleStep (cycleStep i 1) j.val)
  else if j.val=m then a else b

theorem insert {n m : Nat} (G : Graph n) (R : Rim G m) (size : n=m+2)
    (i : Fin m) (a b : Fin n)
    (different : a≠b) (ao : a∉Set.range R.vertices) (bo : b∉Set.range R.vertices)
    (ab : (relation G).Adj a b)
    (left : (relation G).Adj (R.vertices i) a)
    (right : (relation G).Adj b (R.vertices (cycleStep i 1))) :
    ∃ W : Rim G n, ∀ j,W.vertices j=labels G R i a b j := by
  have mPos : 0<m := Nat.zero_lt_of_lt i.isLt
  let f := labels G R i a b
  let pivot := cycleStep i 1
  have old_ne_a (j : Fin m) : R.vertices j≠a := fun e=>ao ⟨j,e⟩
  have old_ne_b (j : Fin m) : R.vertices j≠b := fun e=>bo ⟨j,e⟩
  have inj : Function.Injective f := by
    intro x y same
    have hx := x.isLt
    have hy := y.isLt
    by_cases x0 : x.val<m <;> by_cases y0 : y.val<m
    · have eq : R.vertices (cycleStep pivot x.val)=R.vertices (cycleStep pivot y.val) := by
        simpa only [f,labels,x0,y0,ite_true] using same
      have eq' : (⟨x.val,x0⟩ : Fin m)=⟨y.val,y0⟩ :=
        cycleRotation_injective pivot (R.vertices.injective eq)
      exact Fin.ext (congrArg (fun i : Fin m=>i.val) eq')
    · by_cases y1 : y.val=m
      · have eq : R.vertices (cycleStep pivot x.val)=a := by
          simpa only [f,labels,x0,y0,y1,ite_true,ite_false,Nat.lt_irrefl] using same
        exact (old_ne_a _ eq).elim
      · have eq : R.vertices (cycleStep pivot x.val)=b := by
          simpa only [f,labels,x0,y0,y1,ite_true,ite_false,Nat.lt_irrefl] using same
        exact (old_ne_b _ eq).elim
    · by_cases x1 : x.val=m
      · have eq : a=R.vertices (cycleStep pivot y.val) := by
          simpa only [f,labels,x0,y0,x1,ite_true,ite_false,Nat.lt_irrefl] using same
        exact (old_ne_a _ eq.symm).elim
      · have eq : b=R.vertices (cycleStep pivot y.val) := by
          simpa only [f,labels,x0,y0,x1,ite_true,ite_false,Nat.lt_irrefl] using same
        exact (old_ne_b _ eq.symm).elim
    by_cases x1 : x.val=m <;> by_cases y1 : y.val=m
    · exact Fin.ext (by omega)
    · exact (different (by simpa only [f,labels,x0,y0,x1,y1,ite_true,ite_false,Nat.lt_irrefl] using same)).elim
    · exact (different ((by simpa only [f,labels,x0,y0,x1,y1,ite_true,ite_false,Nat.lt_irrefl] using same) :
        b=a).symm).elim
    · exact Fin.ext (by omega)
  have next (j : Fin n) : (relation G).Adj (f j) (f (cycleStep j 1)) := by
    let k := cycleStep j 1
    have jLt := j.isLt
    have kval : k.val=(j.val+1)%n := rfl
    by_cases interior : j.val<(m-1)
    · have ks : k.val=j.val+1 := by rw [kval,Nat.mod_eq_of_lt (by omega)]
      have kl : k.val<m := by omega
      have jl : j.val<m := by omega
      have adj : (relation G).Adj (R.vertices (cycleStep pivot j.val))
          (R.vertices (cycleStep pivot (j.val+1))) := by
        rw [←cycleStep_add]
        exact R.follows _ _ rfl
      change (relation G).Adj (f j) (f k)
      have bound : j.val+1<m := by omega
      simpa only [f,labels,jl,kl,ite_true,ks,bound] using adj
    by_cases atLast : j.val=(m-1)
    · have kl : k.val=m := by rw [kval,atLast,show m-1+1=m by omega,Nat.mod_eq_of_lt (show m<n by omega)]
      have fj : f j=R.vertices i := by
        have jl : j.val<m := by omega
        have back : cycleStep (cycleStep i 1) (m-1)=i := by
          have positive := i.isLt
          rw [cycleStep_add,show 1+(m-1)=m by omega,cycleStep_period]
        dsimp only [f,labels]
        rw [ite_eq_left jl,atLast,back]
      have fk : f k=a := by simp [f,labels,kl]
      change (relation G).Adj (f j) (f k)
      rwa [fj,fk]
    by_cases atFirst : j.val=m
    · have kl : k.val=(m+1) := by rw [kval,atFirst,Nat.mod_eq_of_lt (show m+1<n by omega)]
      change (relation G).Adj (f j) (f k)
      have hk : ¬m+1<m := by omega
      have ne : m+1≠m := by omega
      simpa [f,labels,atFirst,kl,hk,ne] using ab
    have atSecond : j.val=(m+1) := by omega
    have kl : k.val=0 := by rw [kval,atSecond,show m+1+1=n by omega,Nat.mod_self]
    have zero : cycleStep (cycleStep i 1) 0=cycleStep i 1 := Fin.ext (by
      change (pivot.val+0)%m=pivot.val
      rw [Nat.add_zero,Nat.mod_eq_of_lt pivot.isLt])
    change (relation G).Adj (f j) (f k)
    have h0 : 0<m := by have := i.isLt;omega
    have h1 : ¬m+1<m := by omega
    have ne : m+1≠m := by omega
    simpa [f,labels,atSecond,kl,zero,h0,h1,ne] using right
  exact ⟨⟨⟨f,inj⟩,fun j k step=>by
    have eq : k=cycleStep j 1 := Fin.ext step
    subst k
    exact next j⟩,fun _=>rfl⟩

macro "oddHFSInsertDegreeFact%" name:ident : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `RamseyC9.BrandtNine name.getId))

theorem rim_degree {n : Nat} (G : Graph n) (W : Rim G n) (room : 6≤n)
    (avoid : ¬G.ContainsCycle (n-1)) (s : Fin n) :
    let u := W.vertices (cycleStep s (n-1))
    let v := W.vertices s
    let weight := (relation G).degreeIn (List.finRange n) u +
      (relation G).degreeIn (List.finRange n) v
    weight≤n ∧
      (n≤weight → (relation G).Adj u (W.vertices (cycleStep s (n-4))) ∧
        (relation G).Adj v (W.vertices (cycleStep s 3))) := by
  dsimp only
  let K := (relation G).induced W.vertices
  have rim (i : Fin n) : K.Adj i (cycleStep i 1) := W.follows _ _ rfl
  have no : ¬ContainsExact K (n-1) := by
    rintro ⟨f,inj,path⟩
    exact avoid ((C12RimSplice.exact_iff G).mp ⟨W.vertices∘f,W.vertices.injective.comp inj,path⟩)
  have weight (i : Fin n) : K.degreeIn (List.finRange n) i=
      (relation G).degreeIn (List.finRange n) (W.vertices i) :=
    (oddHFSInsertDegreeFact% RamseyC9.Graph.degreeIn_spanning_labels) (relation G)
      W.vertices W.vertices.injective i
  have result := (HFSAdjacentChords.adjacent_chords K (by omega) rim no s)
  dsimp only at result
  have zero : cycleStep s 0=s := Fin.ext (by
    change (s.val+0)%n=s.val
    rw [Nat.add_zero,Nat.mod_eq_of_lt s.isLt])
  rw [zero,weight,weight] at result
  exact ⟨result.1,result.2.1⟩

#print axioms insert
#print axioms rim_degree

end Erdos556External.OddHFSInsert
