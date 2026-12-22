module
public meta import Lean.PrivateName
import all C13HamiltonianPredecessors

/-! Private Erdős #556 collaboration under Christian Hissibini.
A physical Hamiltonian rim by inserting the adjacent exterior pair. -/
namespace Erdos556External.TeamC22Insert

open RamseyC12 C12RostaFrame C12ShortCircumference
open RamseyC9 (cycleStep cycleStep_add cycleRotation_injective)
open ExteriorBlockReduction (ContainsExact)
set_option autoImplicit false

def labels (G : Graph 23) (R : Rim G 21) (i : Fin 21) (a b : Fin 23)
    (j : Fin 23) : Fin 23 :=
  if j.val<21 then R.vertices (cycleStep (cycleStep i 1) j.val)
  else if j.val=21 then a else b

theorem insert (G : Graph 23) (R : Rim G 21) (i : Fin 21) (a b : Fin 23)
    (different : a≠b) (ao : a∉Set.range R.vertices) (bo : b∉Set.range R.vertices)
    (ab : (relation G).Adj a b)
    (left : (relation G).Adj (R.vertices i) a)
    (right : (relation G).Adj b (R.vertices (cycleStep i 1))) :
    ∃ W : Rim G 23, ∀ j,W.vertices j=labels G R i a b j := by
  let f := labels G R i a b
  let pivot := cycleStep i 1
  have old_ne_a (j : Fin 21) : R.vertices j≠a := fun e=>ao ⟨j,e⟩
  have old_ne_b (j : Fin 21) : R.vertices j≠b := fun e=>bo ⟨j,e⟩
  have inj : Function.Injective f := by
    intro x y same
    have hx := x.isLt
    have hy := y.isLt
    by_cases x0 : x.val<21 <;> by_cases y0 : y.val<21
    · have eq : R.vertices (cycleStep pivot x.val)=R.vertices (cycleStep pivot y.val) := by
        simpa only [f,labels,x0,y0,ite_true] using same
      have eq' : (⟨x.val,x0⟩ : Fin 21)=⟨y.val,y0⟩ :=
        cycleRotation_injective pivot (R.vertices.injective eq)
      exact Fin.ext (congrArg (fun i : Fin 21=>i.val) eq')
    · by_cases y1 : y.val=21
      · have eq : R.vertices (cycleStep pivot x.val)=a := by
          simpa only [f,labels,x0,y0,y1,ite_true,ite_false,Nat.lt_irrefl] using same
        exact (old_ne_a _ eq).elim
      · have eq : R.vertices (cycleStep pivot x.val)=b := by
          simpa only [f,labels,x0,y0,y1,ite_true,ite_false,Nat.lt_irrefl] using same
        exact (old_ne_b _ eq).elim
    · by_cases x1 : x.val=21
      · have eq : a=R.vertices (cycleStep pivot y.val) := by
          simpa only [f,labels,x0,y0,x1,ite_true,ite_false,Nat.lt_irrefl] using same
        exact (old_ne_a _ eq.symm).elim
      · have eq : b=R.vertices (cycleStep pivot y.val) := by
          simpa only [f,labels,x0,y0,x1,ite_true,ite_false,Nat.lt_irrefl] using same
        exact (old_ne_b _ eq.symm).elim
    by_cases x1 : x.val=21 <;> by_cases y1 : y.val=21
    · exact Fin.ext (by omega)
    · exact (different (by simpa only [f,labels,x0,y0,x1,y1,ite_true,ite_false,Nat.lt_irrefl] using same)).elim
    · exact (different ((by simpa only [f,labels,x0,y0,x1,y1,ite_true,ite_false,Nat.lt_irrefl] using same) :
        b=a).symm).elim
    · exact Fin.ext (by omega)
  have next (j : Fin 23) : (relation G).Adj (f j) (f (cycleStep j 1)) := by
    let k := cycleStep j 1
    have jLt := j.isLt
    have kval : k.val=(j.val+1)%23 := rfl
    by_cases interior : j.val<20
    · have ks : k.val=j.val+1 := by rw [kval,Nat.mod_eq_of_lt (by omega)]
      have kl : k.val<21 := by omega
      have jl : j.val<21 := by omega
      have adj : (relation G).Adj (R.vertices (cycleStep pivot j.val))
          (R.vertices (cycleStep pivot (j.val+1))) := by
        rw [←cycleStep_add]
        exact R.follows _ _ rfl
      change (relation G).Adj (f j) (f k)
      have bound : j.val+1<21 := by omega
      simpa only [f,labels,jl,kl,ite_true,ks,bound] using adj
    by_cases at70 : j.val=20
    · have kl : k.val=21 := by rw [kval,at70]
      have fj : f j=R.vertices i := by
        have jl : j.val<21 := by omega
        dsimp only [f,labels]
        rw [ite_eq_left jl,at70,show cycleStep (cycleStep i 1) 20=cycleStep i 21 from cycleStep_add i 1 20]
        congr 1
        apply Fin.ext
        change (i.val+21)%21=i.val
        rw [Nat.add_mod_right,Nat.mod_eq_of_lt i.isLt]
      have fk : f k=a := by simp [f,labels,kl]
      change (relation G).Adj (f j) (f k)
      rwa [fj,fk]
    by_cases at71 : j.val=21
    · have kl : k.val=22 := by rw [kval,at71]
      change (relation G).Adj (f j) (f k)
      simpa [f,labels,at71,kl] using ab
    have at72 : j.val=22 := by omega
    have kl : k.val=0 := by rw [kval,at72]
    have zero : cycleStep (cycleStep i 1) 0=cycleStep i 1 := Fin.ext (by
      change (pivot.val+0)%21=pivot.val
      rw [Nat.add_zero,Nat.mod_eq_of_lt pivot.isLt])
    change (relation G).Adj (f j) (f k)
    simpa [f,labels,at72,kl,zero] using right
  exact ⟨⟨⟨f,inj⟩,fun j k step=>by
    have eq : k=cycleStep j 1 := Fin.ext step
    subst k
    exact next j⟩,fun _=>rfl⟩

macro "teamC64DegreeFact%" name:ident : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `RamseyC9.BrandtNine name.getId))

theorem rim_degree (G : Graph 23) (W : Rim G 23) (avoid : ¬G.ContainsCycle 22)
    (s : Fin 23) :
    let u := W.vertices (cycleStep s 22)
    let v := W.vertices s
    let weight := (relation G).degreeIn (List.finRange 23) u +
      (relation G).degreeIn (List.finRange 23) v
    weight≤23 ∧
      (23≤weight → (relation G).Adj u (W.vertices (cycleStep s 19)) ∧
        (relation G).Adj v (W.vertices (cycleStep s 3))) := by
  dsimp only
  let K := (relation G).induced W.vertices
  have rim (i : Fin 23) : K.Adj i (cycleStep i 1) := W.follows _ _ rfl
  have no : ¬ContainsExact K 22 := by
    rintro ⟨f,inj,path⟩
    exact avoid ((C12RimSplice.exact_iff G).mp ⟨W.vertices∘f,W.vertices.injective.comp inj,path⟩)
  have weight (i : Fin 23) : K.degreeIn (List.finRange 23) i=
      (relation G).degreeIn (List.finRange 23) (W.vertices i) :=
    (teamC64DegreeFact% RamseyC9.Graph.degreeIn_spanning_labels) (relation G)
      W.vertices W.vertices.injective i
  have result := (HFSAdjacentChords.adjacent_chords K (by omega) rim no s)
  dsimp only at result
  have zero : cycleStep s 0=s := Fin.ext (by
    change (s.val+0)%23=s.val
    rw [Nat.add_zero,Nat.mod_eq_of_lt s.isLt])
  rw [zero,weight,weight] at result
  exact ⟨result.1,result.2.1⟩

#print axioms insert
#print axioms rim_degree

end Erdos556External.TeamC22Insert
