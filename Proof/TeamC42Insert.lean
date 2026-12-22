module
public meta import Lean.PrivateName
import all C13HamiltonianPredecessors

/-! Private Erdős #556 collaboration under Christian Hissibini.
A physical Hamiltonian rim by inserting the adjacent exterior pair. -/
namespace Erdos556External.TeamC42Insert

open RamseyC12 C12RostaFrame C12ShortCircumference
open RamseyC9 (cycleStep cycleStep_add cycleRotation_injective)
open ExteriorBlockReduction (ContainsExact)
set_option autoImplicit false

def labels (G : Graph 43) (R : Rim G 41) (i : Fin 41) (a b : Fin 43)
    (j : Fin 43) : Fin 43 :=
  if j.val<41 then R.vertices (cycleStep (cycleStep i 1) j.val)
  else if j.val=41 then a else b

theorem insert (G : Graph 43) (R : Rim G 41) (i : Fin 41) (a b : Fin 43)
    (different : a≠b) (ao : a∉Set.range R.vertices) (bo : b∉Set.range R.vertices)
    (ab : (relation G).Adj a b)
    (left : (relation G).Adj (R.vertices i) a)
    (right : (relation G).Adj b (R.vertices (cycleStep i 1))) :
    ∃ W : Rim G 43, ∀ j,W.vertices j=labels G R i a b j := by
  let f := labels G R i a b
  let pivot := cycleStep i 1
  have old_ne_a (j : Fin 41) : R.vertices j≠a := fun e=>ao ⟨j,e⟩
  have old_ne_b (j : Fin 41) : R.vertices j≠b := fun e=>bo ⟨j,e⟩
  have inj : Function.Injective f := by
    intro x y same
    have hx := x.isLt
    have hy := y.isLt
    by_cases x0 : x.val<41 <;> by_cases y0 : y.val<41
    · have eq : R.vertices (cycleStep pivot x.val)=R.vertices (cycleStep pivot y.val) := by
        simpa only [f,labels,x0,y0,ite_true] using same
      have eq' : (⟨x.val,x0⟩ : Fin 41)=⟨y.val,y0⟩ :=
        cycleRotation_injective pivot (R.vertices.injective eq)
      exact Fin.ext (congrArg (fun i : Fin 41=>i.val) eq')
    · by_cases y1 : y.val=41
      · have eq : R.vertices (cycleStep pivot x.val)=a := by
          simpa only [f,labels,x0,y0,y1,ite_true,ite_false,Nat.lt_irrefl] using same
        exact (old_ne_a _ eq).elim
      · have eq : R.vertices (cycleStep pivot x.val)=b := by
          simpa only [f,labels,x0,y0,y1,ite_true,ite_false,Nat.lt_irrefl] using same
        exact (old_ne_b _ eq).elim
    · by_cases x1 : x.val=41
      · have eq : a=R.vertices (cycleStep pivot y.val) := by
          simpa only [f,labels,x0,y0,x1,ite_true,ite_false,Nat.lt_irrefl] using same
        exact (old_ne_a _ eq.symm).elim
      · have eq : b=R.vertices (cycleStep pivot y.val) := by
          simpa only [f,labels,x0,y0,x1,ite_true,ite_false,Nat.lt_irrefl] using same
        exact (old_ne_b _ eq.symm).elim
    by_cases x1 : x.val=41 <;> by_cases y1 : y.val=41
    · exact Fin.ext (by omega)
    · exact (different (by simpa only [f,labels,x0,y0,x1,y1,ite_true,ite_false,Nat.lt_irrefl] using same)).elim
    · exact (different ((by simpa only [f,labels,x0,y0,x1,y1,ite_true,ite_false,Nat.lt_irrefl] using same) :
        b=a).symm).elim
    · exact Fin.ext (by omega)
  have next (j : Fin 43) : (relation G).Adj (f j) (f (cycleStep j 1)) := by
    let k := cycleStep j 1
    have jLt := j.isLt
    have kval : k.val=(j.val+1)%43 := rfl
    by_cases interior : j.val<40
    · have ks : k.val=j.val+1 := by rw [kval,Nat.mod_eq_of_lt (by omega)]
      have kl : k.val<41 := by omega
      have jl : j.val<41 := by omega
      have adj : (relation G).Adj (R.vertices (cycleStep pivot j.val))
          (R.vertices (cycleStep pivot (j.val+1))) := by
        rw [←cycleStep_add]
        exact R.follows _ _ rfl
      change (relation G).Adj (f j) (f k)
      have bound : j.val+1<41 := by omega
      simpa only [f,labels,jl,kl,ite_true,ks,bound] using adj
    by_cases at70 : j.val=40
    · have kl : k.val=41 := by rw [kval,at70]
      have fj : f j=R.vertices i := by
        have jl : j.val<41 := by omega
        dsimp only [f,labels]
        rw [ite_eq_left jl,at70,show cycleStep (cycleStep i 1) 40=cycleStep i 41 from cycleStep_add i 1 40]
        congr 1
        apply Fin.ext
        change (i.val+41)%41=i.val
        rw [Nat.add_mod_right,Nat.mod_eq_of_lt i.isLt]
      have fk : f k=a := by simp [f,labels,kl]
      change (relation G).Adj (f j) (f k)
      rwa [fj,fk]
    by_cases at71 : j.val=41
    · have kl : k.val=42 := by rw [kval,at71]
      change (relation G).Adj (f j) (f k)
      simpa [f,labels,at71,kl] using ab
    have at72 : j.val=42 := by omega
    have kl : k.val=0 := by rw [kval,at72]
    have zero : cycleStep (cycleStep i 1) 0=cycleStep i 1 := Fin.ext (by
      change (pivot.val+0)%41=pivot.val
      rw [Nat.add_zero,Nat.mod_eq_of_lt pivot.isLt])
    change (relation G).Adj (f j) (f k)
    simpa [f,labels,at72,kl,zero] using right
  exact ⟨⟨⟨f,inj⟩,fun j k step=>by
    have eq : k=cycleStep j 1 := Fin.ext step
    subst k
    exact next j⟩,fun _=>rfl⟩

macro "teamC64DegreeFact%" name:ident : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `RamseyC9.BrandtNine name.getId))

theorem rim_degree (G : Graph 43) (W : Rim G 43) (avoid : ¬G.ContainsCycle 42)
    (s : Fin 43) :
    let u := W.vertices (cycleStep s 42)
    let v := W.vertices s
    let weight := (relation G).degreeIn (List.finRange 43) u +
      (relation G).degreeIn (List.finRange 43) v
    weight≤43 ∧
      (43≤weight → (relation G).Adj u (W.vertices (cycleStep s 39)) ∧
        (relation G).Adj v (W.vertices (cycleStep s 3))) := by
  dsimp only
  let K := (relation G).induced W.vertices
  have rim (i : Fin 43) : K.Adj i (cycleStep i 1) := W.follows _ _ rfl
  have no : ¬ContainsExact K 42 := by
    rintro ⟨f,inj,path⟩
    exact avoid ((C12RimSplice.exact_iff G).mp ⟨W.vertices∘f,W.vertices.injective.comp inj,path⟩)
  have weight (i : Fin 43) : K.degreeIn (List.finRange 43) i=
      (relation G).degreeIn (List.finRange 43) (W.vertices i) :=
    (teamC64DegreeFact% RamseyC9.Graph.degreeIn_spanning_labels) (relation G)
      W.vertices W.vertices.injective i
  have result := (HFSAdjacentChords.adjacent_chords K (by omega) rim no s)
  dsimp only at result
  have zero : cycleStep s 0=s := Fin.ext (by
    change (s.val+0)%43=s.val
    rw [Nat.add_zero,Nat.mod_eq_of_lt s.isLt])
  rw [zero,weight,weight] at result
  exact ⟨result.1,result.2.1⟩

#print axioms insert
#print axioms rim_degree

end Erdos556External.TeamC42Insert
