module
public meta import Lean.PrivateName
import all C13HamiltonianPredecessors

/-! Private Erdős #556 collaboration under Christian Hissibini.
A physical Hamiltonian rim by inserting the adjacent exterior pair. -/
namespace Erdos556External.TeamC50Insert

open RamseyC12 C12RostaFrame C12ShortCircumference
open RamseyC9 (cycleStep cycleStep_add cycleRotation_injective)
open ExteriorBlockReduction (ContainsExact)
set_option autoImplicit false

def labels (G : Graph 51) (R : Rim G 49) (i : Fin 49) (a b : Fin 51)
    (j : Fin 51) : Fin 51 :=
  if j.val<49 then R.vertices (cycleStep (cycleStep i 1) j.val)
  else if j.val=49 then a else b

theorem insert (G : Graph 51) (R : Rim G 49) (i : Fin 49) (a b : Fin 51)
    (different : a≠b) (ao : a∉Set.range R.vertices) (bo : b∉Set.range R.vertices)
    (ab : (relation G).Adj a b)
    (left : (relation G).Adj (R.vertices i) a)
    (right : (relation G).Adj b (R.vertices (cycleStep i 1))) :
    ∃ W : Rim G 51, ∀ j,W.vertices j=labels G R i a b j := by
  let f := labels G R i a b
  let pivot := cycleStep i 1
  have old_ne_a (j : Fin 49) : R.vertices j≠a := fun e=>ao ⟨j,e⟩
  have old_ne_b (j : Fin 49) : R.vertices j≠b := fun e=>bo ⟨j,e⟩
  have inj : Function.Injective f := by
    intro x y same
    have hx := x.isLt
    have hy := y.isLt
    by_cases x0 : x.val<49 <;> by_cases y0 : y.val<49
    · have eq : R.vertices (cycleStep pivot x.val)=R.vertices (cycleStep pivot y.val) := by
        simpa only [f,labels,x0,y0,ite_true] using same
      have eq' : (⟨x.val,x0⟩ : Fin 49)=⟨y.val,y0⟩ :=
        cycleRotation_injective pivot (R.vertices.injective eq)
      exact Fin.ext (congrArg (fun i : Fin 49=>i.val) eq')
    · by_cases y1 : y.val=49
      · have eq : R.vertices (cycleStep pivot x.val)=a := by
          simpa only [f,labels,x0,y0,y1,ite_true,ite_false,Nat.lt_irrefl] using same
        exact (old_ne_a _ eq).elim
      · have eq : R.vertices (cycleStep pivot x.val)=b := by
          simpa only [f,labels,x0,y0,y1,ite_true,ite_false,Nat.lt_irrefl] using same
        exact (old_ne_b _ eq).elim
    · by_cases x1 : x.val=49
      · have eq : a=R.vertices (cycleStep pivot y.val) := by
          simpa only [f,labels,x0,y0,x1,ite_true,ite_false,Nat.lt_irrefl] using same
        exact (old_ne_a _ eq.symm).elim
      · have eq : b=R.vertices (cycleStep pivot y.val) := by
          simpa only [f,labels,x0,y0,x1,ite_true,ite_false,Nat.lt_irrefl] using same
        exact (old_ne_b _ eq.symm).elim
    by_cases x1 : x.val=49 <;> by_cases y1 : y.val=49
    · exact Fin.ext (by omega)
    · exact (different (by simpa only [f,labels,x0,y0,x1,y1,ite_true,ite_false,Nat.lt_irrefl] using same)).elim
    · exact (different ((by simpa only [f,labels,x0,y0,x1,y1,ite_true,ite_false,Nat.lt_irrefl] using same) :
        b=a).symm).elim
    · exact Fin.ext (by omega)
  have next (j : Fin 51) : (relation G).Adj (f j) (f (cycleStep j 1)) := by
    let k := cycleStep j 1
    have jLt := j.isLt
    have kval : k.val=(j.val+1)%51 := rfl
    by_cases interior : j.val<48
    · have ks : k.val=j.val+1 := by rw [kval,Nat.mod_eq_of_lt (by omega)]
      have kl : k.val<49 := by omega
      have jl : j.val<49 := by omega
      have adj : (relation G).Adj (R.vertices (cycleStep pivot j.val))
          (R.vertices (cycleStep pivot (j.val+1))) := by
        rw [←cycleStep_add]
        exact R.follows _ _ rfl
      change (relation G).Adj (f j) (f k)
      have bound : j.val+1<49 := by omega
      simpa only [f,labels,jl,kl,ite_true,ks,bound] using adj
    by_cases at70 : j.val=48
    · have kl : k.val=49 := by rw [kval,at70]
      have fj : f j=R.vertices i := by
        have jl : j.val<49 := by omega
        dsimp only [f,labels]
        rw [ite_eq_left jl,at70,show cycleStep (cycleStep i 1) 48=cycleStep i 49 from cycleStep_add i 1 48]
        congr 1
        apply Fin.ext
        change (i.val+49)%49=i.val
        rw [Nat.add_mod_right,Nat.mod_eq_of_lt i.isLt]
      have fk : f k=a := by simp [f,labels,kl]
      change (relation G).Adj (f j) (f k)
      rwa [fj,fk]
    by_cases at71 : j.val=49
    · have kl : k.val=50 := by rw [kval,at71]
      change (relation G).Adj (f j) (f k)
      simpa [f,labels,at71,kl] using ab
    have at72 : j.val=50 := by omega
    have kl : k.val=0 := by rw [kval,at72]
    have zero : cycleStep (cycleStep i 1) 0=cycleStep i 1 := Fin.ext (by
      change (pivot.val+0)%49=pivot.val
      rw [Nat.add_zero,Nat.mod_eq_of_lt pivot.isLt])
    change (relation G).Adj (f j) (f k)
    simpa [f,labels,at72,kl,zero] using right
  exact ⟨⟨⟨f,inj⟩,fun j k step=>by
    have eq : k=cycleStep j 1 := Fin.ext step
    subst k
    exact next j⟩,fun _=>rfl⟩

macro "teamC64DegreeFact%" name:ident : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `RamseyC9.BrandtNine name.getId))

theorem rim_degree (G : Graph 51) (W : Rim G 51) (avoid : ¬G.ContainsCycle 50)
    (s : Fin 51) :
    let u := W.vertices (cycleStep s 50)
    let v := W.vertices s
    let weight := (relation G).degreeIn (List.finRange 51) u +
      (relation G).degreeIn (List.finRange 51) v
    weight≤51 ∧
      (51≤weight → (relation G).Adj u (W.vertices (cycleStep s 47)) ∧
        (relation G).Adj v (W.vertices (cycleStep s 3))) := by
  dsimp only
  let K := (relation G).induced W.vertices
  have rim (i : Fin 51) : K.Adj i (cycleStep i 1) := W.follows _ _ rfl
  have no : ¬ContainsExact K 50 := by
    rintro ⟨f,inj,path⟩
    exact avoid ((C12RimSplice.exact_iff G).mp ⟨W.vertices∘f,W.vertices.injective.comp inj,path⟩)
  have weight (i : Fin 51) : K.degreeIn (List.finRange 51) i=
      (relation G).degreeIn (List.finRange 51) (W.vertices i) :=
    (teamC64DegreeFact% RamseyC9.Graph.degreeIn_spanning_labels) (relation G)
      W.vertices W.vertices.injective i
  have result := (HFSAdjacentChords.adjacent_chords K (by omega) rim no s)
  dsimp only at result
  have zero : cycleStep s 0=s := Fin.ext (by
    change (s.val+0)%51=s.val
    rw [Nat.add_zero,Nat.mod_eq_of_lt s.isLt])
  rw [zero,weight,weight] at result
  exact ⟨result.1,result.2.1⟩

#print axioms insert
#print axioms rim_degree

end Erdos556External.TeamC50Insert
