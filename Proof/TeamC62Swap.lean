module
import all C13HamiltonianPredecessors

/-! Private Erdős #556 collaboration under Christian Hissibini.
The two exterior vertices replace two actual consecutive rim vertices. -/
namespace Erdos556External.TeamC62Swap

open RamseyC12 C12RostaFrame C12ShortCircumference
open RamseyC9 (cycleStep cycleStep_add)
set_option autoImplicit false

theorem replace (G : Graph 63) (R : Rim G 61) (a b : Fin 63)
    (different : a≠b) (ao : a∉Set.range R.vertices) (bo : b∉Set.range R.vertices)
    (ab : (relation G).Adj a b) (i : Fin 61)
    (left : (relation G).Adj (R.vertices i) a)
    (right : (relation G).Adj b (R.vertices (cycleStep i 3))) :
    ∃ T : Rim G 61, (R.vertices (cycleStep i 1))∉Set.range T.vertices ∧
      (R.vertices (cycleStep i 2))∉Set.range T.vertices := by
  let j₁ := cycleStep i 1
  let j₂ := cycleStep i 2
  let j₃ := cycleStep i 3
  have ij₁ : i≠j₁ := by
    intro e
    have h := congrArg Fin.val e
    change i.val=(i.val+1)%61 at h
    have := i.isLt
    omega
  have ij₂ : i≠j₂ := by
    intro e
    have h := congrArg Fin.val e
    change i.val=(i.val+2)%61 at h
    have := i.isLt
    omega
  have j₁j₂ : j₁≠j₂ := by
    intro e
    have h := congrArg Fin.val e
    change (i.val+1)%61=(i.val+2)%61 at h
    have := i.isLt
    omega
  have j₃j₁ : j₃≠j₁ := by
    intro e
    have h := congrArg Fin.val e
    change (i.val+3)%61=(i.val+1)%61 at h
    have := i.isLt
    omega
  have j₃j₂ : j₃≠j₂ := by
    intro e
    have h := congrArg Fin.val e
    change (i.val+3)%61=(i.val+2)%61 at h
    have := i.isLt
    omega
  have s₁ : cycleStep j₁ 1=j₂ := cycleStep_add i 1 1
  have s₂ : cycleStep j₂ 1=j₃ := cycleStep_add i 2 1
  have step_inj (x y : Fin 61) (h : cycleStep x 1=cycleStep y 1) : x=y := by
    apply Fin.ext
    have eq := congrArg Fin.val h
    change (x.val+1)%61=(y.val+1)%61 at eq
    have := x.isLt
    have := y.isLt
    omega
  let f (j : Fin 61) := if j=j₁ then a else if j=j₂ then b else R.vertices j
  have old_ne_a (j : Fin 61) : R.vertices j≠a := fun e=>ao ⟨j,e⟩
  have old_ne_b (j : Fin 61) : R.vertices j≠b := fun e=>bo ⟨j,e⟩
  have inj : Function.Injective f := by
    intro x y same
    by_cases x1 : x=j₁ <;> by_cases x2 : x=j₂ <;>
      by_cases y1 : y=j₁ <;> by_cases y2 : y=j₂
    all_goals
      simp only [f,j₁j₂.symm,x1,x2,y1,y2,ite_true,ite_false] at same
      first
      | exact (j₁j₂ (x1.symm.trans x2)).elim
      | exact (j₁j₂ (y1.symm.trans y2)).elim
      | exact x1.trans y1.symm
      | exact x2.trans y2.symm
      | exact (different same).elim
      | exact (different same.symm).elim
      | exact (old_ne_a _ same).elim
      | exact (old_ne_a _ same.symm).elim
      | exact (old_ne_b _ same).elim
      | exact (old_ne_b _ same.symm).elim
      | exact R.vertices.injective same
  have next (j : Fin 61) : (relation G).Adj (f j) (f (cycleStep j 1)) := by
    by_cases ji : j=i
    · subst j
      simpa only [f,ij₁,ij₂,ite_false,show cycleStep i 1=j₁ from rfl,ite_true] using left
    by_cases j1 : j=j₁
    · subst j
      simpa only [f,s₁,j₁j₂.symm,ite_true,ite_false] using ab
    by_cases j2 : j=j₂
    · subst j
      simpa only [f,s₂,j₁j₂.symm,j₃j₁,j₃j₂,ite_true,ite_false] using right
    have n1 : cycleStep j 1≠j₁ := fun e=>ji (step_inj j i e)
    have n2 : cycleStep j 1≠j₂ := fun e=>j1 (step_inj j j₁ (e.trans s₁.symm))
    have adj : (relation G).Adj (R.vertices j) (R.vertices (cycleStep j 1)) :=
      R.follows j _ rfl
    simpa only [f,j1,j2,n1,n2,ite_false] using adj
  let T : Rim G 61 := ⟨⟨f,inj⟩,fun x y hy=>by
    have eq : y=cycleStep x 1 := Fin.ext hy
    subst y
    exact next x⟩
  refine ⟨T,?_,?_⟩
  · rintro ⟨j,h⟩
    change f j=R.vertices j₁ at h
    by_cases j1 : j=j₁ <;> by_cases j2 : j=j₂
    all_goals
      simp only [f,j₁j₂.symm,j1,j2,ite_true,ite_false] at h
      first
      | exact old_ne_a _ h.symm
      | exact old_ne_b _ h.symm
      | exact j1 (R.vertices.injective h)
  · rintro ⟨j,h⟩
    change f j=R.vertices j₂ at h
    by_cases j1 : j=j₁ <;> by_cases j2 : j=j₂
    all_goals
      simp only [f,j₁j₂.symm,j1,j2,ite_true,ite_false] at h
      first
      | exact old_ne_a _ h.symm
      | exact old_ne_b _ h.symm
      | exact j2 (R.vertices.injective h)

#print axioms replace

/-- Total degree of the two physical omissions of a 61-cycle. -/
noncomputable def pairWeight (G : Graph 63) (a b : Fin 63) : Nat :=
  (relation G).degreeIn (List.finRange 63) a + (relation G).degreeIn (List.finRange 63) b

def Maximal (G : Graph 63) (P : C13HamiltonianPredecessors.Two G) : Prop :=
  ∀ Q : C13HamiltonianPredecessors.Two G, pairWeight G Q.first Q.second ≤
    pairWeight G P.first P.second

theorem recruit_maximal (G : Graph 63) (hamiltonian : G.ContainsCycle 63)
    (absent : ¬G.ContainsCycle 62) (dense : 62*62+4<4*G.edgeCount) :
    ∃ P : C13HamiltonianPredecessors.Two G, Maximal G P := by
  classical
  obtain ⟨P⟩ := C13HamiltonianPredecessors.two G (by omega) hamiltonian absent dense
  let admissible (w : Nat) := ∃ P : C13HamiltonianPredecessors.Two G,
    pairWeight G P.first P.second=w
  have witness : admissible (pairWeight G P.first P.second) := ⟨P,rfl⟩
  have bound (a b : Fin 63) : pairWeight G a b≤130 := by
    have ca := List.countP_le_length (p:=fun v=>decide ((relation G).Adj a v))
      (l:=List.finRange 63)
    have cb := List.countP_le_length (p:=fun v=>decide ((relation G).Adj b v))
      (l:=List.finRange 63)
    rw [List.length_finRange] at ca cb
    change (relation G).degreeIn (List.finRange 63) a≤63 at ca
    change (relation G).degreeIn (List.finRange 63) b≤63 at cb
    unfold pairWeight
    omega
  obtain ⟨M,top⟩ := Nat.findGreatest_spec (P:=admissible) (bound P.first P.second) witness
  refine ⟨M,fun Q=>?_⟩
  rw [top]
  exact Nat.le_findGreatest (P:=admissible) (bound Q.first Q.second) ⟨Q,rfl⟩

theorem maximal_swap (G : Graph 63) (P : C13HamiltonianPredecessors.Two G)
    (maximal : Maximal G P) (i : Fin 61)
    (x y : Fin 63) (different : x≠y)
    (xOff : x∉Set.range P.retained.vertices) (yOff : y∉Set.range P.retained.vertices)
    (xy : (relation G).Adj x y)
    (left : (relation G).Adj (P.retained.vertices i) x)
    (right : (relation G).Adj y (P.retained.vertices (cycleStep i 3))) :
    pairWeight G (P.retained.vertices (cycleStep i 1)) (P.retained.vertices (cycleStep i 2))
      ≤ pairWeight G P.first P.second := by
  set u := P.retained.vertices (cycleStep i 1)
  set v := P.retained.vertices (cycleStep i 2)
  by_contra! h
  obtain ⟨T,uOff,vOff⟩ := replace G P.retained x y different xOff yOff xy i left right
  have uv : (relation G).Adj u v := P.retained.follows _ _ (congrArg Fin.val (cycleStep_add i 1 1).symm)
  have lower : 63-3 ≤ pairWeight G u v := by
    have p := P.lower
    change 63-3 ≤ pairWeight G P.first P.second at p
    omega
  exact (Nat.not_le_of_lt h) (maximal
    ⟨T,u,v,fun e=>(relation G).loopless u (e.symm ▸ uv),uv,uOff,vOff,lower⟩)

#print axioms recruit_maximal
#print axioms maximal_swap


end Erdos556External.TeamC62Swap
