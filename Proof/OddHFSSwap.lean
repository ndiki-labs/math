module
import all C13HamiltonianPredecessors

/-! Private Erdős #556 collaboration under Christian Hissibini.
The two exterior vertices replace two actual consecutive rim vertices. -/
namespace Erdos556External.OddHFSSwap

open RamseyC12 C12RostaFrame C12ShortCircumference
open RamseyC9 (cycleStep cycleStep_add)
set_option autoImplicit false

theorem replace {n m : Nat} (G : Graph n) (R : Rim G m) (room : 4≤m) (a b : Fin n)
    (different : a≠b) (ao : a∉Set.range R.vertices) (bo : b∉Set.range R.vertices)
    (ab : (relation G).Adj a b) (i : Fin m)
    (left : (relation G).Adj (R.vertices i) a)
    (right : (relation G).Adj b (R.vertices (cycleStep i 3))) :
    ∃ T : Rim G m, (R.vertices (cycleStep i 1))∉Set.range T.vertices ∧
      (R.vertices (cycleStep i 2))∉Set.range T.vertices := by
  let j₁ := cycleStep i 1
  let j₂ := cycleStep i 2
  let j₃ := cycleStep i 3
  have differentOffsets (a b : Nat) (af : a<m) (bf : b<m) (ne : a≠b) :
      cycleStep i a≠cycleStep i b := by
    intro eq
    have h : (⟨a,af⟩ : Fin m)=⟨b,bf⟩ := RamseyC9.cycleRotation_injective i eq
    exact ne (congrArg Fin.val h)
  have ij₁ : i≠j₁ := by
    have start : cycleStep i 0=i := Fin.ext (Nat.mod_eq_of_lt i.isLt)
    exact fun e=>differentOffsets 0 1 (by omega) (by omega) (by decide) (start.trans e)
  have ij₂ : i≠j₂ := by
    have start : cycleStep i 0=i := Fin.ext (Nat.mod_eq_of_lt i.isLt)
    exact fun e=>differentOffsets 0 2 (by omega) (by omega) (by decide) (start.trans e)
  have j₁j₂ : j₁≠j₂ := differentOffsets 1 2 (by omega) (by omega) (by decide)
  have j₃j₁ : j₃≠j₁ := differentOffsets 3 1 (by omega) (by omega) (by decide)
  have j₃j₂ : j₃≠j₂ := differentOffsets 3 2 (by omega) (by omega) (by decide)
  have s₁ : cycleStep j₁ 1=j₂ := cycleStep_add i 1 1
  have s₂ : cycleStep j₂ 1=j₃ := cycleStep_add i 2 1
  have step_inj (x y : Fin m) (h : cycleStep x 1=cycleStep y 1) : x=y := by
    let a : Fin m := ⟨1,by omega⟩
    have equiv (t : Fin m) : cycleStep t 1=cycleStep a t.val := Fin.ext (by
      change (t.val+1)%m=(1+t.val)%m;rw [Nat.add_comm])
    exact RamseyC9.cycleRotation_injective a ((equiv x).symm.trans (h.trans (equiv y)))
  let f (j : Fin m) := if j=j₁ then a else if j=j₂ then b else R.vertices j
  have old_ne_a (j : Fin m) : R.vertices j≠a := fun e=>ao ⟨j,e⟩
  have old_ne_b (j : Fin m) : R.vertices j≠b := fun e=>bo ⟨j,e⟩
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
  have next (j : Fin m) : (relation G).Adj (f j) (f (cycleStep j 1)) := by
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
  let T : Rim G m := ⟨⟨f,inj⟩,fun x y hy=>by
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

/-- Total degree of the two physical omissions of a near-spanning cycle. -/
noncomputable def pairWeight {n : Nat} (G : Graph n) (a b : Fin n) : Nat :=
  (relation G).degreeIn (List.finRange n) a + (relation G).degreeIn (List.finRange n) b

def Maximal {n : Nat} (G : Graph n) (P : C13HamiltonianPredecessors.Two G) : Prop :=
  ∀ Q : C13HamiltonianPredecessors.Two G, pairWeight G Q.first Q.second ≤
    pairWeight G P.first P.second

theorem recruit_maximal {n : Nat} (G : Graph n) (room : 15≤n) (hamiltonian : G.ContainsCycle n)
    (absent : ¬G.ContainsCycle (n-1)) (dense : (n-1)*(n-1)+4<4*G.edgeCount) :
    ∃ P : C13HamiltonianPredecessors.Two G, Maximal G P := by
  classical
  obtain ⟨P⟩ := C13HamiltonianPredecessors.two G (by omega) hamiltonian absent dense
  let admissible (w : Nat) := ∃ P : C13HamiltonianPredecessors.Two G,
    pairWeight G P.first P.second=w
  have witness : admissible (pairWeight G P.first P.second) := ⟨P,rfl⟩
  have bound (a b : Fin n) : pairWeight G a b≤2*n := by
    have ca := List.countP_le_length (p:=fun v=>decide ((relation G).Adj a v))
      (l:=List.finRange n)
    have cb := List.countP_le_length (p:=fun v=>decide ((relation G).Adj b v))
      (l:=List.finRange n)
    rw [List.length_finRange] at ca cb
    change (relation G).degreeIn (List.finRange n) a≤n at ca
    change (relation G).degreeIn (List.finRange n) b≤n at cb
    unfold pairWeight
    omega
  obtain ⟨M,top⟩ := Nat.findGreatest_spec (P:=admissible) (bound P.first P.second) witness
  refine ⟨M,fun Q=>?_⟩
  rw [top]
  exact Nat.le_findGreatest (P:=admissible) (bound Q.first Q.second) ⟨Q,rfl⟩

theorem maximal_swap {n : Nat} (G : Graph n) (P : C13HamiltonianPredecessors.Two G)
    (room : 6≤n) (maximal : Maximal G P) (i : Fin (n-2))
    (x y : Fin n) (different : x≠y)
    (xOff : x∉Set.range P.retained.vertices) (yOff : y∉Set.range P.retained.vertices)
    (xy : (relation G).Adj x y)
    (left : (relation G).Adj (P.retained.vertices i) x)
    (right : (relation G).Adj y (P.retained.vertices (cycleStep i 3))) :
    pairWeight G (P.retained.vertices (cycleStep i 1)) (P.retained.vertices (cycleStep i 2))
      ≤ pairWeight G P.first P.second := by
  set u := P.retained.vertices (cycleStep i 1)
  set v := P.retained.vertices (cycleStep i 2)
  by_contra! h
  obtain ⟨T,uOff,vOff⟩ := replace G P.retained (by omega) x y different xOff yOff xy i left right
  have uv : (relation G).Adj u v := P.retained.follows _ _ (congrArg Fin.val (cycleStep_add i 1 1).symm)
  have lower : n-3 ≤ pairWeight G u v := by
    have p := P.lower
    change n-3 ≤ pairWeight G P.first P.second at p
    omega
  exact (Nat.not_le_of_lt h) (maximal
    ⟨T,u,v,fun e=>(relation G).loopless u (e.symm ▸ uv),uv,uOff,vOff,lower⟩)

#print axioms recruit_maximal
#print axioms maximal_swap


end Erdos556External.OddHFSSwap
