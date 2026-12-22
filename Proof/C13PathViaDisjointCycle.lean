module
public meta import Lean.PrivateName
import all C13SixBlockEndpointPath

/-! Christian Hissibini, private. Reuse the qualified two-terminal
recruitment to route through a cycle disjoint from the prescribed ends. -/
namespace Erdos556External.C13PathViaDisjointCycle

open RamseyC12 C12RostaFrame C13PathsOnDisjointSets
open C12ShortCircumference (relation)
open scoped Classical
set_option autoImplicit false
set_option maxRecDepth 16384

macro "extendCycleRoute%" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `C13SixBlockEndpointPath
    `Erdos556External.C13SixBlockEndpointPath.extend))

theorem recruit {n : Nat} (G : Graph n) (conn : (relation G).IsTwoConnected) {x y : Fin n} (different : x≠y)
    {c minimum : Nat} (R : Rim G c) (len : 3≤c) (longRim : 2*minimum≤c+1)
    (safe : ∀ i,R.vertices i≠x ∧ R.vertices i≠y) :
    ∃ k,minimum+2≤k ∧ Nonempty ((relation G).SimplePath k x y) := by
  let f : Fin 2 ↪ Fin n := ⟨![x,y],by
    intro i j eq
    fin_cases i <;> fin_cases j <;> simp [different,different.symm] at eq ⊢⟩
  have apart : Disjoint (Set.range R.vertices) (Set.range f) := by
    apply Set.disjoint_left.mpr
    rintro _ ⟨i,rfl⟩ ⟨j,eq⟩
    fin_cases j
    · exact (safe i).1 eq.symm
    exact (safe i).2 eq.symm
  obtain ⟨l,long,⟨Q⟩⟩ := C13CliqueCycleRoutes.route (minimum:=minimum) G f (by decide) conn R len longRim apart
  have clean (i : Fin (l+1)) : Q.path.vertex i≠x ∧ Q.path.vertex i≠y :=
    ⟨fun e=>Q.exterior i ⟨0,e.symm⟩,fun e=>Q.exterior i ⟨1,e.symm⟩⟩
  have order : ∀ a b : Fin 2,a≠b→(a=0 ∧ b=1) ∨ (a=1 ∧ b=0) := by decide +kernel
  refine ⟨l+2,by omega,?_⟩
  rcases order Q.a Q.b Q.distinct with ⟨a,b⟩|⟨a,b⟩
  · have first := Q.first
    have last := Q.last
    rw [a] at first
    rw [b] at last
    exact (extendCycleRoute%) Q.path clean different ((G.symm _ _).trans first) last
  have first := Q.last
  have last := Q.first
  rw [b] at first
  rw [a] at last
  exact (extendCycleRoute%) Q.path.reverse (fun i=>clean i.rev) different ((G.symm _ _).trans first) last

#print axioms recruit
end Erdos556External.C13PathViaDisjointCycle

