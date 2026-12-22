module
import all C13CliqueCycleRoutes

/-! Christian Hissibini, private. Reuse the qualified two-terminal
recruitment to route through a cycle disjoint from the prescribed ends. -/
namespace Erdos556External.C13SixBlockEndpointPath

open RamseyC12 C12RostaFrame C13PathsOnDisjointSets
open C12ShortCircumference (relation)
open scoped Classical
set_option autoImplicit false
set_option maxRecDepth 16384

variable {n : Nat} {G : Graph n} {x y : Fin n}

private theorem extend {a b : Fin n} {l : Nat}
    (P : (relation G).SimplePath l a b) (safe : ∀ i,P.vertex i≠x ∧ P.vertex i≠y)
    (different : x≠y) (start : G.adj x a=true) (finish : G.adj b y=true) :
    Nonempty ((relation G).SimplePath (l+2) x y) := by
  let A : On (relation G) 0 x x {x} := ⟨RamseyC9.Graph.SimplePath.single _ x,fun _=>rfl⟩
  let B : On (relation G) l a b {z | z≠x ∧ z≠y} := ⟨P,safe⟩
  let C : On (relation G) 0 y y {y} := ⟨RamseyC9.Graph.SimplePath.single _ y,fun _=>rfl⟩
  have left : Disjoint ({x} : Set (Fin n)) {z | z≠x ∧ z≠y} :=
    Set.disjoint_singleton_left.mpr (fun h=>h.1 rfl)
  have right : Disjoint (({x} : Set (Fin n))∪{z | z≠x ∧ z≠y}) {y} := by
    apply Set.disjoint_left.mpr
    rintro w (eq | mem) same
    · exact different (eq.symm.trans same)
    exact mem.2 same
  have length : 0+1+l+1+0=l+2 := by omega
  exact ⟨length ▸ (connect (connect A B left start) C right finish).path⟩

theorem fromRim (G : Graph n) (conn : (relation G).IsTwoConnected) {x y : Fin n} (different : x≠y)
    {c : Nat} (R : Rim G c) (len : 3≤c) (safe : ∀ i,R.vertices i≠x ∧ R.vertices i≠y) :
    ∃ k,4≤k ∧ Nonempty ((relation G).SimplePath k x y) := by
  let f : Fin 2 ↪ Fin n := ⟨![x,y],by
    intro i j eq
    fin_cases i <;> fin_cases j <;> simp [different,different.symm] at eq ⊢⟩
  have apart : Disjoint (Set.range R.vertices) (Set.range f) := by
    apply Set.disjoint_left.mpr
    rintro _ ⟨i,rfl⟩ ⟨j,eq⟩
    fin_cases j
    · exact (safe i).1 eq.symm
    exact (safe i).2 eq.symm
  obtain ⟨l,long,⟨Q⟩⟩ := C13CliqueCycleRoutes.route (minimum:=2) G f (by decide) conn R len (by omega) apart
  have clean (i : Fin (l+1)) : Q.path.vertex i≠x ∧ Q.path.vertex i≠y :=
    ⟨fun e=>Q.exterior i ⟨0,e.symm⟩,fun e=>Q.exterior i ⟨1,e.symm⟩⟩
  have order : ∀ a b : Fin 2,a≠b→(a=0 ∧ b=1) ∨ (a=1 ∧ b=0) := by decide +kernel
  refine ⟨l+2,by omega,?_⟩
  rcases order Q.a Q.b Q.distinct with ⟨a,b⟩|⟨a,b⟩
  · have first := Q.first
    have last := Q.last
    rw [a] at first
    rw [b] at last
    exact extend Q.path clean different ((G.symm _ _).trans first) last
  have first := Q.last
  have last := Q.first
  rw [b] at first
  rw [a] at last
  exact extend Q.path.reverse (fun i=>clean i.rev) different ((G.symm _ _).trans first) last

#print axioms fromRim
end Erdos556External.C13SixBlockEndpointPath

