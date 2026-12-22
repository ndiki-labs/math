module
public meta import Lean.PrivateName
import all Odd36FiveDetourMissing

namespace Erdos556External.Odd34FiveGraph
open SimpleGraph Erdos556.OddWindows Odd36FiveDetourPlans
open PathDoubleSweep (contacts)
open scoped BigOperators
set_option autoImplicit false
universe u

def graph (M : Finset (Fin 11)) (x y : Fin 6) : Prop :=
  x≠y ∧ ∀ e∈M,Odd36FiveDetourPlans.edge e≠s(x,y)

instance (M : Finset (Fin 11)) (x y : Fin 6) : Decidable (graph M x y) := by unfold graph; infer_instance

def modelDegree (M : Finset (Fin 11)) (i : Fin 6) : Nat :=
  Fintype.card {j : Fin 6 // graph M i j}

def total (M : Finset (Fin 11)) : Nat := ∑ i : Fin 6,modelDegree M i

def common (M : Finset (Fin 11)) : Prop := ∃ z : Fin 6,graph M 2 z ∧ graph M 3 z

instance (M : Finset (Fin 11)) : Decidable (common M) := by unfold common; infer_instance

def Screen (M : Finset (Fin 11)) : Prop :=
  12≤modelDegree M 0+modelDegree M 1+modelDegree M 2+modelDegree M 3 ∧
  12≤modelDegree M 2+modelDegree M 3+modelDegree M 4+modelDegree M 5 ∧
  24≤total M+modelDegree M 2+modelDegree M 3 ∧
  (common M → 29≤total M+modelDegree M 2+modelDegree M 3) ∧
  (¬common M → modelDegree M 2+modelDegree M 3≤6)

instance (M : Finset (Fin 11)) : Decidable (Screen M) := by unfold Screen; infer_instance

def parity : Finset (Fin 11) := {1,3,5,7,8,10}

macro "priorFiveMissing%" name:ident : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `Odd36FiveDetourMissing name.getId))

theorem graph_agrees {V : Type u} (G : SimpleGraph V) (Q : Path G.Adj 6) (i j : Fin 6) :
    graph (Odd36FiveDetourMissing.missing G Q) i j ↔ G.Adj (Q.vertex i) (Q.vertex j) := by
  classical
  constructor
  · rintro ⟨ne,good⟩
    by_contra no
    obtain ⟨e,mem,_,eq⟩ := (priorFiveMissing% Erdos556External.Odd36FiveDetourMissing.covers) G Q i j ne no
    exact good e mem eq
  intro hit
  refine ⟨fun eq=>G.irrefl (eq ▸ hit),?_⟩
  intro e member eq
  have absent := (Finset.mem_filter.mp member).2.2
  rcases Sym2.eq_iff.mp eq with ⟨hi,hj⟩|⟨hi,hj⟩
  · exact absent (by simpa only [hi,hj] using hit)
  exact absent (by simpa only [hi,hj] using hit.symm)

theorem degree_agrees {V : Type u} (G : SimpleGraph V) (Q : Path G.Adj 6) (i : Fin 6) :
    modelDegree (Odd36FiveDetourMissing.missing G Q) i = contacts Q (Q.vertex i) := by
  classical
  apply Fintype.card_congr
  exact
    { toFun := fun j=>⟨j.val,(graph_agrees G Q i j.val).mp j.property⟩
      invFun := fun j=>⟨j.val,(graph_agrees G Q i j.val).mpr j.property⟩
      left_inv := fun _=>rfl
      right_inv := fun _=>rfl }

#print axioms degree_agrees
end Erdos556External.Odd34FiveGraph
