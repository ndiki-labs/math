module
public meta import Lean.PrivateName
import all C8StrictQuarterCore
import all TeamSmallEvenDenseCore
import all C8ColorBridge

/-! Christian Hissibini, private. The one-colour C8 obstruction is reduced
to genuine induced cores on twenty through twenty-nine vertices. -/
namespace Erdos556External.C8DenseCoreReduction
open Erdos556 RamseyC9 ExteriorBlockReduction PeelingBudgetIdentity
set_option autoImplicit false

macro "c8RecruitFact%" name:ident : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `TeamSmallEvenDenseCore name.getId))

theorem graph_core (G : Graph 29) (absent : ¬ContainsExact G 8)
    (surplus : 136≤G.edgeCount) :
    ∃ xs : List (Fin 29), xs.Nodup ∧ 20≤xs.length ∧ xs.length≤29 ∧
      (∀ x∈xs,5≤G.degreeIn xs x) ∧ 4*xs.length+20≤G.edgeCountIn xs := by
  have initial : deletionBudget 4 29=106 := by decide
  obtain ⟨xs,distinct,lower,upper,minimum,payment⟩ :=
    (c8RecruitFact% Erdos556External.TeamSmallEvenDenseCore.recruit_core) G 4
      (by rw [initial];omega)
  rw [initial,budget_formula 4 xs.length (by omega)] at payment
  have dense : 4*xs.length+20≤G.edgeCountIn xs := by omega
  have size : 20≤xs.length := by
    by_contra! short
    let label (i : Fin xs.length) : Fin 29 := xs[i.val]
    have once : Function.Injective label := by
      intro i j same
      exact Fin.ext (distinct.eq_of_getElem_eq i.isLt j.isLt same)
    let H := G.induced label
    have listed : (List.finRange xs.length).map label=xs := by
      apply List.ext_getElem
      · simp
      intro i left right
      simp only [List.getElem_map,List.getElem_finRange,label,Fin.val_cast]
    have records : H.edgeCount=G.edgeCountIn xs := by
      rw [←Graph.edgeCountIn_finRange,Graph.edgeCountIn_induced,listed]
    have arithmetic : ∀ s : Fin 20,s.val*s.val<4*(4*s.val+20) := by decide +kernel
    have bound := arithmetic ⟨xs.length,short⟩
    change xs.length*xs.length<4*(4*xs.length+20) at bound
    exact absent (exact_cycle_of_induced G label once
      (C8StrictQuarterCore.contains_of_dense H (by rw [records];omega) (by rw [records];omega)))
  exact ⟨xs,distinct,size,upper,minimum,dense⟩

def LargeCoreGoal : Prop :=
  ∀ (G : Graph 29) (xs : List (Fin 29)),xs.Nodup → 20≤xs.length → xs.length≤29 →
    (∀ x∈xs,5≤G.degreeIn xs x) → 4*xs.length+20≤G.edgeCountIn xs → ContainsExact G 8

theorem edge_cap (remaining : LargeCoreGoal) (G : Graph 29) (absent : ¬ContainsExact G 8) :
    G.edgeCount≤135 := by
  by_contra! excess
  obtain ⟨xs,distinct,lower,upper,minimum,dense⟩ := graph_core G absent (by omega)
  exact absent (remaining G xs distinct lower upper minimum dense)

theorem ramsey_of_large_core (remaining : LargeCoreGoal) : RamseyProperty 8 29 :=
  SmallEvenExtremalRamsey.ramsey8 (edge_cap remaining)

#print axioms graph_core
#print axioms edge_cap
#print axioms ramsey_of_large_core
end Erdos556External.C8DenseCoreReduction
