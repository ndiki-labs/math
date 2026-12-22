module
import all C5NeighbourhoodDissociation
import Mathlib.Tactic.FinCases

/-! Christian Hissibini, private. Apply the three-edge path obstruction
to an actual colour neighbourhood. A degree of at least thirteen alone
would supply the forbidden nine-vertex induced matching and isolates. -/
namespace Erdos556External.C5NeighbourhoodDegree

open RamseyC12 C12ShortCircumference C12RimSplice C12AnchorCutBudget
open C5ArrangeMatching C5NeighbourhoodDissociation
set_option autoImplicit false

theorem no_three {n : Nat} (G : Graph n) (v : Fin n) (S : Finset (Fin n))
    (stars : ∀ x∈S,(relation G).Adj v x) (avoid : ¬G.ContainsCycle 5) : NoThree (relation G) S := by
  intro a ha b hb c hc d hd ac ad bd ab bc cd
  let H := relation G
  have ne {x y : Fin n} (edge : H.Adj x y) : x≠y :=
    fun eq=>H.loopless y (eq ▸ edge)
  have va := stars a ha
  have vb := stars b hb
  have vc := stars c hc
  have vd := stars d hd
  have va' := ne va
  have vb' := ne vb
  have vc' := ne vc
  have vd' := ne vd
  have ab' := ne ab
  have bc' := ne bc
  have cd' := ne cd
  let vertices : Fin 5→Fin n := ![v,a,b,c,d]
  have once : Function.Injective vertices := by
    intro x y equal
    fin_cases x <;> fin_cases y <;>
      simp_all [vertices,Ne.symm va',Ne.symm vb',Ne.symm vc',Ne.symm vd',
        Ne.symm ab',Ne.symm ac,Ne.symm ad,Ne.symm bc',Ne.symm bd,Ne.symm cd']
  apply avoid
  apply (exact_iff G).mp
  refine ⟨vertices,once,?_⟩
  intro i
  fin_cases i
  · exact va
  · exact ab
  · exact bc
  · exact cd
  exact H.symmetric vd

theorem cap {n : Nat} (G : Graph n) (avoid : ¬G.ContainsCycle 5)
    (noMatching : ∀ U : Finset (Fin n),U.card=9 → ¬UniqueNeighbour (relation G) U) :
    ∀ v : Fin n, G.degree v≤12 := by
  classical
  intro v
  by_contra! high
  let S := Finset.univ.filter (fun x=>G.adj v x=true)
  have degree : S.card=G.degree v := C12AnchorCutBudget.whole G v
  have pathMissing := no_three G v S (fun x hx=>(Finset.mem_filter.mp hx).2) avoid
  obtain ⟨U,_,matching,large⟩ := select (relation G) S pathMissing
  have nine : 9≤U.card := by omega
  obtain ⟨T,inU,exactly⟩ := Finset.exists_subset_card_eq nine
  exact noMatching T exactly (fun a ha b hb c hc ab ac=>
    matching a (inU ha) b (inU hb) c (inU hc) ab ac)

set_option pp.fullNames true in
#check @cap
#print axioms no_three
#print axioms cap

end Erdos556External.C5NeighbourhoodDegree
