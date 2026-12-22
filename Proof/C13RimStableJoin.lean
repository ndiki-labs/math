module
import all C13RimExterior

/-! Christian Hissibini, private. Transport and join two actual independent
sets, one on the rim and one in the induced exterior. -/
namespace Erdos556External.C13RimStableJoin

open RamseyC12 C12RostaFrame C12RostaRed C13RimExterior
open C13BipartiteBlock (StableCap)
open C12ShortCircumference (relation)
set_option autoImplicit false

theorem card_bound {n k bound : Nat} (G : Graph n) (r : Rim G k) (E : Exterior G r)
    (stable : StableCap (relation G) bound) (R : Finset (Fin k)) (U : Finset (Fin (n-k)))
    (rimIndependent : ∀ i∈R,∀ j∈R,G.adj (r.vertices i) (r.vertices j)=false)
    (exteriorIndependent : ∀ x∈U,∀ y∈U,¬(relation E.graph).Adj x y)
    (apart : ∀ i∈R,∀ x∈U,i∉touches r (E.label x)) : R.card+U.card≤bound := by
  classical
  let A := R.map r.vertices
  let B := U.map E.label
  have disjoint : Disjoint A B := Finset.disjoint_left.mpr (by
    intro z inA inB
    obtain ⟨i,_,sameI⟩ := Finset.mem_map.mp inA
    obtain ⟨x,_,sameX⟩ := Finset.mem_map.mp inB
    exact E.fresh x i (sameI.trans sameX.symm))
  have onRim (a : Fin n) (ha : a∈A) (b : Fin n) (hb : b∈A) : ¬(relation G).Adj a b := by
    obtain ⟨i,hi,rfl⟩ := Finset.mem_map.mp ha
    obtain ⟨j,hj,rfl⟩ := Finset.mem_map.mp hb
    intro edge
    exact Bool.false_ne_true ((rimIndependent i hi j hj).symm.trans edge)
  have onExterior (a : Fin n) (ha : a∈B) (b : Fin n) (hb : b∈B) : ¬(relation G).Adj a b := by
    obtain ⟨i,hi,rfl⟩ := Finset.mem_map.mp ha
    obtain ⟨j,hj,rfl⟩ := Finset.mem_map.mp hb
    exact exteriorIndependent i hi j hj
  have cross (a : Fin n) (ha : a∈A) (b : Fin n) (hb : b∈B) : ¬(relation G).Adj a b := by
    obtain ⟨i,hi,rfl⟩ := Finset.mem_map.mp ha
    obtain ⟨j,hj,rfl⟩ := Finset.mem_map.mp hb
    exact fun edge=>apart i hi j hj ((touches_iff r _ _).mpr edge)
  have independent : ∀ a∈A∪B,∀ b∈A∪B,¬(relation G).Adj a b := by
    intro a ha b hb edge
    rcases Finset.mem_union.mp ha with ha | ha <;> rcases Finset.mem_union.mp hb with hb | hb
    · exact onRim a ha b hb edge
    · exact cross a ha b hb edge
    · exact cross b hb a ha ((relation G).symmetric edge)
    exact onExterior a ha b hb edge
  have cap := stable (A∪B) independent
  rw [Finset.card_union_of_disjoint disjoint] at cap
  simpa only [A,B,Finset.card_map] using cap

#print axioms card_bound
end Erdos556External.C13RimStableJoin
