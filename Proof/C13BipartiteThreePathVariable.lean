module
import all C13BipartiteThreePath

/-! Christian Hissibini, private. A three-edge path in the true exterior
cut, at any degree threshold paying for the middle rectangle. -/
namespace Erdos556External.C13BipartiteThreePathVariable

open RamseyC9 C13BipartiteDefects C13BipartiteThreePath
set_option autoImplicit false

theorem path_three_with_degree {n : Nat} (G : Graph n) (part : Fin n→Bool)
    (proper : ∀ i j,G.Adj i j → part i≠part j) (c : Bool)
    (x y : Fin n) (left : x∈side part c) (right : y∈side part (!c)) (edge : G.Adj x y)
    (degree : Nat) (dx : degree≤G.degreeIn (sideList part (!c)) x)
    (dy : degree≤G.degreeIn (sideList part c) y)
    (room : (side part c).card*(side part (!c)).card<G.edgeCount+(degree-1)*(degree-1)) :
    Nonempty (G.SimplePath 3 x y) := by
  classical
  let X := (neighbors G part (!c) y).erase x
  let Y := (neighbors G part c x).erase y
  have leftIn : X⊆side part c := by
    intro u hu
    have hit := (neighbors_spec.mp (Finset.mem_erase.mp hu).2).1
    simpa only [Bool.not_not] using hit
  have rightIn : Y⊆side part (!c) := fun u hu=>(neighbors_spec.mp (Finset.mem_erase.mp hu).2).1
  have one : x∈neighbors G part (!c) y :=
    neighbors_spec.mpr ⟨by simpa only [Bool.not_not] using left,G.symmetric edge⟩
  have two : y∈neighbors G part c x := neighbors_spec.mpr ⟨right,edge⟩
  have leftCount : degree-1≤X.card := by
    dsimp only [X]
    rw [Finset.card_erase_of_mem one,neighbors_card,Bool.not_not]
    omega
  have rightCount : degree-1≤Y.card := by
    dsimp only [Y]
    rw [Finset.card_erase_of_mem two,neighbors_card]
    omega
  have linked : ∃ v∈X,∃ u∈Y,G.Adj v u := by
    by_cases existsLink : ∃ v∈X,∃ u∈Y,G.Adj v u
    · exact existsLink
    exfalso
    have all := rectangle_debt G part proper c X Y leftIn rightIn
      (by intro v hv u hu e;exact existsLink ⟨v,hv,u,hu,e⟩)
    have product : (degree-1)*(degree-1)≤X.card*Y.card := Nat.mul_le_mul leftCount rightCount
    omega
  obtain ⟨v,hv,u,hu,vu⟩ := linked
  have xu : G.Adj x u := (neighbors_spec.mp (Finset.mem_erase.mp hu).2).2
  have vy : G.Adj v y := G.symmetric (neighbors_spec.mp (Finset.mem_erase.mp hv).2).2
  have xv : x≠v := (Finset.mem_erase.mp hv).1.symm
  have uy : u≠y := (Finset.mem_erase.mp hu).1
  let f : Fin 4→Fin n := ![x,u,v,y]
  have once : Function.Injective f := by
    intro i j eq
    fin_cases i <;> fin_cases j <;> simp [f] at eq <;>
      first | rfl | exact (xv eq).elim | exact (xv eq.symm).elim |
        exact (uy eq).elim | exact (uy eq.symm).elim |
        exact (G.loopless _ (eq ▸ xu)).elim | exact (G.loopless _ (eq.symm ▸ xu)).elim |
        exact (G.loopless _ (eq ▸ vy)).elim | exact (G.loopless _ (eq.symm ▸ vy)).elim |
        exact (G.loopless _ (eq ▸ vu)).elim | exact (G.loopless _ (eq.symm ▸ vu)).elim |
        exact (G.loopless _ (eq ▸ edge)).elim | exact (G.loopless _ (eq.symm ▸ edge)).elim
  refine ⟨⟨f,once,rfl,rfl,?_⟩⟩
  intro i
  fin_cases i
  · exact xu
  · exact G.symmetric vu
  exact vy

#print axioms path_three_with_degree

end Erdos556External.C13BipartiteThreePathVariable
