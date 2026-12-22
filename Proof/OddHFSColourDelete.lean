module
import all C13BipartiteDefects
import all C12RimSplice

/-! Exact vertex-deletion coloring lemma from Christian Hissibini's C13Order37Core.
This independent consumer requires only the bipartition of the induced deletion. -/
namespace Erdos556External.OddHFSColourDelete
open RamseyC12
open C12ShortCircumference (relation)
open C13BipartiteDefects (side member)
set_option autoImplicit false

theorem colour_delete {n N : Nat} (G : Graph N) (E : Fin n ↪ Fin N) (v : Fin N)
    (range : ∀ x,x∈Set.range E ↔ x≠v) (nonbip : ¬(relation G).Bipartite)
    (part : Fin n→Bool) (proper : ∀ i j,(relation (G.induced E E.injective)).Adj i j→part i≠part j)
    (c : Bool) : ∃ x∈side part c,(relation G).Adj v (E x) := by
  classical
  by_contra! missing
  have locate (x : Fin N) (hx : x≠v) : ∃ i,E i=x := (range x).mpr hx
  let U (x : Fin N) := if hx : x=v then c else part (Classical.choose (locate x hx))
  have centre : U v=c := dite_eq_left rfl
  have labels (i : Fin n) : U (E i)=part i := by
    have away : E i≠v := (range _).mp ⟨i,rfl⟩
    dsimp [U]
    rw [dite_eq_right away]
    exact congrArg part (E.injective (Classical.choose_spec (locate (E i) away)))
  apply nonbip ⟨U,?_⟩
  intro x y e equal
  by_cases xv : x=v
  · subst x
    have yv : y≠v := fun h=>(relation G).loopless v (h ▸ e)
    obtain ⟨i,rfl⟩ := locate y yv
    rw [centre,labels] at equal
    exact missing i ((member part c i).mpr equal.symm) e
  obtain ⟨i,rfl⟩ := locate x xv
  by_cases yv : y=v
  · subst y
    rw [centre,labels] at equal
    exact missing i ((member part c i).mpr equal) ((relation G).symmetric e)
  obtain ⟨j,rfl⟩ := locate y yv
  rw [labels,labels] at equal
  exact proper i j e equal

end Erdos556External.OddHFSColourDelete
