module
import all C13Terminal13Shape

/-! Christian Hissibini, private. Three edges on the eight non-universal
vertices form the needed Hamilton order in two elementary arrangements:
three disjoint edges, or one disjoint edge and a two-edge path. -/
namespace Erdos556External.C13UniversalForest

open SimpleGraph C13Terminal13Shape
set_option autoImplicit false

private def order (joined : Bool) (i : Fin 13) : Fin 13 :=
  if joined then (#[0,5,6,1,7,8,9,2,10,3,11,4,12] : Array (Fin 13))[i.val]'(by simpa using i.isLt)
  else (#[0,5,6,1,7,8,2,9,10,3,11,4,12] : Array (Fin 13))[i.val]'(by simpa using i.isLt)

private def inside (joined : Bool) (x y : Fin 8) : Prop :=
  (x=0 ∧ y=1) ∨ (x=2 ∧ y=3) ∨ (if joined then x=3 ∧ y=4 else x=4 ∧ y=5)

private instance (joined : Bool) (x y : Fin 8) : Decidable (inside joined x y) := by
  unfold inside
  infer_instance

private theorem once (joined : Bool) : Function.Injective (order joined) := by
  cases joined <;> decide +kernel

private theorem cases (joined : Bool) (i : Fin 13) :
    (∃ u : Fin 5,order joined i=u.castAdd 8) ∨
    (∃ u : Fin 5,order joined (i+1)=u.castAdd 8) ∨
    (∃ u v : Fin 8,order joined i=u.natAdd 5 ∧ order joined (i+1)=v.natAdd 5 ∧ inside joined u v) := by
  revert i joined
  decide +kernel

theorem rim {V : Type} {G : SimpleGraph V} (A : Fin 5 ↪ V) (B : Fin 8 ↪ V)
    (apart : ∀ i j,A i≠B j) (full : ∀ i,Universal G (A i)) (joined : Bool)
    (one : G.Adj (B 0) (B 1)) (two : G.Adj (B 2) (B 3))
    (three : if joined then G.Adj (B 3) (B 4) else G.Adj (B 4) (B 5)) :
    ∃ vertices : Fin 13↪ V,∀ i,G.Adj (vertices i) (vertices (i+1)) := by
  let f (i : Fin 13) : V := Fin.addCases (m:=5) (n:=8) A B i
  have injective : Function.Injective f := by
    intro i j same
    induction i using (@Fin.addCases 5 8) with
    | left u =>
      induction j using (@Fin.addCases 5 8) with
      | left v =>
        exact congrArg (Fin.castAdd 8) (A.injective (by simpa only [f,Fin.addCases_left] using same))
      | right v =>
        exact (apart u v (by simpa only [f,Fin.addCases_left,Fin.addCases_right] using same)).elim
    | right u =>
      induction j using (@Fin.addCases 5 8) with
      | left v => exact (apart v u (by simpa only [f,Fin.addCases_left,Fin.addCases_right] using same.symm)).elim
      | right v =>
        exact congrArg (Fin.natAdd 5) (B.injective (by simpa only [f,Fin.addCases_right] using same))
  let seq : Fin 13↪V := ⟨f ∘ order joined,injective.comp (once joined)⟩
  have different (i : Fin 13) : seq i≠seq (i+1) := by
    intro eq
    have same := congrArg Fin.val (seq.injective eq)
    change i.val=(i.val+1)%13 at same
    have bound := i.isLt
    omega
  refine ⟨seq,?_⟩
  intro i
  have ne := different i
  change f (order joined i)≠f (order joined (i+1)) at ne
  change G.Adj (f (order joined i)) (f (order joined (i+1)))
  rcases cases joined i with ⟨u,loc⟩ | ⟨v,loc⟩ | ⟨u,v,first,last,kind⟩
  · rw [loc] at ne ⊢
    simp only [f,Fin.addCases_left] at ne ⊢
    exact full u _ ne
  · rw [loc] at ne ⊢
    simp only [f,Fin.addCases_left] at ne ⊢
    exact (full v _ ne.symm).symm
  rw [first,last]
  simp only [f,Fin.addCases_right]
  rcases kind with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|last
  · exact one
  · exact two
  cases joined
  · obtain ⟨rfl,rfl⟩ := last
    exact three
  obtain ⟨rfl,rfl⟩ := last
  exact three

#print axioms rim
end Erdos556External.C13UniversalForest
