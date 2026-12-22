module
import all Odd32CycleJoins

namespace Erdos556External.Odd32EndpointSixtyTwo
open SimpleGraph Erdos556.OddWindows GraphBicycles ActualOddBase
open scoped Classical
set_option autoImplicit false

theorem exclude {V : Type} [Fintype V] (G : SimpleGraph V) (P : Path G.Adj 63)
    (closing : G.Adj (P.vertex 62) (P.vertex 0)) (c x : V)
    (freshC : ∀ i, P.vertex i≠c) (freshX : ∀ i, P.vertex i≠x)
    (c0 : G.Adj c (P.vertex 0)) (c62 : G.Adj c (P.vertex 62))
    (xc : G.Adj x c) (noCycle : ¬(labelled G).HasCycleLength 65) :
    (¬G.Adj x (P.vertex 0)) ∧ (¬G.Adj x (P.vertex 1)) ∧
      (¬G.Adj x (P.vertex 61)) ∧ (¬G.Adj x (P.vertex 62)) := by
  have route (i j : Fin 63) (ij : i≠j) (a b : V) (ab : G.Adj a b)
      (freshA : ∀ k, P.vertex k≠a) (freshB : ∀ k, P.vertex k≠b)
      (first : G.Adj (P.vertex i) a) (last : G.Adj b (P.vertex j)) :
      ∃ Q : Path G.Adj 4, Q.vertex 0=P.vertex i ∧ Q.vertex (Fin.last 3)=P.vertex j ∧
        ∀ t : Fin 4, 0<t.val → t.val<3 → ∀ k, P.vertex k≠Q.vertex t := by
    have different : a≠b := fun equal=>G.irrefl (equal ▸ ab)
    have endpoints : P.vertex i≠P.vertex j := fun equal=>ij (P.injective equal)
    let Q : Path G.Adj 4 := Erdos556.IndexedPaths.ofList [P.vertex i,a,b,P.vertex j]
      ⟨by simp [List.nodup_cons,endpoints,different,freshA,freshB,
          fun k=>(freshA k).symm,fun k=>(freshB k).symm],
        .cons first (.cons ab (.cons last (.single _)))⟩ rfl
    refine ⟨Q,rfl,rfl,?_⟩
    intro t positive before k
    have positions : t=1 ∨ t=2 := by omega
    rcases positions with rfl|rfl
    · exact freshA k
    exact freshB k
  have close (Q : Path G.Adj 4) (first : Q.vertex 0=P.vertex 62)
      (last : Q.vertex (Fin.last 3)=P.vertex 0)
      (fresh : ∀ t : Fin 4, 0<t.val → t.val<3 → ∀ k, P.vertex k≠Q.vertex t) : False :=
    noCycle (Odd33TriangleEnds.close_with G P Q (by decide) (by decide) first last fresh)
  refine ⟨?_,?_,?_,?_⟩
  · intro x0
    obtain ⟨Q,first,last,fresh⟩ := route 62 0 (by decide) c x xc.symm freshC freshX c62.symm x0
    exact close Q first last fresh
  · intro x1
    obtain ⟨Q,first,last,fresh⟩ := route 0 1 (by decide) c x xc.symm freshC freshX c0.symm x1
    exact noCycle (Odd32CycleJoins.replace G P Q 0 1 (by decide) (by decide) (by decide)
      first last closing fresh)
  · intro x61
    obtain ⟨Q,first,last,fresh⟩ := route 61 62 (by decide) x c xc freshX freshC x61.symm c62
    exact noCycle (Odd32CycleJoins.replace G P Q 61 62 (by decide) (by decide) (by decide)
      first last closing fresh)
  intro x62
  obtain ⟨Q,first,last,fresh⟩ := route 62 0 (by decide) x c xc freshX freshC x62.symm c0
  exact close Q first last fresh

#print axioms exclude
end Erdos556External.Odd32EndpointSixtyTwo
