module
import all Erdos556.DistinctRepresentatives
import all Erdos556.IndexedPaths

/-! Christian Hissibini, private #556 proof work.
Source: audit r78 cleaning of J; 2δ(J)>p+2 and |J|≤p give at least three
common neighbours. This file derives the actual two- and three-edge paths.
-/
namespace Erdos556.DenseCorePaths

open OddWindows (Path)
open Erdos556Splices (Chain Simple)

theorem common_count (vertices : List V) (p q : V → Bool) :
    (vertices.filter p).length + (vertices.filter q).length ≤
      vertices.length + (vertices.filter (fun x => p x && q x)).length := by
  induction vertices with
  | nil => simp
  | cons x xs ih =>
    cases hp : p x <;> cases hq : q x <;> simp [hp, hq] at * <;> omega

noncomputable def neighbours {s : Nat} (edge : Fin s → Fin s → Prop) (u : Fin s) :
    List (Fin s) := by
  classical
  exact (List.finRange s).filter (fun x => decide (edge u x))

noncomputable def commonNeighbours {s : Nat} (edge : Fin s → Fin s → Prop)
    (u v : Fin s) : List (Fin s) := by
  classical
  exact (List.finRange s).filter (fun x => decide (edge u x) && decide (edge v x))

theorem mem_neighbours {s : Nat} (edge : Fin s → Fin s → Prop) (u x : Fin s) :
    x ∈ neighbours edge u ↔ edge u x := by
  classical
  simp [neighbours]

theorem mem_common {s : Nat} (edge : Fin s → Fin s → Prop) (u v x : Fin s) :
    x ∈ commonNeighbours edge u v ↔ edge u x ∧ edge v x := by
  classical
  simp [commonNeighbours]

theorem three_common {s d : Nat} (edge : Fin s → Fin s → Prop)
    (minimum : ∀ u, d ≤ (neighbours edge u).length) (dense : s+2 < 2*d)
    (u v : Fin s) : 3 ≤ (commonNeighbours edge u v).length := by
  classical
  have bound := common_count (List.finRange s)
    (fun x => decide (edge u x)) (fun x => decide (edge v x))
  have du := minimum u
  have dv := minimum v
  change (neighbours edge u).length + (neighbours edge v).length ≤
    (List.finRange s).length + (commonNeighbours edge u v).length at bound
  simp only [List.length_finRange] at bound
  omega

/-- Every two distinct vertices have actual simple paths of TWO and THREE
edges. The minimum-degree hypothesis and the strict bound are sufficient;
the short paths are constructed and are not supplied as assumptions.
-/
theorem twoAndThreeEdgePaths {s d : Nat} (edge : Fin s → Fin s → Prop)
    (symmetric : ∀ {u v}, edge u v → edge v u)
    (loopless : ∀ x, ¬ edge x x)
    (minimum : ∀ u, d ≤ (neighbours edge u).length) (dense : s+2 < 2*d)
    (u v : Fin s) (different : u ≠ v) :
    (∃ path : Path edge 3, path.vertex 0 = u ∧ path.vertex 2 = v) ∧
    (∃ path : Path edge 4, path.vertex 0 = u ∧ path.vertex 3 = v) := by
  classical
  have commonDistinct (x y : Fin s) : (commonNeighbours edge x y).Nodup :=
    (List.nodup_finRange s).filter _
  have neighbourDistinct (x : Fin s) : (neighbours edge x).Nodup :=
    (List.nodup_finRange s).filter _
  have count := three_common edge minimum dense u v
  obtain ⟨z, hz, _⟩ := ThreeTransitions.chooseFresh (commonNeighbours edge u v) []
    (commonDistinct u v) (by simp; omega)
  obtain ⟨uz, vz⟩ := (mem_common edge u v z).mp hz
  have uzNe : u ≠ z := fun h => loopless u (h ▸ uz)
  have zvNe : z ≠ v := fun h => loopless v (h ▸ vz)
  have twoSimple : Simple edge [u,z,v] :=
    ⟨by simp [uzNe, zvNe, different], .cons uz (.cons (symmetric vz) (.single v))⟩
  have du := minimum u
  have us := u.isLt
  have atLeastTwo : 2 ≤ d := by omega
  obtain ⟨a, ha, av⟩ := ThreeTransitions.chooseFresh (neighbours edge u) [v]
    (neighbourDistinct u) (by simp; omega)
  have ua := (mem_neighbours edge u a).mp ha
  have uaNe : u ≠ a := fun h => loopless u (h ▸ ua)
  have avNe : a ≠ v := by simpa using av
  have count2 := three_common edge minimum dense a v
  obtain ⟨b, hb, bu⟩ := ThreeTransitions.chooseFresh (commonNeighbours edge a v) [u]
    (commonDistinct a v) (by simp; omega)
  obtain ⟨ab, vb⟩ := (mem_common edge a v b).mp hb
  have abNe : a ≠ b := fun h => loopless a (h ▸ ab)
  have bvNe : b ≠ v := fun h => loopless v (h ▸ vb)
  have buNe : b ≠ u := by simpa using bu
  have threeSimple : Simple edge [u,a,b,v] := by
    refine ⟨?_, .cons ua (.cons ab (.cons (symmetric vb) (.single v)))⟩
    simp [uaNe, abNe, bvNe, different, avNe, Ne.symm buNe]
  exact ⟨⟨IndexedPaths.ofList [u,z,v] twoSimple rfl, rfl, rfl⟩,
    ⟨IndexedPaths.ofList [u,a,b,v] threeSimple rfl, rfl, rfl⟩⟩

end Erdos556.DenseCorePaths
