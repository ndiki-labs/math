module
import all Erdos556.MinimalPathCover

/-! Private #556, Christian Hissibini.
Source r85, threshold798: a triangle-free strong graph of independence<=16
has at most16(16+3)/2=152 vertices. Classical neighbourhood induction on a
finite actual vertex list; no finite graph enumeration or external theorem.
-/
namespace Erdos556.TriangleFreeBound

def IndependenceBound (edge : V → V → Prop) (vertices : List V) (a : Nat) : Prop :=
  ∀ xs : List V, xs ⊆ vertices → xs.Nodup →
    (∀ u ∈ xs, ∀ v ∈ xs, u ≠ v → ¬ edge u v) → xs.length ≤ a

def TriangleFree (edge : V → V → Prop) : Prop :=
  ∀ x y z, edge x y → edge y z → edge z x → False

def triangleBound : Nat → Nat
  | 0 => 0
  | a+1 => triangleBound a+a+2

theorem triangle_free_bound {V : Type u} (edge : V → V → Prop)
    (symmetric : ∀ {x y}, edge x y → edge y x) (free : TriangleFree edge)
    (vertices : List V) (distinct : vertices.Nodup) (a : Nat)
    (independence : IndependenceBound edge vertices a) : vertices.length ≤ triangleBound a := by
  classical
  induction a generalizing vertices with
  | zero =>
    cases vertices with
    | nil => exact Nat.le_refl 0
    | cons x xs =>
      have small := independence [x] (by simp) (by simp) (by
        intro u hu v hv different
        have ux : u=x := by simpa using hu
        have vx : v=x := by simpa using hv
        exact False.elim (different (ux.trans vx.symm)))
      simp at small
  | succ a ih =>
    cases vertices with
    | nil => exact Nat.zero_le _
    | cons x xs =>
      have nd := List.nodup_cons.mp distinct
      let neighbours := xs.filter (fun y => decide (edge x y))
      let rest := xs.filter (fun y => decide (¬ edge x y))
      have neighbourSubset : neighbours ⊆ x::xs := by
        intro y hy
        exact List.mem_cons_of_mem x (List.mem_filter.mp hy).1
      have neighbourIndependent : ∀ u ∈ neighbours, ∀ v ∈ neighbours, u ≠ v → ¬ edge u v := by
        intro u hu v hv _ adjacent
        have xu : edge x u := of_decide_eq_true (List.mem_filter.mp hu).2
        have xv : edge x v := of_decide_eq_true (List.mem_filter.mp hv).2
        exact free x u v xu adjacent (symmetric xv)
      have neighbourCount := independence neighbours neighbourSubset (nd.2.filter _) neighbourIndependent
      have restSubset : rest ⊆ xs := fun _ hx => (List.mem_filter.mp hx).1
      have restNoEdge : ∀ u ∈ rest, ¬ edge x u := by
        intro u hu
        exact of_decide_eq_true (List.mem_filter.mp hu).2
      have restCap : IndependenceBound edge rest a := by
        intro zs subset zsDistinct independent
        have fresh : x ∉ zs := fun hx => nd.1 (restSubset (subset hx))
        have allIn : (x::zs) ⊆ x::xs := by
          intro u hu
          rcases List.mem_cons.mp hu with equal | tail
          · exact List.mem_cons.mpr (Or.inl equal)
          · exact List.mem_cons_of_mem x (restSubset (subset tail))
        have independent' : ∀ u ∈ x::zs, ∀ v ∈ x::zs, u ≠ v → ¬ edge u v := by
          intro u hu v hv different
          rcases List.mem_cons.mp hu with equalU | inU
          · rcases List.mem_cons.mp hv with equalV | inV
            · exact False.elim (different (equalU.trans equalV.symm))
            · intro adjacent
              exact restNoEdge v (subset inV) (by simpa [equalU] using adjacent)
          · rcases List.mem_cons.mp hv with equalV | inV
            · intro adjacent
              exact restNoEdge u (subset inU) (symmetric (by simpa [equalV] using adjacent))
            · exact independent u inU v inV different
        have count := independence (x::zs) allIn (List.nodup_cons.mpr ⟨fresh, zsDistinct⟩) independent'
        simpa using count
      have restCount := ih rest (nd.2.filter _) restCap
      have split : xs.length=neighbours.length+rest.length := by
        simpa [neighbours, rest, List.countP_eq_length_filter] using
          List.length_eq_countP_add_countP (fun y => decide (edge x y)) (l := xs)
      simp only [List.length_cons, triangleBound]
      omega

theorem triangle_bound_16 : triangleBound 16=152 := by decide

theorem triangle_free_152 {V : Type u} (edge : V → V → Prop)
    (symmetric : ∀ {x y}, edge x y → edge y x) (free : TriangleFree edge)
    (vertices : List V) (distinct : vertices.Nodup)
    (independence : IndependenceBound edge vertices 16) : vertices.length ≤ 152 := by
  simpa only [triangle_bound_16] using triangle_free_bound edge symmetric free vertices distinct 16 independence

/-- Across a genuine nonempty separating cut, independence<=2 forces both
parts to be cliques. The opposite-part witness makes any internal nonedge
into an independent triple. Connectivity/separation recruitment is separate.
-/
theorem separated_parts_complete {V : Type u} (edge : V → V → Prop)
    (symmetric : ∀ {x y}, edge x y → edge y x)
    (left right : List V) (a b : V) (leftNonempty : a ∈ left) (rightNonempty : b ∈ right)
    (apart : ∀ u ∈ left, ∀ v ∈ right, u ≠ v)
    (noCross : ∀ u ∈ left, ∀ v ∈ right, ¬ edge u v)
    (independence : IndependenceBound edge (left++right) 2) :
    (∀ u ∈ left, ∀ v ∈ left, u ≠ v → edge u v) ∧
    (∀ u ∈ right, ∀ v ∈ right, u ≠ v → edge u v) := by
  classical
  have force (u v z : V) (distinctUV : u ≠ v) (distinctUZ : u ≠ z) (distinctVZ : v ≠ z)
      (members : [u,v,z] ⊆ left++right) (uz : ¬ edge u z) (vz : ¬ edge v z) : edge u v := by
    apply Classical.byContradiction
    intro uv
    have nd : [u,v,z].Nodup := by simp [distinctUV, distinctUZ, distinctVZ]
    have independent : ∀ x ∈ [u,v,z], ∀ y ∈ [u,v,z], x ≠ y → ¬ edge x y := by
      intro x hx y hy different
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx hy
      rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl
      · exact False.elim (different rfl)
      · exact uv
      · exact uz
      · exact fun h => uv (symmetric h)
      · exact False.elim (different rfl)
      · exact vz
      · exact fun h => uz (symmetric h)
      · exact fun h => vz (symmetric h)
      · exact False.elim (different rfl)
    have count := independence [u,v,z] members nd independent
    simp at count
  constructor
  · intro u hu v hv different
    apply force u v b different (apart u hu b rightNonempty) (apart v hv b rightNonempty)
    · intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl <;> simp [hu, hv, rightNonempty]
    · exact noCross u hu b rightNonempty
    · exact noCross v hv b rightNonempty
  · intro u hu v hv different
    apply force u v a different (apart a leftNonempty u hu).symm (apart a leftNonempty v hv).symm
    · intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl <;> simp [hu, hv, leftNonempty]
    · exact fun h => noCross a leftNonempty u hu (symmetric h)
    · exact fun h => noCross a leftNonempty v hv (symmetric h)

end Erdos556.TriangleFreeBound
