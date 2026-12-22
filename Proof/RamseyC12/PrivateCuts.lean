module
import all RamseyC12.Paths

namespace RamseyC12

def Graph.TriangleFree (G : Graph n) : Prop :=
  ∀ a b c, G.adj a b = true → G.adj b c = true → G.adj c a = false

def Graph.privateSide (G : Graph n) (u v x : Fin n) : Bool :=
  G.adj u x && decide (x ≠ v)

def Graph.privateCut (G : Graph n) (u v : Fin n) : Graph n where
  adj x y := G.adj x y &&
    ((G.privateSide u v x && G.privateSide v u y) ||
      (G.privateSide v u x && G.privateSide u v y))
  symm x y := by simp only [G.symm x y, Bool.and_comm, Bool.or_comm]
  loopless x := by simp [G.loopless]

theorem Graph.privateSide_properties (G : Graph n) (u v x : Fin n)
    (h : G.privateSide u v x = true) : x ≠ u ∧ x ≠ v ∧ G.adj u x = true := by
  obtain ⟨adjacent, notAnchor⟩ := Bool.and_eq_true_iff.mp h
  refine ⟨?_, of_decide_eq_true notAnchor, adjacent⟩
  intro eq
  subst x
  simp [G.loopless] at adjacent

theorem Graph.private_sides_disjoint (G : Graph n) (tri : G.TriangleFree)
    (u v x : Fin n) (edge : G.adj u v = true)
    (left : G.privateSide u v x = true) (right : G.privateSide v u x = true) : False := by
  have lu := (G.privateSide_properties u v x left).2.2
  have rv := (G.privateSide_properties v u x right).2.2
  have absent := tri u v x edge rv
  have present := (G.symm x u).trans lu
  rw [absent] at present
  contradiction

theorem Graph.privateCut_sub (G : Graph n) (u v x y : Fin n)
    (edge : (G.privateCut u v).adj x y = true) : G.adj x y = true := by
  exact (Bool.and_eq_true_iff.mp edge).1

theorem Graph.privateCut_orientation (G : Graph n) (u v x y : Fin n)
    (edge : (G.privateCut u v).adj x y = true) :
    (G.privateSide u v x = true ∧ G.privateSide v u y = true) ∨
      (G.privateSide v u x = true ∧ G.privateSide u v y = true) := by
  have h := (Bool.and_eq_true_iff.mp edge).2
  simpa only [Bool.or_eq_true_iff, Bool.and_eq_true_iff] using h

theorem Graph.privateCut_profile_flip (G : Graph n) (tri : G.TriangleFree)
    (u v x y : Fin n) (uv : G.adj u v = true)
    (edge : (G.privateCut u v).adj x y = true) :
    G.privateSide u v x = !(G.privateSide u v y) := by
  rcases G.privateCut_orientation u v x y edge with ⟨lx, ry⟩ | ⟨rx, ly⟩
  · have noLeft : G.privateSide u v y = false := Bool.eq_false_iff.mpr
      (fun left => G.private_sides_disjoint tri u v y uv left ry)
    simp [lx, noLeft]
  · have noLeft : G.privateSide u v x = false := Bool.eq_false_iff.mpr
      (fun left => G.private_sides_disjoint tri u v x uv left rx)
    simp [ly, noLeft]

private theorem odd_path_profile (profile : Fin 10 → Bool)
    (steps : ∀ i : Fin 9, profile i.castSucc = !(profile i.succ)) :
    profile 0 = !(profile (Fin.last 9)) := by
  have h0 := steps 0
  have h1 := steps 1
  have h2 := steps 2
  have h3 := steps 3
  have h4 := steps 4
  have h5 := steps 5
  have h6 := steps 6
  have h7 := steps 7
  have h8 := steps 8
  change profile 0 = !(profile 1) at h0
  change profile 1 = !(profile 2) at h1
  change profile 2 = !(profile 3) at h2
  change profile 3 = !(profile 4) at h3
  change profile 4 = !(profile 5) at h4
  change profile 5 = !(profile 6) at h5
  change profile 6 = !(profile 7) at h6
  change profile 7 = !(profile 8) at h7
  change profile 8 = !(profile (Fin.last 9)) at h8
  rw [h1, h2, h3, h4, h5, h6, h7, h8] at h0
  simpa using h0

/-- No ten-vertex path survives in the bipartite cut of the private
neighbourhoods of an edge in a triangle-free C12-free graph. -/
theorem Graph.no_private_cut_path (G : Graph n) (tri : G.TriangleFree)
    (avoid : ¬ ContainsC12 G) (u v : Fin n) (uv : G.adj u v = true)
    (a b : Fin n) (P : (G.privateCut u v).SimplePath 9 a b) : False := by
  have firstVertex : P.vertex (0 : Fin 10) = a := by
    have eq : (0 : Fin 10) = ⟨0, by decide⟩ := Fin.ext (by decide)
    rw [eq]
    exact P.first
  have member (i : Fin 10) :
      G.privateSide u v (P.vertex i) = true ∨ G.privateSide v u (P.vertex i) = true := by
    by_cases hi : i.val < 9
    · have edge := P.consecutive ⟨i.val, hi⟩
      rcases G.privateCut_orientation u v _ _ edge with h | h
      · exact Or.inl h.1
      · exact Or.inr h.1
    · have ieq : i = Fin.last 9 := Fin.ext (by
        change i.val = 9
        have := i.isLt
        omega)
      subst i
      rcases G.privateCut_orientation u v _ _ (P.consecutive 8) with h | h
      · exact Or.inr h.2
      · exact Or.inl h.2
  have freshU (i : Fin 10) : P.vertex i ≠ u := by
    rcases member i with h | h
    · exact (G.privateSide_properties u v _ h).1
    · exact (G.privateSide_properties v u _ h).2.1
  have freshV (i : Fin 10) : P.vertex i ≠ v := by
    rcases member i with h | h
    · exact (G.privateSide_properties u v _ h).2.1
    · exact (G.privateSide_properties v u _ h).1
  have flip := odd_path_profile (fun i => G.privateSide u v (P.vertex i)) (fun i =>
    G.privateCut_profile_flip tri u v _ _ uv (P.consecutive i))
  let Q : G.SimplePath 9 a b := P.liftSubgraph (G.privateCut_sub u v)
  by_cases firstLeft : G.privateSide u v (P.vertex 0) = true
  · have lastRight : G.privateSide v u (P.vertex (Fin.last 9)) = true := by
      rcases member (Fin.last 9) with h | h
      · rw [firstLeft, h] at flip
        contradiction
      · exact h
    have head : G.adj u a = true := by
      have h := (G.privateSide_properties u v _ firstLeft).2.2
      rw [firstVertex] at h
      exact h
    have tail : G.adj b v = true := by
      have h := (G.privateSide_properties v u _ lastRight).2.2
      rw [P.last] at h
      exact (G.symm b v).trans h
    exact avoid (containsC12_of_private_path G u v a b uv Q head tail freshU freshV)
  · have firstRight : G.privateSide v u (P.vertex 0) = true := (member 0).resolve_left firstLeft
    have lastLeft : G.privateSide u v (P.vertex (Fin.last 9)) = true := by
      cases last : G.privateSide u v (P.vertex (Fin.last 9))
      · rw [last] at flip
        have yes : G.privateSide u v (P.vertex 0) = true := by
          simpa only [Bool.not_false] using flip
        exact False.elim (firstLeft yes)
      · rfl
    have head : G.adj u b = true := by
      have h := (G.privateSide_properties u v _ lastLeft).2.2
      simpa only [P.last] using h
    have tail : G.adj a v = true := by
      have h := (G.privateSide_properties v u _ firstRight).2.2
      rw [firstVertex] at h
      exact (G.symm a v).trans h
    exact avoid (containsC12_of_private_path G u v b a uv Q.reverse head tail
      (fun i => freshU i.rev) (fun i => freshV i.rev))

end RamseyC12
