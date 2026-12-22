module
import all RamseyC12.Graph

namespace RamseyC12

/-- A path of a specified number of edges, with distinct vertices. -/
structure Graph.SimplePath (G : Graph n) (length : Nat) (start finish : Fin n) where
  vertex : Fin (length + 1) → Fin n
  injective : Function.Injective vertex
  first : vertex ⟨0, Nat.succ_pos length⟩ = start
  last : vertex (Fin.last length) = finish
  consecutive (i : Fin length) : G.adj (vertex i.castSucc) (vertex i.succ) = true

def Graph.SimplePath.reverse {G : Graph n} {a b : Fin n} (P : G.SimplePath d a b) :
    G.SimplePath d b a where
  vertex i := P.vertex i.rev
  injective := P.injective.comp (fun i j h => by
    have hh := congrArg Fin.rev h
    simpa only [Fin.rev_rev] using hh)
  first := by
    have h : (⟨0, Nat.succ_pos d⟩ : Fin (d + 1)).rev = Fin.last d := Fin.ext (by simp)
    rw [h]
    exact P.last
  last := by
    have h : (Fin.last d).rev = (⟨0, Nat.succ_pos d⟩ : Fin (d + 1)) := Fin.ext (by simp)
    rw [h]
    exact P.first
  consecutive i := by
    rw [Fin.rev_castSucc, Fin.rev_succ, G.symm]
    exact P.consecutive i.rev

def Graph.SimplePath.liftSubgraph {G H : Graph n}
    (sub : ∀ u v, H.adj u v = true → G.adj u v = true)
    {a b : Fin n} (P : H.SimplePath d a b) : G.SimplePath d a b where
  vertex := P.vertex
  injective := P.injective
  first := P.first
  last := P.last
  consecutive i := sub _ _ (P.consecutive i)

/-- The ten path vertices, followed by the two anchors, form twelve distinct
vertices. This is the exact private-neighbourhood closure used by the gel. -/
theorem containsC12_of_private_path (G : Graph n) (u v a b : Fin n)
    (edge : G.adj u v = true) (P : G.SimplePath 9 a b)
    (head : G.adj u a = true) (tail : G.adj b v = true)
    (freshU : ∀ i, P.vertex i ≠ u) (freshV : ∀ i, P.vertex i ≠ v) :
    ContainsC12 G := by
  have uv : u ≠ v := by
    intro h
    subst v
    simp [G.loopless] at edge
  let word (i : Fin 12) : Fin n :=
    if hi : i.val < 10 then P.vertex ⟨i.val, hi⟩ else if i.val = 10 then v else u
  have low (i : Fin 12) (hi : i.val < 10) : word i = P.vertex ⟨i.val, hi⟩ := by
    simp [word, hi]
  have ten (i : Fin 12) (hi : i.val = 10) : word i = v := by simp [word, hi]
  have eleven (i : Fin 12) (hi : i.val = 11) : word i = u := by simp [word, hi]
  have injective : Function.Injective word := by
    intro i j h
    have ii := i.isLt
    have jj := j.isLt
    by_cases hi : i.val < 10
    · by_cases hj : j.val < 10
      · rw [low i hi, low j hj] at h
        exact Fin.ext (congrArg (fun k : Fin 10 => k.val) (P.injective h))
      · by_cases jten : j.val = 10
        · rw [low i hi, ten j jten] at h
          exact False.elim (freshV _ h)
        · rw [low i hi, eleven j (by omega)] at h
          exact False.elim (freshU _ h)
    · by_cases hj : j.val < 10
      · by_cases iten : i.val = 10
        · rw [ten i iten, low j hj] at h
          exact False.elim (freshV _ h.symm)
        · rw [eleven i (by omega), low j hj] at h
          exact False.elim (freshU _ h.symm)
      · by_cases iten : i.val = 10 <;> by_cases jten : j.val = 10
        · exact Fin.ext (by omega)
        · rw [ten i iten, eleven j (by omega)] at h
          exact False.elim (uv h.symm)
        · rw [eleven i (by omega), ten j jten] at h
          exact False.elim (uv h)
        · exact Fin.ext (by omega)
  refine ⟨word, injective, ?_⟩
  intro i j hij
  have ii := i.isLt
  have jj := j.isLt
  by_cases hi : i.val < 9
  · have jval : j.val = i.val + 1 := by omega
    rw [low i (by omega), low j (by omega)]
    have index : (⟨j.val, by omega⟩ : Fin 10) = (⟨i.val + 1, by omega⟩ : Fin 10) :=
      Fin.ext jval
    rw [index]
    exact P.consecutive ⟨i.val, hi⟩
  · have cases : i.val = 9 ∨ i.val = 10 ∨ i.val = 11 := by omega
    rcases cases with h | h | h
    · have ieq : i = (9 : Fin 12) := Fin.ext h
      have jeq : j = (10 : Fin 12) := Fin.ext (by omega)
      subst i; subst j
      change G.adj (P.vertex (Fin.last 9)) v = true
      simpa only [P.last] using tail
    · rw [ten i h, eleven j (by omega)]
      exact (G.symm v u).trans edge
    · have jeq : j = (0 : Fin 12) := Fin.ext (by omega)
      rw [eleven i h, jeq, low 0 (by decide)]
      change G.adj u (P.vertex ⟨0, by decide⟩) = true
      simpa only [P.first] using head

end RamseyC12
