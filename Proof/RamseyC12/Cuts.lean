module
import all RamseyC12.DegreeReduction

namespace RamseyC12

theorem Graph.degreeIn_append (G : Graph n) (xs ys : List (Fin n)) (x : Fin n) :
    G.degreeIn (xs ++ ys) x = G.degreeIn xs x + G.degreeIn ys x := by
  simp [Graph.degreeIn, List.countP_append]

def Graph.cutCount (G : Graph n) (xs ys : List (Fin n)) : Nat :=
  (xs.map (G.degreeIn ys)).sum

theorem Graph.edgeCountIn_append (G : Graph n) (xs ys : List (Fin n)) :
    G.edgeCountIn (xs ++ ys) =
      G.edgeCountIn xs + G.edgeCountIn ys + G.cutCount xs ys := by
  induction xs with
  | nil => simp [Graph.edgeCountIn, Graph.cutCount]
  | cons x xs ih =>
    simp only [List.cons_append, Graph.edgeCountIn, G.degreeIn_append, ih,
      Graph.cutCount, List.map_cons, List.sum_cons]
    omega

theorem Graph.cutCount_append (G : Graph n) (xs ys zs : List (Fin n)) :
    G.cutCount (xs ++ ys) zs = G.cutCount xs zs + G.cutCount ys zs := by
  simp [Graph.cutCount]

theorem Graph.cutCount_zero (G : Graph n) (xs ys : List (Fin n))
    (h : ∀ x ∈ xs, ∀ y ∈ ys, G.adj x y = false) : G.cutCount xs ys = 0 := by
  have hd (x : Fin n) (hx : x ∈ xs) : G.degreeIn ys x = 0 := by
    unfold Graph.degreeIn
    apply List.countP_eq_zero.mpr
    intro y hy
    simp [h x hx y hy]
  unfold Graph.cutCount
  rw [List.map_congr_left (fun x hx => hd x hx)]
  induction xs <;> simp_all

/-- Exact overlap correction for a separator, without a graph theorem premise. -/
theorem Graph.separator_edge_partition (G : Graph n) (X U V : List (Fin n))
    (cover : (X ++ U ++ V).Perm (List.finRange n))
    (separate : ∀ u ∈ U, ∀ v ∈ V, G.adj u v = false) :
    G.edgeCount + G.edgeCountIn X = G.edgeCountIn (X ++ U) + G.edgeCountIn (X ++ V) := by
  have he := G.edgeCountIn_perm cover
  rw [G.edgeCountIn_finRange] at he
  have hz := G.cutCount_zero U V separate
  rw [G.edgeCountIn_append (X ++ U) V, G.cutCount_append, hz,
    G.edgeCountIn_append X U] at he
  rw [G.edgeCountIn_append X U, G.edgeCountIn_append X V]
  omega

theorem minimal_list_bound (G : Graph n) (hm : MinimalAbove ceiling G)
    (xs : List (Fin n)) (hnd : xs.Nodup) (hlt : xs.length < n) :
    G.edgeCountIn xs ≤ ceiling xs.length := by
  obtain ⟨f, hf, he⟩ := G.induced_from_list xs hnd
  have h := hm.2 xs.length f hf hlt
  rw [he] at h
  exact h

/-- The two hereditary ceilings bound each nontrivial separator. -/
theorem minimal_separator_budget (G : Graph n) (hm : MinimalAbove ceiling G)
    (X U V : List (Fin n)) (cover : (X ++ U ++ V).Perm (List.finRange n))
    (hU : U ≠ []) (hV : V ≠ [])
    (separate : ∀ u ∈ U, ∀ v ∈ V, G.adj u v = false) :
    G.edgeCount + G.edgeCountIn X ≤ ceiling (X.length + U.length) + ceiling (X.length + V.length) := by
  have nd : (X ++ U ++ V).Nodup := cover.nodup_iff.mpr (List.nodup_finRange n)
  have ndXU : (X ++ U).Nodup := nd.sublist (List.sublist_append_left _ _)
  have ndXV : (X ++ V).Nodup :=
    nd.sublist ((List.sublist_append_left X U).append (List.Sublist.refl V))
  have total := cover.length_eq
  simp only [List.length_append, List.length_finRange] at total
  have upos : 0 < U.length := by cases U <;> simp_all
  have vpos : 0 < V.length := by cases V <;> simp_all
  have hleft := minimal_list_bound G hm (X ++ U) ndXU (by simp; omega)
  have hright := minimal_list_bound G hm (X ++ V) ndXV (by simp; omega)
  have partition := G.separator_edge_partition X U V cover separate
  simp only [List.length_append] at hleft hright
  omega

theorem Graph.degreeIn_le_pred (G : Graph n) (xs : List (Fin n)) (x : Fin n)
    (hx : x ∈ xs) : G.degreeIn xs x ≤ xs.length - 1 := by
  have hl : G.degreeIn (xs.erase x) x ≤ (xs.erase x).length := List.countP_le_length
  have hd := (List.perm_cons_erase hx).countP_eq (G.adj x)
  simp only [List.countP_cons, G.loopless, Bool.false_eq_true, ite_false, Nat.add_zero] at hd
  rw [List.length_erase_of_mem hx] at hl
  unfold Graph.degreeIn at *
  omega

theorem minimal_separator_side_size (G : Graph n) (hm : MinimalAbove ceiling G)
    (lo : 23 ≤ n) (X U V : List (Fin n))
    (cover : (X ++ U ++ V).Perm (List.finRange n)) (hU : U ≠ [])
    (separate : ∀ u ∈ U, ∀ v ∈ V, G.adj u v = false) :
    step n + 2 ≤ X.length + U.length := by
  cases U with
  | nil => contradiction
  | cons u us =>
    have hu : u ∈ u :: us := by simp
    have hz : G.degreeIn V u = 0 := by
      unfold Graph.degreeIn
      apply List.countP_eq_zero.mpr
      intro v hv
      simp [separate u hu v hv]
    have hd := cover.countP_eq (G.adj u)
    have hdeg : G.degree u = G.degreeIn (X ++ u :: us) u := by
      unfold Graph.degree Graph.degreeIn at *
      rw [List.countP_append] at hd
      omega
    have lower := minimal_degree_floor G hm lo u
    have upper := G.degreeIn_le_pred (X ++ u :: us) u (by simp)
    rw [hdeg] at lower
    simp only [List.length_append] at upper
    omega

def connectivityFloor (n : Nat) : Nat :=
  if n ≤ 40 then 6 else if n ≤ 43 then 5 else if n = 44 then 6 else 7

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
theorem separator_numeric_table : ∀ n : Fin 46, 36 ≤ n.val →
    ∀ k : Fin 7, k.val < connectivityFloor n.val → ∀ a : Fin 46,
      a.val < n.val → step n.val + 2 ≤ a.val →
      step n.val + 2 ≤ n.val + k.val - a.val →
      n.val + k.val - a.val < n.val →
      ceiling a.val + ceiling (n.val + k.val - a.val) ≤ ceiling n.val := by decide

theorem connectivityFloor_le7 (n : Nat) : connectivityFloor n ≤ 7 := by
  unfold connectivityFloor
  split <;> (try split) <;> (try split) <;> omega

/-- Connectivity in separator form, including the empty separator. -/
theorem minimal_separator_size (G : Graph n) (hm : MinimalAbove ceiling G)
    (lo : 36 ≤ n) (hi : n ≤ 45) (X U V : List (Fin n))
    (cover : (X ++ U ++ V).Perm (List.finRange n)) (hU : U ≠ []) (hV : V ≠ [])
    (separate : ∀ u ∈ U, ∀ v ∈ V, G.adj u v = false) :
    connectivityFloor n ≤ X.length := by
  by_cases hk : connectivityFloor n ≤ X.length
  · exact hk
  have cutSmall : X.length < 7 := by have := connectivityFloor_le7 n; omega
  have aside := minimal_separator_side_size G hm (by omega) X U V cover hU separate
  have swapped : (X ++ V ++ U).Perm (List.finRange n) := by
    apply List.Perm.trans _ cover
    have perm : (V ++ U).Perm (U ++ V) := List.perm_append_comm
    simpa only [List.append_assoc] using List.Perm.append_left X perm
  have bside := minimal_separator_side_size G hm (by omega) X V U swapped hV (by
    intro v hv u hu
    rw [G.symm v u]
    exact separate u hu v hv)
  have total := cover.length_eq
  simp only [List.length_append, List.length_finRange] at total
  have upos : 0 < U.length := by cases U <;> simp_all
  have vpos : 0 < V.length := by cases V <;> simp_all
  have cap := separator_numeric_table ⟨n, by omega⟩ lo ⟨X.length, cutSmall⟩
    (by dsimp only; omega) ⟨X.length + U.length, by omega⟩
    (by dsimp only; omega) aside (by dsimp only; omega) (by dsimp only; omega)
  dsimp only at cap
  have eqn : n + X.length - (X.length + U.length) = X.length + V.length := by omega
  simp only [eqn] at cap
  have bound := minimal_separator_budget G hm X U V cover hU hV separate
  have over := hm.1
  omega

theorem Graph.edgeCountIn_positive_of_adj (G : Graph n) (xs : List (Fin n))
    (nd : xs.Nodup) (u v : Fin n) (hu : u ∈ xs) (hv : v ∈ xs)
    (edge : G.adj u v = true) : 0 < G.edgeCountIn xs := by
  have ne : v ≠ u := by
    intro h
    subst v
    simp [G.loopless] at edge
  have vm : v ∈ xs.erase u := nd.mem_erase_iff.mpr ⟨ne, hv⟩
  have hd : 0 < G.degreeIn (xs.erase u) u := by
    apply Nat.pos_of_ne_zero
    intro hz
    exact List.countP_eq_zero.mp hz v vm edge
  have he := G.edgeCountIn_erase hu
  have perm := List.perm_cons_erase hu
  have degree := perm.countP_eq (G.adj u)
  simp only [List.countP_cons, G.loopless, Bool.false_eq_true, ite_false, Nat.add_zero] at degree
  unfold Graph.degreeIn at *
  omega

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
theorem five_separator_numeric_table : ∀ n : Fin 46, 41 ≤ n.val → n.val ≤ 43 →
    ∀ a : Fin 46, a.val < n.val → step n.val + 2 ≤ a.val →
      step n.val + 2 ≤ n.val + 5 - a.val → n.val + 5 - a.val < n.val →
      ceiling a.val + ceiling (n.val + 5 - a.val) ≤ ceiling n.val + 1 := by decide

/-- At orders 41--43, every five-vertex separator is an independent set. -/
theorem minimal_five_separator_independent (G : Graph n) (hm : MinimalAbove ceiling G)
    (lo : 41 ≤ n) (hi : n ≤ 43) (X U V : List (Fin n))
    (cover : (X ++ U ++ V).Perm (List.finRange n)) (hU : U ≠ []) (hV : V ≠ [])
    (size : X.length = 5) (separate : ∀ u ∈ U, ∀ v ∈ V, G.adj u v = false) :
    ∀ u ∈ X, ∀ v ∈ X, G.adj u v = false := by
  have aside := minimal_separator_side_size G hm (by omega) X U V cover hU separate
  have swapped : (X ++ V ++ U).Perm (List.finRange n) := by
    apply List.Perm.trans _ cover
    have perm : (V ++ U).Perm (U ++ V) := List.perm_append_comm
    simpa only [List.append_assoc] using List.Perm.append_left X perm
  have bside := minimal_separator_side_size G hm (by omega) X V U swapped hV (by
    intro v hv u hu
    rw [G.symm v u]
    exact separate u hu v hv)
  have total := cover.length_eq
  simp only [List.length_append, List.length_finRange] at total
  have upos : 0 < U.length := by cases U <;> simp_all
  have vpos : 0 < V.length := by cases V <;> simp_all
  have cap := five_separator_numeric_table ⟨n, by omega⟩ lo hi
    ⟨X.length + U.length, by omega⟩ (by dsimp only; omega) aside
    (by dsimp only; omega) (by dsimp only; omega)
  dsimp only at cap
  have eqn : n + 5 - (X.length + U.length) = X.length + V.length := by omega
  rw [eqn] at cap
  have budget := minimal_separator_budget G hm X U V cover hU hV separate
  have over := hm.1
  have nd : (X ++ U ++ V).Nodup := cover.nodup_iff.mpr (List.nodup_finRange n)
  have ndX : X.Nodup :=
    (nd.sublist (List.sublist_append_left (X ++ U) V)).sublist (List.sublist_append_left X U)
  intro u hu v hv
  cases edge : G.adj u v with
  | false => rfl
  | true =>
    have positive := G.edgeCountIn_positive_of_adj X ndX u v hu hv edge
    omega

end RamseyC12
