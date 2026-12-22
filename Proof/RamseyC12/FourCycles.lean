module
import all RamseyC12.CommonNeighbours

namespace RamseyC12

theorem pairSum_congr_ne (xs : List α) (nd : xs.Nodup) (f g : α → α → Nat)
    (eq : ∀ x ∈ xs, ∀ y ∈ xs, x ≠ y → f x y = g x y) :
    pairSum xs f = pairSum xs g := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    obtain ⟨notMem, nd⟩ := List.nodup_cons.mp nd
    simp only [pairSum]
    have row : xs.map (f x) = xs.map (g x) := by
      apply List.map_congr_left
      intro y hy
      exact eq x (by simp) y (by simp [hy]) (fun h => notMem (h ▸ hy))
    rw [row, ih nd (fun u hu v hv h => eq u (by simp [hu]) v (by simp [hv]) h)]

theorem sum_map_mul (xs : List α) (c : Nat) (f : α → Nat) :
    (xs.map fun x => c * f x).sum = c * (xs.map f).sum := by
  induction xs with
  | nil => simp
  | cons x xs ih => simp [ih, Nat.mul_add]

/-- An ordered pair of distinct selected vertices counts twice an unordered pair. -/
theorem ordered_indicator_pairs [DecidableEq α] (xs : List α) (nd : xs.Nodup)
    (p : α → Bool) :
    (xs.map fun x => (xs.map fun y =>
      if x ≠ y ∧ p x = true ∧ p y = true then 1 else 0).sum).sum =
      2 * pairBudget (xs.countP p) := by
  let f (x y : α) : Nat := if x ≠ y ∧ p x = true ∧ p y = true then 1 else 0
  have symm : ∀ x y, f x y = f y x := by
    intro x y
    simp only [f]
    congr 1
    apply propext
    constructor
    · rintro ⟨ne, px, py⟩; exact ⟨Ne.symm ne, py, px⟩
    · rintro ⟨ne, py, px⟩; exact ⟨Ne.symm ne, px, py⟩
  have h := pairSum_double xs f symm (fun x => by simp [f])
  have eq : pairSum xs f = pairSum xs (fun x y => if p x && p y then 1 else 0) := by
    apply pairSum_congr_ne xs nd
    intro x hx y hy ne
    simp [f, ne]
  rw [eq, pairSum_indicator] at h
  exact h

def Graph.Rectangle (G : Graph n) (u v x y : Fin n) : Prop :=
  u ≠ v ∧ x ≠ y ∧ G.adj u x = true ∧ G.adj v x = true ∧
    G.adj u y = true ∧ G.adj v y = true

instance (G : Graph n) (u v x y : Fin n) : Decidable (G.Rectangle u v x y) :=
  inferInstanceAs (Decidable (_ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _))

def Graph.rectangleCount (G : Graph n) : Nat :=
  let xs := List.finRange n
  (xs.map fun u => (xs.map fun v => (xs.map fun x => (xs.map fun y =>
    if G.Rectangle u v x y then 1 else 0).sum).sum).sum).sum

theorem Graph.rectangle_row (G : Graph n) (u v : Fin n) :
    ((List.finRange n).map fun x => ((List.finRange n).map fun y =>
      if G.Rectangle u v x y then 1 else 0).sum).sum =
        if u = v then 0 else 2 * pairBudget (G.commonDegree u v) := by
  by_cases eq : u = v
  · simp [Graph.Rectangle, eq, sum_map_zero]
  · have h := ordered_indicator_pairs (List.finRange n) (List.nodup_finRange n)
        (fun x => G.adj u x && G.adj v x)
    simpa [Graph.Rectangle, eq, Bool.and_eq_true_iff, and_assoc, Graph.commonDegree] using h

/-- The ordered rectangle count is four times the count with both opposite
vertex pairs unordered. -/
theorem Graph.rectangle_common_identity (G : Graph n) :
    G.rectangleCount = 4 * G.commonPairCount := by
  let xs := List.finRange n
  let f (u v : Fin n) := if u = v then 0 else pairBudget (G.commonDegree u v)
  have symm : ∀ u v, f u v = f v u := by
    intro u v
    have common : G.commonDegree u v = G.commonDegree v u := by
      simp only [Graph.commonDegree, Bool.and_comm]
    simp only [f, common, eq_comm]
  have diag : ∀ u, f u u = 0 := by intro u; simp [f]
  have pairs : pairSum xs f = G.commonPairCount := by
    unfold Graph.commonPairCount
    apply pairSum_congr_ne xs (List.nodup_finRange n)
    intro u hu v hv ne
    simp [f, ne]
  have h := pairSum_double xs f symm diag
  rw [pairs] at h
  unfold Graph.rectangleCount
  have rows : (fun u => (xs.map fun v => (xs.map fun x => (xs.map fun y =>
      if G.Rectangle u v x y then 1 else 0).sum).sum).sum) =
      (fun u => 2 * (xs.map (f u)).sum) := by
    funext u
    have eq : (fun v => (xs.map fun x => (xs.map fun y =>
        if G.Rectangle u v x y then 1 else 0).sum).sum) = (fun v => 2 * f u v) := by
      funext v
      rw [G.rectangle_row]
      by_cases same : u = v <;> simp [f, same]
    rw [eq, sum_map_mul]
  change (xs.map _).sum = _
  rw [rows, sum_map_mul, h]
  omega

theorem Graph.edgeCountIn_pairSum (G : Graph n) (xs : List (Fin n)) :
    G.edgeCountIn xs = pairSum xs (fun u v => if G.adj u v then 1 else 0) := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp only [Graph.edgeCountIn, pairSum, sum_indicator, Graph.degreeIn, ih]

def Graph.privateEdgeSum (G : Graph n) : Nat :=
  pairSum (List.finRange n) (fun u v => if G.adj u v then (G.privateCut u v).edgeCount else 0)

theorem Graph.private_rectangle_iff (G : Graph n) (u v x y : Fin n) :
    (G.adj u v = true ∧ (G.privateCut u v).adj x y = true) ↔
      G.Rectangle u y v x ∨ G.Rectangle u x v y := by
  constructor
  · rintro ⟨uv, cut⟩
    have xy := G.privateCut_sub u v x y cut
    rcases G.privateCut_orientation u v x y cut with ⟨lx, ry⟩ | ⟨rx, ly⟩
    · obtain ⟨_, xv, ux⟩ := G.privateSide_properties u v x lx
      obtain ⟨_, yu, vy⟩ := G.privateSide_properties v u y ry
      exact Or.inl ⟨Ne.symm yu, Ne.symm xv, uv, (G.symm y v).trans vy,
        ux, (G.symm y x).trans xy⟩
    · obtain ⟨_, xu, vx⟩ := G.privateSide_properties v u x rx
      obtain ⟨_, yv, uy⟩ := G.privateSide_properties u v y ly
      exact Or.inr ⟨Ne.symm xu, Ne.symm yv, uv, (G.symm x v).trans vx, uy, xy⟩
  · intro h
    rcases h with ⟨uy, vx, uv, yv, ux, yx⟩ | ⟨ux, vy, uv, xv, uy, xy⟩
    · refine ⟨uv, ?_⟩
      have xy := (G.symm x y).trans yx
      have vy := (G.symm v y).trans yv
      simp [Graph.privateCut, Graph.privateSide, xy, ux, vy, Ne.symm uy, Ne.symm vx]
    · refine ⟨uv, ?_⟩
      have vx := (G.symm v x).trans xv
      simp [Graph.privateCut, Graph.privateSide, xy, uy, vx, Ne.symm ux, Ne.symm vy]

theorem Graph.private_rectangle_disjoint (G : Graph n) (tri : G.TriangleFree)
    (u v x y : Fin n) (r1 : G.Rectangle u y v x) (r2 : G.Rectangle u x v y) : False := by
  have uv := r1.2.2.1
  have ux := r1.2.2.2.2.1
  have vx := (G.symm v x).trans r2.2.2.2.1
  have xu := (G.symm x u).trans ux
  have absent := tri u v x uv vx
  rw [absent] at xu
  contradiction

theorem Graph.private_rectangle_indicator (G : Graph n) (tri : G.TriangleFree)
    (u v x y : Fin n) :
    (if G.adj u v = true ∧ (G.privateCut u v).adj x y = true then 1 else 0) =
      (if G.Rectangle u y v x then 1 else 0) + (if G.Rectangle u x v y then 1 else 0) := by
  by_cases present : G.adj u v = true ∧ (G.privateCut u v).adj x y = true
  · rcases (G.private_rectangle_iff u v x y).mp present with r1 | r2
    · have no2 : ¬ G.Rectangle u x v y := G.private_rectangle_disjoint tri u v x y r1
      simp [present, r1, no2]
    · have no1 : ¬ G.Rectangle u y v x := fun r1 => G.private_rectangle_disjoint tri u v x y r1 r2
      simp [present, r2, no1]
  · have no1 : ¬ G.Rectangle u y v x := fun r1 =>
        present ((G.private_rectangle_iff u v x y).mpr (Or.inl r1))
    have no2 : ¬ G.Rectangle u x v y := fun r2 =>
        present ((G.private_rectangle_iff u v x y).mpr (Or.inr r2))
    simp [present, no1, no2]

def quadSum (xs : List α) (f : α → α → α → α → Nat) : Nat :=
  (xs.map fun u => (xs.map fun v => (xs.map fun x => (xs.map (f u v x)).sum).sum).sum).sum

theorem quadSum_add (xs : List α) (f g : α → α → α → α → Nat) :
    quadSum xs (fun u v x y => f u v x y + g u v x y) = quadSum xs f + quadSum xs g := by
  unfold quadSum
  have inn (u v x : α) := sum_map_add xs (f u v x) (g u v x)
  have middle (u v : α) :
      (xs.map fun x => (xs.map fun y => f u v x y + g u v x y).sum).sum =
      (xs.map fun x => (xs.map (f u v x)).sum).sum +
      (xs.map fun x => (xs.map (g u v x)).sum).sum := by
    have eq : (fun x => (xs.map fun y => f u v x y + g u v x y).sum) =
        (fun x => (xs.map (f u v x)).sum + (xs.map (g u v x)).sum) := by
      funext x; exact inn u v x
    rw [eq, sum_map_add]
  have outer (u : α) :
      (xs.map fun v => (xs.map fun x => (xs.map fun y => f u v x y + g u v x y).sum).sum).sum =
      (xs.map fun v => (xs.map fun x => (xs.map (f u v x)).sum).sum).sum +
      (xs.map fun v => (xs.map fun x => (xs.map (g u v x)).sum).sum).sum := by
    have eq := funext (middle u)
    rw [eq, sum_map_add]
  rw [funext outer, sum_map_add]

theorem quadSum_swap23 (xs : List α) (f : α → α → α → α → Nat) :
    quadSum xs (fun u v x y => f u x v y) = quadSum xs f := by
  unfold quadSum
  apply congrArg List.sum
  apply List.map_congr_left
  intro u hu
  exact sum_map_sum_comm xs xs (fun v x => (xs.map (f u x v)).sum)

theorem quadSum_rotate234 (xs : List α) (f : α → α → α → α → Nat) :
    quadSum xs (fun u v x y => f u y v x) = quadSum xs f := by
  unfold quadSum
  apply congrArg List.sum
  apply List.map_congr_left
  intro u hu
  have eq (v : α) :
      (xs.map fun x => (xs.map fun y => f u y v x).sum).sum =
        (xs.map fun y => (xs.map fun x => f u y v x).sum).sum :=
    sum_map_sum_comm xs xs (fun x y => f u y v x)
  rw [funext eq]
  exact sum_map_sum_comm xs xs (fun v y => (xs.map (f u y v)).sum)

theorem Graph.private_ordered_rectangle_identity (G : Graph n) (tri : G.TriangleFree) :
    quadSum (List.finRange n) (fun u v x y =>
      if G.adj u v = true ∧ (G.privateCut u v).adj x y = true then 1 else 0) =
        2 * G.rectangleCount := by
  have eq := funext fun u => funext fun v => funext fun x => funext fun y =>
    G.private_rectangle_indicator tri u v x y
  rw [eq, quadSum_add,
    quadSum_rotate234 _ (fun u v x y => if G.Rectangle u v x y then 1 else 0),
    quadSum_swap23 _ (fun u v x y => if G.Rectangle u v x y then 1 else 0)]
  change G.rectangleCount + G.rectangleCount = 2 * G.rectangleCount
  omega

theorem Graph.ordered_edge_sum (G : Graph n) :
    ((List.finRange n).map fun u => ((List.finRange n).map fun v =>
      if G.adj u v then 1 else 0).sum).sum = 2 * G.edgeCount := by
  have rows : (fun u => ((List.finRange n).map fun v => if G.adj u v then 1 else 0).sum) =
      G.degree := by
    funext u
    exact sum_indicator _ _
  rw [rows, G.degree_sum_all]

theorem Graph.ext_adj (G H : Graph n) (eq : G.adj = H.adj) : G = H := by
  cases G
  cases H
  cases eq
  rfl

theorem Graph.privateCut_swap (G : Graph n) (u v : Fin n) :
    G.privateCut u v = G.privateCut v u := by
  apply Graph.ext_adj
  funext x y
  simp only [Graph.privateCut, Bool.or_comm]

theorem Graph.private_ordered_edge_identity (G : Graph n) :
    quadSum (List.finRange n) (fun u v x y =>
      if G.adj u v = true ∧ (G.privateCut u v).adj x y = true then 1 else 0) =
        4 * G.privateEdgeSum := by
  let xs := List.finRange n
  let f (u v : Fin n) := if G.adj u v then (G.privateCut u v).edgeCount else 0
  have rows (u v : Fin n) :
      (xs.map fun x => (xs.map fun y =>
        if G.adj u v = true ∧ (G.privateCut u v).adj x y = true then 1 else 0).sum).sum =
        2 * f u v := by
    cases edge : G.adj u v
    · simp [edge, sum_map_zero, f]
    · simpa [edge, f] using (G.privateCut u v).ordered_edge_sum
  have symm : ∀ u v, f u v = f v u := by
    intro u v
    simp only [f, G.symm u v, G.privateCut_swap u v]
  have diag : ∀ u, f u u = 0 := by intro u; simp [f, G.loopless]
  have h := pairSum_double xs f symm diag
  have eq (u : Fin n) :
      (fun v => (xs.map fun x => (xs.map fun y =>
        if G.adj u v = true ∧ (G.privateCut u v).adj x y = true then 1 else 0).sum).sum) =
      (fun v => 2 * f u v) := funext (rows u)
  have eq2 (u : Fin n) :
      (xs.map fun v => (xs.map fun x => (xs.map fun y =>
        if G.adj u v = true ∧ (G.privateCut u v).adj x y = true then 1 else 0).sum).sum).sum =
      2 * (xs.map (f u)).sum := by
    rw [eq, sum_map_mul]
  unfold quadSum
  change (xs.map _).sum = _
  rw [funext eq2, sum_map_mul, h]
  change 2 * (2 * G.privateEdgeSum) = 4 * G.privateEdgeSum
  omega

/-- Each quadrilateral contributes to four edge-anchored private cuts and
to two pairs of opposite vertices. No geometric counting assumption remains. -/
theorem Graph.private_common_identity (G : Graph n) (tri : G.TriangleFree) :
    G.privateEdgeSum = 2 * G.commonPairCount := by
  have h1 := G.private_ordered_rectangle_identity tri
  have h2 := G.private_ordered_edge_identity
  rw [G.rectangle_common_identity] at h1
  omega

end RamseyC12
