module
import all RamseyC9.BrandtNine

namespace RamseyC9

/-- A path with all its vertices in the listed part of the graph. -/
private def Graph.PathIn (G : Graph n) (length : Nat) (a b : Fin n) (vertices : List (Fin n)) : Prop :=
  ∃ path : G.SimplePath length a b, ∀ i, path.vertex i ∈ vertices

private theorem Graph.PathIn.reverse {G : Graph n} {d : Nat} {a b : Fin n} {xs : List (Fin n)}
    (path : G.PathIn d a b xs) : G.PathIn d b a xs := by
  obtain ⟨P, inside⟩ := path
  exact ⟨P.reverse, fun i => inside i.rev⟩

private theorem Graph.PathIn.mono {G : Graph n} {d : Nat} {a b : Fin n} {xs ys : List (Fin n)}
    (path : G.PathIn d a b xs) (subset : xs ⊆ ys) : G.PathIn d a b ys := by
  obtain ⟨P, inside⟩ := path
  exact ⟨P, fun i => subset (inside i)⟩

private theorem Graph.PathIn.appendVertex {G : Graph n} {d : Nat} {a b w : Fin n} {xs : List (Fin n)}
    (path : G.PathIn d a b xs) (fresh : w ∉ xs) (edge : G.Adj b w) :
    G.PathIn (d + 1) a w (w :: xs) := by
  obtain ⟨P, inside⟩ := path
  refine ⟨P.snoc w (fun i eq => fresh (eq ▸ inside i)) edge, ?_⟩
  intro i
  induction i using Fin.lastCases with
  | last => simp [Graph.SimplePath.snoc]
  | cast i => exact List.mem_cons_of_mem _ (by simpa [Graph.SimplePath.snoc] using inside i)

private theorem Graph.PathIn.push {G : Graph n} {d : Nat} {a b w : Fin n} {xs : List (Fin n)}
    (path : G.PathIn d a b xs) (fresh : w ∉ xs) (edge : G.Adj w a) :
    G.PathIn (d + 1) w b (w :: xs) :=
  (path.reverse.appendVertex fresh (G.symmetric edge)).reverse

/-- The two independent sides of a bipartite core, with the paths needed
to close short ears. The paths stay within the two sides. -/
structure Graph.AlternatingCore (G : Graph n) where
  left : List (Fin n)
  right : List (Fin n)
  left_size : 4 ≤ left.length
  right_size : 4 ≤ right.length
  left_nodup : left.Nodup
  right_nodup : right.Nodup
  disjoint : ∀ x ∈ left, ∀ y ∈ right, x ≠ y
  left_stable : ∀ x ∈ left, ∀ y ∈ left, ¬ G.Adj x y
  right_stable : ∀ x ∈ right, ∀ y ∈ right, ¬ G.Adj x y
  left_paths : ∀ x ∈ left, ∀ y ∈ left, x ≠ y → ∀ d ∈ [2,4,6], G.PathIn d x y (left ++ right)
  right_paths : ∀ x ∈ right, ∀ y ∈ right, x ≠ y → ∀ d ∈ [2,4,6], G.PathIn d x y (left ++ right)
  cross_paths : ∀ x ∈ left, ∀ y ∈ right, ∀ d ∈ [3,5,7], G.PathIn d x y (left ++ right)

def Graph.AlternatingCore.order {G : Graph n} (C : G.AlternatingCore) : Nat :=
  C.left.length + C.right.length

private def Graph.AlternatingCore.swap {G : Graph n} (C : G.AlternatingCore) : G.AlternatingCore where
  left := C.right
  right := C.left
  left_size := C.right_size
  right_size := C.left_size
  left_nodup := C.right_nodup
  right_nodup := C.left_nodup
  disjoint := fun x hx y hy => (C.disjoint y hy x hx).symm
  left_stable := C.right_stable
  right_stable := C.left_stable
  left_paths := fun x hx y hy ne d hd =>
    (C.right_paths x hx y hy ne d hd).mono (fun _ h => (List.mem_append.mp h).elim
      (List.mem_append_right _) (List.mem_append_left _))
  right_paths := fun x hx y hy ne d hd =>
    (C.left_paths x hx y hy ne d hd).mono (fun _ h => (List.mem_append.mp h).elim
      (List.mem_append_right _) (List.mem_append_left _))
  cross_paths := fun x hx y hy d hd =>
    (C.cross_paths y hy x hx d hd).reverse.mono (fun _ h => (List.mem_append.mp h).elim
      (List.mem_append_right _) (List.mem_append_left _))

private def k44Edge (i j : Fin 8) : Bool := decide (i.val < 4 ∧ 4 ≤ j.val ∨ j.val < 4 ∧ 4 ≤ i.val)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
private theorem k44_path_checks : ∀ (i j : Fin 8) (d : Fin 8), i ≠ j →
    (if (i.val < 4) = (j.val < 4) then d.val ∈ [2,4,6] else d.val ∈ [3,5,7]) →
    checksPath k44Edge i j d.val (finitePath k44Edge i j d.val) = true := by
  decide +kernel

private theorem k44_path {G : Graph n} (f : Fin 8 → Fin n) (inj : Function.Injective f)
    (cross : ∀ i j, k44Edge i j = true → G.Adj (f i) (f j))
    {i j : Fin 8} (ne : i ≠ j) (d : Nat)
    (lengths : if (i.val < 4) = (j.val < 4) then d ∈ [2,4,6] else d ∈ [3,5,7]) :
    G.PathIn d (f i) (f j) ((List.finRange 8).map f) := by
  have small : d < 8 := by split at lengths <;> simp at lengths <;> omega
  obtain ⟨P, labels⟩ := lift_checked_path f inj k44Edge cross _ i j d
    (k44_path_checks i j ⟨d,small⟩ ne lengths)
  exact ⟨P, fun q => by obtain ⟨k,eq⟩ := labels q; exact List.mem_map.mpr ⟨k,List.mem_finRange _,eq.symm⟩⟩

private theorem Graph.inducedK44_core_with_sides {G : Graph n} (f : Fin 8 → Fin n)
    (inj : Function.Injective f)
    (adj : ∀ i j, G.Adj (f i) (f j) ↔ (i.val < 4 ∧ 4 ≤ j.val) ∨ (j.val < 4 ∧ 4 ≤ i.val))
    (P Q : List (Fin n)) (inP : ∀ i, i.val < 4 → f i ∈ P) (inQ : ∀ i, 4 ≤ i.val → f i ∈ Q) :
    ∃ C : G.AlternatingCore, C.left.length = 4 ∧ C.right.length = 4 ∧
      (∀ u ∈ C.left, ∀ v ∈ C.right, G.Adj u v) ∧ C.left ⊆ P ∧ C.right ⊆ Q := by
  let L := (List.finRange 8).filter fun i => decide (i.val < 4)
  let R := (List.finRange 8).filter fun i => decide (4 ≤ i.val)
  let A := L.map f
  let B := R.map f
  have inA (v : Fin n) : v ∈ A ↔ ∃ i : Fin 8, i.val < 4 ∧ f i = v := by
    simp [A,L]
  have inB (v : Fin n) : v ∈ B ↔ ∃ i : Fin 8, 4 ≤ i.val ∧ f i = v := by
    simp [B,R]
  have cross (i j) (edge : k44Edge i j = true) : G.Adj (f i) (f j) := (adj i j).mpr (of_decide_eq_true edge)
  have inside : (List.finRange 8).map f ⊆ A ++ B := by
    intro x hx
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp hx
    by_cases h : i.val < 4
    · exact List.mem_append_left _ ((inA _).mpr ⟨i,h,rfl⟩)
    · exact List.mem_append_right _ ((inB _).mpr ⟨i,by omega,rfl⟩)
  refine ⟨⟨A,B,?_,?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩,?_,?_,?_,?_,?_⟩
  · simpa only [A,List.length_map] using (show 4 ≤ L.length by decide)
  · simpa only [B,List.length_map] using (show 4 ≤ R.length by decide)
  · exact ((List.nodup_finRange _).filter _).map _ (fun _ _ ne he => ne (inj he))
  · exact ((List.nodup_finRange _).filter _).map _ (fun _ _ ne he => ne (inj he))
  · intro x hx y hy eq
    obtain ⟨i,hi,rfl⟩ := (inA _).mp hx
    obtain ⟨j,hj,rfl⟩ := (inB _).mp hy
    have e := congrArg Fin.val (inj eq)
    omega
  · intro x hx y hy edge
    obtain ⟨i,hi,rfl⟩ := (inA _).mp hx
    obtain ⟨j,hj,rfl⟩ := (inA _).mp hy
    rcases (adj i j).mp edge with h | h <;> omega
  · intro x hx y hy edge
    obtain ⟨i,hi,rfl⟩ := (inB _).mp hx
    obtain ⟨j,hj,rfl⟩ := (inB _).mp hy
    rcases (adj i j).mp edge with h | h <;> omega
  · intro x hx y hy ne d hd
    obtain ⟨i,hi,rfl⟩ := (inA _).mp hx
    obtain ⟨j,hj,rfl⟩ := (inA _).mp hy
    exact (k44_path f inj cross (fun eq => ne (congrArg f eq)) d (by simp [hi,hj,hd])).mono inside
  · intro x hx y hy ne d hd
    obtain ⟨i,hi,rfl⟩ := (inB _).mp hx
    obtain ⟨j,hj,rfl⟩ := (inB _).mp hy
    have hi' : ¬ i.val < 4 := by omega
    have hj' : ¬ j.val < 4 := by omega
    exact (k44_path f inj cross (fun eq => ne (congrArg f eq)) d (by simp [hi',hj',hd])).mono inside
  · intro x hx y hy d hd
    obtain ⟨i,hi,rfl⟩ := (inA _).mp hx
    obtain ⟨j,hj,rfl⟩ := (inB _).mp hy
    have hj' : ¬ j.val < 4 := by omega
    have ne : i ≠ j := fun eq => hj' (eq ▸ hi)
    exact (k44_path f inj cross ne d (by simp [hi,hj',hd])).mono inside

  · simpa only [A,List.length_map] using (show L.length = 4 by decide)
  · simpa only [B,List.length_map] using (show R.length = 4 by decide)
  · intro u hu v hv
    obtain ⟨i,hi,rfl⟩ := (inA _).mp hu
    obtain ⟨j,hj,rfl⟩ := (inB _).mp hv
    exact (adj i j).mpr (Or.inl ⟨hi,hj⟩)
  · intro x hx
    obtain ⟨i,hi,rfl⟩ := (inA _).mp hx
    exact inP i hi
  · intro x hx
    obtain ⟨i,hi,rfl⟩ := (inB _).mp hx
    exact inQ i hi

private theorem Graph.inducedK44_core {G : Graph n} (h : G.ContainsInducedK44) :
    ∃ C : G.AlternatingCore, C.left.length = 4 ∧ C.right.length = 4 ∧
      ∀ u ∈ C.left, ∀ v ∈ C.right, G.Adj u v := by
  obtain ⟨f,inj,adj⟩ := h
  obtain ⟨C,ls,rs,edges,_,_⟩ := G.inducedK44_core_with_sides f inj adj
    (List.finRange n) (List.finRange n) (fun _ _ => List.mem_finRange _) (fun _ _ => List.mem_finRange _)
  exact ⟨C,ls,rs,edges⟩

theorem Graph.hasAlternatingCore_of_inducedK44 {G : Graph n} (h : G.ContainsInducedK44) :
    Nonempty G.AlternatingCore := by
  obtain ⟨C,_,_,_⟩ := G.inducedK44_core h
  exact ⟨C⟩

/-- A vertex outside the core cannot have neighbours on both sides. -/
theorem Graph.AlternatingCore.no_mixed_attachment {G : Graph n}
    (C : G.AlternatingCore) (avoid : ¬ G.ContainsC9) {w x y : Fin n}
    (fresh : w ∉ C.left ++ C.right) (hx : x ∈ C.left) (hy : y ∈ C.right)
    (wx : G.Adj w x) (wy : G.Adj w y) : False := by
  obtain ⟨P, inside⟩ := C.cross_paths x hx y hy 7 (by simp)
  exact avoid (G.containsC9_of_seven_path P w (fun i eq => fresh (eq ▸ inside i)) wx (G.symmetric wy))

private def Graph.AlternatingCore.extendLeft {G : Graph n} (C : G.AlternatingCore)
    (w : Fin n) (fresh : w ∉ C.left ++ C.right)
    (avoid : ¬ G.ContainsC9) {a b : Fin n}
    (ha : a ∈ C.right) (hb : b ∈ C.right) (ne : a ≠ b)
    (wa : G.Adj w a) (wb : G.Adj w b)
    (common : ∀ v ∈ C.left, ∃ u ∈ C.right, G.Adj w u ∧ G.Adj v u) :
    G.AlternatingCore := by
  let L := w :: C.left
  have old : C.left ++ C.right ⊆ L ++ C.right := fun _ h => List.mem_cons_of_mem _ h
  have avoidingLeft (v) (hv : v ∈ C.left) : ¬ G.Adj w v :=
    fun h => C.no_mixed_attachment avoid fresh hv ha h wa
  have left (v) (hv : v ∈ C.left) (d) (hd : d ∈ [2,4,6]) :
      G.PathIn d w v (L ++ C.right) := by
    obtain ⟨u,hu,wu,vu⟩ := common v hv
    rcases (show d = 2 ∨ d = 4 ∨ d = 6 by simpa using hd) with rfl | rfl | rfl
    · have oldPath : G.PathIn 1 u v (C.left ++ C.right) := by
        refine ⟨Graph.SimplePath.one (G.symmetric vu), fun i => ?_⟩
        change (if i.val = 0 then u else v) ∈ C.left ++ C.right
        split
        · exact List.mem_append_right _ hu
        · exact List.mem_append_left _ hv
      exact oldPath.push fresh wu
    · exact ((C.cross_paths v hv u hu 3 (by simp)).reverse).push fresh wu
    · exact ((C.cross_paths v hv u hu 5 (by simp)).reverse).push fresh wu
  have cross (v) (hv : v ∈ C.right) (d) (hd : d ∈ [3,5,7]) :
      G.PathIn d w v (L ++ C.right) := by
    have choose : ∃ u ∈ C.right, u ≠ v ∧ G.Adj w u := by
      by_cases h : a = v
      · exact ⟨b,hb,(h ▸ ne).symm,wb⟩
      · exact ⟨a,ha,h,wa⟩
    obtain ⟨u,hu,un,w_u⟩ := choose
    rcases (show d = 3 ∨ d = 5 ∨ d = 7 by simpa using hd) with rfl | rfl | rfl
    · exact (C.right_paths u hu v hv un 2 (by simp)).push fresh w_u
    · exact (C.right_paths u hu v hv un 4 (by simp)).push fresh w_u
    · exact (C.right_paths u hu v hv un 6 (by simp)).push fresh w_u
  refine ⟨L,C.right,by simp [L]; have := C.left_size; omega,C.right_size,
    List.nodup_cons.mpr ⟨fun h => fresh (List.mem_append_left _ h), C.left_nodup⟩,
    C.right_nodup,?_,?_,C.right_stable,?_,?_,?_⟩
  · intro x hx y hy
    rcases List.mem_cons.mp hx with rfl | old
    · exact fun eq => fresh (eq ▸ List.mem_append_right _ hy)
    · exact C.disjoint x old y hy
  · intro x hx y hy adj
    rcases List.mem_cons.mp hx with rfl | oldX <;> rcases List.mem_cons.mp hy with rfl | oldY
    · exact G.loopless _ adj
    · exact avoidingLeft _ oldY adj
    · exact avoidingLeft _ oldX (G.symmetric adj)
    · exact C.left_stable _ oldX _ oldY adj
  · intro x hx y hy neq d hd
    rcases List.mem_cons.mp hx with rfl | oldX <;> rcases List.mem_cons.mp hy with rfl | oldY
    · exact False.elim (neq rfl)
    · exact left _ oldY d hd
    · exact (left _ oldX d hd).reverse
    · exact (C.left_paths x oldX y oldY neq d hd).mono old
  · exact fun x hx y hy ne d hd => (C.right_paths x hx y hy ne d hd).mono old
  · intro x hx y hy d hd
    rcases List.mem_cons.mp hx with rfl | oldX
    · exact cross y hy d hd
    · exact (C.cross_paths x oldX y hy d hd).mono old

/-- A largest core exists since its two sides are disjoint lists without
repetitions. Maximizing its order suffices for the attachment argument. -/
theorem Graph.exists_largest_alternatingCore {G : Graph n} (h : Nonempty G.AlternatingCore) :
    ∃ C : G.AlternatingCore, ∀ D : G.AlternatingCore, D.order ≤ C.order := by
  obtain ⟨C⟩ := h
  let p (m : Nat) := ∃ D : G.AlternatingCore, D.order = m
  have bound (m) (hm : p m) : m ≤ n := by
    obtain ⟨D,rfl⟩ := hm
    have nd := List.nodup_append.mpr ⟨D.left_nodup,D.right_nodup,D.disjoint⟩
    have h := nd.length_le_of_subset (fun x _ => List.mem_finRange x)
    simpa [Graph.AlternatingCore.order] using h
  obtain ⟨m, ⟨D,rfl⟩, largest⟩ := exists_maximal_nat_of_bound p n ⟨C.order,C,rfl⟩ bound
  exact ⟨D,fun E => largest E.order ⟨E,rfl⟩⟩

/-- Maximal under enlargement of the two specified sides. -/
def Graph.AlternatingCore.IsMaximal {G : Graph n} (C : G.AlternatingCore) : Prop :=
  ∀ D : G.AlternatingCore, C.left ⊆ D.left → C.right ⊆ D.right → D.order ≤ C.order

private theorem Graph.AlternatingCore.maximal_of_largest {G : Graph n} (C : G.AlternatingCore)
    (largest : ∀ D : G.AlternatingCore, D.order ≤ C.order) : C.IsMaximal :=
  fun D _ _ => largest D

private theorem Graph.AlternatingCore.maximal_swap {G : Graph n} (C : G.AlternatingCore)
    (maximal : C.IsMaximal) : C.swap.IsMaximal := by
  intro D hleft hright
  simpa [Graph.AlternatingCore.order,Graph.AlternatingCore.swap,Nat.add_comm] using maximal D.swap hright hleft

private theorem Graph.AlternatingCore.exists_maximal_extension {G : Graph n} (seed : G.AlternatingCore) :
    ∃ C : G.AlternatingCore, seed.left ⊆ C.left ∧ seed.right ⊆ C.right ∧ C.IsMaximal := by
  let p (order : Nat) := ∃ D : G.AlternatingCore,
    seed.left ⊆ D.left ∧ seed.right ⊆ D.right ∧ D.order = order
  have bound (m) (hm : p m) : m ≤ n := by
    obtain ⟨D,_,_,rfl⟩ := hm
    have nd := List.nodup_append.mpr ⟨D.left_nodup,D.right_nodup,D.disjoint⟩
    have h := nd.length_le_of_subset (fun x _ => List.mem_finRange x)
    simpa [Graph.AlternatingCore.order] using h
  obtain ⟨_,⟨C,l,r,rfl⟩,maximal⟩ := exists_maximal_nat_of_bound p n
    ⟨seed.order,seed,(fun _ h => h),(fun _ h => h),rfl⟩ bound
  refine ⟨C,l,r,fun D dl dr => maximal D.order ⟨D,?_,?_,rfl⟩⟩
  · exact fun x hx => dl (l hx)
  · exact fun x hx => dr (r hx)

/-- At a largest core, a multiple attachment on one side misses the
entire neighbourhood of some vertex on the other side. -/
private theorem Graph.AlternatingCore.missing_row_of_maximal_extension {G : Graph n}
    (C : G.AlternatingCore) (maximal : C.IsMaximal)
    (avoid : ¬ G.ContainsC9) {w a b : Fin n}
    (fresh : w ∉ C.left ++ C.right) (ha : a ∈ C.right) (hb : b ∈ C.right)
    (ne : a ≠ b) (wa : G.Adj w a) (wb : G.Adj w b) :
    ∃ v ∈ C.left, ∀ u ∈ C.right, G.Adj w u → ¬ G.Adj v u := by
  classical
  apply Classical.byContradiction
  intro none
  have common (v) (hv : v ∈ C.left) : ∃ u ∈ C.right, G.Adj w u ∧ G.Adj v u := by
    apply Classical.byContradiction
    intro no
    exact none ⟨v,hv,fun u hu wu vu => no ⟨u,hu,wu,vu⟩⟩
  let D := C.extendLeft w fresh avoid ha hb ne wa wb common
  have bigger : D.order = C.order + 1 := by simp [D,Graph.AlternatingCore.extendLeft,Graph.AlternatingCore.order]; omega
  have le := maximal D (fun _ h => List.mem_cons_of_mem _ h) (fun _ h => h)
  omega

theorem Graph.AlternatingCore.missing_row_of_multiple_attachment {G : Graph n}
    (C : G.AlternatingCore) (maximal : ∀ D : G.AlternatingCore, D.order ≤ C.order)
    (avoid : ¬ G.ContainsC9) {w a b : Fin n}
    (fresh : w ∉ C.left ++ C.right) (ha : a ∈ C.right) (hb : b ∈ C.right)
    (ne : a ≠ b) (wa : G.Adj w a) (wb : G.Adj w b) :
    ∃ v ∈ C.left, ∀ u ∈ C.right, G.Adj w u → ¬ G.Adj v u :=
  C.missing_row_of_maximal_extension (C.maximal_of_largest maximal) avoid fresh ha hb ne wa wb

private theorem Graph.cycle_of_exterior_and_interior_paths {G : Graph n}
    {vertices : List (Fin n)} (distinct : vertices.Nodup) {a b u v : Fin n}
    (ha : a ∈ vertices) (hb : b ∈ vertices) (ne : a ≠ b)
    {d k : Nat} (P : G.SimplePath d u v) (outside : ∀ i, P.vertex i ∉ vertices)
    (au : G.Adj a u) (vb : G.Adj v b) (inside : G.PathIn k b a vertices)
    (positive : 0 < k) (sum : d + 2 + k = 9) : G.ContainsC9 := by
  obtain ⟨i,hi⟩ := exists_inList_of_mem ha
  obtain ⟨j,hj⟩ := exists_inList_of_mem hb
  have labels := inList_injective vertices distinct
  have ne' : i ≠ j := fun h => ne (hi.symm.trans (congrArg (inList vertices) h |>.trans hj))
  obtain ⟨E,inner⟩ := G.attach_exterior_path (inList vertices) labels ne' P
    (fun t l eq => outside t (eq ▸ inList_mem vertices l)) (hi.symm ▸ au) (hj.symm ▸ vb)
  let E' : G.SimplePath (d + 2) a b := E.reframe hi hj
  obtain ⟨Q,Qin⟩ := inside
  apply G.containsC9_of_two_paths E' Q (by omega) positive sum
  intro t r tend rend eq
  by_cases hzero : t.val = 0
  · have pos : t = 0 := Fin.ext hzero
    have start : E'.vertex t = a := pos ▸ E'.first
    have last : Q.vertex r = Q.vertex (Fin.last k) := eq.symm.trans (start.trans Q.last.symm)
    have impossible := congrArg Fin.val (Q.injective last)
    change r.val = k at impossible
    omega
  · obtain ⟨l,hl⟩ := exists_inList_of_mem (Qin r)
    simp only [E', Graph.SimplePath.reframe] at eq
    exact inner t (by omega) tend l (eq.trans hl.symm)

private theorem Graph.AlternatingCore.nodup {G : Graph n} (C : G.AlternatingCore) :
    (C.left ++ C.right).Nodup :=
  List.nodup_append.mpr ⟨C.left_nodup,C.right_nodup,C.disjoint⟩

/-- The prescribed same-side paths forbid an exterior edge with two
distinct attachment labels on that side. -/
theorem Graph.AlternatingCore.same_label_of_external_edge {G : Graph n}
    (C : G.AlternatingCore) (avoid : ¬ G.ContainsC9) {u v a b : Fin n}
    (uout : u ∉ C.left ++ C.right) (vout : v ∉ C.left ++ C.right)
    (ha : a ∈ C.left) (hb : b ∈ C.left)
    (ua : G.Adj u a) (vb : G.Adj v b) (uv : G.Adj u v) : a = b := by
  classical
  apply Classical.byContradiction
  intro h
  obtain ⟨P,inside⟩ := C.left_paths a ha b hb h 6 (by simp)
  exact avoid (G.containsC9_of_six_path (u := u) (v := v) P
    (fun i eq => uout (show u ∈ C.left ++ C.right from eq ▸ inside i))
    (fun i eq => vout (show v ∈ C.left ++ C.right from eq ▸ inside i)) ua (G.symmetric vb)
    (G.symmetric uv))

/-- An exterior two-edge path cannot run from a vertex attached to the
left side to a vertex attached to the right side. -/
theorem Graph.AlternatingCore.no_two_edge_crossing {G : Graph n}
    (C : G.AlternatingCore) (avoid : ¬ G.ContainsC9) {u v w a b : Fin n}
    (uout : u ∉ C.left ++ C.right) (vout : v ∉ C.left ++ C.right) (wout : w ∉ C.left ++ C.right)
    (ha : a ∈ C.left) (hb : b ∈ C.right)
    (ua : G.Adj u a) (wb : G.Adj w b) (uv : G.Adj u v) (vw : G.Adj v w) : False := by
  have ne : u ≠ w := fun eq => C.no_mixed_attachment avoid uout ha hb ua (eq ▸ wb)
  have vn : v ≠ w := fun eq => G.loopless w (eq ▸ vw)
  let P := (Graph.SimplePath.one uv).snoc w (fun i => by
    change (if i.val = 0 then u else v) ≠ w
    split <;> assumption) vw
  have outside : ∀ i : Fin 3, P.vertex i ∉ C.left ++ C.right := by
    intro i
    induction i using Fin.lastCases with
    | last => simpa only [P,Graph.SimplePath.snoc,Fin.lastCases_last]
    | cast i =>
      change (Fin.lastCases w ((Graph.SimplePath.one uv).vertex) i.castSucc) ∉ C.left ++ C.right
      rw [Fin.lastCases_castSucc]
      change (if i.val = 0 then u else v) ∉ _
      split <;> assumption
  exact avoid (G.cycle_of_exterior_and_interior_paths C.nodup (List.mem_append_left _ ha)
    (List.mem_append_right _ hb) (C.disjoint a ha b hb) P outside (G.symmetric ua) wb
    (C.cross_paths a ha b hb 5 (by simp)).reverse (by decide) (by decide))

private theorem Graph.AlternatingCore.no_edge_among_left_attachments {G : Graph n}
    (C : G.AlternatingCore) (conn : G.IsTwoConnected) (avoid : ¬ G.ContainsC9)
    (allTouch : ∀ x ∉ C.left ++ C.right,
      (∃ a ∈ C.left, G.Adj x a) ∨ (∃ b ∈ C.right, G.Adj x b))
    {u v a b : Fin n} (uout : u ∉ C.left ++ C.right) (vout : v ∉ C.left ++ C.right)
    (ha : a ∈ C.left) (hb : b ∈ C.left)
    (ua : G.Adj u a) (vb : G.Adj v b) (uv : G.Adj u v) : False := by
  have eq := C.same_label_of_external_edge avoid uout vout ha hb ua vb uv
  subst b
  let component (x : Fin n) : Prop := x ∉ C.left ++ C.right ∧ G.Adj x a ∧
    ∃ y ∉ C.left ++ C.right, G.Adj y a ∧ G.Adj x y
  have start : component u := ⟨uout,ua,v,vout,vb,uv⟩
  have closed {x y} (hx : component x) (ny : y ≠ a) (xy : G.Adj x y) : component y := by
    obtain ⟨xout,xa,z,zout,za,xz⟩ := hx
    have yout : y ∉ C.left ++ C.right := by
      intro mem
      rcases List.mem_append.mp mem with left | right
      · exact ny (C.same_label_of_external_edge avoid xout zout left ha xy za xz)
      · exact C.no_mixed_attachment avoid xout ha right xa xy
    rcases allTouch y yout with ⟨k,hk,yk⟩ | ⟨k,hk,yk⟩
    · have eq := C.same_label_of_external_edge avoid xout yout ha hk xa yk xy
      exact ⟨yout,eq.symm ▸ yk,x,xout,xa,G.symmetric xy⟩
    · exact False.elim (C.no_two_edge_crossing avoid zout xout yout ha hk za yk (G.symmetric xz) xy)
  obtain ⟨target, ht⟩ := List.exists_mem_of_ne_nil C.right (show C.right ≠ [] from by
    intro eq; have h := C.right_size; rw [eq] at h; simp at h)
  have une : u ≠ a := fun h => uout (h ▸ List.mem_append_left _ ha)
  obtain ⟨d,P,noa⟩ := conn.2 a u target une (C.disjoint a ha target ht).symm
  have stays (i : Fin (d + 1)) : component (P.vertex i) := by
    induction i using Fin.induction with
    | zero =>
      have hf : P.vertex (0 : Fin (d + 1)) = u := P.first
      rw [hf]
      exact start
    | succ i prev => exact closed prev (noa i.succ) (P.consecutive i)
  have finish := stays (Fin.last d)
  rw [P.last] at finish
  exact finish.1 (List.mem_append_right _ ht)

/-- In a nonbipartite two-connected graph, a core cannot meet every
exterior vertex through an attachment. -/
theorem Graph.AlternatingCore.exists_unattached {G : Graph n} (C : G.AlternatingCore)
    (conn : G.IsTwoConnected) (avoid : ¬ G.ContainsC9) (nonbipartite : ¬ G.Bipartite) :
    ∃ w ∉ C.left ++ C.right, ∀ x ∈ C.left ++ C.right, ¬ G.Adj w x := by
  classical
  apply Classical.byContradiction
  intro none
  have allTouch : ∀ y ∉ C.left ++ C.right,
      (∃ a ∈ C.left, G.Adj y a) ∨ (∃ b ∈ C.right, G.Adj y b) := by
    intro y hy
    apply Classical.byContradiction
    intro h
    exact none ⟨y,hy,fun x hx xy => (List.mem_append.mp hx).elim
      (fun ht => h (Or.inl ⟨x,ht,xy⟩)) (fun ht => h (Or.inr ⟨x,ht,xy⟩))⟩
  let left (u : Fin n) := u ∈ C.left ∨ u ∉ C.left ++ C.right ∧ ∃ x ∈ C.right, G.Adj u x
  let right (u : Fin n) := u ∈ C.right ∨ u ∉ C.left ++ C.right ∧ ∃ x ∈ C.left, G.Adj u x
  have cover (u : Fin n) : left u ∨ right u := by
    by_cases h : u ∈ C.left ++ C.right
    · exact (List.mem_append.mp h).elim (fun h => Or.inl (Or.inl h)) (fun h => Or.inr (Or.inl h))
    · exact (allTouch u h).elim (fun h₁ => Or.inr (Or.inr ⟨h,h₁⟩))
        (fun h₁ => Or.inl (Or.inr ⟨h,h₁⟩))
  have leftStable {x y} (hx : left x) (hy : left y) (xy : G.Adj x y) : False := by
    rcases hx with hx | ⟨xo,a,ha,xa⟩ <;> rcases hy with hy | ⟨yo,b,hb,yb⟩
    · exact C.left_stable x hx y hy xy
    · exact C.no_mixed_attachment avoid yo hx hb (G.symmetric xy) yb
    · exact C.no_mixed_attachment avoid xo hy ha xy xa
    · have ox : x ∉ C.swap.left ++ C.swap.right := fun h =>
        xo ((List.mem_append.mp h).elim (List.mem_append_right _) (List.mem_append_left _))
      have oy : y ∉ C.swap.left ++ C.swap.right := fun h =>
        yo ((List.mem_append.mp h).elim (List.mem_append_right _) (List.mem_append_left _))
      have ext : ∀ w ∉ C.swap.left ++ C.swap.right,
          (∃ a ∈ C.swap.left, G.Adj w a) ∨ (∃ b ∈ C.swap.right, G.Adj w b) :=
        fun w hw => (allTouch w (fun hl =>
          hw ((List.mem_append.mp hl).elim (List.mem_append_right _) (List.mem_append_left _)))).symm
      exact C.swap.no_edge_among_left_attachments conn avoid ext ox oy ha hb xa yb xy
  have rightStable {x y} (hx : right x) (hy : right y) (xy : G.Adj x y) : False := by
    rcases hx with hx | ⟨xo,a,ha,xa⟩ <;> rcases hy with hy | ⟨yo,b,hb,yb⟩
    · exact C.right_stable x hx y hy xy
    · exact C.no_mixed_attachment avoid yo hb hx yb (G.symmetric xy)
    · exact C.no_mixed_attachment avoid xo ha hy xa xy
    · exact C.no_edge_among_left_attachments conn avoid allTouch xo yo ha hb xa yb xy
  apply nonbipartite
  refine ⟨fun x => decide (left x), fun u v e eq => ?_⟩
  have heq := Bool.eq_iff_iff.mp eq
  have equiv : left u ↔ left v :=
    ⟨fun h => of_decide_eq_true (heq.mp (decide_eq_true h)),
      fun h => of_decide_eq_true (heq.mpr (decide_eq_true h))⟩
  by_cases h : left u
  · exact leftStable h (equiv.mp h) e
  · exact rightStable ((cover u).resolve_left h) ((cover v).resolve_left (fun x => h (equiv.mpr x))) e

/-- The unattached vertex strengthens the available capacity on both
sides of the core from twelve vertices to eleven. -/
theorem Graph.AlternatingCore.sides_le_eleven {G : Graph n} (C : G.AlternatingCore)
    (conn : G.IsTwoConnected) (avoid : ¬ G.ContainsC9) (nonbipartite : ¬ G.Bipartite)
    (indep : ¬ G.HasIndependentSet 13) :
    C.left.length ≤ 11 ∧ C.right.length ≤ 11 := by
  obtain ⟨w,wo,noc⟩ := C.exists_unattached conn avoid nonbipartite
  have bound (side : List (Fin n)) (nd : side.Nodup)
      (sub : side ⊆ C.left ++ C.right) (stable : ∀ x ∈ side, ∀ y ∈ side, ¬ G.Adj x y) :
      side.length ≤ 11 := by
    apply Classical.byContradiction
    intro big
    refine indep (G.hasIndependentSet_of_list (w :: side)
      (List.nodup_cons.mpr ⟨fun h => wo (sub h),nd⟩) (by simp; omega) ?_)
    intro x hx y hy edge
    rcases List.mem_cons.mp hx with hx | hx <;> rcases List.mem_cons.mp hy with hy | hy
    · rw [hx,hy] at edge
      exact G.loopless w edge
    · rw [hx] at edge
      exact noc y (sub hy) edge
    · rw [hy] at edge
      exact noc x (sub hx) (G.symmetric edge)
    · exact stable x hx y hy edge
  exact ⟨bound C.left C.left_nodup (fun _ => List.mem_append_left _) C.left_stable,
    bound C.right C.right_nodup (fun _ => List.mem_append_right _) C.right_stable⟩

#print axioms Graph.AlternatingCore.no_two_edge_crossing
#print axioms Graph.AlternatingCore.exists_unattached
#print axioms Graph.AlternatingCore.sides_le_eleven

#print axioms Graph.hasAlternatingCore_of_inducedK44
#print axioms Graph.AlternatingCore.missing_row_of_multiple_attachment


private def sixCliqueEarEdge (i j : Fin 8) : Bool :=
  decide (i ≠ j ∧ i.val < 6 ∧ j.val < 6) ||
    (min i.val j.val == 4 && max i.val j.val == 6) ||
    (min i.val j.val == 5 && max i.val j.val == 7) ||
    (min i.val j.val == 6 && max i.val j.val == 7)

/-- An embedded six-clique and one three-edge ear, with the ear attached
to clique labels four and five. The ambient graph may have extra edges. -/
structure Graph.SixCliqueEar (G : Graph n) where
  label : Fin 8 → Fin n
  injective : Function.Injective label
  edges : ∀ i j, sixCliqueEarEdge i j = true → G.Adj (label i) (label j)

theorem Graph.hasSixCliqueEar {G : Graph n}
    (K : Fin 6 → Fin n) (inj : Function.Injective K) (clique : ∀ i j, i ≠ j → G.Adj (K i) (K j))
    {a b : Fin 6} (ab : a ≠ b) {u v : Fin n}
    (uo : ∀ i, K i ≠ u) (vo : ∀ i, K i ≠ v)
    (au : G.Adj (K a) u) (uv : G.Adj u v) (vb : G.Adj v (K b)) :
    Nonempty G.SixCliqueEar := by
  obtain ⟨middle, midinj, avoids⟩ := choose_indices (s := 4) ([a,b] : List (Fin 6)) (by simp)
  have freshA (i : Fin 4) : middle i ≠ a := by
    intro h
    exact avoids i (by simp [h])
  let A : Fin 5 → Fin 6 := Fin.lastCases a middle
  have ainj : Function.Injective A := injective_lastCases a midinj freshA
  have freshB (i : Fin 5) : A i ≠ b := by
    induction i using Fin.lastCases with
    | last => rw [show A (Fin.last 4) = a from Fin.lastCases_last ..]; exact ab
    | cast i =>
      rw [show A i.castSucc = middle i from Fin.lastCases_castSucc ..]
      intro h
      exact avoids i (by simp [h])
  let R : Fin 6 → Fin 6 := Fin.lastCases b A
  have rinj : Function.Injective R := injective_lastCases b ainj freshB
  have ra : R 4 = a := by
    have eq : (4 : Fin 6) = (Fin.last 4).castSucc := by decide
    calc
      R 4 = R (Fin.last 4).castSucc := congrArg R eq
      _ = A (Fin.last 4) := Fin.lastCases_castSucc ..
      _ = a := Fin.lastCases_last ..
  have rb : R 5 = b := Fin.lastCases_last ..
  let reordered := K ∘ R
  let S : Fin 7 → Fin n := Fin.lastCases u reordered
  let labels : Fin 8 → Fin n := Fin.lastCases v S
  have uvne : u ≠ v := fun e => G.loopless v (e ▸ uv)
  have sinj : Function.Injective S := injective_lastCases u (inj.comp rinj) (fun i => uo (R i))
  have vinj : Function.Injective labels := injective_lastCases v sinj (by
    intro i
    induction i using Fin.lastCases with
    | last => exact uvne
    | cast i => simpa only [S,reordered,Fin.lastCases_castSucc,Function.comp_apply] using vo (R i))
  have old (i : Fin 6) : labels i.castSucc.castSucc = K (R i) := by
    simp [labels,S,reordered]
  have h4 : labels 4 = K a := by
    have h : (4 : Fin 8) = (4 : Fin 6).castSucc.castSucc := by decide
    rw [h,old,ra]
  have h5 : labels 5 = K b := by
    have h : (5 : Fin 8) = (5 : Fin 6).castSucc.castSucc := by decide
    rw [h,old,rb]
  have h6 : labels 6 = u := by
    have h : (6 : Fin 8) = (Fin.last 6).castSucc := by decide
    calc
      labels 6 = labels (Fin.last 6).castSucc := congrArg labels h
      _ = S (Fin.last 6) := Fin.lastCases_castSucc ..
      _ = u := Fin.lastCases_last ..
  have h7 : labels 7 = v := Fin.lastCases_last ..
  refine ⟨⟨labels,vinj,?_⟩⟩
  intro i j edge
  have table : ∀ i j : Fin 8, sixCliqueEarEdge i j = true →
      (i ≠ j ∧ i.val < 6 ∧ j.val < 6) ∨
      (i = 4 ∧ j = 6) ∨ (i = 6 ∧ j = 4) ∨
      (i = 5 ∧ j = 7) ∨ (i = 7 ∧ j = 5) ∨
      (i = 6 ∧ j = 7) ∨ (i = 7 ∧ j = 6) := by decide +kernel
  rcases table i j edge with ⟨ne,il,jl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · let i' : Fin 6 := ⟨i.val,il⟩
    let j' : Fin 6 := ⟨j.val,jl⟩
    have eqi : i'.castSucc.castSucc = i := Fin.ext rfl
    have eqj : j'.castSucc.castSucc = j := Fin.ext rfl
    rw [← eqi,← eqj,old,old]
    exact clique _ _ (fun eq => ne (eqi.symm.trans (congrArg (fun z => z.castSucc.castSucc) (rinj eq) |>.trans eqj)))
  · simpa only [h4,h6] using au
  · simpa only [h4,h6] using G.symmetric au
  · simpa only [h5,h7] using G.symmetric vb
  · simpa only [h5,h7] using vb
  · simpa only [h6,h7] using uv
  · simpa only [h6,h7] using G.symmetric uv

private def earPathChecked (i j : Fin 8) (d : Nat) : Bool :=
  checksPath sixCliqueEarEdge i j d (finitePath sixCliqueEarEdge i j d)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem ear_short_path_checks : ∀ (i j : Fin 8) (d : Fin 3), i ≠ j →
    earPathChecked i j (3 + d.val) = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem ear_six_path_checks : ∀ i j : Fin 8, i ≠ j →
    ¬ (i = 4 ∧ j = 5) → ¬ (i = 5 ∧ j = 4) →
    earPathChecked i j 6 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem ear_seven_path_checks : ∀ i j k : Fin 8, i ≠ j → i ≠ k → j ≠ k →
    earPathChecked i j 7 = true ∨ earPathChecked i k 7 = true ∨ earPathChecked j k 7 = true := by
  decide +kernel

private theorem Graph.SixCliqueEar.path_of_check {G : Graph n} (E : G.SixCliqueEar)
    {i j : Fin 8} {d : Nat} (check : earPathChecked i j d = true) :
    G.PathIn d (E.label i) (E.label j) ((List.finRange 8).map E.label) := by
  obtain ⟨P,hP⟩ := lift_checked_path E.label E.injective sixCliqueEarEdge E.edges _ _ _ _ check
  exact ⟨P,fun t => by
    obtain ⟨a,eq⟩ := hP t
    exact List.mem_map.mpr ⟨a,List.mem_finRange a,eq.symm⟩⟩

/-- Paths of lengths three, four and five used by the single-ear branch
of the clique exclusion. Only the prescribed ear edges are needed. -/
theorem Graph.SixCliqueEar.short_paths {G : Graph n} (E : G.SixCliqueEar)
    {i j : Fin 8} (ne : i ≠ j) {d : Nat} (lo : 3 ≤ d) (hi : d ≤ 5) :
    G.PathIn d (E.label i) (E.label j) ((List.finRange 8).map E.label) := by
  apply E.path_of_check
  let offset : Fin 3 := ⟨d - 3,by omega⟩
  have test := ear_short_path_checks i j offset ne
  have equality : 3 + offset.val = d := by change 3 + (d - 3) = d; omega
  rwa [equality] at test

/-- Adjacent exterior vertices may realize distinct attachments only
at the two clique endpoints of the designated ear. -/
theorem Graph.SixCliqueEar.external_edge_labels {G : Graph n} (E : G.SixCliqueEar)
    (avoid : ¬ G.ContainsC9) {u v : Fin n} (uo : ∀ i, E.label i ≠ u)
    (vo : ∀ i, E.label i ≠ v) {i j : Fin 8}
    (ne : i ≠ j) (ui : G.Adj u (E.label i)) (vj : G.Adj v (E.label j))
    (uv : G.Adj u v) : (i = 4 ∧ j = 5) ∨ (i = 5 ∧ j = 4) := by
  classical
  apply Classical.byContradiction
  intro no
  obtain ⟨P,inside⟩ := E.path_of_check (ear_six_path_checks i j ne
    (fun e => no (Or.inl e)) (fun e => no (Or.inr e)))
  have inside_label (t) : ∃ k, P.vertex t = E.label k := by
    obtain ⟨k,_,eq⟩ := List.mem_map.mp (inside t)
    exact ⟨k,eq.symm⟩
  exact avoid (G.containsC9_of_six_path P
    (fun t eq => by obtain ⟨k,e⟩ := inside_label t; exact uo k (e.symm.trans eq))
    (fun t eq => by obtain ⟨k,e⟩ := inside_label t; exact vo k (e.symm.trans eq))
    ui (G.symmetric vj) (G.symmetric uv))

/-- Any three distinct labels in the single-ear nucleus include a pair
joined by a seven-edge path. This caps every exterior profile at two. -/
theorem Graph.SixCliqueEar.no_three_attachments {G : Graph n} (E : G.SixCliqueEar)
    (avoid : ¬ G.ContainsC9) {u : Fin n} (fresh : ∀ i, E.label i ≠ u)
    {i j k : Fin 8} (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k)
    (ui : G.Adj u (E.label i)) (uj : G.Adj u (E.label j)) (uk : G.Adj u (E.label k)) : False := by
  have close {a b} (check : earPathChecked a b 7 = true) (ua : G.Adj u (E.label a))
      (ub : G.Adj u (E.label b)) : False := by
    obtain ⟨P,hP⟩ := E.path_of_check check
    apply avoid (G.containsC9_of_seven_path P u ?_ ua (G.symmetric ub))
    intro t eq
    obtain ⟨s,_,e⟩ := List.mem_map.mp (hP t)
    exact fresh s (e.trans eq)
  rcases ear_seven_path_checks i j k ij ik jk with h | h | h
  · exact close h ui uj
  · exact close h ui uk
  · exact close h uj uk

#print axioms Graph.hasSixCliqueEar
#print axioms Graph.SixCliqueEar.short_paths
#print axioms Graph.SixCliqueEar.external_edge_labels
#print axioms Graph.SixCliqueEar.no_three_attachments


/-- The missing row bounds a multiple attachment by that row's number
of missing neighbours. -/
private theorem Graph.AlternatingCore.attachment_degree_bound_of_extension {G : Graph n}
    (C : G.AlternatingCore) (maximal : C.IsMaximal)
    (avoid : ¬ G.ContainsC9) {w a b : Fin n}
    (fresh : w ∉ C.left ++ C.right) (ha : a ∈ C.right) (hb : b ∈ C.right)
    (ne : a ≠ b) (wa : G.Adj w a) (wb : G.Adj w b) :
    ∃ v ∈ C.left, G.degreeIn C.right w + G.degreeIn C.right v ≤ C.right.length := by
  classical
  obtain ⟨v,hv,missing⟩ := C.missing_row_of_maximal_extension maximal avoid fresh ha hb ne wa wb
  refine ⟨v,hv,?_⟩
  have cap (row : List (Fin n)) (sub : row ⊆ C.right) :
      G.degreeIn row w + G.degreeIn row v ≤ row.length := by
    induction row with
    | nil => simp [Graph.degreeIn]
    | cons x xs ih =>
      have h := ih (fun _ hx => sub (List.mem_cons_of_mem _ hx))
      by_cases wx : G.Adj w x
      · have vx := missing x (sub (by simp)) wx
        simp [Graph.degreeIn,wx,vx] at h ⊢
        omega
      · have tail := G.degreeIn xs w + G.degreeIn xs v
        by_cases vx : G.Adj v x <;> simp [Graph.degreeIn,wx,vx] at h ⊢ <;> omega
  exact cap _ (fun _ h => h)

theorem Graph.AlternatingCore.attachment_degree_bound {G : Graph n}
    (C : G.AlternatingCore) (maximal : ∀ D : G.AlternatingCore, D.order ≤ C.order)
    (avoid : ¬ G.ContainsC9) {w a b : Fin n}
    (fresh : w ∉ C.left ++ C.right) (ha : a ∈ C.right) (hb : b ∈ C.right)
    (ne : a ≠ b) (wa : G.Adj w a) (wb : G.Adj w b) :
    ∃ v ∈ C.left, G.degreeIn C.right w + G.degreeIn C.right v ≤ C.right.length :=
  C.attachment_degree_bound_of_extension (C.maximal_of_largest maximal) avoid fresh ha hb ne wa wb

/-- An exterior path of length two, three or four cannot connect
distinct attachment labels of the one-ear nucleus. -/
theorem Graph.SixCliqueEar.no_external_short_path {G : Graph n} (E : G.SixCliqueEar)
    (avoid : ¬ G.ContainsC9) {u v : Fin n} {d : Nat} {i j : Fin 8}
    (ne : i ≠ j) (P : G.SimplePath d u v) (lo : 2 ≤ d) (hi : d ≤ 4)
    (outside : ∀ t a, P.vertex t ≠ E.label a)
    (ui : G.Adj u (E.label i)) (vj : G.Adj v (E.label j)) : False := by
  let vertices := (List.finRange 8).map E.label
  have nd : vertices.Nodup := (List.nodup_finRange _).map _ (fun _ _ h eq => h (E.injective eq))
  have fresh (t) : P.vertex t ∉ vertices := by
    intro h
    obtain ⟨a,_,eq⟩ := List.mem_map.mp h
    exact outside t a eq.symm
  have inside := E.short_paths ne.symm (d := 7 - d) (by omega) (by omega)
  exact avoid (G.cycle_of_exterior_and_interior_paths nd
    (List.mem_map.mpr ⟨i,List.mem_finRange i,rfl⟩) (List.mem_map.mpr ⟨j,List.mem_finRange j,rfl⟩)
    (fun eq => ne (E.injective eq)) P fresh (G.symmetric ui) vj inside (by omega) (by omega))

/-- If an exterior edge gives a second ear, every contact from either
interior vertex to the original nucleus is at one of the two clique ends. -/
theorem Graph.SixCliqueEar.second_ear_attachments {G : Graph n} (E : G.SixCliqueEar)
    (avoid : ¬ G.ContainsC9) {u v : Fin n} (uo : ∀ i, E.label i ≠ u) (vo : ∀ i, E.label i ≠ v)
    (ua : G.Adj u (E.label 4)) (vb : G.Adj v (E.label 5)) (uv : G.Adj u v) :
    (∀ i, G.Adj u (E.label i) → i = 4 ∨ i = 5) ∧
    (∀ i, G.Adj v (E.label i) → i = 4 ∨ i = 5) := by
  constructor
  · intro i ui
    by_cases eq : i = 5
    · exact Or.inr eq
    · rcases E.external_edge_labels avoid uo vo eq ui vb uv with h | h
      · exact Or.inl h.1
      · exact Or.inr h.1
  · intro j vj
    by_cases eq : j = 4
    · exact Or.inl eq
    · rcases E.external_edge_labels avoid uo vo (Ne.symm eq) ua vj uv with h | h
      · exact Or.inr h.2
      · exact Or.inl h.2

#print axioms Graph.AlternatingCore.attachment_degree_bound
#print axioms Graph.SixCliqueEar.no_external_short_path
#print axioms Graph.SixCliqueEar.second_ear_attachments


private theorem Graph.degreeIn_le_length {G : Graph n} (xs : List (Fin n)) (u : Fin n) :
    G.degreeIn xs u ≤ xs.length := List.countP_le_length

private theorem Graph.exists_neighbour_of_pos_degree {G : Graph n} {xs : List (Fin n)} {u : Fin n}
    (h : 0 < G.degreeIn xs u) : ∃ v ∈ xs, G.Adj u v := by
  classical
  apply Classical.byContradiction
  intro none
  have zero : G.degreeIn xs u = 0 := List.countP_eq_zero.mpr fun v hv adj =>
    none ⟨v,hv,of_decide_eq_true adj⟩
  omega

private theorem Graph.exists_other_neighbour {G : Graph n} {xs : List (Fin n)} {u v : Fin n}
    (nd : xs.Nodup) (h : 2 ≤ G.degreeIn xs u) :
    ∃ w ∈ xs, w ≠ v ∧ G.Adj u w := by
  classical
  let ns := xs.filter fun w => decide (G.Adj u w)
  have len : 2 ≤ ns.length := by simpa [ns,Graph.degreeIn,List.countP_eq_length_filter] using h
  have sub : ¬ ns ⊆ [v] := by
    intro hs
    have ndN : ns.Nodup := nd.filter _
    have cap := ndN.length_le_of_subset hs
    change ns.length ≤ [v].length at cap
    simp at cap
    omega
  apply Classical.byContradiction
  intro none
  apply sub
  intro w hw
  obtain ⟨mem,adj⟩ := List.mem_filter.mp hw
  apply List.mem_singleton.mpr
  apply Classical.byContradiction
  intro ne
  exact none ⟨w,mem,ne,of_decide_eq_true adj⟩

private theorem Graph.two_le_degreeIn_of_two_neighbours {G : Graph n} {xs : List (Fin n)}
    {u a b : Fin n} (ha : a ∈ xs) (hb : b ∈ xs) (ne : a ≠ b) (ua : G.Adj u a) (ub : G.Adj u b) :
    2 ≤ G.degreeIn xs u := by
  classical
  let ns := xs.filter fun w => decide (G.Adj u w)
  have nd : ([a,b] : List (Fin n)).Nodup := by simp [ne]
  have sub : [a,b] ⊆ ns := by
    intro v hv
    rcases (show v = a ∨ v = b by simpa using hv) with rfl | rfl
    · exact List.mem_filter.mpr ⟨ha,decide_eq_true ua⟩
    · exact List.mem_filter.mpr ⟨hb,decide_eq_true ub⟩
  simpa [ns,Graph.degreeIn,List.countP_eq_length_filter] using nd.length_le_of_subset sub

private theorem Graph.AlternatingCore.degree_at_least_two {G : Graph n} (C : G.AlternatingCore)
    {x : Fin n} (hx : x ∈ C.left) : 2 ≤ G.degreeIn C.right x := by
  obtain ⟨v,hv⟩ := List.exists_mem_of_ne_nil C.right (by
    intro eq
    have h := C.right_size
    rw [eq] at h
    simp at h)
  have firstStep {v : Fin n} (hv : v ∈ C.right) :
      ∃ a ∈ C.right, a ≠ v ∧ G.Adj x a := by
    obtain ⟨P,inside⟩ := C.cross_paths x hx v hv 3 (by simp)
    have first : P.vertex (0 : Fin 4) = x := P.first
    have last : P.vertex (3 : Fin 4) = v := P.last
    have edge := P.consecutive (0 : Fin 3)
    change G.Adj (P.vertex 0) (P.vertex 1) at edge
    rw [first] at edge
    refine ⟨P.vertex 1,?_,?_,edge⟩
    · exact (List.mem_append.mp (inside 1)).resolve_left (fun h => C.left_stable x hx _ h edge)
    · intro eq
      have he : (1 : Fin 4) = 3 := P.injective (eq.trans last.symm)
      contradiction
  obtain ⟨a,ha,_,xa⟩ := firstStep hv
  obtain ⟨b,hb,ne,xb⟩ := firstStep ha
  exact G.two_le_degreeIn_of_two_neighbours ha hb ne.symm xa xb

private theorem sum_map_bound {α : Type} (xs : List α) (w : α → Nat) (cap : Nat)
    (h : ∀ x ∈ xs, w x ≤ cap) : (xs.map w).sum ≤ xs.length * cap := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    have a := h x (by simp)
    have rest := ih (fun y hy => h y (List.mem_cons_of_mem _ hy))
    simp only [List.map_cons,List.sum_cons,List.length_cons,Nat.add_mul,Nat.one_mul]
    omega

private theorem Graph.AlternatingCore.attached_side_budget {G : Graph n}
    (C : G.AlternatingCore) (maximal : C.IsMaximal)
    (avoid : ¬ G.ContainsC9) (indep : ¬ G.HasIndependentSet 13)
    (R : List (Fin n)) (ndR : R.Nodup) (outside : ∀ x ∈ R, x ∉ C.left ++ C.right) :
    ∃ t, t + 2 ≤ C.right.length ∧
      G.edgeCountIn (C.left ++ C.right) + t ≤ C.left.length * C.right.length ∧
      (∀ w ∈ R, 2 ≤ G.degreeIn C.right w → G.degreeIn C.right w ≤ t) ∧
      ((R.filter fun w => decide (2 ≤ G.degreeIn C.right w)).length + C.left.length ≤ 12) ∧
      (∃ v ∈ C.left, G.degreeIn C.right v + t = C.right.length) := by
  classical
  let deficit (v : Fin n) := C.right.length - G.degreeIn C.right v
  let p (t : Nat) := ∃ v ∈ C.left, deficit v = t
  obtain ⟨v,hv⟩ := List.exists_mem_of_ne_nil C.left (by
    intro eq; have h := C.left_size; rw [eq] at h; simp at h)
  obtain ⟨t,⟨u,hu,tu⟩,max⟩ := exists_maximal_nat_of_bound p C.right.length
    ⟨deficit v,v,hv,rfl⟩ (by rintro k ⟨u,hu,rfl⟩; exact Nat.sub_le _ _)
  have tcap : t + 2 ≤ C.right.length := by
    have deg := C.degree_at_least_two hu
    have degLe := G.degreeIn_le_length C.right u
    change C.right.length - G.degreeIn C.right u = t at tu
    omega
  have rows : G.edgeCountIn (C.left ++ C.right) + t ≤ C.left.length * C.right.length := by
    rw [G.edgeCountIn_eq_cross_sum C.left C.right C.left_stable C.right_stable]
    rw [(List.perm_cons_erase hu |>.map (G.degreeIn C.right)).sum_nat,List.map_cons,List.sum_cons]
    have r := sum_map_bound (C.left.erase u) (G.degreeIn C.right) C.right.length
      (fun w _ => G.degreeIn_le_length C.right w)
    have len := List.length_erase_of_mem hu
    have eq : C.left.length = (C.left.erase u).length + 1 := by
      have := List.length_pos_of_mem hu
      omega
    rw [eq,Nat.add_mul,Nat.one_mul]
    have hdeg := G.degreeIn_le_length C.right u
    change C.right.length - G.degreeIn C.right u = t at tu
    omega
  have degrees (w) (hw : w ∈ R) (big : 2 ≤ G.degreeIn C.right w) : G.degreeIn C.right w ≤ t := by
    obtain ⟨a,ha,wa⟩ := G.exists_neighbour_of_pos_degree (by omega : 0 < G.degreeIn C.right w)
    obtain ⟨b,hb,ne,wb⟩ := G.exists_other_neighbour (v := a) C.right_nodup big
    obtain ⟨v,hv,cap⟩ := C.attachment_degree_bound_of_extension maximal avoid (outside w hw) ha hb ne.symm wa wb
    have upper := max (deficit v) ⟨v,hv,rfl⟩
    change C.right.length - G.degreeIn C.right v ≤ t at upper
    omega
  let many := R.filter fun w => decide (2 ≤ G.degreeIn C.right w)
  have hMany {w : Fin n} (mem : w ∈ many) : w ∈ R ∧ 2 ≤ G.degreeIn C.right w := by
    simpa [many] using mem
  have avoidsLeft {x u : Fin n} (xm : x ∈ many) (hu : u ∈ C.left) (xu : G.Adj x u) : False := by
    obtain ⟨xr,degree⟩ := hMany xm
    obtain ⟨v,hv,xv⟩ := G.exists_neighbour_of_pos_degree (by omega : 0 < G.degreeIn C.right x)
    exact C.no_mixed_attachment avoid (outside x xr) hu hv xu xv
  have attains : G.degreeIn C.right u + t = C.right.length := by
    have d := G.degreeIn_le_length C.right u
    change C.right.length - G.degreeIn C.right u = t at tu
    omega
  refine ⟨t,tcap,rows,degrees,?_,u,hu,attains⟩
  apply Classical.byContradiction
  intro h
  have len : 13 ≤ (many ++ C.left).length := by simp [many] at h ⊢; omega
  have nd := List.nodup_append.mpr ⟨ndR.filter _, C.left_nodup, fun x hx y hy eq =>
    outside x (hMany hx).1 (eq ▸ List.mem_append_left _ hy)⟩
  apply indep (G.hasIndependentSet_of_list (many ++ C.left) nd len ?_)
  intro x hx y hy xy
  rcases List.mem_append.mp hx with hm | hl <;> rcases List.mem_append.mp hy with gm | gl
  · obtain ⟨xr,xd⟩ := hMany hm
    obtain ⟨yr,yd⟩ := hMany gm
    obtain ⟨a,ha,xa⟩ := G.exists_neighbour_of_pos_degree (by omega : 0 < G.degreeIn C.right x)
    obtain ⟨b,hb,ne,yb⟩ := G.exists_other_neighbour (v := a) C.right_nodup yd
    have ox : x ∉ C.swap.left ++ C.swap.right := fun h =>
      outside x xr ((List.mem_append.mp h).elim (List.mem_append_right _) (List.mem_append_left _))
    have oy : y ∉ C.swap.left ++ C.swap.right := fun h =>
      outside y yr ((List.mem_append.mp h).elim (List.mem_append_right _) (List.mem_append_left _))
    exact ne (C.swap.same_label_of_external_edge avoid ox oy ha hb xa yb xy).symm
  · exact avoidsLeft hm gl xy
  · exact avoidsLeft gm hl (G.symmetric xy)
  · exact C.left_stable x hl y gl xy


private theorem sum_map_two_classes {α : Type} (xs : List α) (value : α → Nat)
    (left right : α → Bool) (s t : Nat)
    (point : ∀ x ∈ xs, value x ≤ 1 + (if left x then s else 0) + (if right x then t else 0)) :
    (xs.map value).sum ≤ xs.length + s * xs.countP left + t * xs.countP right := by
  induction xs with
  | nil => simp
  | cons u rest ih =>
    have up := point u (by simp)
    have tail := ih (fun x hx => point x (List.mem_cons_of_mem _ hx))
    cases hleft : left u <;> cases hright : right u <;>
      simp only [hleft,hright,List.map_cons,List.sum_cons,List.length_cons,List.countP_cons,
        Bool.false_eq_true,ite_false,ite_true,Nat.add_zero,Nat.mul_add,Nat.mul_one] at up ⊢ <;> omega

private theorem Graph.AlternatingCore.exterior_cut_budget {G : Graph n}
    (C : G.AlternatingCore) (avoid : ¬ G.ContainsC9) (R : List (Fin n)) {w : Fin n}
    (hw : w ∈ R) (out : ∀ x ∈ R, x ∉ C.left ++ C.right)
    (untouched : ∀ x ∈ C.left ++ C.right, ¬ G.Adj w x) (s t : Nat)
    (leftCap : ∀ x ∈ R, 2 ≤ G.degreeIn C.left x → G.degreeIn C.left x ≤ s)
    (rightCap : ∀ x ∈ R, 2 ≤ G.degreeIn C.right x → G.degreeIn C.right x ≤ t)
    (leftStable : ((R.filter fun x => decide (2 ≤ G.degreeIn C.left x)).length) + C.right.length ≤ 12)
    (rightStable : ((R.filter fun x => decide (2 ≤ G.degreeIn C.right x)).length) + C.left.length ≤ 12) :
    (R.map (G.degreeIn (C.left ++ C.right))).sum ≤
      R.length - 1 + (s - 1) * (12 - C.right.length) + (t - 1) * (12 - C.left.length) := by
  classical
  let left (x : Fin n) := decide (2 ≤ G.degreeIn C.left x)
  let right (x : Fin n) := decide (2 ≤ G.degreeIn C.right x)
  have point (x) (hx : x ∈ R.erase w) :
      G.degreeIn (C.left ++ C.right) x ≤
        1 + (if left x then s - 1 else 0) + (if right x then t - 1 else 0) := by
    have xr := List.mem_of_mem_erase hx
    rw [G.degreeIn_append]
    by_cases L : 0 < G.degreeIn C.left x
    · have zero : G.degreeIn C.right x = 0 := by
        have ⟨a,ha,xa⟩ := G.exists_neighbour_of_pos_degree L
        apply List.countP_eq_zero.mpr
        intro b hb adj
        exact C.no_mixed_attachment avoid (out x xr) ha hb xa (of_decide_eq_true adj)
      by_cases big : 2 ≤ G.degreeIn C.left x
      · have cap := leftCap x xr big
        simp [left,right,big,zero]
        omega
      · simp [left,right,big,zero]
        omega
    · have zero : G.degreeIn C.left x = 0 := by omega
      by_cases big : 2 ≤ G.degreeIn C.right x
      · have cap := rightCap x xr big
        simp [left,right,big,zero]
        omega
      · simp [left,right,big,zero]
        omega
  have cut := sum_map_two_classes (R.erase w) (G.degreeIn (C.left ++ C.right)) left right (s - 1) (t - 1) point
  have leftMono := (List.erase_sublist (a := w) (l := R)).countP_le (p := left)
  have rightMono := (List.erase_sublist (a := w) (l := R)).countP_le (p := right)
  have ls : R.countP left + C.right.length ≤ 12 := by
    simpa only [← List.countP_eq_length_filter] using leftStable
  have rs : R.countP right + C.left.length ≤ 12 := by
    simpa only [← List.countP_eq_length_filter] using rightStable
  have hleft := Nat.mul_le_mul_left (s - 1) (show (R.erase w).countP left ≤ 12 - C.right.length by omega)
  have hright := Nat.mul_le_mul_left (t - 1) (show (R.erase w).countP right ≤ 12 - C.left.length by omega)
  have wzero : G.degreeIn (C.left ++ C.right) w = 0 := List.countP_eq_zero.mpr
    fun x hx e => untouched x hx (of_decide_eq_true e)
  rw [(List.perm_cons_erase hw |>.map (G.degreeIn (C.left ++ C.right))).sum_nat,
    List.map_cons,List.sum_cons,wzero,Nat.zero_add]
  rw [List.length_erase_of_mem hw] at cut
  omega

/-- Orders of a largest alternating core that survive the first
edge count, before splitting the exterior into finer classes. -/
def denseCoreOrderAllowed (n order : Nat) : Prop :=
  (n = 30 ∧ (order = 8 ∨ order = 9 ∨ order = 15)) ∨
  (n = 31 ∧ order ≤ 16) ∨ (n = 32 ∧ order ≤ 17) ∨ (n = 33 ∧ order ≤ 19)

private instance (n order : Nat) : Decidable (denseCoreOrderAllowed n order) := by
  unfold denseCoreOrderAllowed
  infer_instance

set_option maxRecDepth 8192 in
set_option maxHeartbeats 50000000 in
private theorem core_order_table : ∀ (order : Fin 9) (a c : Fin 12) (s t : Fin 10),
    4 ≤ a.val → 4 ≤ c.val → s.val + 2 ≤ a.val → t.val + 2 ≤ c.val →
    ¬ denseCoreOrderAllowed (order.val + 25) (a.val + c.val) →
    let b := order.val + 25
    let r := b - a.val - c.val
    a.val * c.val + cycleFreeEdgeBound r + (r - 1) +
      (s.val - 1) * (12 - c.val) + (t.val - 1) * (12 - a.val) <
    requiredBlockEdges b + max s.val t.val := by
  decide +kernel

private theorem Graph.edgeCount_induced_by_list (G : Graph n) (R : List (Fin n)) (ndR : R.Nodup) :
    (G.induced (inList R)).edgeCount = G.edgeCountIn R := by
  let f := inList R
  have inj := inList_injective R ndR
  have relabel : ((List.finRange R.length).map f).Perm R := by
    apply (List.perm_ext_iff_of_nodup ((List.nodup_finRange _).map _ (fun _ _ ne eq => ne (inj eq))) ndR).mpr
    intro v
    constructor
    · rintro mem
      obtain ⟨i,_,rfl⟩ := List.mem_map.mp mem
      exact inList_mem R i
    · intro mem
      obtain ⟨i,eq⟩ := exists_inList_of_mem mem
      exact List.mem_map.mpr ⟨i,List.mem_finRange i,eq⟩
  rw [← (G.induced f).edgeCountIn_finRange,G.edgeCountIn_induced,G.edgeCountIn_perm relabel]

/-- The coarse edge budget excludes all cores at the small orders and
restricts the size of a largest core at orders thirty to thirty-three. -/
private theorem Graph.AlternatingCore.order_restriction_of_maximal {G : Graph n}
    (C : G.AlternatingCore) (maximal : C.IsMaximal)
    (lo : 25 ≤ n) (hi : n ≤ 33) (conn : G.IsTwoConnected)
    (avoid : ¬ G.ContainsC9) (indep : ¬ G.HasIndependentSet 13)
    (dense : requiredBlockEdges n ≤ G.edgeCount) : denseCoreOrderAllowed n C.order := by
  classical
  apply Classical.byContradiction
  intro forbidden
  have nonbip := G.not_bipartite_of_no_independent_thirteen lo indep
  obtain ⟨w,wo,wno⟩ := C.exists_unattached conn avoid nonbip
  obtain ⟨aCap,cCap⟩ := C.sides_le_eleven conn avoid nonbip indep
  let core := C.left ++ C.right
  let R := (List.finRange n).filter fun x => decide (x ∉ core)
  have inR (x : Fin n) : x ∈ R ↔ x ∉ core := by simp [R]
  have ndR := (List.nodup_finRange n).filter (fun x => decide (x ∉ core))
  have parts : (List.finRange n).Perm (R ++ core) := by
    apply (List.perm_ext_iff_of_nodup (List.nodup_finRange n)
      (List.nodup_append.mpr ⟨ndR,C.nodup,fun x hx y hy eq => (inR x).mp hx (eq ▸ hy)⟩)).mpr
    intro x
    refine ⟨fun _ => ?_, fun _ => List.mem_finRange _⟩
    by_cases h : x ∈ core
    · exact List.mem_append_right _ h
    · exact List.mem_append_left _ ((inR x).mpr h)
  have rsize : R.length = n - C.left.length - C.right.length := by
    have len := parts.length_eq
    simp [core] at len
    omega
  have swapped (x) : x ∈ C.swap.left ++ C.swap.right ↔ x ∈ core := by
    change x ∈ C.right ++ C.left ↔ x ∈ C.left ++ C.right
    simp only [List.mem_append,or_comm]
  obtain ⟨t,tCap,coreT,rightCut,rightStable,_⟩ := C.attached_side_budget maximal avoid indep R ndR
    (fun x hx => (inR x).mp hx)
  obtain ⟨s,sCap,coreS,leftCut,leftStable,_⟩ := C.swap.attached_side_budget (C.maximal_swap maximal) avoid indep R ndR
    (fun x hx hc => (inR x).mp hx ((swapped x).mp hc))
  have lsize := C.left_size
  have rside := C.right_size
  change s + 2 ≤ C.left.length at sCap
  change G.edgeCountIn (C.right ++ C.left) + s ≤ C.right.length * C.left.length at coreS
  rw [G.edgeCountIn_perm (List.perm_append_comm),Nat.mul_comm C.right.length] at coreS
  have capCore : G.edgeCountIn core + max s t ≤ C.left.length * C.right.length := by
    rcases Nat.le_total s t with h | h
    · simpa [Nat.max_eq_right h] using coreT
    · simpa [Nat.max_eq_left h] using coreS
  have cut := C.exterior_cut_budget avoid R ((inR w).mpr wo) (fun x hx => (inR x).mp hx) wno
    s t leftCut rightCut leftStable rightStable
  have smallR : R.length ≤ 24 := by
    simp only [denseCoreOrderAllowed, Graph.AlternatingCore.order] at forbidden
    omega
  let f := inList R
  let H := G.induced f
  have inj := inList_injective R ndR
  have exterior := H.small_block_extremal_bound smallR (fun c => avoid (G.containsC9_of_induced f inj c))
  rw [G.edgeCount_induced_by_list R ndR] at exterior
  have whole := G.edgeCountIn_perm parts
  rw [G.edgeCountIn_finRange,G.edgeCountIn_append] at whole
  change G.edgeCount = G.edgeCountIn R + G.edgeCountIn core +
    (R.map (G.degreeIn (C.left ++ C.right))).sum at whole
  let b : Fin 9 := ⟨n - 25,by omega⟩
  have bval : b.val + 25 = n := by change n - 25 + 25 = n; omega
  have notAllowed : ¬ denseCoreOrderAllowed (b.val + 25) (C.left.length + C.right.length) := by
    rw [bval]
    exact forbidden
  have numerical := core_order_table b ⟨C.left.length,by omega⟩ ⟨C.right.length,by omega⟩
    ⟨s,by omega⟩ ⟨t,by omega⟩ lsize rside sCap tCap notAllowed
  change C.left.length * C.right.length + cycleFreeEdgeBound (b.val + 25 - C.left.length - C.right.length)
    + (b.val + 25 - C.left.length - C.right.length - 1) + (s - 1) * (12 - C.right.length)
    + (t - 1) * (12 - C.left.length) < requiredBlockEdges (b.val + 25) + max s t at numerical
  rw [bval,← rsize] at numerical
  omega

theorem Graph.AlternatingCore.order_restriction {G : Graph n}
    (C : G.AlternatingCore) (largest : ∀ D : G.AlternatingCore, D.order ≤ C.order)
    (lo : 25 ≤ n) (hi : n ≤ 33) (conn : G.IsTwoConnected)
    (avoid : ¬ G.ContainsC9) (indep : ¬ G.HasIndependentSet 13)
    (dense : requiredBlockEdges n ≤ G.edgeCount) : denseCoreOrderAllowed n C.order :=
  C.order_restriction_of_maximal (C.maximal_of_largest largest) lo hi conn avoid indep dense

/-- The induced biclique is excluded throughout the five smallest
orders of the dense-block obligation. -/
theorem Graph.no_inducedK44_of_small_dense_order {G : Graph n}
    (lo : 25 ≤ n) (hi : n ≤ 29) (conn : G.IsTwoConnected)
    (avoid : ¬ G.ContainsC9) (indep : ¬ G.HasIndependentSet 13)
    (dense : requiredBlockEdges n ≤ G.edgeCount) : ¬ G.ContainsInducedK44 :=
  fun core => by
    obtain ⟨C,largest⟩ := G.exists_largest_alternatingCore (G.hasAlternatingCore_of_inducedK44 core)
    have restricted := C.order_restriction largest lo (by omega) conn avoid indep dense
    unfold denseCoreOrderAllowed at restricted
    omega

#print axioms Graph.AlternatingCore.order_restriction
#print axioms Graph.no_inducedK44_of_small_dense_order


private theorem Graph.SixCliqueEar.attachment_degree_le_two {G : Graph n} (E : G.SixCliqueEar)
    (avoid : ¬ G.ContainsC9) {u : Fin n} (fresh : ∀ i, E.label i ≠ u) :
    G.degreeIn ((List.finRange 8).map E.label) u ≤ 2 := by
  classical
  apply Classical.byContradiction
  intro big
  let N := (List.finRange 8).filter fun i => decide (G.Adj u (E.label i))
  have count : N.length = G.degreeIn ((List.finRange 8).map E.label) u := by
    rw [Graph.degreeIn,List.countP_map,List.countP_eq_length_filter]
    rfl
  have nd : N.Nodup := (List.nodup_finRange _).filter _
  have long : 3 ≤ N.length := by omega
  let a := N[0]'(by omega)
  let b := N[1]'(by omega)
  let c := N[2]'(by omega)
  have adj {i : Nat} (hi : i < N.length) : G.Adj u (E.label (N[i]'hi)) :=
    of_decide_eq_true (List.mem_filter.mp (List.getElem_mem hi)).2
  have ab : a ≠ b := fun eq => (by decide : (0 : Nat) ≠ 1) (nd.eq_of_getElem_eq _ _ eq)
  have ac : a ≠ c := fun eq => (by decide : (0 : Nat) ≠ 2) (nd.eq_of_getElem_eq _ _ eq)
  have bc : b ≠ c := fun eq => (by decide : (1 : Nat) ≠ 2) (nd.eq_of_getElem_eq _ _ eq)
  exact E.no_three_attachments avoid fresh ab ac bc (adj (by omega)) (adj (by omega)) (adj (by omega))

/-- The no-exterior-edge branch for a six-clique with an ear, at every
order of the dense-block obligation. -/
theorem Graph.SixCliqueEar.exterior_has_edge_of_dense {G : Graph n} (E : G.SixCliqueEar)
    (lo : 25 ≤ n) (hi : n ≤ 33) (avoid : ¬ G.ContainsC9)
    (dense : requiredBlockEdges n ≤ G.edgeCount) :
    ∃ u v, (∀ i, E.label i ≠ u) ∧ (∀ i, E.label i ≠ v) ∧ G.Adj u v := by
  classical
  obtain ⟨R,ndR,outer,_,perm,nsize⟩ := Graph.partition_around E.label E.injective
  let core := (List.finRange 8).map E.label
  have coreEdges : G.edgeCountIn core ≤ 28 := by
    have small : 8 ≤ 24 := by decide
    have localBound := (G.induced E.label).small_block_extremal_bound small
      (fun h => avoid (G.containsC9_of_induced E.label E.injective h))
    rw [← (G.induced E.label).edgeCountIn_finRange,G.edgeCountIn_induced] at localBound
    exact localBound
  apply Classical.byContradiction
  intro none
  have stable (u) (hu : u ∈ R) (v) (hv : v ∈ R) (edge : G.Adj u v) : False :=
    none ⟨u,v,fun i => (outer u hu i).symm,fun i => (outer v hv i).symm,edge⟩
  have zero (xs : List (Fin n)) (sub : xs ⊆ R) : G.edgeCountIn xs = 0 := by
    induction xs with
    | nil => rfl
    | cons u tail ih =>
      have d : G.degreeIn tail u = 0 := List.countP_eq_zero.mpr fun v hv edge =>
        stable u (sub (by simp)) v (sub (List.mem_cons_of_mem _ hv)) (of_decide_eq_true edge)
      rw [Graph.edgeCountIn,d,ih (fun _ h => sub (List.mem_cons_of_mem _ h))]
  have cut := sum_map_bound R (G.degreeIn core) 2 (fun u hu =>
    E.attachment_degree_le_two avoid (fun i => (outer u hu i).symm))
  have edges := G.edgeCountIn_perm perm
  rw [G.edgeCountIn_finRange,G.edgeCountIn_append,zero R (fun _ h => h),Nat.zero_add] at edges
  have num : ∀ b : Fin 34, 25 ≤ b.val → 28 + 2 * (b.val - 8) < requiredBlockEdges b.val := by decide +kernel
  have gap := num ⟨n,by omega⟩ lo
  change G.edgeCount = G.edgeCountIn core + (R.map (G.degreeIn core)).sum at edges
  change 28 + 2 * (n - 8) < requiredBlockEdges n at gap
  omega

#print axioms Graph.SixCliqueEar.exterior_has_edge_of_dense


/-- At the two smallest dense orders, counting the entire exterior is
already enough to exclude a six-clique with a three-edge ear. -/
theorem Graph.no_sixCliqueEar_of_first_dense_orders {G : Graph n} (lo : 25 ≤ n) (hi : n ≤ 26)
    (avoid : ¬ G.ContainsC9) (dense : requiredBlockEdges n ≤ G.edgeCount) :
    ¬ Nonempty G.SixCliqueEar := by
  rintro ⟨E⟩
  obtain ⟨R,ndR,outer,_,perm,nsize⟩ := Graph.partition_around E.label E.injective
  let core := (List.finRange 8).map E.label
  have coreEdges : G.edgeCountIn core ≤ 28 := by
    have cap := (G.induced E.label).small_block_extremal_bound (by decide)
      (fun h => avoid (G.containsC9_of_induced E.label E.injective h))
    rw [← (G.induced E.label).edgeCountIn_finRange,G.edgeCountIn_induced] at cap
    exact cap
  let f := inList R
  have outsideEdges := (G.induced f).small_block_extremal_bound (by omega)
    (fun h => avoid (G.containsC9_of_induced f (inList_injective R ndR) h))
  rw [G.edgeCount_induced_by_list R ndR] at outsideEdges
  have cut := sum_map_bound R (G.degreeIn core) 2 (fun u hu =>
    E.attachment_degree_le_two avoid (fun i => (outer u hu i).symm))
  have edges := G.edgeCountIn_perm perm
  rw [G.edgeCountIn_finRange,G.edgeCountIn_append] at edges
  change G.edgeCount = G.edgeCountIn R + G.edgeCountIn core + (R.map (G.degreeIn core)).sum at edges
  have rsize : R.length = n - 8 := by omega
  have table : ∀ b : Fin 27, 25 ≤ b.val →
      28 + 2 * (b.val - 8) + cycleFreeEdgeBound (b.val - 8) < requiredBlockEdges b.val := by decide +kernel
  have num := table ⟨n,by omega⟩ lo
  change 28 + 2 * (n - 8) + cycleFreeEdgeBound (n - 8) < requiredBlockEdges n at num
  rw [← rsize] at num
  omega

#print axioms Graph.no_sixCliqueEar_of_first_dense_orders


private theorem Graph.degreeIn_zero_of_no_adj {G : Graph n} {xs : List (Fin n)} {v : Fin n}
    (h : ∀ w ∈ xs, ¬ G.Adj v w) : G.degreeIn xs v = 0 := by
  classical
  exact List.countP_eq_zero.mpr fun w hw edge => h w hw (of_decide_eq_true edge)

private theorem Graph.no_adj_of_degreeIn_zero {G : Graph n} {xs : List (Fin n)} {x y : Fin n}
    (zero : G.degreeIn xs x = 0) (mem : y ∈ xs) : ¬G.Adj x y := by
  classical
  intro edge
  exact List.countP_eq_zero.mp zero y mem (decide_eq_true edge)

private theorem Graph.edgeCountIn_zero_of_stable {G : Graph n} {xs : List (Fin n)}
    (h : ∀ u ∈ xs, ∀ v ∈ xs, ¬ G.Adj u v) : G.edgeCountIn xs = 0 := by
  induction xs with
  | nil => rfl
  | cons u rest ih =>
    rw [Graph.edgeCountIn,G.degreeIn_zero_of_no_adj (fun v hv =>
      h u (by simp) v (List.mem_cons_of_mem _ hv))]
    exact Nat.zero_add _ |>.trans (ih fun a ha b hb =>
      h a (List.mem_cons_of_mem _ ha) b (List.mem_cons_of_mem _ hb))

private theorem Graph.AlternatingCore.degree_zero_on_opposite {G : Graph n}
    (C : G.AlternatingCore) (avoid : ¬ G.ContainsC9) {w : Fin n}
    (outside : w ∉ C.left ++ C.right) (touch : 0 < G.degreeIn C.left w) :
    G.degreeIn C.right w = 0 := by
  obtain ⟨a,ha,wa⟩ := G.exists_neighbour_of_pos_degree touch
  exact G.degreeIn_zero_of_no_adj fun b hb wb => C.no_mixed_attachment avoid outside ha hb wa wb

private noncomputable def coreExterior {G : Graph n} (C : G.AlternatingCore) : List (Fin n) := by
  classical
  exact (List.finRange n).filter (fun w => decide (w ∉ C.left ++ C.right))

private theorem mem_coreExterior {G : Graph n} (C : G.AlternatingCore) (w : Fin n) :
    w ∈ coreExterior C ↔ w ∉ C.left ++ C.right := by
  classical
  simp [coreExterior]

private theorem Graph.AlternatingCore.exterior_partition {G : Graph n} (C : G.AlternatingCore) :
    (coreExterior C).Nodup ∧
    (List.finRange n).Perm (coreExterior C ++ C.left ++ C.right) := by
  classical
  have nd : (coreExterior C).Nodup := (List.nodup_finRange _).filter _
  refine ⟨nd,?_⟩
  rw [List.append_assoc]
  apply (List.perm_ext_iff_of_nodup (List.nodup_finRange n)
    (List.nodup_append.mpr ⟨nd,C.nodup,fun u hu v hv eq => (mem_coreExterior C u).mp hu (eq ▸ hv)⟩)).mpr
  intro v
  refine ⟨fun _ => ?_,fun _ => List.mem_finRange _⟩
  by_cases h : v ∈ C.left ++ C.right
  · exact List.mem_append_right _ h
  · exact List.mem_append_left _ ((mem_coreExterior C v).mpr h)

/-- Each side is split into its vertices that have an edge inside that
side's attachment class and the vertices isolated within the class. -/
private noncomputable def splitAttachmentSide {G : Graph n} (side : List (Fin n)) :
    List (Fin n) × List (Fin n) := by
  classical
  let isolated (x : Fin n) := decide (∀ y ∈ side, ¬ G.Adj x y)
  exact (side.filter isolated, side.filter (!isolated ·))

private theorem Graph.splitAttachmentSide_spec {G : Graph n} (side : List (Fin n)) :
    let quiet := (splitAttachmentSide (G := G) side).1
    let active := (splitAttachmentSide (G := G) side).2
    (quiet ++ active).Perm side ∧
      (∀ u, u ∈ quiet ↔ u ∈ side ∧ ∀ v ∈ side, ¬G.Adj u v) ∧
      ∀ u, u ∈ active ↔ u ∈ side ∧ ∃ v ∈ side, G.Adj u v := by
  classical
  refine ⟨List.filter_append_perm _ side,?_,?_⟩
  · intro u
    simp [splitAttachmentSide]
  · intro u
    simp [splitAttachmentSide]

private theorem Graph.AlternatingCore.active_single_attachment {G : Graph n}
    (C : G.AlternatingCore) (avoid : ¬G.ContainsC9) (side : List (Fin n))
    (mem : ∀ u ∈ side, u ∉ C.left ++ C.right ∧ 0 < G.degreeIn C.left u)
    {x : Fin n} (xside : x ∈ side) (adj : ∃ y ∈ side, G.Adj x y) :
    G.degreeIn C.left x = 1 := by
  obtain ⟨y,hy,xy⟩ := adj
  obtain ⟨b,hb,yb⟩ := G.exists_neighbour_of_pos_degree (mem y hy).2
  have big : ¬ 2 ≤ G.degreeIn C.left x := by
    intro high
    obtain ⟨a,ha,ne,xa⟩ := G.exists_other_neighbour (v := b) C.left_nodup high
    exact ne (C.same_label_of_external_edge avoid (mem x xside).1 (mem y hy).1 ha hb xa yb xy)
  have positive := (mem x xside).2
  omega

/-- Isolated attachments on one side, with one representative from
the active class if present, form a stable set with the opposite side. -/
private theorem Graph.AlternatingCore.quiet_side_stable {G : Graph n}
    (C : G.AlternatingCore) (avoid : ¬ G.ContainsC9)
    (side : List (Fin n)) (nd : side.Nodup)
    (typed : ∀ x ∈ side, x ∉ C.left ++ C.right ∧ 0 < G.degreeIn C.left x) :
    let Q := (splitAttachmentSide (G := G) side).1
    let P := (splitAttachmentSide (G := G) side).2
    ∃ I : List (Fin n), I.Nodup ∧ I ⊆ side ++ C.right ∧
      (∀ u ∈ I, ∀ v ∈ I, ¬G.Adj u v) ∧
      I.length = Q.length + C.right.length + (if P.isEmpty then 0 else 1) := by
  classical
  obtain ⟨pm,quiet,active⟩ := G.splitAttachmentSide_spec side
  let Q := (splitAttachmentSide (G := G) side).1
  let P := (splitAttachmentSide (G := G) side).2
  let someActive := P.take 1
  have qSub : Q ⊆ side := fun x h => ((quiet x).mp h).1
  have activeSub : someActive ⊆ side := fun x h => ((active x).mp (List.mem_of_mem_take h)).1
  have ndBoth := pm.nodup_iff.mpr nd
  have ndThin : (Q ++ someActive).Nodup :=
    List.nodup_append.mpr ⟨(List.nodup_append.mp ndBoth).1,
      (List.nodup_append.mp ndBoth).2.1.take,
      fun u hu v hv => (List.nodup_append.mp ndBoth).2.2 u hu v (List.mem_of_mem_take hv)⟩
  have sub : Q ++ someActive ⊆ side := fun u hu =>
    (List.mem_append.mp hu).elim (fun h => qSub h) (fun h => activeSub h)
  have st : ∀ u ∈ Q ++ someActive, ∀ v ∈ Q ++ someActive, ¬ G.Adj u v := by
    intro u hu v hv edge
    rcases List.mem_append.mp hu with h | h <;> rcases List.mem_append.mp hv with k | k
    · exact ((quiet u).mp h).2 v (qSub k) edge
    · exact ((quiet u).mp h).2 v (activeSub k) edge
    · exact ((quiet v).mp k).2 u (activeSub h) (G.symmetric edge)
    · have len : someActive.length ≤ 1 := by simpa [someActive, List.length_take] using Nat.min_le_left 1 P.length
      obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp h
      obtain ⟨j,hj,rfl⟩ := List.mem_iff_getElem.mp k
      have ij : i = j := by omega
      subst j
      exact G.loopless _ edge
  have sep (u) (hu : u ∈ Q ++ someActive) (v) (hv : v ∈ C.right) : ¬G.Adj u v := by
    have hit := typed u (sub hu)
    obtain ⟨a,ha,ua⟩ := G.exists_neighbour_of_pos_degree hit.2
    exact fun uv => C.no_mixed_attachment avoid hit.1 ha hv ua uv
  have ndAll := List.nodup_append.mpr ⟨ndThin,C.right_nodup,
    fun u hu v hv eq => (typed u (sub hu)).1 (eq ▸ List.mem_append_right _ hv)⟩
  have len : someActive.length = if P.isEmpty then 0 else 1 := by
    dsimp [someActive]
    cases P <;> simp
  refine ⟨(Q ++ someActive) ++ C.right,ndAll,?_,?_,?_⟩
  · intro u hu
    exact (List.mem_append.mp hu).elim (fun h => List.mem_append_left _ (sub h)) (List.mem_append_right _)
  · intro u hu v hv edge
    rcases List.mem_append.mp hu with h | h <;> rcases List.mem_append.mp hv with k | k
    · exact st u h v k edge
    · exact sep u h v k edge
    · exact sep v k u h (G.symmetric edge)
    · exact C.right_stable u h v k edge
  · change ((Q ++ someActive) ++ C.right).length = Q.length + C.right.length + (if P.isEmpty then 0 else 1)
    simp only [List.length_append,len]
    omega

private structure Graph.ExteriorClasses {G : Graph n} (C : G.AlternatingCore) where
  left : List (Fin n)
  right : List (Fin n)
  unattached : List (Fin n)
  perm : (coreExterior C).Perm (left ++ right ++ unattached)
  typesLeft : ∀ x ∈ left, x ∉ C.left ++ C.right ∧ 0 < G.degreeIn C.left x
  typesRight : ∀ x ∈ right, x ∉ C.left ++ C.right ∧ 0 < G.degreeIn C.right x
  typesZ : ∀ x ∈ unattached, x ∉ C.left ++ C.right ∧
    G.degreeIn C.left x = 0 ∧ G.degreeIn C.right x = 0

private def Graph.ExteriorClasses.swap {G : Graph n} {C : G.AlternatingCore}
    (P : G.ExteriorClasses C)
    (exterior : (coreExterior C.swap).Perm (coreExterior C)) : G.ExteriorClasses C.swap where
  left := P.right
  right := P.left
  unattached := P.unattached
  perm := exterior.trans (P.perm.trans (List.perm_append_comm.append_right _))
  typesLeft := fun x hx => ⟨fun bad => (P.typesRight x hx).1
    ((List.perm_append_comm : (C.right ++ C.left).Perm (C.left ++ C.right)).mem_iff.mp bad),
    (P.typesRight x hx).2⟩
  typesRight := fun x hx => ⟨fun bad => (P.typesLeft x hx).1
    ((List.perm_append_comm : (C.right ++ C.left).Perm (C.left ++ C.right)).mem_iff.mp bad),
    (P.typesLeft x hx).2⟩
  typesZ := fun x hx => ⟨fun bad => (P.typesZ x hx).1
    ((List.perm_append_comm : (C.right ++ C.left).Perm (C.left ++ C.right)).mem_iff.mp bad),
    (P.typesZ x hx).2.2,(P.typesZ x hx).2.1⟩

private noncomputable def Graph.AlternatingCore.exterior_classes {G : Graph n}
    (C : G.AlternatingCore) : G.ExteriorClasses C := by
  classical
  let R := coreExterior C
  let ml (w : Fin n) := decide (0 < G.degreeIn C.left w)
  let mr (w : Fin n) := decide (0 < G.degreeIn C.right w)
  let A := R.filter ml
  let R' := R.filter (!ml ·)
  let B := R'.filter mr
  let Z := R'.filter (!mr ·)
  have pp : (A ++ R').Perm R := List.filter_append_perm ml R
  have qq : (B ++ Z).Perm R' := List.filter_append_perm mr R'
  refine ⟨A,B,Z,pp.symm.trans ((qq.symm.append_left A).trans (List.Perm.of_eq (List.append_assoc ..).symm)),?_,?_,?_⟩
  · intro x h
    obtain ⟨xr,edge⟩ := List.mem_filter.mp h
    exact ⟨(mem_coreExterior C x).mp xr,of_decide_eq_true edge⟩
  · intro x h
    obtain ⟨xr,edge⟩ := List.mem_filter.mp h
    exact ⟨(mem_coreExterior C x).mp (List.mem_filter.mp xr).1,of_decide_eq_true edge⟩
  · intro x h
    have hx : x ∈ R ∧ ¬ 0 < G.degreeIn C.left x ∧ ¬ 0 < G.degreeIn C.right x := by
      simpa [Z,R',ml,mr,and_assoc,and_comm,and_left_comm] using h
    exact ⟨(mem_coreExterior C x).mp hx.1, by omega, by omega⟩

private theorem Graph.AlternatingCore.swap_outside {G : Graph n} (C : G.AlternatingCore) (w : Fin n) :
    w ∉ C.swap.left ++ C.swap.right ↔ w ∉ C.left ++ C.right := by
  change (¬ w ∈ C.right ++ C.left) ↔ ¬ w ∈ C.left ++ C.right
  simp only [List.mem_append,or_comm]

private theorem Graph.AlternatingCore.no_active_cross_edges {G : Graph n}
    (C : G.AlternatingCore) (avoid : ¬G.ContainsC9)
    {L R : List (Fin n)} (left : ∀ x ∈ L, x ∉ C.left ++ C.right ∧ 0 < G.degreeIn C.left x)
    (right : ∀ x ∈ R, x ∉ C.left ++ C.right ∧ 0 < G.degreeIn C.right x)
    {u v : Fin n} (hu : u ∈ L) (hv : v ∈ R)
    (active : ∃ w ∈ L, G.Adj u w) : ¬G.Adj u v := by
  obtain ⟨w,hw,uw⟩ := active
  obtain ⟨a,ha,wa⟩ := G.exists_neighbour_of_pos_degree (left w hw).2
  obtain ⟨b,hb,vb⟩ := G.exists_neighbour_of_pos_degree (right v hv).2
  exact fun uv => C.no_two_edge_crossing avoid (left w hw).1 (left u hu).1 (right v hv).1
    ha hb wa vb (G.symmetric uw) uv

private theorem Graph.AlternatingCore.split_cross_budget {G : Graph n}
    (C : G.AlternatingCore) (avoid : ¬ G.ContainsC9)
    (L R : List (Fin n))
    (left : ∀ x ∈ L, x ∉ C.left ++ C.right ∧ 0 < G.degreeIn C.left x)
    (right : ∀ x ∈ R, x ∉ C.left ++ C.right ∧ 0 < G.degreeIn C.right x) :
    (L.map (G.degreeIn R)).sum ≤
      (splitAttachmentSide (G := G) L).1.length * (splitAttachmentSide (G := G) R).1.length := by
  classical
  obtain ⟨lperm,lq,lp⟩ := G.splitAttachmentSide_spec L
  obtain ⟨rperm,rq,rp⟩ := G.splitAttachmentSide_spec R
  let U := (splitAttachmentSide (G := G) L).1
  let P := (splitAttachmentSide (G := G) L).2
  let V := (splitAttachmentSide (G := G) R).1
  let Q := (splitAttachmentSide (G := G) R).2
  have rightZero {u v} (hu : u ∈ L) (hv : v ∈ Q) : ¬G.Adj u v := by
    obtain ⟨vr,active⟩ := (rp v).mp hv
    exact fun uv => C.swap.no_active_cross_edges avoid
      (fun x hx => ⟨(C.swap_outside x).mpr (right x hx).1,(right x hx).2⟩)
      (fun x hx => ⟨(C.swap_outside x).mpr (left x hx).1,(left x hx).2⟩)
      vr hu active (G.symmetric uv)
  have cap (x : Fin n) (hx : x ∈ U) : G.degreeIn R x ≤ V.length := by
    have xL := ((lq x).mp hx).1
    have h := (rperm.countP_eq (fun y => decide (G.Adj x y))).symm
    change G.degreeIn R x = G.degreeIn (V ++ Q) x at h
    rw [h,G.degreeIn_append,G.degreeIn_zero_of_no_adj (fun y hy => rightZero xL hy),Nat.add_zero]
    exact G.degreeIn_le_length V x
  have zero (x : Fin n) (hx : x ∈ P) : G.degreeIn R x = 0 := by
    obtain ⟨xl,active⟩ := (lp x).mp hx
    exact G.degreeIn_zero_of_no_adj fun v hv => C.no_active_cross_edges avoid left right xl hv active
  have hull := sum_map_bound U (G.degreeIn R) V.length cap
  have hzero := sum_map_bound P (G.degreeIn R) 0 (fun x hx => Nat.le_of_eq (zero x hx))
  have hp := (lperm.map (G.degreeIn R)).sum_nat
  change ((U ++ P).map (G.degreeIn R)).sum = _ at hp
  rw [List.map_append,List.sum_append] at hp
  simp only [Nat.mul_zero] at hzero
  change _ ≤ U.length * V.length
  omega

private theorem Graph.AlternatingCore.no_two_sides_from_unattached {G : Graph n}
    (C : G.AlternatingCore) (avoid : ¬G.ContainsC9) (P : G.ExteriorClasses C)
    {z : Fin n} (hz : z ∈ P.unattached) :
    G.degreeIn P.left z = 0 ∨ G.degreeIn P.right z = 0 := by
  by_cases h : G.degreeIn P.left z = 0
  · exact Or.inl h
  · right
    obtain ⟨u,hu,zu⟩ := G.exists_neighbour_of_pos_degree (by omega : 0 < G.degreeIn P.left z)
    apply G.degreeIn_zero_of_no_adj
    intro v hv zv
    obtain ⟨a,ha,ua⟩ := G.exists_neighbour_of_pos_degree (P.typesLeft u hu).2
    obtain ⟨b,hb,vb⟩ := G.exists_neighbour_of_pos_degree (P.typesRight v hv).2
    exact C.no_two_edge_crossing avoid (P.typesLeft u hu).1 (P.typesZ z hz).1 (P.typesRight v hv).1
      ha hb ua vb (G.symmetric zu) zv

private theorem Graph.AlternatingCore.same_label_of_exterior_three_path {G : Graph n}
    (C : G.AlternatingCore) (avoid : ¬G.ContainsC9) {x y u v a b : Fin n}
    (xout : x ∉ C.left ++ C.right) (yout : y ∉ C.left ++ C.right)
    (uout : u ∉ C.left ++ C.right) (vout : v ∉ C.left ++ C.right)
    (xu : G.Adj x u) (uv : G.Adj u v) (vy : G.Adj v y)
    (xv : x ≠ v) (yu : y ≠ u) (xy : x ≠ y)
    (ha : a ∈ C.left) (hb : b ∈ C.left) (xa : G.Adj x a) (yb : G.Adj y b) : a = b := by
  apply Classical.byContradiction
  intro diff
  let P := Graph.SimplePath.one xu
  have within : G.PathIn 1 x u [u,x] := by
    refine ⟨P, fun i => ?_⟩
    change (if i.val = 0 then x else u) ∈ [u,x]
    split <;> simp
  have vu : v ≠ u := fun eq => G.loopless u (eq ▸ uv)
  have yv : y ≠ v := fun eq => G.loopless v (eq ▸ vy)
  have route := (within.appendVertex (by simp [vu,xv.symm]) uv).appendVertex (by simp [yv,yu,xy.symm]) vy
  obtain ⟨Q,inQ⟩ := route
  have off (i) : Q.vertex i ∉ C.left ++ C.right := by
    have h := inQ i
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with eq | eq | eq | eq
    · rw [eq]; exact yout
    · rw [eq]; exact vout
    · rw [eq]; exact uout
    · rw [eq]; exact xout
  exact avoid (G.cycle_of_exterior_and_interior_paths C.nodup
    (List.mem_append_left _ ha) (List.mem_append_left _ hb) diff Q off (G.symmetric xa) yb
    (C.left_paths b hb a ha (Ne.symm diff) 4 (by simp)) (by decide) (by decide))

/-- The second attachment layer of answer-35. A vertex outside the
core cannot meet the two sets of multiple attachments, and an edge
within one second layer forces a single common attachment. -/
theorem Graph.AlternatingCore.second_layer_contacts {G : Graph n}
    (C : G.AlternatingCore) (avoid : ¬G.ContainsC9)
    (X Y : List (Fin n)) (ndX : X.Nodup) (ndY : Y.Nodup)
    (left : ∀ x ∈ X, x ∉ C.left ++ C.right ∧ 2 ≤ G.degreeIn C.left x)
    (right : ∀ y ∈ Y, y ∉ C.left ++ C.right ∧ 2 ≤ G.degreeIn C.right y) :
    (∀ z ∉ C.left ++ C.right, G.degreeIn X z = 0 ∨ G.degreeIn Y z = 0) ∧
    (∀ u v, u ∉ C.left ++ C.right → v ∉ C.left ++ C.right →
      u ∉ X → v ∉ X → G.Adj u v → 0 < G.degreeIn X u → 0 < G.degreeIn X v →
      ∃ x ∈ X, G.Adj u x ∧ G.Adj v x ∧ G.degreeIn X u = 1 ∧ G.degreeIn X v = 1) ∧
    (∀ u v, u ∉ C.left ++ C.right → v ∉ C.left ++ C.right →
      u ∉ Y → v ∉ Y → G.Adj u v → 0 < G.degreeIn Y u → 0 < G.degreeIn Y v →
      ∃ y ∈ Y, G.Adj u y ∧ G.Adj v y ∧ G.degreeIn Y u = 1 ∧ G.degreeIn Y v = 1) := by
  have sameSide (D : G.AlternatingCore) (L : List (Fin n))
      (types : ∀ x ∈ L, x ∉ D.left ++ D.right ∧ 2 ≤ G.degreeIn D.left x)
      (nodup : L.Nodup)
      (u v : Fin n) (uo : u ∉ D.left ++ D.right) (vo : v ∉ D.left ++ D.right)
      (ul : u ∉ L) (vl : v ∉ L) (uv : G.Adj u v)
      (up : 0 < G.degreeIn L u) (vp : 0 < G.degreeIn L v) :
      ∃ x ∈ L, G.Adj u x ∧ G.Adj v x ∧ G.degreeIn L u = 1 ∧ G.degreeIn L v = 1 := by
    have eq_of_contact {x y : Fin n} (hx : x ∈ L) (hy : y ∈ L)
        (ux : G.Adj u x) (vy : G.Adj v y) : x = y := by
      apply Classical.byContradiction
      intro diff
      obtain ⟨a,ha,xa⟩ := G.exists_neighbour_of_pos_degree (xs := D.left) (u := x) (by have := (types x hx).2; omega)
      obtain ⟨b,hb,ab,yb⟩ := G.exists_other_neighbour (v := a) D.left_nodup (types y hy).2
      exact ab (D.same_label_of_exterior_three_path avoid (types x hx).1 (types y hy).1 uo vo
        (G.symmetric ux) uv vy (fun e => vl (e ▸ hx)) (fun e => ul (e ▸ hy)) diff ha hb xa yb |>.symm)
    obtain ⟨x,xl,ux⟩ := G.exists_neighbour_of_pos_degree up
    obtain ⟨y,yl,vy⟩ := G.exists_neighbour_of_pos_degree vp
    have same := eq_of_contact xl yl ux vy
    subst y
    refine ⟨x,xl,ux,vy,?_,?_⟩
    · apply Classical.byContradiction
      intro no
      obtain ⟨z,zl,zx,uz⟩ := G.exists_other_neighbour (v := x) nodup (by omega : 2 ≤ G.degreeIn L u)
      exact zx (eq_of_contact zl xl uz vy)
    · apply Classical.byContradiction
      intro no
      obtain ⟨z,zl,zx,vz⟩ := G.exists_other_neighbour (v := x) nodup (by omega : 2 ≤ G.degreeIn L v)
      exact zx (eq_of_contact (x := x) (y := z) xl zl ux vz).symm
  refine ⟨?_,?_,?_⟩
  · intro z zo
    by_cases h : G.degreeIn X z = 0
    · exact Or.inl h
    · right
      apply G.degreeIn_zero_of_no_adj
      intro y hy zy
      obtain ⟨x,hx,zx⟩ := G.exists_neighbour_of_pos_degree (by omega : 0 < G.degreeIn X z)
      obtain ⟨a,ha,xa⟩ := G.exists_neighbour_of_pos_degree (xs := C.left) (u := x) (by have := (left x hx).2; omega)
      obtain ⟨b,hb,yb⟩ := G.exists_neighbour_of_pos_degree (xs := C.right) (u := y) (by have := (right y hy).2; omega)
      exact C.no_two_edge_crossing avoid (left x hx).1 zo (right y hy).1 ha hb xa yb (G.symmetric zx) zy
  · exact sameSide C X left ndX
  · exact sameSide C.swap Y (fun y hy => ⟨(C.swap_outside y).mpr (right y hy).1,(right y hy).2⟩)
      ndY |> fun h u v uo vo => h u v ((C.swap_outside u).mpr uo) ((C.swap_outside v).mpr vo)

#print axioms Graph.AlternatingCore.second_layer_contacts

private theorem Graph.small_induced_edge_count {G : Graph n} (avoid : ¬G.ContainsC9)
    (xs : List (Fin n)) (nd : xs.Nodup) (size : xs.length ≤ 24) :
    G.edgeCountIn xs ≤ cycleFreeEdgeBound xs.length := by
  rw [← G.edgeCount_induced_by_list xs nd]
  exact (G.induced (inList xs)).small_block_extremal_bound size
    (fun h => avoid (G.containsC9_of_induced _ (inList_injective xs nd) h))

/-- A graph without a path on eight vertices has at most three edges per
vertex. At minimum degree four a longest path closes to a cycle, and
that cycle has no edge to the remaining vertices. -/
private theorem Graph.edgeCountIn_le_three_of_no_eight_vertex_path {G : Graph n}
    (S : List (Fin n)) (nd : S.Nodup) (avoid : ∀ a b, ¬G.PathIn 7 a b S) :
    G.edgeCountIn S ≤ 3 * S.length := by
  classical
  induction hSize : S.length using Nat.strongRecOn generalizing S with
  | ind m ih =>
    cases S with
    | nil => simp [Graph.edgeCountIn]
    | cons v tail =>
      let S := v :: tail
      change S.Nodup at nd
      change S.length = m at hSize
      change G.edgeCountIn S ≤ 3 * m
      rw [← hSize]
      by_cases low : ∃ x ∈ S, G.degreeIn S x ≤ 3
      · obtain ⟨x,hx,deg⟩ := low
        have count := G.edgeCountIn_erase hx
        have size : (S.erase x).length = m - 1 := (List.length_erase_of_mem hx).trans (congrArg (· - 1) hSize)
        have pos : 0 < m := hSize ▸ List.length_pos_of_mem hx
        have cap := ih (S.erase x).length (by rw [size]; omega) (S.erase x) (nd.erase _)
          (fun a b p => avoid a b (p.mono List.erase_sublist.subset)) rfl
        change G.edgeCountIn S ≤ 3 * S.length
        omega
      let paths (d : Nat) := ∃ a b, G.PathIn d a b S
      have limit (d : Nat) (h : paths d) : d ≤ 6 := by
        obtain ⟨a,b,P,inside⟩ := h
        apply Classical.byContradiction
        intro big
        let i : Fin (d+1) := ⟨0,by omega⟩
        let j : Fin (d+1) := ⟨7,by omega⟩
        let Q := P.segment i j (by change 0 ≤ 7; omega)
        apply avoid _ _
        refine ⟨Q,fun k => ?_⟩
        change P.vertex ⟨0+k.val,_⟩ ∈ S
        exact inside _
      obtain ⟨d,⟨a,b,P,inside⟩,maximal⟩ := exists_maximal_nat_of_bound paths 6
        ⟨0,v,v,Graph.SimplePath.single G v,fun _ => by simp [Graph.SimplePath.single,S]⟩ limit
      have dl := limit d ⟨a,b,P,inside⟩
      have endpoint {u w} (Q : G.SimplePath d u w) (within : ∀ i, Q.vertex i ∈ S) :
          4 ≤ G.degreeIn Q.vertexList w := by
        let nbrs := S.filter fun y => decide (G.Adj w y)
        have hs : nbrs ⊆ Q.vertexList := by
          intro z hz
          obtain ⟨sz,edge⟩ := List.mem_filter.mp hz
          apply Classical.byContradiction
          intro missed
          have route : G.PathIn d u w Q.vertexList :=
            ⟨Q,fun i => (Q.mem_vertexList _).mpr ⟨i,rfl⟩⟩
          have newer := (route.appendVertex missed (of_decide_eq_true edge)).mono
            (fun y hy => (List.mem_cons.mp hy).elim (fun eq => eq ▸ sz)
              (fun mem => by obtain ⟨i,eq⟩ := (Q.mem_vertexList y).mp mem; exact eq ▸ within i))
          have impossible := maximal (d+1) ⟨u,z,newer⟩
          omega
        have eq : G.degreeIn nbrs w = G.degreeIn S w := by
          unfold Graph.degreeIn
          simp only [List.countP_eq_length_filter]
          rw [List.filter_eq_self.mpr (fun y hy => (List.mem_filter.mp hy).2)]
        have hw : w ∈ S := Q.last ▸ within (Fin.last d)
        have hdeg : 4 ≤ G.degreeIn S w := by
          apply Classical.byContradiction
          intro no
          exact low ⟨w,hw,by omega⟩
        exact Nat.le_trans (eq.symm ▸ hdeg) (G.degreeIn_le_of_subset (nd.filter _) hs w)
      have reversed : P.reverse.vertexList ⊆ P.vertexList := by
        intro z hz
        obtain ⟨i,hi⟩ := (P.reverse.mem_vertexList z).mp hz
        exact (P.mem_vertexList z).mpr ⟨i.rev,hi⟩
      have ha := Nat.le_trans (endpoint P.reverse (fun i => inside i.rev))
        (G.degreeIn_le_of_subset P.reverse.vertexList_nodup reversed a)
      have hb := endpoint P inside
      obtain ⟨C,inj,edges,cover⟩ := G.cycle_embedding_of_path_endpoint_degree_sum_gt P (by omega)
      let A := (List.finRange (d+1)).map C
      have ndA : A.Nodup := (List.nodup_finRange _).map _ (fun _ _ h eq => h (inj eq))
      have sizeA : A.length = d+1 := by simp [A]
      have memA (i : Fin (d+1)) : C i ∈ A := List.mem_map.mpr ⟨i,List.mem_finRange _,rfl⟩
      have inS : A ⊆ S := by
        intro x hx
        obtain ⟨i,_,rfl⟩ := List.mem_map.mp hx
        obtain ⟨j,hj⟩ := cover i
        exact hj ▸ inside j
      let B := S.filter fun y => decide (y ∉ A)
      have bp (y : Fin n) : y ∈ B ↔ y ∈ S ∧ y ∉ A := by simp [B]
      have ndB : B.Nodup := nd.filter _
      have perm : (A++B).Perm S := by
        apply (List.perm_ext_iff_of_nodup (List.nodup_append.mpr
          ⟨ndA,ndB,fun x hx y hy eq => (bp y |>.mp hy).2 (eq ▸ hx)⟩) nd).mpr
        intro y
        simp only [List.mem_append,bp]
        exact ⟨fun h => h.elim (inS ·) And.left,fun hy => by
          by_cases h : y ∈ A
          · exact Or.inl h
          · exact Or.inr ⟨hy,h⟩⟩
      have separated {x y} (hx : x ∈ A) (hy : y ∈ B) : ¬G.Adj x y := by
        intro xy
        obtain ⟨i,_,rfl⟩ := List.mem_map.mp hx
        let Q := G.path_along_cycle C inj edges i (l := d) (by omega)
        have route : G.PathIn d (C i) (C (cycleStep i d)) A := ⟨Q,fun _ => memA _⟩
        have longer := (route.push (bp y |>.mp hy).2 (G.symmetric xy)).mono
          (fun z hz => (List.mem_cons.mp hz).elim (fun eq => eq ▸ (bp y |>.mp hy).1) (inS ·))
        have impossible := maximal (d+1) ⟨_,_,longer⟩
        omega
      have length := perm.length_eq
      simp only [List.length_append] at length
      have capB := ih B.length (by omega) B ndB
        (fun a b p => avoid a b (p.mono (fun y hp => (bp y |>.mp hp).1))) rfl
      have capA := sum_map_bound A (G.degreeIn A) 6 (fun x hx => by
        have cap := G.degreeIn_le_pred_length hx
        omega)
      rw [G.degree_sum] at capA
      have cut := sum_map_bound A (G.degreeIn B) 0 (fun x hx =>
        Nat.le_of_eq (G.degreeIn_zero_of_no_adj (fun _ hy => separated hx hy)))
      have count := G.edgeCountIn_perm perm
      rw [G.edgeCountIn_append] at count
      omega

private noncomputable def Graph.cutEdges (G : Graph n) (A B : List (Fin n)) : Nat :=
  (A.map (G.degreeIn B)).sum

private theorem Graph.cutEdges_comm (G : Graph n) (A B : List (Fin n)) :
    G.cutEdges A B = G.cutEdges B A := by
  have h := G.edgeCountIn_perm (List.perm_append_comm (l₁ := A) (l₂ := B))
  rw [G.edgeCountIn_append,G.edgeCountIn_append] at h
  unfold Graph.cutEdges
  omega

private theorem Graph.cutEdges_append_left (G : Graph n) (A B C : List (Fin n)) :
    G.cutEdges (A ++ B) C = G.cutEdges A C + G.cutEdges B C := by
  simp [Graph.cutEdges]

private theorem Graph.cutEdges_append_right (G : Graph n) (A B C : List (Fin n)) :
    G.cutEdges A (B ++ C) = G.cutEdges A B + G.cutEdges A C := by
  rw [G.cutEdges_comm A _,G.cutEdges_append_left,G.cutEdges_comm B A,G.cutEdges_comm C A]

private theorem Graph.cutEdges_perm_left (G : Graph n) {A B : List (Fin n)}
    (p : A.Perm B) (C : List (Fin n)) : G.cutEdges A C = G.cutEdges B C :=
  (p.map _).sum_nat

private theorem Graph.cutEdges_perm_right (G : Graph n) {A B : List (Fin n)}
    (p : A.Perm B) (C : List (Fin n)) : G.cutEdges C A = G.cutEdges C B :=
  (G.cutEdges_comm _ _).trans ((G.cutEdges_perm_left p C).trans (G.cutEdges_comm _ _))

private theorem Graph.cutEdges_le_product (G : Graph n) (A B : List (Fin n)) :
    G.cutEdges A B ≤ A.length * B.length :=
  sum_map_bound A _ B.length (fun x _ => G.degreeIn_le_length B x)

private theorem Graph.cutEdges_zero {G : Graph n} {A B : List (Fin n)}
    (absent : ∀ x ∈ A, ∀ y ∈ B, ¬G.Adj x y) : G.cutEdges A B = 0 := by
  have h := sum_map_bound A (G.degreeIn B) 0 (fun x hx =>
    Nat.le_of_eq (G.degreeIn_zero_of_no_adj (absent x hx)))
  simpa [Graph.cutEdges] using h

private theorem Graph.edgeCountIn_join (G : Graph n) (A B : List (Fin n)) :
    G.edgeCountIn (A ++ B) = G.edgeCountIn A + G.edgeCountIn B + G.cutEdges A B :=
  G.edgeCountIn_append A B

private theorem Graph.no_eight_vertex_path_of_attachment_labels {G : Graph n}
    (avoid : ¬G.ContainsC9) (S A : List (Fin n))
    (disjoint : ∀ x ∈ A, x ∉ S)
    (touch : ∀ u ∈ S, ∃ x ∈ A, G.Adj u x)
    (same : ∀ u ∈ S, ∀ v ∈ S, ∀ x ∈ A, ∀ y ∈ A,
      G.Adj u v → G.Adj u x → G.Adj v y → x = y) :
    ∀ a b, ¬G.PathIn 7 a b S := by
  intro a b h
  obtain ⟨P,within⟩ := h
  obtain ⟨x,hx,ax⟩ := touch a (P.first ▸ within ⟨0,by decide⟩)
  have contact (i : Fin (7+1)) : G.Adj (P.vertex i) x := by
    induction i using Fin.induction with
    | zero => exact P.first.symm ▸ ax
    | succ i prev =>
      obtain ⟨y,hy,edge⟩ := touch (P.vertex i.succ) (within i.succ)
      have eq := same _ (within i.castSucc) _ (within i.succ) x hx y hy (P.consecutive i) prev edge
      exact eq.symm ▸ edge
  let Q := P.snoc x (fun i eq => disjoint x hx (eq ▸ within i))
    (P.last ▸ contact (Fin.last 7))
  exact avoid (G.containsC9_of_eight_path Q (G.symmetric ax))

private theorem Graph.AlternatingCore.attachment_path_budget {G : Graph n}
    (C : G.AlternatingCore) (avoid : ¬G.ContainsC9) (S : List (Fin n)) (nd : S.Nodup)
    (typed : ∀ x ∈ S, x ∉ C.left ++ C.right ∧ 0 < G.degreeIn C.left x) :
    G.edgeCountIn S ≤ 3 * S.length := by
  apply G.edgeCountIn_le_three_of_no_eight_vertex_path S nd
  apply G.no_eight_vertex_path_of_attachment_labels avoid S C.left
  · exact fun x hx hs => (typed x hs).1 (List.mem_append_left _ hx)
  · exact fun x hx => G.exists_neighbour_of_pos_degree (typed x hx).2
  · intro u hu v hv a ha b hb edge ua vb
    exact C.same_label_of_external_edge avoid (typed u hu).1 (typed v hv).1 ha hb ua vb edge

private theorem Graph.count_active_edges {G : Graph n} (side : List (Fin n)) :
    G.edgeCountIn side = G.edgeCountIn (splitAttachmentSide (G := G) side).2 := by
  classical
  obtain ⟨perm,q,p⟩ := G.splitAttachmentSide_spec side
  let Q := (splitAttachmentSide (G := G) side).1
  let P := (splitAttachmentSide (G := G) side).2
  rw [← G.edgeCountIn_perm perm, G.edgeCountIn_append]
  have q0 : G.edgeCountIn Q = 0 := G.edgeCountIn_zero_of_stable
    (fun x hx y hy => ((q x).mp hx).2 y ((q y).mp hy).1)
  have empty := sum_map_bound Q (G.degreeIn P) 0 (fun x hx => Nat.le_of_eq
    (G.degreeIn_zero_of_no_adj (fun y hy => ((q x).mp hx).2 y ((p y).mp hy).1)))
  simp only [Nat.mul_zero] at empty
  change G.edgeCountIn Q + G.edgeCountIn P + (Q.map (G.degreeIn P)).sum = G.edgeCountIn P
  omega

private theorem Graph.AlternatingCore.no_four_edge_crossing {G : Graph n}
    (C : G.AlternatingCore) (avoid : ¬G.ContainsC9) {x u v w y a b : Fin n}
    (nd : ([y,w,v,u,x] : List (Fin n)).Nodup)
    (out : ∀ z ∈ ([y,w,v,u,x] : List (Fin n)), z ∉ C.left ++ C.right)
    (xu : G.Adj x u) (uv : G.Adj u v) (vw : G.Adj v w) (wy : G.Adj w y)
    (ha : a ∈ C.left) (hb : b ∈ C.right) (xa : G.Adj x a) (yb : G.Adj y b) : False := by
  have start : G.PathIn 1 x u [u,x] := by
    refine ⟨Graph.SimplePath.one xu,fun i => ?_⟩
    change (if i.val = 0 then x else u) ∈ [u,x]
    split <;> simp
  have p := start.appendVertex
    (List.nodup_cons.mp (List.nodup_cons.mp (List.nodup_cons.mp nd).2).2).1 uv
  have q := p.appendVertex (List.nodup_cons.mp (List.nodup_cons.mp nd).2).1 vw
  obtain ⟨P,inside⟩ := q.appendVertex (List.nodup_cons.mp nd).1 wy
  exact avoid (G.cycle_of_exterior_and_interior_paths C.nodup
    (List.mem_append_left _ ha) (List.mem_append_right _ hb) (C.disjoint a ha b hb)
    P (fun i => out _ (inside i)) (G.symmetric xa) yb
    (C.cross_paths a ha b hb 3 (by simp)).reverse (by decide) (by decide))

private theorem Graph.second_layer_side_budget {G : Graph n} (avoid : ¬G.ContainsC9)
    (A S : List (Fin n)) (nd : S.Nodup) (sep : ∀ x ∈ A, x ∉ S)
    (touch : ∀ u ∈ S, 0 < G.degreeIn A u)
    (same : ∀ u ∈ S, ∀ v ∈ S, G.Adj u v →
      ∃ x ∈ A, G.Adj u x ∧ G.Adj v x ∧ G.degreeIn A u = 1 ∧ G.degreeIn A v = 1)
    (finite : ∀ T : List (Fin n), T ⊆ S → T.Nodup → G.edgeCountIn T ≤ cycleFreeEdgeBound T.length) :
    let split := splitAttachmentSide (G := G) S
    let k := split.2.length
    G.edgeCountIn S + G.cutEdges S A ≤
      min (cycleFreeEdgeBound k) (3 * k) + k + A.length * split.1.length := by
  classical
  let split := splitAttachmentSide (G := G) S
  obtain ⟨perm,quiet,active⟩ := G.splitAttachmentSide_spec S
  have sub : split.2 ⊆ S := fun x hx => ((active x).mp hx).1
  have ndP := (List.nodup_append.mp (perm.nodup_iff.mpr nd)).2.1
  have onEdge {u v x y} (us : u ∈ split.2) (vs : v ∈ split.2) (hx : x ∈ A) (hy : y ∈ A)
      (uv : G.Adj u v) (ux : G.Adj u x) (vy : G.Adj v y) : x = y := by
    obtain ⟨w,hw,uw,vw,du,dv⟩ := same u (sub us) v (sub vs) uv
    have eqU : x = w := by
      apply Classical.byContradiction
      intro h
      have two := G.two_le_degreeIn_of_two_neighbours hx hw h ux uw
      omega
    have eqV : y = w := by
      apply Classical.byContradiction
      intro h
      have two := G.two_le_degreeIn_of_two_neighbours hy hw h vy vw
      omega
    exact eqU.trans eqV.symm
  have noPath := G.no_eight_vertex_path_of_attachment_labels avoid split.2 A
    (fun x hx hs => sep x hx (sub hs))
    (fun x hx => G.exists_neighbour_of_pos_degree (touch x (sub hx)))
    (fun _ us _ vs _ hx _ hy uv ux vy => onEdge us vs hx hy uv ux vy)
  have pe := G.edgeCountIn_le_three_of_no_eight_vertex_path split.2 ndP noPath
  have fe := finite split.2 sub ndP
  have whole : G.edgeCountIn S = G.edgeCountIn split.2 := G.count_active_edges S
  have d : ∀ x ∈ split.2, G.degreeIn A x = 1 := by
    intro x hx
    obtain ⟨xs,y,hy,xy⟩ := (active x).mp hx
    obtain ⟨_,_,_,_,one,_⟩ := same _ xs _ hy xy
    exact one
  have cut := sum_map_bound split.2 (G.degreeIn A) 1 (fun x hx => Nat.le_of_eq (d x hx))
  have hush := G.cutEdges_le_product split.1 A
  have a := G.cutEdges_perm_left perm A
  rw [G.cutEdges_append_left] at a
  change G.cutEdges split.1 A + G.cutEdges split.2 A = G.cutEdges S A at a
  change G.cutEdges split.2 A ≤ split.2.length * 1 at cut
  change G.edgeCountIn S + G.cutEdges S A ≤
    min (cycleFreeEdgeBound split.2.length) (3 * split.2.length) + split.2.length +
      A.length * split.1.length
  rw [Nat.mul_comm A.length]
  have bound := Nat.le_min.mpr ⟨fe,pe⟩
  omega

private structure Graph.ContactPartition (G : Graph n) (A B S : List (Fin n)) where
  left : List (Fin n)
  right : List (Fin n)
  rest : List (Fin n)
  perm : (left ++ right ++ rest).Perm S
  leftSpec : ∀ u, u ∈ left ↔ u ∈ S ∧ 0 < G.degreeIn A u
  rightSpec : ∀ u, u ∈ right ↔ u ∈ S ∧ 0 < G.degreeIn B u
  restSpec : ∀ u, u ∈ rest ↔ u ∈ S ∧ G.degreeIn A u = 0 ∧ G.degreeIn B u = 0

private noncomputable def Graph.partitionContacts (G : Graph n) (A B S : List (Fin n))
    (sep : ∀ u ∈ S, G.degreeIn A u = 0 ∨ G.degreeIn B u = 0) :
    G.ContactPartition A B S := by
  classical
  let l (u : Fin n) := decide (0 < G.degreeIn A u)
  let r (u : Fin n) := decide (0 < G.degreeIn B u)
  let rest := S.filter (fun u => !l u)
  let left := S.filter l
  let right := rest.filter r
  let zero := rest.filter (fun u => !r u)
  have p := List.filter_append_perm l S
  have q := List.filter_append_perm r rest
  refine ⟨left,right,zero,?_,?_,?_,?_⟩
  · have step := q.append_left left
    rw [← List.append_assoc] at step
    exact step.trans p
  · intro u
    simp [left,l]
  · intro u
    simp only [right,rest,List.mem_filter,Bool.not_eq_true',l,r,decide_eq_false_iff_not,decide_eq_true_eq]
    constructor
    · exact fun h => ⟨h.1.1,h.2⟩
    · intro ⟨hs,pos⟩
      have h := sep u hs
      exact ⟨⟨hs,fun nz => by omega⟩,pos⟩
  · intro u
    simp [zero,rest,l,r,and_comm]

private theorem Graph.AlternatingCore.no_three_edge_same_side {G : Graph n}
    (C : G.AlternatingCore) (avoid : ¬G.ContainsC9) {w u v x a : Fin n}
    (nd : ([x,v,u,w] : List (Fin n)).Nodup)
    (outside : ∀ z ∈ ([x,v,u,w] : List (Fin n)), z ∉ C.left ++ C.right)
    (wu : G.Adj w u) (uv : G.Adj u v) (vx : G.Adj v x)
    (ha : a ∈ C.left) (wa : G.Adj w a) (degree : 2 ≤ G.degreeIn C.left x) : False := by
  obtain ⟨b,hb,fresh,bx⟩ := G.exists_other_neighbour C.left_nodup degree
  have ne : a ≠ b := fresh.symm
  have start : G.PathIn 1 w u [u,w] := by
    refine ⟨Graph.SimplePath.one wu,fun i => ?_⟩
    change (if i.val = 0 then w else u) ∈ [u,w]
    split <;> simp
  have p := start.appendVertex (List.nodup_cons.mp (List.nodup_cons.mp nd).2).1 uv
  obtain ⟨P,inside⟩ := p.appendVertex (List.nodup_cons.mp nd).1 vx
  exact avoid (G.cycle_of_exterior_and_interior_paths C.nodup
    (List.mem_append_left _ ha) (List.mem_append_left _ hb) ne P
    (fun i => outside _ (inside i)) (G.symmetric wa) bx
    (C.left_paths a ha b hb ne 4 (by simp)).reverse (by decide) (by decide))

private theorem Graph.partitioned_cut_budget {G : Graph n} (W U V M N : List (Fin n))
    (ndW : W.Nodup) (nd : (M ++ N).Nodup) (sub : M ++ N ⊆ W)
    (cap : ∀ w ∈ W, G.degreeIn (U ++ V) w ≤ max U.length V.length)
    (noM : ∀ w ∈ M, ∀ u ∈ U, ¬G.Adj w u)
    (noN : ∀ w ∈ N, ∀ v ∈ V, ¬G.Adj w v) :
    G.cutEdges W (U ++ V) ≤ M.length*V.length + N.length*U.length +
      (W.length-M.length-N.length)*max U.length V.length := by
  classical
  let R := W.filter (fun w => decide (w ∉ M ++ N))
  have spec w : w ∈ R ↔ w ∈ W ∧ w ∉ M ++ N := by simp [R]
  have perm : ((M ++ N) ++ R).Perm W := by
    apply (List.perm_ext_iff_of_nodup (List.nodup_append.mpr
      ⟨nd,ndW.filter _,fun w hw r hr eq => ((spec r).mp hr).2 (eq ▸ hw)⟩) ndW).mpr
    intro w
    rw [List.mem_append,spec]
    exact ⟨fun h => h.elim (fun z => sub z) And.left,fun h => by
      by_cases hw : w ∈ M ++ N
      · exact Or.inl hw
      · exact Or.inr ⟨h,hw⟩⟩
  have len := perm.length_eq
  simp only [List.length_append] at len
  have mCap : G.cutEdges M (U ++ V) ≤ M.length * V.length := by
    apply sum_map_bound
    intro w hw
    rw [G.degreeIn_append,G.degreeIn_zero_of_no_adj (noM w hw),Nat.zero_add]
    exact G.degreeIn_le_length _ _
  have nCap : G.cutEdges N (U ++ V) ≤ N.length * U.length := by
    apply sum_map_bound
    intro w hw
    rw [G.degreeIn_append,G.degreeIn_zero_of_no_adj (noN w hw),Nat.add_zero]
    exact G.degreeIn_le_length _ _
  have rCap : G.cutEdges R (U ++ V) ≤ R.length * max U.length V.length :=
    sum_map_bound _ _ _ (fun w hw => cap w ((spec w).mp hw).1)
  rw [← G.cutEdges_perm_left perm (U ++ V),G.cutEdges_append_left,G.cutEdges_append_left,
    show W.length-M.length-N.length=R.length by omega]
  omega

private theorem Graph.AlternatingCore.second_layer_edge_budget {G : Graph n}
    (C : G.AlternatingCore) (avoid : ¬G.ContainsC9)
    (X Y S : List (Fin n)) (nd : (X ++ Y ++ S).Nodup)
    (out : ∀ u ∈ X ++ Y ++ S, u ∉ C.left ++ C.right)
    (left : ∀ x ∈ X, 2 ≤ G.degreeIn C.left x)
    (right : ∀ y ∈ Y, 2 ≤ G.degreeIn C.right y)
    (stableX : ∀ x ∈ X, ∀ y ∈ X, ¬G.Adj x y)
    (stableY : ∀ x ∈ Y, ∀ y ∈ Y, ¬G.Adj x y)
    (finite : ∀ T : List (Fin n), T ⊆ S → T.Nodup → G.edgeCountIn T ≤ cycleFreeEdgeBound T.length)
    (P : G.ContactPartition X Y S) (M N : List (Fin n)) (ndMN : (M ++ N).Nodup)
    (mnRest : M ++ N ⊆ P.rest)
    (noM : ∀ w ∈ M, ∀ u ∈ P.left, ¬G.Adj w u)
    (noN : ∀ w ∈ N, ∀ v ∈ P.right, ¬G.Adj w v) :
    let U := splitAttachmentSide (G := G) P.left
    let V := splitAttachmentSide (G := G) P.right
    let ku := U.2.length
    let kv := V.2.length
    G.edgeCountIn (X ++ Y ++ S) ≤
      X.length * Y.length + (min (cycleFreeEdgeBound ku) (3*ku) + ku + X.length * U.1.length) +
      (min (cycleFreeEdgeBound kv) (3*kv) + kv + Y.length * V.1.length) +
      U.1.length * V.1.length + cycleFreeEdgeBound P.rest.length +
      (M.length*P.right.length + N.length*P.left.length +
        (P.rest.length-M.length-N.length)*max P.left.length P.right.length) := by
  classical
  let U := P.left
  let V := P.right
  let W := P.rest
  let SU := splitAttachmentSide (G := G) U
  let SV := splitAttachmentSide (G := G) V
  have ⟨ndXY,ndS,sep⟩ := List.nodup_append.mp nd
  have ⟨ndX,ndY,xy⟩ := List.nodup_append.mp ndXY
  have ⟨ndUV,ndW,uvw⟩ := List.nodup_append.mp (P.perm.nodup_iff.mpr ndS)
  have ⟨ndU,ndV,uv⟩ := List.nodup_append.mp ndUV
  have subU : U ⊆ S := fun x hx => ((P.leftSpec x).mp hx).1
  have subV : V ⊆ S := fun x hx => ((P.rightSpec x).mp hx).1
  have subW : W ⊆ S := fun x hx => ((P.restSpec x).mp hx).1
  have outX x (hx : x ∈ X) := out x (List.mem_append_left _ (List.mem_append_left _ hx))
  have outY y (hy : y ∈ Y) := out y (List.mem_append_left _ (List.mem_append_right _ hy))
  have outS s (hs : s ∈ S) := out s (List.mem_append_right _ hs)
  have xs x (hx : x ∈ X) s (hs : s ∈ S) : x ≠ s := sep x (List.mem_append_left _ hx) s hs
  have ys y (hy : y ∈ Y) s (hs : s ∈ S) : y ≠ s := sep y (List.mem_append_right _ hy) s hs
  obtain ⟨separation,sameU,sameV⟩ := C.second_layer_contacts avoid X Y ndX ndY
    (fun x h => ⟨outX x h,left x h⟩) (fun x h => ⟨outY x h,right x h⟩)
  have contactU (z) (hz : z ∈ U) := ((P.leftSpec z).mp hz).2
  have contactV (z) (hz : z ∈ V) := ((P.rightSpec z).mp hz).2
  have sameU' u (hu : u ∈ U) v (hv : v ∈ U) :=
    sameU u v (outS u (subU hu)) (outS v (subU hv))
      (fun h => xs u h u (subU hu) rfl) (fun h => xs v h v (subU hv) rfl)
  have sameV' u (hu : u ∈ V) v (hv : v ∈ V) :=
    sameV u v (outS u (subV hu)) (outS v (subV hv))
      (fun h => ys u h u (subV hu) rfl) (fun h => ys v h v (subV hv) rfl)
  have capU := G.second_layer_side_budget avoid X U ndU (fun x hx hs => xs x hx x (subU hs) rfl)
    contactU (fun u hu v hv e => sameU' u hu v hv e (contactU u hu) (contactU v hv))
    (fun l incl nodup => finite l (fun x h => subU (incl h)) nodup)
  have capV := G.second_layer_side_budget avoid Y V ndV (fun x hx hs => ys x hx x (subV hs) rfl)
    contactV (fun u hu v hv e => sameV' u hu v hv e (contactV u hu) (contactV v hv))
    (fun l incl nodup => finite l (fun x h => subV (incl h)) nodup)
  have route {u w v} (hu : u ∈ U) (hw : w ∈ S) (hv : v ∈ V)
      (wu : w ≠ u) (wv : w ≠ v) (uw : G.Adj u w) (wvEdge : G.Adj w v) : False := by
    obtain ⟨x,hx,ux⟩ := G.exists_neighbour_of_pos_degree (contactU u hu)
    obtain ⟨y,hy,vy⟩ := G.exists_neighbour_of_pos_degree (contactV v hv)
    obtain ⟨a,ha,xa⟩ := G.exists_neighbour_of_pos_degree (by have := left x hx; omega : 0 < G.degreeIn C.left x)
    obtain ⟨b,hb,yb⟩ := G.exists_neighbour_of_pos_degree (by have := right y hy; omega : 0 < G.degreeIn C.right y)
    have ndPath : ([y,v,w,u,x] : List (Fin n)).Nodup := by
      simp [ys y hy v (subV hv),ys y hy w hw,ys y hy u (subU hu),(xy x hx y hy).symm,
        wv.symm,(uv u hu v hv).symm,(xs x hx v (subV hv)).symm,wu,
        (xs x hx w hw).symm,(xs x hx u (subU hu)).symm]
    apply C.no_four_edge_crossing avoid ndPath _ (G.symmetric ux) uw wvEdge vy ha hb xa yb
    intro z hz
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl | rfl | rfl | rfl | rfl
    · exact outY _ hy
    · exact outS _ (subV hv)
    · exact outS _ hw
    · exact outS _ (subU hu)
    · exact outX _ hx
  have activeU {u v} (hu : u ∈ U) (hv : v ∈ V) (act : ∃ t ∈ U, G.Adj u t) :
      ¬G.Adj u v := by
    intro edge
    obtain ⟨t,ht,ut⟩ := act
    exact route ht (subU hu) hv (fun eq => G.loopless _ (eq ▸ ut)) (uv _ hu _ hv) (G.symmetric ut) edge
  have activeV {u v} (hu : u ∈ U) (hv : v ∈ V) (act : ∃ t ∈ V, G.Adj v t) :
      ¬G.Adj u v := by
    intro edge
    obtain ⟨t,ht,vt⟩ := act
    exact route hu (subV hv) ht (uv _ hu _ hv).symm (fun eq => G.loopless _ (eq ▸ vt)) edge vt
  obtain ⟨up,_,ua⟩ := G.splitAttachmentSide_spec U
  obtain ⟨vp,_,va⟩ := G.splitAttachmentSide_spec V
  have noFromActive : G.cutEdges SU.2 V = 0 :=
    G.cutEdges_zero (fun u hu v hv =>
      activeU ((ua u).mp hu).1 hv ((ua u).mp hu).2)
  have noIntoActive : G.cutEdges SU.1 SV.2 = 0 :=
    G.cutEdges_zero (fun u hu v hv =>
      activeV ((up.mem_iff).mp (List.mem_append_left _ hu)) ((va v).mp hv).1 ((va v).mp hv).2)
  have crossUV : G.cutEdges U V ≤ SU.1.length * SV.1.length := by
    rw [← G.cutEdges_perm_left up V,G.cutEdges_append_left,noFromActive,Nat.add_zero]
    rw [← G.cutEdges_perm_right vp SU.1,G.cutEdges_append_right,noIntoActive,Nat.add_zero]
    exact G.cutEdges_le_product _ _
  have oneSide : ∀ w ∈ W, G.degreeIn (U ++ V) w ≤ max U.length V.length := by
    intro w hw
    rw [G.degreeIn_append]
    have dw : G.degreeIn U w = 0 ∨ G.degreeIn V w = 0 := by
      by_cases h : G.degreeIn U w = 0
      · exact Or.inl h
      · right
        obtain ⟨u,hu,wu⟩ := G.exists_neighbour_of_pos_degree (by omega : 0 < G.degreeIn U w)
        apply G.degreeIn_zero_of_no_adj
        intro v hv wv
        exact route hu (subW hw) hv (fun eq => uvw u (List.mem_append_left _ hu) w hw eq.symm)
          (fun eq => uvw v (List.mem_append_right _ hv) w hw eq.symm) (G.symmetric wu) wv
    rcases dw with h | h
    · rw [h,Nat.zero_add]
      exact Nat.le_trans (G.degreeIn_le_length _ _) (Nat.le_max_right _ _)
    · rw [h,Nat.add_zero]
      exact Nat.le_trans (G.degreeIn_le_length _ _) (Nat.le_max_left _ _)
  have capW := G.partitioned_cut_budget W U V M N ndW ndMN mnRest oneSide noM noN
  have noVX : G.cutEdges V X = 0 := G.cutEdges_zero (fun v hv x hx =>
    G.no_adj_of_degreeIn_zero ((separation v (outS v (subV hv))).resolve_right (by
      have := contactV v hv; omega)) hx)
  have noUY : G.cutEdges U Y = 0 := G.cutEdges_zero (fun u hu y hy =>
    G.no_adj_of_degreeIn_zero ((separation u (outS u (subU hu))).resolve_left (by
      have := contactU u hu; omega)) hy)
  have noWX : G.cutEdges W X = 0 := G.cutEdges_zero (fun w hw x hx =>
    G.no_adj_of_degreeIn_zero ((P.restSpec w).mp hw).2.1 hx)
  have noWY : G.cutEdges W Y = 0 := G.cutEdges_zero (fun w hw y hy =>
    G.no_adj_of_degreeIn_zero ((P.restSpec w).mp hw).2.2 hy)
  have cutXY := G.cutEdges_le_product X Y
  have eW := finite W subW ndW
  have pS : (U ++ V ++ W).Perm S := P.perm
  have eS : G.edgeCountIn S = G.edgeCountIn U + G.edgeCountIn V + G.edgeCountIn W +
    G.cutEdges U V + G.cutEdges W (U ++ V) := by
    rw [← G.edgeCountIn_perm pS,G.edgeCountIn_join,G.edgeCountIn_join,
      G.cutEdges_comm (U ++ V) W]
    omega
  have cSX : G.cutEdges S X = G.cutEdges U X := by
    rw [← G.cutEdges_perm_left pS X,G.cutEdges_append_left,G.cutEdges_append_left,noVX,noWX]
    omega
  have cSY : G.cutEdges S Y = G.cutEdges V Y := by
    rw [← G.cutEdges_perm_left pS Y,G.cutEdges_append_left,G.cutEdges_append_left,noUY,noWY]
    omega
  change G.edgeCountIn (X ++ Y ++ S) ≤
    X.length * Y.length + (min (cycleFreeEdgeBound SU.2.length) (3 * SU.2.length) + SU.2.length + X.length * SU.1.length) +
    (min (cycleFreeEdgeBound SV.2.length) (3 * SV.2.length) + SV.2.length + Y.length * SV.1.length) +
    SU.1.length * SV.1.length + cycleFreeEdgeBound W.length +
    (M.length*V.length + N.length*U.length + (W.length-M.length-N.length)*max U.length V.length)
  rw [G.edgeCountIn_join,G.edgeCountIn_join,G.edgeCountIn_zero_of_stable stableX,
    G.edgeCountIn_zero_of_stable stableY,G.cutEdges_comm (X ++ Y) S,G.cutEdges_append_right,cSX,cSY,eS]
  change G.edgeCountIn U + G.cutEdges U X ≤
    min (cycleFreeEdgeBound SU.2.length) (3 * SU.2.length) + SU.2.length + X.length * SU.1.length at capU
  change G.edgeCountIn V + G.cutEdges V Y ≤
    min (cycleFreeEdgeBound SV.2.length) (3 * SV.2.length) + SV.2.length + Y.length * SV.1.length at capV
  omega

private noncomputable def multipleAttachments {G : Graph n} (side anchors : List (Fin n)) :
    List (Fin n) := by
  classical
  exact side.filter fun x => decide (2 ≤ G.degreeIn anchors x)

private noncomputable def singleAttachments {G : Graph n} (side anchors : List (Fin n)) :
    List (Fin n) := by
  classical
  exact side.filter fun x => !decide (2 ≤ G.degreeIn anchors x)

private theorem attachmentMultiplicitySpec {G : Graph n} (side anchors : List (Fin n)) :
    ((multipleAttachments (G := G) side anchors) ++
      (singleAttachments (G := G) side anchors)).Perm side := by
  classical
  exact List.filter_append_perm _ side

private theorem Graph.nonisolated_count_ne_one {G : Graph n} (L : List (Fin n)) : (splitAttachmentSide (G := G) L).2.length ≠ 1 := by
  intro len
  obtain ⟨_,_,active⟩ := G.splitAttachmentSide_spec L
  let S := (splitAttachmentSide (G := G) L).2
  have notEmpty : S ≠ [] := by
    intro h
    have e : S.length = 1 := len
    simp [h] at e
  obtain ⟨x,hx⟩ := List.exists_mem_of_ne_nil S notEmpty
  obtain ⟨hxL,y,hyL,xy⟩ := (active x).mp hx
  have hy : y ∈ S := (active y).mpr ⟨hyL,x,hxL,G.symmetric xy⟩
  obtain ⟨k,hk,eqx⟩ := List.mem_iff_getElem.mp hx
  obtain ⟨l,hl,eqy⟩ := List.mem_iff_getElem.mp hy
  have one : S.length = 1 := len
  obtain rfl : k = l := by omega
  exact G.loopless x ((eqy.symm.trans eqx) ▸ xy)

private def layerBudget (x y u v k l w p q : Nat) : Nat :=
  x*y + (min (cycleFreeEdgeBound k) (3*k) + k + x*(u-k)) +
    (min (cycleFreeEdgeBound l) (3*l) + l + y*(v-l)) +
    (u-k)*(v-l) + cycleFreeEdgeBound w + (p*v + q*u + (w-p-q)*max u v)

private theorem Graph.stable_slack {G : Graph n} (indep : ¬G.HasIndependentSet 13)
    (I J : List (Fin n)) (ndI : I.Nodup) (ndJ : J.Nodup)
    (disjoint : ∀ x ∈ I, x ∉ J)
    (stI : ∀ x ∈ I, ∀ y ∈ I, ¬G.Adj x y) (stJ : ∀ x ∈ J, ∀ y ∈ J, ¬G.Adj x y)
    (across : ∀ x ∈ I, ∀ y ∈ J, ¬G.Adj x y) : I.length + J.length ≤ 12 := by
  apply Classical.byContradiction
  intro bad
  refine indep (G.hasIndependentSet_of_list (I ++ J) ?_ ?_ ?_)
  · exact List.nodup_append.mpr ⟨ndI,ndJ,fun x hx y hy ne => disjoint x hx (ne ▸ hy)⟩
  · rw [List.length_append]
    omega
  · intro x hx y hy
    rcases List.mem_append.mp hx with ix | jx <;> rcases List.mem_append.mp hy with iy | jy
    · exact stI x ix y iy
    · exact across x ix y jy
    · exact fun e => across y iy x jx (G.symmetric e)
    · exact stJ x jx y jy

private theorem Graph.size_le_five_of_pairwise_adj {G : Graph n} (noSix : ¬ G.ContainsClique 6)
    (Z : List (Fin n)) (ndZ : Z.Nodup) (edges : ∀ u ∈ Z, ∀ v ∈ Z, u ≠ v → G.Adj u v) :
    Z.length ≤ 5 := by
  apply Classical.byContradiction
  intro large
  let f (i : Fin 6) := inList Z ⟨i.val,by have := i.isLt; omega⟩
  have inj : Function.Injective f := fun i j eq => Fin.ext (congrArg (fun k : Fin Z.length => k.val) (inList_injective Z ndZ eq))
  exact noSix ⟨f,inj,fun i j ne => edges _ (inList_mem _ _) _ (inList_mem _ _) (fun h => ne (inj h))⟩

private def verticesWithSlack (n slack : Nat) : Nat :=
  if slack = 0 then 0 else if slack = 1 then 5 else n

private theorem Graph.length_le_of_stable_slack {G : Graph n}
    (I : List (Fin n)) (nd : I.Nodup) (slack : Nat)
    (bounds : ∀ S : List (Fin n), S ⊆ I → S.Nodup →
      (∀ u ∈ S, ∀ v ∈ S, ¬G.Adj u v) → S.length ≤ slack)
    (noSix : ¬G.ContainsClique 6) : I.length ≤ verticesWithSlack n slack := by
  unfold verticesWithSlack
  split
  · rename_i zero
    apply Nat.le_zero.mpr
    apply List.length_eq_zero_iff.mpr
    apply Classical.byContradiction
    intro ne
    obtain ⟨x,hx⟩ := List.exists_mem_of_ne_nil I ne
    have cap := bounds [x] (fun y hy => (List.mem_singleton.mp hy).symm ▸ hx) (by simp)
      (by intro u hu v hv; simp only [List.mem_singleton] at hu hv; subst u; subst v; exact G.loopless _)
    simp [zero] at cap
  · split
    · rename_i one
      apply G.size_le_five_of_pairwise_adj noSix I nd
      intro x hx y hy ne
      apply Classical.byContradiction
      intro off
      have cap := bounds [x,y] (by
        intro u hu
        simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
        rcases hu with rfl | rfl <;> assumption) (by simp [ne])
        (by
          intro u hu v hv
          simp only [List.mem_cons,List.not_mem_nil,or_false] at hu hv
          rcases hu with rfl | rfl <;> rcases hv with rfl | rfl
          · exact G.loopless _
          · exact off
          · exact fun e => off (G.symmetric e)
          · exact G.loopless _)
      simp [one] at cap
    · simpa only [List.length_finRange] using
        nd.length_le_of_subset (show I ⊆ List.finRange n from fun u _ => List.mem_finRange u)

private theorem Graph.length_slack_after_prefix {G : Graph n}
    (indep : ¬G.HasIndependentSet 13) (I J : List (Fin n)) (ndI : I.Nodup)
    (disj : ∀ x ∈ I, x ∉ J) (stable : ∀ u ∈ I, ∀ v ∈ I, ¬G.Adj u v)
    (absent : ∀ u ∈ I, ∀ v ∈ J, ¬G.Adj u v) :
    ∀ S : List (Fin n), S ⊆ J → S.Nodup →
      (∀ u ∈ S, ∀ v ∈ S, ¬G.Adj u v) → S.length ≤ 12-I.length := by
  intro S incl nd st
  have cap := G.stable_slack indep I S ndI nd (fun u hu h => disj u hu (incl h))
    stable st (fun u hu v hv => absent u hu v (incl hv))
  omega

private theorem Graph.AlternatingCore.unreached_vertices_independence {G : Graph n} {C : G.AlternatingCore}
    (P : G.ExteriorClasses C) (avoid : ¬G.ContainsC9) (indep : ¬G.HasIndependentSet 13)
    (X : List (Fin n)) (ndX : X.Nodup)
    (sub : X ⊆ P.left) (stableX : ∀ x ∈ X, ∀ y ∈ X, ¬G.Adj x y)
    (S : List (Fin n)) (ndS : S.Nodup) (inS : S ⊆ P.unattached)
    (unreached : ∀ u ∈ S, G.degreeIn X u = 0)
    (stableS : ∀ u ∈ S, ∀ v ∈ S, ¬G.Adj u v) :
    S.length ≤ 12 - C.right.length - X.length := by
  classical
  let L := C.right ++ X
  have off x (hx : x ∈ X) : G.degreeIn C.right x = 0 :=
    C.degree_zero_on_opposite avoid (P.typesLeft x (sub hx)).1 (P.typesLeft x (sub hx)).2
  have ndL : L.Nodup := List.nodup_append.mpr ⟨C.right_nodup,ndX,fun u hu x hx eq =>
    (P.typesLeft x (sub hx)).1 (List.mem_append_right _ (eq ▸ hu))⟩
  have stable u (hu : u ∈ L) v (hv : v ∈ L) : ¬G.Adj u v := by
    rcases List.mem_append.mp hu with c | x <;> rcases List.mem_append.mp hv with c' | x'
    · exact C.right_stable _ c _ c'
    · exact fun e => G.no_adj_of_degreeIn_zero (off v x') c (G.symmetric e)
    · exact G.no_adj_of_degreeIn_zero (off u x) c'
    · exact stableX u x v x'
  have ndP := P.perm.nodup_iff.mp C.exterior_partition.1
  have disj u (hu : u ∈ L) (uz : u ∈ S) : False := by
    rcases List.mem_append.mp hu with hc | hx
    · exact (P.typesZ u (inS uz)).1 (List.mem_append_right _ hc)
    · exact (List.nodup_append.mp ndP).2.2 u (List.mem_append_left _ (sub hx)) u (inS uz) rfl
  have noEdges u (hu : u ∈ L) v (hv : v ∈ S) : ¬G.Adj u v := by
    rcases List.mem_append.mp hu with hc | hx
    · exact fun e => G.no_adj_of_degreeIn_zero (P.typesZ v (inS hv)).2.2 hc (G.symmetric e)
    · exact fun e => G.no_adj_of_degreeIn_zero (unreached v hv) hx (G.symmetric e)
  have bounds := G.length_slack_after_prefix indep L S ndL disj stable noEdges
  simpa only [L,List.length_append,← Nat.sub_sub] using bounds S (fun _ h => h) ndS stableS

private theorem Graph.AlternatingCore.unreached_vertices_bound {G : Graph n} {C : G.AlternatingCore}
    (P : G.ExteriorClasses C) (avoid : ¬G.ContainsC9) (indep : ¬G.HasIndependentSet 13)
    (nd : P.unattached.Nodup) (X : List (Fin n)) (ndX : X.Nodup)
    (sub : X ⊆ P.left) (stableX : ∀ x ∈ X, ∀ y ∈ X, ¬G.Adj x y)
    (noSix : ¬G.ContainsClique 6) :
    ((P.unattached).filter (fun z => decide (G.degreeIn X z = 0))).length ≤
      verticesWithSlack n (12 - C.right.length - X.length) := by
  classical
  let Z := P.unattached.filter (fun z => decide (G.degreeIn X z = 0))
  have flag u (hu : u ∈ Z) : u ∈ P.unattached ∧ G.degreeIn X u = 0 := by simpa [Z] using hu
  apply G.length_le_of_stable_slack Z (nd.filter _) _ _ noSix
  intro S incl ndS st
  exact C.unreached_vertices_independence P avoid indep X ndX sub stableX
    S ndS (fun x h => (flag x (incl h)).1) (fun x h => (flag x (incl h)).2) st

/-- The vertices of the new layer that lie in the unlabelled class
account for at least the layer size minus the number of single contacts.
Its isolated vertices lie in a stable set. If the available independence
is one and the class has two vertices, both are nonisolated. -/
private theorem Graph.layer_nonisolated_lower_bound {G : Graph n}
    (U J Z : List (Fin n)) (ndU : U.Nodup) (cover : U ⊆ J ++ Z) (slack : Nat)
    (bounds : ∀ S : List (Fin n), S ⊆ U → S ⊆ Z → S.Nodup →
      (∀ u ∈ S, ∀ v ∈ S, ¬G.Adj u v) → S.length ≤ slack) :
    let k := (splitAttachmentSide (G := G) U).2.length
    U.length-J.length ≤ k+slack ∧ (slack=1 → 2 ≤ U.length-J.length → U.length-J.length ≤ k) := by
  classical
  let A := splitAttachmentSide (G := G) U
  obtain ⟨part,aq,aa⟩ := G.splitAttachmentSide_spec U
  let W := U.filter (fun x => decide (x ∈ Z))
  let Q := A.1.filter (fun x => decide (x ∈ Z))
  have wSpec x : x ∈ W ↔ x ∈ U ∧ x ∈ Z := by simp [W]
  have qSpec x : x ∈ Q ↔ x ∈ A.1 ∧ x ∈ Z := by simp [Q]
  let unl (x : Fin n) := decide (x ∈ Z)
  have ws := (List.filter_append_perm unl U).length_eq
  simp only [List.length_append] at ws
  have outside := (show (U.filter (fun x => !unl x)).Nodup from ndU.filter _).length_le_of_subset (l₂ := J) (fun x hx => by
    have off : x ∈ U ∧ x ∉ Z := by simpa [unl] using hx
    exact (List.mem_append.mp (cover off.1)).resolve_right off.2)
  have least : U.length - J.length ≤ W.length := by
    change W.length + _ = _ at ws
    omega
  have ndA := List.nodup_append.mp (part.nodup_iff.mpr ndU)
  have c1 := bounds Q (fun x hx => ((aq x).mp ((qSpec x).mp hx).1).1)
    (fun x hx => ((qSpec x).mp hx).2) (ndA.1.filter _)
    (fun u hu v hv => ((aq u).mp ((qSpec u).mp hu).1).2 v ((aq v).mp ((qSpec v).mp hv).1).1)
  have sub : W ⊆ Q ++ A.2 := by
    intro x hx
    obtain ⟨xu,xz⟩ := (wSpec x).mp hx
    rcases List.mem_append.mp (part.mem_iff.mpr xu) with hi | ha
    · exact List.mem_append_left _ ((qSpec x).mpr ⟨hi,xz⟩)
    · exact List.mem_append_right _ ha
  have compare := (show W.Nodup from ndU.filter _).length_le_of_subset sub
  change W.length ≤ _ at compare
  rw [List.length_append] at compare
  change U.length-J.length ≤ A.2.length+slack ∧ _
  refine ⟨by omega,fun one enough => ?_⟩
  have everyone : W ⊆ A.2 := by
    intro x hx
    rcases List.mem_append.mp (sub hx) with quiet | active
    · have wx (w) (h : w ∈ W) : w ∈ U := ((wSpec w).mp h).1
      obtain ⟨y,hy,ne⟩ := find_outside (xs := W) (used := [x]) (ndU.filter _)
        (by simp; omega)
      have different : x ≠ y := fun h => ne (by simp [h])
      have off := ((aq x).mp ((qSpec x).mp quiet).1).2 y (wx y hy)
      have check := bounds [x,y] (by
        intro t ht
        simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
        rcases ht with rfl | rfl
        · exact wx _ hx
        · exact wx _ hy)
        (by
          intro t ht
          simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
          rcases ht with rfl | rfl
          · exact ((wSpec _).mp hx).2
          · exact ((wSpec _).mp hy).2)
        (by simp [different])
        (by
          intro u hu v hv
          simp only [List.mem_cons,List.not_mem_nil,or_false] at hu hv
          rcases hu with rfl | rfl <;> rcases hv with rfl | rfl
          · exact G.loopless _
          · exact off
          · exact fun e => off (G.symmetric e)
          · exact G.loopless _)
      simp [one] at check
    · exact active
  have cc := (show W.Nodup from ndU.filter _).length_le_of_subset everyone
  change U.length-J.length ≤ A.2.length
  omega

private theorem Graph.AlternatingCore.exterior_layer_profile {G : Graph n}
    {C : G.AlternatingCore} (P : G.ExteriorClasses C) (avoid : ¬G.ContainsC9) (indep : ¬G.HasIndependentSet 13)
    (finite : ∀ T : List (Fin n), T ⊆ coreExterior C → T.Nodup →
      G.edgeCountIn T ≤ cycleFreeEdgeBound T.length) :
    let A := splitAttachmentSide (G := G) P.left
    let B := splitAttachmentSide (G := G) P.right
    let X := multipleAttachments (G := G) A.1 C.left
    let Y := multipleAttachments (G := G) B.1 C.right
    let x := X.length
    let y := Y.length
    let i := A.1.length - x
    let j := B.1.length - y
    let z := P.unattached.length
    ∃ u v k l w : Nat,
      u ≤ (if x = 0 then 0 else j + z) ∧ v ≤ (if y = 0 then 0 else i + z) ∧
      (u-j)+(v-i) ≤ z ∧ w+u+v = i+j+A.2.length+B.2.length+z ∧
      k ≤ u ∧ l ≤ v ∧ k ≠ 1 ∧ l ≠ 1 ∧
      (¬G.ContainsClique 6 →
        z ≤ u + verticesWithSlack n (12-C.right.length-x) ∧
        z ≤ v + verticesWithSlack n (12-C.left.length-y)) ∧
      (u-j ≤ k+(12-C.left.length-y) ∧
        ((12-C.left.length-y)=1 → 2 ≤ u-j → u-j ≤ k)) ∧
      (v-i ≤ l+(12-C.right.length-x) ∧
        ((12-C.right.length-x)=1 → 2 ≤ v-i → v-i ≤ l)) ∧
      G.edgeCountIn (coreExterior C) ≤ layerBudget x y u v k l w A.2.length B.2.length := by
  classical
  let A := splitAttachmentSide (G := G) P.left
  let B := splitAttachmentSide (G := G) P.right
  let X := multipleAttachments (G := G) A.1 C.left
  let Y := multipleAttachments (G := G) B.1 C.right
  let I := singleAttachments (G := G) A.1 C.left
  let J := singleAttachments (G := G) B.1 C.right
  let S := I ++ (J ++ (A.2 ++ B.2)) ++ P.unattached
  have xp : (X ++ I).Perm A.1 := attachmentMultiplicitySpec A.1 C.left
  have yp : (Y ++ J).Perm B.1 := attachmentMultiplicitySpec B.1 C.right
  obtain ⟨ap,aq,aa⟩ := G.splitAttachmentSide_spec P.left
  obtain ⟨bp,bq,ba⟩ := G.splitAttachmentSide_spec P.right
  have parts : (X ++ Y ++ S).Perm (coreExterior C) := by
    have aperm := (xp.append_right A.2).trans ap
    have bperm := (yp.append_right B.2).trans bp
    refine List.Perm.trans ?_ ((aperm.append bperm).append_right P.unattached |>.trans P.perm.symm)
    have s1 := (List.perm_append_comm (l₁ := Y) (l₂ := I)).append_right
      (J ++ A.2 ++ B.2 ++ P.unattached)
    have s2 := (List.perm_append_comm (l₁ := Y ++ J) (l₂ := A.2)).append_right
      (B.2 ++ P.unattached)
    simpa only [S,List.append_assoc] using (s1.trans
      (show (I ++ Y ++ (J ++ A.2 ++ B.2 ++ P.unattached)).Perm
        (I ++ (A.2 ++ (Y ++ J)) ++ (B.2 ++ P.unattached)) by
          simpa only [List.append_assoc] using s2.append_left I)).append_left X
  have nd := parts.nodup_iff.mpr C.exterior_partition.1
  have ndS := (List.nodup_append.mp nd).2.1
  have xSpec (w) : w ∈ X ↔ w ∈ A.1 ∧ 2 ≤ G.degreeIn C.left w := by simp [X,multipleAttachments]
  have ySpec (w) : w ∈ Y ↔ w ∈ B.1 ∧ 2 ≤ G.degreeIn C.right w := by simp [Y,multipleAttachments]
  have xL x (hx : x ∈ X) : x ∈ P.left := ((aq x).mp ((xSpec x).mp hx).1).1
  have yR y (hy : y ∈ Y) : y ∈ P.right := ((bq y).mp ((ySpec y).mp hy).1).1
  have iL x (hx : x ∈ I) : x ∈ P.left := ((aq x).mp (List.mem_filter.mp hx).1).1
  have jR y (hy : y ∈ J) : y ∈ P.right := ((bq y).mp (List.mem_filter.mp hy).1).1
  have out x (hx : x ∈ X ++ Y ++ S) := (mem_coreExterior C x).mp (parts.mem_iff.mp hx)
  have xTyping x (hx : x ∈ X) : x ∉ C.left ++ C.right ∧ 2 ≤ G.degreeIn C.left x := ⟨(P.typesLeft x (xL x hx)).1,((xSpec x).mp hx).2⟩
  have yTyping y (hy : y ∈ Y) : y ∉ C.left ++ C.right ∧ 2 ≤ G.degreeIn C.right y := ⟨(P.typesRight y (yR y hy)).1,((ySpec y).mp hy).2⟩
  obtain ⟨sep,_,_⟩ := C.second_layer_contacts avoid X Y
    (List.nodup_append.mp (List.nodup_append.mp nd).1).1
    (List.nodup_append.mp (List.nodup_append.mp nd).1).2.1 xTyping yTyping
  let T := G.partitionContacts X Y S (fun w hw => sep w (out w (List.mem_append_right _ hw)))
  have xStable x (hx : x ∈ X) y (hy : y ∈ P.left) : ¬G.Adj x y :=
    ((aq x).mp ((xSpec x).mp hx).1).2 y hy
  have yStable y (hy : y ∈ Y) x (hx : x ∈ P.right) : ¬G.Adj y x :=
    ((bq y).mp ((ySpec y).mp hy).1).2 x hx
  have rightTyped x (hx : x ∈ P.right) :
      x ∉ C.swap.left ++ C.swap.right ∧ 0 < G.degreeIn C.swap.left x :=
    ⟨(C.swap_outside x).mpr (P.typesRight x hx).1,(P.typesRight x hx).2⟩
  have leftTyped x (hx : x ∈ P.left) :
      x ∉ C.swap.left ++ C.swap.right ∧ 0 < G.degreeIn C.swap.right x :=
    ⟨(C.swap_outside x).mpr (P.typesLeft x hx).1,(P.typesLeft x hx).2⟩
  have touchX u (hu : u ∈ T.left) : u ∈ J ++ P.unattached := by
    obtain ⟨hS,pos⟩ := (T.leftSpec u).mp hu
    obtain ⟨x,hx,ux⟩ := G.exists_neighbour_of_pos_degree pos
    simp only [S,List.mem_append] at hS
    rcases hS with (i | j | ap | bp) | z
    · exact False.elim (xStable x hx u (iL u i) (G.symmetric ux))
    · exact List.mem_append_left _ j
    · exact False.elim (xStable x hx u ((aa u).mp ap).1 (G.symmetric ux))
    · exact False.elim (C.swap.no_active_cross_edges avoid rightTyped leftTyped
        ((ba u).mp bp).1 (xL x hx) ((ba u).mp bp).2 ux)
    · exact List.mem_append_right _ z
  have touchY v (hv : v ∈ T.right) : v ∈ I ++ P.unattached := by
    obtain ⟨hS,pos⟩ := (T.rightSpec v).mp hv
    obtain ⟨y,hy,vy⟩ := G.exists_neighbour_of_pos_degree pos
    simp only [S,List.mem_append] at hS
    rcases hS with (i | j | ap | bp) | z
    · exact List.mem_append_left _ i
    · exact False.elim (yStable y hy v (jR v j) (G.symmetric vy))
    · exact False.elim (C.no_active_cross_edges avoid P.typesLeft P.typesRight
        ((aa v).mp ap).1 (yR y hy) ((aa v).mp ap).2 vy)
    · exact False.elim (yStable y hy v ((ba v).mp bp).1 (G.symmetric vy))
    · exact List.mem_append_right _ z
  have d := T.perm.nodup_iff.mpr ndS
  have ndU := (List.nodup_append.mp (List.nodup_append.mp d).1).1
  have ndV := (List.nodup_append.mp (List.nodup_append.mp d).1).2.1
  have Ushape : T.left.length ≤ (if X.length = 0 then 0 else J.length+P.unattached.length) := by
    split
    · rename_i zero
      have h : T.left = [] := by
        apply Classical.byContradiction
        intro ne
        obtain ⟨u,hu⟩ := List.exists_mem_of_ne_nil T.left ne
        obtain ⟨x,hx,_⟩ := G.exists_neighbour_of_pos_degree ((T.leftSpec u).mp hu).2
        have := List.length_pos_of_mem hx
        omega
      simp [h]
    · simpa only [List.length_append] using ndU.length_le_of_subset touchX
  have Vshape : T.right.length ≤ (if Y.length = 0 then 0 else I.length+P.unattached.length) := by
    split
    · rename_i zero
      have h : T.right = [] := by
        apply Classical.byContradiction
        intro ne
        obtain ⟨v,hv⟩ := List.exists_mem_of_ne_nil T.right ne
        obtain ⟨y,hy,_⟩ := G.exists_neighbour_of_pos_degree ((T.rightSpec v).mp hv).2
        have := List.length_pos_of_mem hy
        omega
      simp [h]
    · simpa only [List.length_append] using ndV.length_le_of_subset touchY
  have UVsize : T.left.length + T.right.length ≤ J.length + I.length + P.unattached.length := by
    have sub : T.left ++ T.right ⊆ (J ++ I) ++ P.unattached := by
      intro x hx
      rcases List.mem_append.mp hx with ul | vr
      · exact (List.mem_append.mp (touchX x ul)).elim
          (fun h => List.mem_append_left _ (List.mem_append_left _ h)) (List.mem_append_right _)
      · exact (List.mem_append.mp (touchY x vr)).elim
          (fun h => List.mem_append_left _ (List.mem_append_right _ h)) (List.mem_append_right _)
    simpa only [List.length_append] using (List.nodup_append.mp d).1.length_le_of_subset sub
  have activeInS (w) (hw : w ∈ A.2 ++ B.2) : w ∈ S := by
    unfold S
    exact List.mem_append_left _ (List.mem_append_right _ (List.mem_append_right _ hw))
  have activeRest : A.2 ++ B.2 ⊆ T.rest := by
    intro w hw
    have ws := activeInS w hw
    rcases List.mem_append.mp (T.perm.mem_iff.mpr ws) with h | h
    · have off (v) : v ∈ J ++ P.unattached → v ∉ A.2 ++ B.2 := by
        intro vj ab
        have sides := List.nodup_append.mp ndS
        change (I ++ (J ++ (A.2 ++ B.2)) ++ P.unattached).Nodup at ndS
        rcases List.mem_append.mp vj with jv | zv
        · have inside := (List.nodup_append.mp sides.1).2.1
          exact (List.nodup_append.mp inside).2.2 _ jv _ ab rfl
        · exact sides.2.2 _ (List.mem_append_right _ (List.mem_append_right _ ab)) _ zv rfl
      rcases List.mem_append.mp h with u | v
      · exact False.elim (off w (touchX w u) hw)
      · have uj := touchY w v
        rcases List.mem_append.mp uj with iw | zw
        · have sides := List.nodup_append.mp ndS
          exact False.elim ((List.nodup_append.mp sides.1).2.2 w iw w
            (List.mem_append_right _ hw) rfl)
        · have sides := List.nodup_append.mp ndS
          exact False.elim (sides.2.2 w (List.mem_append_right _ (List.mem_append_right _ hw)) w zw rfl)
    · exact h
  have activeND : (A.2 ++ B.2).Nodup :=
    (List.nodup_append.mp (List.nodup_append.mp (List.nodup_append.mp ndS).1).2.1).2.1
  have noFromActive (D : G.AlternatingCore) (L M E : List (Fin n))
      (lType : ∀ w ∈ L, w ∉ D.left ++ D.right ∧ 0 < G.degreeIn D.left w)
      (mType : ∀ x ∈ M, x ∉ D.left ++ D.right ∧ 2 ≤ G.degreeIn D.left x)
      (quiet : ∀ x ∈ M, ∀ w ∈ L, ¬G.Adj x w)
      (eType : ∀ v ∈ E, v ∉ D.left ++ D.right ∧ 0 < G.degreeIn M v)
      (eDisj : ∀ v ∈ E, v ∉ L ∧ v ∉ M) :
      ∀ u ∈ (splitAttachmentSide (G := G) L).2, ∀ v ∈ E, ¬G.Adj u v := by
    intro u hu v hv uv
    obtain ⟨ul,w,wl,uw⟩ := (G.splitAttachmentSide_spec L).2.2 u |>.mp hu
    obtain ⟨x,xm,vx⟩ := G.exists_neighbour_of_pos_degree (eType v hv).2
    obtain ⟨a,ha,wa⟩ := G.exists_neighbour_of_pos_degree (lType w wl).2
    have uvNe : u ≠ v := fun h => (eDisj v hv).1 (h ▸ ul)
    have wv : w ≠ v := fun h => (eDisj v hv).1 (h ▸ wl)
    have xu : x ≠ u := fun h => quiet x xm w wl (h.symm ▸ uw)
    have xw : x ≠ w := fun h => quiet x xm u ul (h.symm ▸ G.symmetric uw)
    have xv : x ≠ v := fun h => (eDisj v hv).2 (h ▸ xm)
    have un : u ≠ w := fun h => G.loopless w (h ▸ uw)
    apply D.no_three_edge_same_side avoid (by simp [xv,xu,xw,uvNe.symm,wv.symm,un]) _
      (G.symmetric uw) uv vx ha wa (mType x xm).2
    intro z hz
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl | rfl | rfl | rfl
    · exact (mType _ xm).1
    · exact (eType _ hv).1
    · exact (lType _ ul).1
    · exact (lType _ wl).1
  have leftDisj (v) (hv : v ∈ T.left) : v ∉ P.left ∧ v ∉ X := by
    have off : v ∉ P.left := by
      intro l
      obtain ⟨x,hx,vx⟩ := G.exists_neighbour_of_pos_degree ((T.leftSpec v).mp hv).2
      exact xStable x hx v l (G.symmetric vx)
    exact ⟨off,fun h => off (xL v h)⟩
  have rightDisj (v) (hv : v ∈ T.right) : v ∉ P.right ∧ v ∉ Y := by
    have off : v ∉ P.right := by
      intro r
      obtain ⟨y,hy,vy⟩ := G.exists_neighbour_of_pos_degree ((T.rightSpec v).mp hv).2
      exact yStable y hy v r (G.symmetric vy)
    exact ⟨off,fun h => off (yR v h)⟩
  have caps := C.second_layer_edge_budget avoid X Y S nd out
    (fun x hx => (xTyping x hx).2) (fun y hy => (yTyping y hy).2)
    (fun x hx y hy => xStable x hx y (xL y hy)) (fun x hx y hy => yStable x hx y (yR y hy))
    (fun l incl nl => finite l (fun x h => parts.mem_iff.mp (List.mem_append_right _ (incl h))) nl)
    T A.2 B.2 activeND activeRest
    (noFromActive C P.left X T.left P.typesLeft xTyping
      xStable
      (fun v hv => ⟨out v (List.mem_append_right _ ((T.leftSpec v).mp hv).1),
        ((T.leftSpec v).mp hv).2⟩) leftDisj)
    (noFromActive C.swap P.right Y T.right rightTyped
      (fun y hy => ⟨(C.swap_outside y).mpr (yTyping y hy).1,(yTyping y hy).2⟩)
      yStable
      (fun v hv => ⟨(C.swap_outside v).mpr (out v (List.mem_append_right _ ((T.rightSpec v).mp hv).1)),
        ((T.rightSpec v).mp hv).2⟩) rightDisj)
  let W := splitAttachmentSide (G := G) T.left
  let Z := splitAttachmentSide (G := G) T.right
  have countU : W.1.length + W.2.length = T.left.length := by
    simpa only [List.length_append] using (G.splitAttachmentSide_spec T.left).1.length_eq
  have countV : Z.1.length + Z.2.length = T.right.length := by
    simpa only [List.length_append] using (G.splitAttachmentSide_spec T.right).1.length_eq
  have size := T.perm.length_eq
  simp only [S,List.length_append] at size
  have xl := xp.length_eq
  have yl := yp.length_eq
  simp only [List.length_append] at xl yl
  have i : I.length = A.1.length - X.length := by omega
  have j : J.length = B.1.length - Y.length := by omega
  have extPerm : (coreExterior C.swap).Perm (coreExterior C) := by
    apply (List.perm_ext_iff_of_nodup C.swap.exterior_partition.1 C.exterior_partition.1).mpr
    intro v
    rw [mem_coreExterior,mem_coreExterior,C.swap_outside]
  let Rev := P.swap extPerm
  have ndXY := (List.nodup_append.mp nd).1
  have ndX := (List.nodup_append.mp ndXY).1
  have ndY := (List.nodup_append.mp ndXY).2.1
  have nonisolatedU := G.layer_nonisolated_lower_bound T.left J P.unattached ndU touchX
    (12-C.left.length-Y.length) (fun L incl part nodup stable =>
      C.swap.unreached_vertices_independence Rev avoid indep Y ndY (fun y hy => yR y hy)
        (fun x hx y hy => yStable x hx y (yR y hy)) L nodup part
        (fun z hz => (sep z (out z (List.mem_append_right _ ((T.leftSpec z).mp (incl hz)).1))).resolve_left
          (by have h := ((T.leftSpec z).mp (incl hz)).2; omega)) stable)
  have nonisolatedV := G.layer_nonisolated_lower_bound T.right I P.unattached ndV touchY
    (12-C.right.length-X.length) (fun L incl part nodup stable =>
      C.unreached_vertices_independence P avoid indep X ndX (fun x hx => xL x hx)
        (fun x hx y hy => xStable x hx y (xL y hy)) L nodup part
        (fun z hz => (sep z (out z (List.mem_append_right _ ((T.rightSpec z).mp (incl hz)).1))).resolve_right
          (by have h := ((T.rightSpec z).mp (incl hz)).2; omega)) stable)
  rw [G.edgeCountIn_perm parts] at caps
  refine ⟨T.left.length,T.right.length,W.2.length,Z.2.length,T.rest.length,?_,?_,?_,?_,
    by omega,by omega,G.nonisolated_count_ne_one _,G.nonisolated_count_ne_one _,?_,?_,?_,?_⟩
  · change T.left.length ≤ _ at Ushape
    rw [j] at Ushape
    exact Ushape
  · change T.right.length ≤ _ at Vshape
    rw [i] at Vshape
    exact Vshape
  · rw [← i,← j]
    by_cases ul : T.left.length ≤ J.length <;> by_cases vr : T.right.length ≤ I.length
    · simp [Nat.sub_eq_zero_of_le ul, Nat.sub_eq_zero_of_le vr]
    · split at Vshape <;> omega
    · split at Ushape <;> omega
    · omega
  · rw [← i,← j]
    change T.rest.length+T.left.length+T.right.length =
      I.length+J.length+A.2.length+B.2.length+P.unattached.length
    change T.left.length+T.right.length+T.rest.length =
      I.length+(J.length+(A.2.length+B.2.length))+P.unattached.length at size
    omega
  · intro noSix
    have ndZ := (List.nodup_append.mp (P.perm.nodup_iff.mp C.exterior_partition.1)).2.1
    have zS z (h : z ∈ P.unattached) : z ∈ S := List.mem_append_right _ h
    have bound (L D : List (Fin n)) (typ : ∀ z ∈ P.unattached, 0 < G.degreeIn L z → z ∈ D)
        (lim : Nat)
        (cap : (P.unattached.filter (fun z => decide (G.degreeIn L z = 0))).length ≤ lim) :
        P.unattached.length ≤ D.length + lim := by
      let has (z : Fin n) := decide (G.degreeIn L z = 0)
      have partition := (List.filter_append_perm has P.unattached).length_eq
      simp only [List.length_append] at partition
      have other := (show (P.unattached.filter (fun z => !has z)).Nodup from ndZ.filter _).length_le_of_subset (l₂ := D) (fun z hz => by
        have parts : z ∈ P.unattached ∧ G.degreeIn L z ≠ 0 := by simpa [has] using hz
        exact typ z parts.1 (by omega))
      change (P.unattached.filter has).length ≤ lim at cap
      omega
    have leftCap := C.unreached_vertices_bound P avoid indep ndZ X (List.nodup_append.mp ndXY).1
      (fun x hx => xL x hx) (fun x hx y hy => xStable x hx y (xL y hy)) noSix
    have rightCap := C.swap.unreached_vertices_bound Rev avoid indep ndZ Y (List.nodup_append.mp ndXY).2.1
      (fun y hy => yR y hy) (fun x hx y hy => yStable x hx y (yR y hy)) noSix
    exact ⟨bound X T.left (fun z h pos => (T.leftSpec z).mpr ⟨zS z h,pos⟩) _ leftCap,
      bound Y T.right (fun z h pos => (T.rightSpec z).mpr ⟨zS z h,pos⟩) _ rightCap⟩
  · rw [← j]
    exact nonisolatedU
  · rw [← i]
    exact nonisolatedV
  · unfold layerBudget
    change G.edgeCountIn (coreExterior C) ≤ _ + (_ + _ + X.length * W.1.length) +
      (_ + _ + Y.length * Z.1.length) + W.1.length * Z.1.length + _ + _ at caps
    rw [show T.left.length - W.2.length = W.1.length by omega,
      show T.right.length - Z.2.length = Z.1.length by omega]
    exact caps

private theorem Graph.small_exterior_subsets {G : Graph n} (C : G.AlternatingCore)
    (avoid : ¬G.ContainsC9) (small : (coreExterior C).length ≤ 24)
    (L : List (Fin n)) (sub : L ⊆ coreExterior C) (nd : L.Nodup) :
    G.edgeCountIn L ≤ cycleFreeEdgeBound L.length :=
  G.small_induced_edge_count avoid L nd (Nat.le_trans (nd.length_le_of_subset sub) small)

private theorem Graph.AlternatingCore.exterior_class_edge_budget {G : Graph n}
    {C : G.AlternatingCore} (P : G.ExteriorClasses C) (avoid : ¬G.ContainsC9)
    (finite : ∀ L : List (Fin n), L ⊆ coreExterior C → L.Nodup →
      G.edgeCountIn L ≤ cycleFreeEdgeBound L.length) :
    let A := splitAttachmentSide (G := G) P.left
    let B := splitAttachmentSide (G := G) P.right
    G.edgeCountIn (coreExterior C) ≤ A.1.length * B.1.length +
      P.unattached.length * max P.left.length P.right.length +
      min (cycleFreeEdgeBound A.2.length) (3*A.2.length) +
      min (cycleFreeEdgeBound B.2.length) (3*B.2.length) + cycleFreeEdgeBound P.unattached.length := by
  classical
  let A := splitAttachmentSide (G := G) P.left
  let B := splitAttachmentSide (G := G) P.right
  let L := P.left
  let R := P.right
  let Z := P.unattached
  have nd := P.perm.nodup_iff.mp C.exterior_partition.1
  rw [List.append_assoc] at nd
  obtain ⟨ndL,ndRest,_⟩ := List.nodup_append.mp nd
  obtain ⟨ndR,ndZ,_⟩ := List.nodup_append.mp ndRest
  obtain ⟨pa,_,activeA⟩ := G.splitAttachmentSide_spec L
  obtain ⟨pb,_,activeB⟩ := G.splitAttachmentSide_spec R
  have la := pa.length_eq
  have lb := pb.length_eq
  have len := P.perm.length_eq
  simp only [List.length_append] at la lb len
  change A.1.length + A.2.length = L.length at la
  change B.1.length + B.2.length = R.length at lb
  change _ = L.length + R.length + Z.length at len
  have maxA := finite A.2 (fun x hx => P.perm.mem_iff.mpr
    (List.mem_append_left _ (List.mem_append_left _ ((activeA x).mp hx).1)))
    (List.nodup_append.mp (pa.nodup_iff.mpr ndL)).2.1
  have maxB := finite B.2 (fun x hx => P.perm.mem_iff.mpr
    (List.mem_append_left _ (List.mem_append_right _ ((activeB x).mp hx).1)))
    (List.nodup_append.mp (pb.nodup_iff.mpr ndR)).2.1
  have maxZ := finite Z (fun x hx => P.perm.mem_iff.mpr (List.mem_append_right _ hx)) ndZ
  have pathA := C.attachment_path_budget avoid A.2 (List.nodup_append.mp (pa.nodup_iff.mpr ndL)).2.1
    (fun u hu => P.typesLeft u ((activeA u).mp hu).1)
  have pathB := C.swap.attachment_path_budget avoid B.2 (List.nodup_append.mp (pb.nodup_iff.mpr ndR)).2.1
    (fun u hu => ⟨(C.swap_outside u).mpr (P.typesRight u ((activeB u).mp hu).1).1,
      (P.typesRight u ((activeB u).mp hu).1).2⟩)
  have strongA := Nat.le_min.mpr ⟨maxA,pathA⟩
  have strongB := Nat.le_min.mpr ⟨maxB,pathB⟩
  have cross := C.split_cross_budget avoid L R P.typesLeft P.typesRight
  have crossZ := sum_map_bound Z (G.degreeIn (L ++ R)) (max L.length R.length) (fun z hz => by
    rw [G.degreeIn_append]
    rcases C.no_two_sides_from_unattached avoid P hz with h | h
    · rw [h,Nat.zero_add]
      exact Nat.le_trans (G.degreeIn_le_length R z) (Nat.le_max_right _ _)
    · rw [h,Nat.add_zero]
      exact Nat.le_trans (G.degreeIn_le_length L z) (Nat.le_max_left _ _))
  have full : (coreExterior C).Perm (Z ++ (L ++ R)) :=
    P.perm.trans List.perm_append_comm
  rw [G.edgeCountIn_perm full,G.edgeCountIn_append,G.edgeCountIn_append,
    G.count_active_edges L,G.count_active_edges R]
  change (L.map (G.degreeIn R)).sum ≤ A.1.length * B.1.length at cross
  change G.edgeCountIn Z +
      (G.edgeCountIn A.2 + G.edgeCountIn B.2 + (L.map (G.degreeIn R)).sum) +
      (Z.map (G.degreeIn (L ++ R))).sum ≤
    A.1.length * B.1.length + Z.length * max L.length R.length +
    min (cycleFreeEdgeBound A.2.length) (3*A.2.length) +
    min (cycleFreeEdgeBound B.2.length) (3*B.2.length) + cycleFreeEdgeBound Z.length
  omega


private theorem Graph.AlternatingCore.side_cut_choice {G : Graph n}
    (C : G.AlternatingCore) (avoid : ¬G.ContainsC9) (side : List (Fin n))
    (typed : ∀ x ∈ side, x ∉ C.left ++ C.right ∧ 0 < G.degreeIn C.left x)
    (s : Nat) (cap : ∀ x ∈ side, 2 ≤ G.degreeIn C.left x → G.degreeIn C.left x ≤ s) :
    let P := splitAttachmentSide (G := G) side
    ∃ high : Bool,
      (high = true → 0 < P.1.length ∧ 2 ≤ s) ∧
      (side.map (G.degreeIn (C.left ++ C.right))).sum ≤
        P.2.length + if high then P.1.length * s else P.1.length := by
  classical
  let U := (splitAttachmentSide (G := G) side).1
  let V := (splitAttachmentSide (G := G) side).2
  obtain ⟨perm,quiet,active⟩ := G.splitAttachmentSide_spec side
  have zeroRight (x) (hx : x ∈ side) :
      G.degreeIn (C.left ++ C.right) x = G.degreeIn C.left x := by
    rw [G.degreeIn_append,C.degree_zero_on_opposite avoid (typed x hx).1 (typed x hx).2,Nat.add_zero]
  have cv := sum_map_bound V (G.degreeIn (C.left ++ C.right)) 1 (fun x hx => by
    obtain ⟨mem,has⟩ := (active x).mp hx
    rw [zeroRight x mem,C.active_single_attachment avoid side typed mem has]
    exact Nat.le_refl _)
  have sumeq := (perm.map (G.degreeIn (C.left ++ C.right))).sum_nat
  rw [List.map_append,List.sum_append] at sumeq
  change (U.map (G.degreeIn (C.left ++ C.right))).sum + (V.map (G.degreeIn (C.left ++ C.right))).sum = _ at sumeq
  by_cases h : ∃ x ∈ U, 2 ≤ G.degreeIn C.left x
  · obtain ⟨x,mem,big⟩ := h
    have hsize := List.length_pos_of_mem mem
    have sHigh : 2 ≤ s := Nat.le_trans big (cap x ((quiet x).mp mem).1 big)
    refine ⟨true,fun _ => ⟨hsize,sHigh⟩,?_⟩
    have cu := sum_map_bound U (G.degreeIn (C.left ++ C.right)) s (fun x mx => by
      have m := ((quiet x).mp mx).1
      rw [zeroRight x m]
      by_cases large : 2 ≤ G.degreeIn C.left x
      · exact cap x m large
      · omega)
    change _ ≤ V.length + U.length * s
    simp only [Nat.mul_one] at cv
    omega
  · refine ⟨false,by simp,?_⟩
    have cu := sum_map_bound U (G.degreeIn (C.left ++ C.right)) 1 (fun x mx => by
      rw [zeroRight x ((quiet x).mp mx).1]
      have no : ¬ 2 ≤ G.degreeIn C.left x := fun big => h ⟨x,mx,big⟩
      omega)
    change _ ≤ V.length + U.length
    simp only [Nat.mul_one] at cu cv
    omega

private theorem Graph.AlternatingCore.multiple_cut_choice {G : Graph n}
    (C : G.AlternatingCore) (side : List (Fin n))
    (s : Nat) (cap : ∀ x ∈ side, 2 ≤ G.degreeIn C.left x → G.degreeIn C.left x ≤ s) :
    let P := splitAttachmentSide (G := G) side
    let X := multipleAttachments (G := G) P.1 C.left
    let x := X.length
    0 < x → 2 ≤ s := by
  intro P X x pos
  obtain ⟨u,hu⟩ := List.exists_mem_of_ne_nil X (by intro h; simp [x,h] at pos)
  have mem : u ∈ P.1 ∧ 2 ≤ G.degreeIn C.left u := by
    simpa [X,multipleAttachments] using hu
  exact Nat.le_trans mem.2 (cap u ((G.splitAttachmentSide_spec side).2.1 u |>.mp mem.1).1 mem.2)

private theorem Graph.AlternatingCore.multiple_cut_count {G : Graph n}
    (C : G.AlternatingCore) (avoid : ¬G.ContainsC9) (side : List (Fin n))
    (typed : ∀ x ∈ side, x ∉ C.left ++ C.right ∧ 0 < G.degreeIn C.left x)
    (s : Nat) (cap : ∀ x ∈ side, 2 ≤ G.degreeIn C.left x → G.degreeIn C.left x ≤ s) :
    let P := splitAttachmentSide (G := G) side
    let X := multipleAttachments (G := G) P.1 C.left
    let x := X.length
    let i := P.1.length - x
    x ≤ P.1.length ∧ G.cutEdges side (C.left ++ C.right) ≤ (P.2.length + i) +
      (if decide (0 < x) then x * s else x) := by
  classical
  let P := splitAttachmentSide (G := G) side
  let X := multipleAttachments (G := G) P.1 C.left
  let I := singleAttachments (G := G) P.1 C.left
  let K := C.left ++ C.right
  obtain ⟨perm,q,p⟩ := G.splitAttachmentSide_spec side
  have xi : (X ++ I).Perm P.1 := attachmentMultiplicitySpec P.1 C.left
  have len := xi.length_eq
  simp only [List.length_append] at len
  have eqDegree (u) (hu : u ∈ side) : G.degreeIn K u = G.degreeIn C.left u := by
    rw [show K = C.left ++ C.right from rfl,G.degreeIn_append,
      C.degree_zero_on_opposite avoid (typed u hu).1 (typed u hu).2,Nat.add_zero]
  have cutP : G.cutEdges P.2 K ≤ P.2.length := by
    have h := sum_map_bound P.2 (G.degreeIn K) 1 (fun u hu => by
      obtain ⟨us,t,ts,ut⟩ := (p u).mp hu
      rw [eqDegree u us,C.active_single_attachment avoid side typed us ⟨t,ts,ut⟩]
      exact Nat.le_refl _)
    simpa only [Graph.cutEdges,Nat.mul_one] using h
  have cutI : G.cutEdges I K ≤ I.length := by
    have h := sum_map_bound I (G.degreeIn K) 1 (fun u hu => by
      have hI : u ∈ P.1 ∧ ¬2 ≤ G.degreeIn C.left u := by
        simpa [I,singleAttachments] using hu
      rw [eqDegree u ((q u).mp hI.1).1]
      omega)
    simpa only [Graph.cutEdges,Nat.mul_one] using h
  have cutX : G.cutEdges X K ≤ X.length * s := sum_map_bound X (G.degreeIn K) s (fun u hu => by
    have hm : u ∈ P.1 ∧ 2 ≤ G.degreeIn C.left u := by simpa [X,multipleAttachments] using hu
    have us := ((q u).mp hm.1).1
    rw [eqDegree u us]
    exact cap u us hm.2)
  have count : G.cutEdges side K = (G.cutEdges X K + G.cutEdges I K) + G.cutEdges P.2 K := by
    have subst := G.cutEdges_perm_left ((xi.append_right P.2).trans perm) K
    rw [G.cutEdges_append_left,G.cutEdges_append_left] at subst
    exact subst.symm
  have upper : X.length ≤ P.1.length := by omega
  refine ⟨upper,?_⟩
  change G.cutEdges side K ≤ P.2.length + (P.1.length-X.length) +
    (if decide (0 < X.length) then X.length * s else X.length)
  by_cases pos : 0 < X.length
  · simp only [decide_eq_true pos,ite_true]; omega
  · have zero : X.length = 0 := by omega
    have cutzero : G.cutEdges X K = 0 := by
      rw [List.length_eq_zero_iff.mp zero]; rfl
    simp only [decide_eq_false pos,Bool.false_eq_true,ite_false]
    omega

private theorem sum_map_add_nat {α : Type} (xs : List α) (f g : α → Nat) :
    (xs.map (fun x => f x + g x)).sum = (xs.map f).sum + (xs.map g).sum := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp only [List.map_cons,List.sum_cons,ih]; omega

private theorem Graph.AlternatingCore.two_deficits_budget {G : Graph n} (C : G.AlternatingCore)
    {u v : Fin n} (hu : u ∈ C.left) (hv : v ∈ C.right)
    {s t : Nat} (sRow : G.degreeIn C.left v + s = C.left.length)
    (tRow : G.degreeIn C.right u + t = C.right.length) :
    G.edgeCountIn (C.left ++ C.right) + s + t ≤ C.left.length * C.right.length + 1 := by
  classical
  let L := C.left.erase u
  let R := C.right.erase v
  have permL := List.perm_cons_erase hu
  have permR := List.perm_cons_erase hv
  have lenL : L.length + 1 = C.left.length := by simpa [L] using permL.length_eq.symm
  have lenR : R.length + 1 = C.right.length := by simpa [R] using permR.length_eq.symm
  have split (x : Fin n) : G.degreeIn C.right x =
      G.degreeIn R x + (if G.Adj v x then 1 else 0) := by
    have h := permR.countP_eq (fun y => decide (G.Adj x y))
    change G.degreeIn C.right x = List.countP (fun y => decide (G.Adj x y)) (v :: R) at h
    simpa only [Graph.degreeIn,List.countP_cons, decide_eq_true_eq,
      show G.Adj x v ↔ G.Adj v x from ⟨G.symmetric,G.symmetric⟩] using h
  have count := G.edgeCountIn_eq_cross_sum C.left C.right C.left_stable C.right_stable
  rw [(permL.map (G.degreeIn C.right)).sum_nat,List.map_cons,List.sum_cons] at count
  change G.edgeCountIn _ = G.degreeIn C.right u + (L.map (G.degreeIn C.right)).sum at count
  have parts : (L.map (G.degreeIn C.right)).sum = (L.map (G.degreeIn R)).sum + G.degreeIn L v := by
    rw [show (L.map (G.degreeIn C.right)).sum =
      (L.map (fun x => G.degreeIn R x + if G.Adj v x then 1 else 0)).sum from
        congrArg List.sum (List.map_congr_left (fun x _ => split x))]
    rw [sum_map_add_nat]
    have lift (xs : List (Fin n)) :
        (xs.map (fun x => if G.Adj v x then 1 else 0)).sum = G.degreeIn xs v := by
      induction xs with
      | nil => rfl
      | cons x rest ih =>
        simp only [List.map_cons,List.sum_cons,Graph.degreeIn,List.countP_cons,decide_eq_true_eq] at ih ⊢
        omega
    rw [lift]
  have counted : G.edgeCountIn (C.left ++ C.right) =
      G.degreeIn C.right u + (L.map (G.degreeIn R)).sum + G.degreeIn L v := by
    rw [count,parts,Nat.add_assoc]
  have cap1 := sum_map_bound L (G.degreeIn R) R.length (fun x _ => G.degreeIn_le_length R x)
  have cap2 := G.degreeIn_le_of_subset (C.left_nodup.erase u) (fun _ h => List.mem_of_mem_erase h) v
  change (L.map (G.degreeIn R)).sum ≤ L.length * R.length at cap1
  change G.degreeIn L v ≤ G.degreeIn C.left v at cap2
  rw [← lenL] at sRow
  rw [← lenR] at tRow
  rw [← lenL, ← lenR,Nat.add_mul,Nat.mul_add,Nat.one_mul,Nat.mul_one]
  omega

private theorem Graph.AlternatingCore.deficit_cap_from_seed {G : Graph n} (C seed : G.AlternatingCore)
    (l : seed.left ⊆ C.left) (r : seed.right ⊆ C.right) (ls : seed.left.length = 4)
    (rs : seed.right.length = 4) (cross : ∀ x ∈ seed.left, ∀ y ∈ seed.right, G.Adj x y)
    {u : Fin n} (hu : u ∈ C.left) {d : Nat} (row : G.degreeIn C.right u + d = C.right.length)
    (cap : d + 2 ≤ C.right.length) :
    d ≤ C.right.length - (if C.left.length = 4 then 4 else 2) := by
  classical
  split
  · rename_i size
    have comes : u ∈ seed.left := by
      apply Classical.byContradiction
      intro missing
      have nd := List.nodup_cons.mpr ⟨missing,seed.left_nodup⟩
      have bound := nd.length_le_of_subset (show u :: seed.left ⊆ C.left from
        fun x hx => (List.mem_cons.mp hx).elim (fun eq => eq ▸ hu) (fun m => l m))
      simp only [List.length_cons,ls,size] at bound
      omega
    have hfull : G.degreeIn seed.right u = 4 := by
      have h : seed.right.countP (fun v => decide (G.Adj u v)) = seed.right.length :=
        List.countP_eq_length.mpr (fun v hv => decide_eq_true (cross u comes v hv))
      change G.degreeIn seed.right u = seed.right.length at h
      rw [h,rs]
    have dlo := G.degreeIn_le_of_subset seed.right_nodup r u
    omega
  · omega


private def attachmentGain (u v s t : Nat) : Nat :=
  max (u + v)
    (max (if 0 < u ∧ 2 ≤ s then (u - 1) * s + v else 0)
      (max (if 0 < v ∧ 2 ≤ t then u + (v - 1) * t else 0)
        (if 0 < u ∧ 0 < v ∧ 2 ≤ s ∧ 2 ≤ t then (u - 1) * s + (v - 1) * t + 1 else 0)))

private theorem leftover_multiplier (u s S : Nat) (hu : 0 < u) (h : s ≤ S) :
    u * s ≤ (u - 1) * S + s := by
  have hmul := Nat.mul_le_mul_left (u - 1) h
  have equal : u * s = (u - 1) * s + s := by
    conv => lhs; rw [show u = (u - 1) + 1 by omega]
    rw [Nat.add_mul,Nat.one_mul]
  omega

private theorem combined_cut_budget
    (core cutA cutC a c u v p q s t S T : Nat) (hs : s ≤ S) (ht : t ≤ T)
    (coreS : core + s ≤ a * c) (coreT : core + t ≤ a * c)
    (coreBoth : core + s + t ≤ a * c + 1) (highA highC : Bool)
    (hasA : highA = true → 0 < u ∧ 2 ≤ s) (hasC : highC = true → 0 < v ∧ 2 ≤ t)
    (budgetA : cutA ≤ p + if highA then u * s else u)
    (budgetC : cutC ≤ q + if highC then v * t else v) :
    core + cutA + cutC ≤ a * c + p + q + attachmentGain u v S T := by
  cases highA <;> cases highC
  · have gain : u + v ≤ attachmentGain u v S T := Nat.le_max_left _ _
    simp only [Bool.false_eq_true,ite_false] at budgetA budgetC
    omega
  · obtain ⟨vpos,large⟩ := hasC rfl
    have hmul := leftover_multiplier v t T vpos ht
    have gain : u + (v - 1) * T ≤ attachmentGain u v S T := by
      have ok : 0 < v ∧ 2 ≤ T := ⟨vpos,by omega⟩
      simp only [attachmentGain,ite_eq_left ok]
      exact Nat.le_trans (Nat.le_max_left _ _) (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _))
    simp only [Bool.false_eq_true,ite_false,ite_true] at budgetA budgetC
    omega
  · obtain ⟨upos,large⟩ := hasA rfl
    have hmul := leftover_multiplier u s S upos hs
    have gain : (u - 1) * S + v ≤ attachmentGain u v S T := by
      have ok : 0 < u ∧ 2 ≤ S := ⟨upos,by omega⟩
      simp only [attachmentGain,ite_eq_left ok]
      exact Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _)
    simp only [Bool.false_eq_true,ite_false,ite_true] at budgetA budgetC
    omega
  · obtain ⟨upos,largeS⟩ := hasA rfl
    obtain ⟨vpos,largeT⟩ := hasC rfl
    have hmul := leftover_multiplier u s S upos hs
    have hmul' := leftover_multiplier v t T vpos ht
    have gain : (u - 1) * S + (v - 1) * T + 1 ≤ attachmentGain u v S T := by
      have ok : 0 < u ∧ 0 < v ∧ 2 ≤ S ∧ 2 ≤ T := ⟨upos,vpos,by omega,by omega⟩
      simp only [attachmentGain,ite_eq_left ok]
      exact Nat.le_trans (Nat.le_max_right _ _) (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _))
    simp only [ite_true] at budgetA budgetC
    omega

/-- Core orders left by the first subdivision of the exterior. -/
def refinedCoreOrderAllowed (n order : Nat) : Prop :=
  (n = 32 ∧ order ∈ [8,10,11,12,13,14,16]) ∨ (n = 33 ∧ order ≤ 17)

private instance (n order : Nat) : Decidable (refinedCoreOrderAllowed n order) := by
  unfold refinedCoreOrderAllowed
  infer_instance

private def splitExteriorBound (r u v p q : Nat) : Nat :=
  let z := r - u - v - p - q
  min (cycleFreeEdgeBound r) (u * v + z * max (u + p) (v + q)
    + cycleFreeEdgeBound p + cycleFreeEdgeBound q + cycleFreeEdgeBound z)

private def refinedCoreBound (b a c u v p q : Nat) : Nat :=
  let r := b - a - c
  let S := a - (if c = 4 then 4 else 2)
  let T := c - (if a = 4 then 4 else 2)
  a * c + p + q + attachmentGain u v S T + splitExteriorBound r u v p q

private abbrev RefinedOrderTable : Prop :=
    ∀ (order : Fin 4) (a c : Fin 12), 4 ≤ a.val → 4 ≤ c.val →
      denseCoreOrderAllowed (order.val + 30) (a.val + c.val) →
      ¬ refinedCoreOrderAllowed (order.val + 30) (a.val + c.val) →
      ∀ (u : Fin (13 - c.val)) (v : Fin (13 - a.val)),
        let b := order.val + 30
        let r := b - a.val - c.val
        ∀ (p : Fin (r - u.val - v.val)) (q : Fin (r - u.val - v.val - p.val)),
          u.val + c.val + (if p.val = 0 then 0 else 1) ≤ 12 →
          v.val + a.val + (if q.val = 0 then 0 else 1) ≤ 12 →
          refinedCoreBound b a.val c.val u.val v.val p.val q.val < requiredBlockEdges b

/-- The outside vertex of an order-32 block meets both independent
sets of size twelve, so these sets cannot be disjoint. -/
def Graph.NoDisjointStableTwelves (G : Graph n) : Prop :=
  ∀ (I J : List (Fin n)), I.Nodup → J.Nodup → I.length = 12 → J.length = 12 →
    (∀ x ∈ I, ∀ y ∈ I, ¬G.Adj x y) → (∀ x ∈ J, ∀ y ∈ J, ¬G.Adj x y) →
    (∀ x ∈ I, x ∉ J) → False

private structure Graph.AlternatingCore.LayerEvidence {G : Graph n} (C : G.AlternatingCore) (u v p q : Nat) : Prop where
  pNe : p ≠ 1
  qNe : q ≠ 1
  zCap : let z := n-C.left.length-C.right.length-u-v-p-q
         ¬G.ContainsClique 6 → (C.left.length=11 ∨ C.right.length=11) → z ≤ 5
  first : let z := n-C.left.length-C.right.length-u-v-p-q
          G.edgeCountIn (coreExterior C) ≤ u*v+z*max (u+p) (v+q)+
            min (cycleFreeEdgeBound p) (3*p)+min (cycleFreeEdgeBound q) (3*q)+cycleFreeEdgeBound z
  second :
    let a := C.left.length
    let c := C.right.length
    let z := n-a-c-u-v-p-q
    let S := a - (if c = 4 then 4 else 2)
    let T := c - (if a = 4 then 4 else 2)
       ∃ x y f g k l w : Nat,
         x ≤ u ∧ y ≤ v ∧ (0 < x → 2 ≤ S) ∧ (0 < y → 2 ≤ T) ∧
         f ≤ (if x = 0 then 0 else v-y+z) ∧ g ≤ (if y = 0 then 0 else u-x+z) ∧
         (f-(v-y))+(g-(u-x)) ≤ z ∧ w+f+g = u-x+(v-y)+p+q+z ∧
         k ≤ f ∧ l ≤ g ∧ k ≠ 1 ∧ l ≠ 1 ∧
         (¬G.ContainsClique 6 →
           z ≤ f + verticesWithSlack n (12-c-x) ∧ z ≤ g + verticesWithSlack n (12-a-y)) ∧
         (f-(v-y) ≤ k+(12-a-y) ∧ ((12-a-y)=1 → 2 ≤ f-(v-y) → f-(v-y) ≤ k)) ∧
         (g-(u-x) ≤ l+(12-c-x) ∧ ((12-c-x)=1 → 2 ≤ g-(u-x) → g-(u-x) ≤ l)) ∧
         G.edgeCountIn (coreExterior C) ≤ layerBudget x y f g k l w p q ∧
         G.edgeCount ≤ G.edgeCountIn (coreExterior C) +
           (a*c+p+q+(u-x)+(v-y)+attachmentGain x y S T)

set_option maxHeartbeats 750000 in
private theorem Graph.AlternatingCore.seeded_edge_budget {G : Graph n}
    (C seed : G.AlternatingCore) (maximal : C.IsMaximal)
    (seedLeft : seed.left ⊆ C.left) (seedRight : seed.right ⊆ C.right)
    (ls : seed.left.length = 4) (rs : seed.right.length = 4)
    (crossSeed : ∀ a ∈ seed.left, ∀ b ∈ seed.right, G.Adj a b)
    (large : 24 < n) (conn : G.IsTwoConnected) (avoid : ¬G.ContainsC9)
    (indep : ¬G.HasIndependentSet 13)
    (finite : ∀ L : List (Fin n), L ⊆ coreExterior C → L.Nodup →
      G.edgeCountIn L ≤ cycleFreeEdgeBound L.length) :
    let a := C.left.length
    let c := C.right.length
    let r := n - a - c
    let S := a - (if c = 4 then 4 else 2)
    let T := c - (if a = 4 then 4 else 2)
    ∃ u v p q : Nat, u + v + p + q < r ∧
      u + c + (if p = 0 then 0 else 1) ≤ 12 ∧
      v + a + (if q = 0 then 0 else 1) ≤ 12 ∧ a ≤ 11 ∧ c ≤ 11 ∧
      (let I := u + c + (if p = 0 then 0 else 1)
       let J := v + a + (if q = 0 then 0 else 1)
       let z := r - u - v - p - q
       ¬(I = 12 ∧ J = 12) ∧
         (¬G.ContainsClique 6 → ((I = 11 ∧ J = 12) ∨ (I = 12 ∧ J = 11)) → z ≤ 5)) ∧
      G.edgeCount ≤ G.edgeCountIn (coreExterior C) + (a * c + p + q + attachmentGain u v S T) ∧
      (G.edgeCountIn (coreExterior C) ≤
        let z := r - u - v - p - q
        u * v + z * max (u + p) (v + q) + cycleFreeEdgeBound p + cycleFreeEdgeBound q +
          cycleFreeEdgeBound z) ∧
      C.LayerEvidence u v p q := by
  classical
  have nonbip := G.not_bipartite_of_no_independent_thirteen (by omega) indep
  obtain ⟨aCap,cCap⟩ := C.sides_le_eleven conn avoid nonbip indep
  obtain ⟨w,wo,wno⟩ := C.exists_unattached conn avoid nonbip
  let R := coreExterior C
  let X := C.exterior_classes
  let A := splitAttachmentSide (G := G) X.left
  let B := splitAttachmentSide (G := G) X.right
  let core := C.left ++ C.right
  let a := C.left.length
  let c := C.right.length
  let u := A.1.length
  let v := B.1.length
  let p := A.2.length
  let q := B.2.length
  let z := X.unattached.length
  let S := a - (if c = 4 then 4 else 2)
  let T := c - (if a = 4 then 4 else 2)
  have inR (x) : x ∈ R ↔ x ∉ core := mem_coreExterior C x
  have ⟨ndR,perm⟩ := C.exterior_partition
  have split := X.perm.length_eq
  have len : n = R.length + a + c := by
    have h := perm.length_eq
    simpa only [List.length_finRange,List.length_append] using h
  have loA : 4 ≤ a := C.left_size
  have loC : 4 ≤ c := C.right_size
  have rsize : R.length = n - a - c := by omega
  have totalLeft : X.left.length = u + p := by
    have h := (G.splitAttachmentSide_spec X.left).1.length_eq
    simpa only [List.length_append] using h.symm
  have totalRight : X.right.length = v + q := by
    have h := (G.splitAttachmentSide_spec X.right).1.length_eq
    simpa only [List.length_append] using h.symm
  have nz : 0 < z := by
    have Rw := (inR w).mpr wo
    have all := X.perm.mem_iff.mp Rw
    apply List.length_pos_of_mem
    rcases List.mem_append.mp all with both | inZ
    · rcases List.mem_append.mp both with l | r
      · obtain ⟨x,hx,wx⟩ := G.exists_neighbour_of_pos_degree (X.typesLeft w l).2
        exact False.elim (wno x (List.mem_append_left _ hx) wx)
      · obtain ⟨x,hx,wx⟩ := G.exists_neighbour_of_pos_degree (X.typesRight w r).2
        exact False.elim (wno x (List.mem_append_right _ hx) wx)
    · exact inZ
  have lengths : R.length = u + v + p + q + z := by
    simp only [List.length_append,totalLeft,totalRight] at split
    change R.length = u + p + (v + q) + z at split
    omega
  have leftR (x) (hx : x ∈ X.left) : x ∈ R := (inR x).mpr (X.typesLeft x hx).1
  have rightR (x) (hx : x ∈ X.right) : x ∈ R := (inR x).mpr (X.typesRight x hx).1
  have swapRight (x) (hx : x ∈ X.right) :
      x ∉ C.swap.left ++ C.swap.right ∧ 0 < G.degreeIn C.swap.left x :=
    ⟨(C.swap_outside x).mpr (X.typesRight x hx).1,(X.typesRight x hx).2⟩
  obtain ⟨t,twoT,coreT,capT,_,rowU,memU,eqU⟩ :=
    C.attached_side_budget maximal avoid indep R ndR (fun x hx => (inR x).mp hx)
  obtain ⟨s,twoS,coreS,capS,_,rowV,memV,eqV⟩ :=
    C.swap.attached_side_budget (C.maximal_swap maximal) avoid indep R ndR
      (fun x hx => (C.swap_outside x).mpr ((inR x).mp hx))
  change G.edgeCountIn (C.right ++ C.left) + s ≤ c * a at coreS
  rw [G.edgeCountIn_perm List.perm_append_comm,Nat.mul_comm c a] at coreS
  have Sbound : s ≤ S := C.swap.deficit_cap_from_seed seed.swap seedRight seedLeft rs ls
    (fun x hx y hy => G.symmetric (crossSeed y hy x hx)) memV eqV twoS
  have Tbound : t ≤ T := C.deficit_cap_from_seed seed seedLeft seedRight ls rs crossSeed memU eqU twoT
  have coreBoth := C.two_deficits_budget memU memV eqV eqU
  obtain ⟨highA,hA,cutA⟩ := C.side_cut_choice avoid X.left X.typesLeft s
    (fun x hx => capS x (leftR x hx))
  obtain ⟨highB,hB,cutB⟩ := C.swap.side_cut_choice avoid X.right swapRight t
    (fun x hx => capT x (rightR x hx))
  change (X.right.map (G.degreeIn (C.right ++ C.left))).sum ≤ q + if highB then v * t else v at cutB
  have dSwap (x : Fin n) : G.degreeIn (C.right ++ C.left) x = G.degreeIn core x :=
    List.perm_append_comm.countP_eq (fun y => decide (G.Adj x y))
  rw [List.map_congr_left (fun x _ => dSwap x)] at cutB
  have eZ := sum_map_bound X.unattached (G.degreeIn core) 0 (fun x hx => by
    obtain ⟨_,l,r⟩ := X.typesZ x hx
    rw [show core = C.left ++ C.right from rfl,G.degreeIn_append,l,r,Nat.zero_add]
    exact Nat.le_refl _)
  have cut := combined_cut_budget (G.edgeCountIn core)
    (X.left.map (G.degreeIn core)).sum (X.right.map (G.degreeIn core)).sum
    a c u v p q s t S T Sbound Tbound coreS coreT coreBoth highA highB hA hB cutA cutB
  have sides := (X.perm.map (G.degreeIn core)).sum_nat
  simp only [List.map_append,List.sum_append] at sides
  have whole := G.edgeCountIn_perm perm
  rw [G.edgeCountIn_finRange,List.append_assoc,G.edgeCountIn_append] at whole
  change G.edgeCount = G.edgeCountIn R + G.edgeCountIn core + (R.map (G.degreeIn core)).sum at whole
  have ext₂ := C.exterior_class_edge_budget X avoid finite
  change G.edgeCountIn R ≤ u * v + z * max X.left.length X.right.length +
    min (cycleFreeEdgeBound p) (3*p) + min (cycleFreeEdgeBound q) (3*q) + cycleFreeEdgeBound z at ext₂
  have zEq : z = R.length - u - v - p - q := by omega
  rw [totalLeft,totalRight,zEq] at ext₂
  obtain ⟨I,ndI,subI,stableI,lenI⟩ := C.quiet_side_stable avoid X.left
    (List.nodup_append.mp (List.nodup_append.mp (X.perm.nodup_iff.mp ndR)).1).1 X.typesLeft
  obtain ⟨J,ndJ,subJ,stableJ,lenJ⟩ := C.swap.quiet_side_stable avoid X.right
    (List.nodup_append.mp (List.nodup_append.mp (X.perm.nodup_iff.mp ndR)).1).2.1 swapRight
  have zStable (side opposite : List (Fin n)) (sideIn : side ⊆ X.left ++ X.right)
      (anchor : ∀ x ∈ opposite, x ∈ C.left ++ C.right)
      (U : List (Fin n)) (sub : U ⊆ side ++ opposite)
      (ndU : U.Nodup) (stable : ∀ x ∈ U, ∀ y ∈ U, ¬G.Adj x y)
      (Z' : List (Fin n)) (ndZ' : Z'.Nodup) (Zsub : Z' ⊆ X.unattached)
      (noContact : ∀ x ∈ Z', G.degreeIn side x = 0)
      (stZ : ∀ x ∈ Z', ∀ y ∈ Z', ¬G.Adj x y) :
      U.length + Z'.length ≤ 12 := by
    refine G.stable_slack indep U Z' ndU ndZ' ?_ stable stZ ?_
    · intro x hx hz
      rcases List.mem_append.mp (sub hx) with sh | oh
      · have no := (X.perm.nodup_iff.mp ndR)
        exact (List.nodup_append.mp no).2.2 x (sideIn sh) x (Zsub hz) rfl
      · exact (X.typesZ x (Zsub hz)).1 (anchor x oh)
    · intro x hx y hy xy
      rcases List.mem_append.mp (sub hx) with hs | ho
      · exact G.no_adj_of_degreeIn_zero (noContact y hy) hs (G.symmetric xy)
      · rcases List.mem_append.mp (anchor x ho) with l | r
        · exact G.no_adj_of_degreeIn_zero (X.typesZ y (Zsub hy)).2.1 l (G.symmetric xy)
        · exact G.no_adj_of_degreeIn_zero (X.typesZ y (Zsub hy)).2.2 r (G.symmetric xy)
  have flag (l : List (Fin n)) : ((if l.isEmpty then 0 else 1) : Nat) = (if l.length = 0 then 0 else 1) := by
    cases l <;> rfl
  change I.length = u + c + (if A.2.isEmpty then 0 else 1) at lenI
  change J.length = v + a + (if B.2.isEmpty then 0 else 1) at lenJ
  rw [flag] at lenI lenJ
  change I.length = u + c + (if p = 0 then 0 else 1) at lenI
  change J.length = v + a + (if q = 0 then 0 else 1) at lenJ
  have capI : I.length ≤ 12 := by
    apply Classical.byContradiction
    intro bad
    exact indep (G.hasIndependentSet_of_list I ndI (by omega) stableI)
  have capJ : J.length ≤ 12 := by
    apply Classical.byContradiction
    intro bad
    exact indep (G.hasIndependentSet_of_list J ndJ (by omega) stableJ)
  have leftSlack := zStable X.left C.right (fun _ h => List.mem_append_left _ h)
    (fun _ h => List.mem_append_right _ h) I subI ndI stableI
  have rightSlack := zStable X.right C.left (fun _ h => List.mem_append_right _ h)
    (fun _ h => List.mem_append_left _ h) J subJ ndJ stableJ
  have saturatedLeft (full : I.length = 12) {x : Fin n} (hx : x ∈ X.unattached) :
      G.degreeIn X.right x = 0 := by
    rcases C.no_two_sides_from_unattached avoid X hx with zero | zero
    · have cap := leftSlack [x] (by simp) (by simpa using hx)
        (fun y hy => (List.mem_singleton.mp hy) ▸ zero)
        (by intro y hy w hw; simp only [List.mem_singleton] at hy hw; subst y; subst w; exact G.loopless _)
      simp only [List.length_singleton] at cap
      omega
    · exact zero
  have saturatedRight (full : J.length = 12) {x : Fin n} (hx : x ∈ X.unattached) :
      G.degreeIn X.left x = 0 := by
    rcases C.no_two_sides_from_unattached avoid X hx with zero | zero
    · exact zero
    · have cap := rightSlack [x] (by simp) (by simpa using hx)
        (fun y hy => (List.mem_singleton.mp hy) ▸ zero)
        (by intro y hy w hw; simp only [List.mem_singleton] at hy hw; subst y; subst w; exact G.loopless _)
      simp only [List.length_singleton] at cap
      omega
  have ndZ := (List.nodup_append.mp (X.perm.nodup_iff.mp ndR)).2.1
  have clique_of_slack (U : List (Fin n)) (one : U.length = 11)
      (slack : ∀ Z' : List (Fin n), Z'.Nodup → Z' ⊆ X.unattached →
        (∀ x ∈ Z', ∀ y ∈ Z', ¬G.Adj x y) → U.length + Z'.length ≤ 12)
      (noSix : ¬ G.ContainsClique 6) : z ≤ 5 := by
    refine G.size_le_five_of_pairwise_adj noSix X.unattached ndZ (fun x hx y hy different => ?_)
    apply Classical.byContradiction
    intro absent
    have cap := slack [x,y] (by simp [different]) (by intro t ht; simp only [List.mem_cons,List.not_mem_nil,or_false] at ht; rcases ht with rfl | rfl <;> assumption)
      (by
        intro a ha b hb
        simp only [List.mem_cons,List.not_mem_nil,or_false] at ha hb
        rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
        · exact G.loopless _
        · exact absent
        · exact fun e => absent (G.symmetric e)
        · exact G.loopless _)
    simp at cap
    omega
  have zeroZ : (X.unattached.map (G.degreeIn core)).sum = 0 := by simpa using eZ
  change (R.map (G.degreeIn core)).sum =
    ((X.left.map (G.degreeIn core)).sum + (X.right.map (G.degreeIn core)).sum) +
      (X.unattached.map (G.degreeIn core)).sum at sides
  rw [zeroZ,Nat.add_zero] at sides
  refine ⟨u,v,p,q,by omega,by omega,by omega,aCap,cCap,?_,?_,?_,?_⟩
  · refine ⟨?_,?_⟩
    · rintro ⟨fullI,fullJ⟩
      obtain ⟨x,hx⟩ := List.exists_mem_of_ne_nil X.unattached (by
        intro h
        change 0 < X.unattached.length at nz
        simp [h] at nz)
      have cap := leftSlack [x] (by simp) (by simpa using hx)
        (fun y hy => saturatedRight (by omega) (by rw [List.mem_singleton.mp hy]; exact hx))
        (by intro y hy t ht; simp only [List.mem_singleton] at hy ht; subst y; subst t; exact G.loopless _)
      simp only [List.length_singleton] at cap
      omega
    · intro noSix h
      rcases h with ⟨hI,hJ⟩ | ⟨hI,hJ⟩
      · have cap := clique_of_slack I (by omega)
          (fun Z' nd incl st => leftSlack Z' nd incl (fun x hx => saturatedRight (by omega) (incl hx)) st) noSix
        change z ≤ 5 at cap
        rw [← rsize,← zEq]
        exact cap
      · have cap := clique_of_slack J (by omega)
          (fun Z' nd incl st => rightSlack Z' nd incl (fun x hx => saturatedLeft (by omega) (incl hx)) st) noSix
        change z ≤ 5 at cap
        rw [← rsize,← zEq]
        exact cap
  · calc
      G.edgeCount = G.edgeCountIn R + (G.edgeCountIn core +
          (X.left.map (G.degreeIn core)).sum + (X.right.map (G.degreeIn core)).sum) := by
        rw [whole,sides,Nat.add_assoc,Nat.add_assoc]
      _ ≤ _ := Nat.add_le_add_left cut _
  · rw [← rsize]
    let Z := R.length-u-v-p-q
    change G.edgeCountIn R ≤ u*v+Z*max (u+p) (v+q)+cycleFreeEdgeBound p+
      cycleFreeEdgeBound q+cycleFreeEdgeBound Z
    change G.edgeCountIn R ≤ u*v+Z*max (u+p) (v+q)+min (cycleFreeEdgeBound p) (3*p)+
      min (cycleFreeEdgeBound q) (3*q)+cycleFreeEdgeBound Z at ext₂
    have ep := Nat.min_le_left (cycleFreeEdgeBound p) (3*p)
    have eq := Nat.min_le_left (cycleFreeEdgeBound q) (3*q)
    omega
  · have pNe := G.nonisolated_count_ne_one X.left
    have qNe := G.nonisolated_count_ne_one X.right
    let x := (multipleAttachments (G := G) A.1 C.left).length
    let y := (multipleAttachments (G := G) B.1 C.right).length
    have sx := C.multiple_cut_choice X.left s (fun i h => capS i (leftR i h))
    have ty := C.swap.multiple_cut_choice X.right t (fun i h => capT i (rightR i h))
    obtain ⟨xu,cutX⟩ := C.multiple_cut_count avoid X.left X.typesLeft s (fun i h => capS i (leftR i h))
    obtain ⟨yv,cutY⟩ := C.swap.multiple_cut_count avoid X.right swapRight t (fun i h => capT i (rightR i h))
    change 0 < x → 2 ≤ s at sx
    change 0 < y → 2 ≤ t at ty
    change x ≤ u at xu
    change y ≤ v at yv
    change G.cutEdges X.left core ≤ (p+(u-x))+(if decide (0 < x) then x*s else x) at cutX
    change (X.right.map (G.degreeIn (C.right ++ C.left))).sum ≤
      (q+(v-y))+(if decide (0 < y) then y*t else y) at cutY
    rw [List.map_congr_left (fun v _ => dSwap v)] at cutY
    have exactCut := combined_cut_budget (G.edgeCountIn core)
      (X.left.map (G.degreeIn core)).sum (X.right.map (G.degreeIn core)).sum
      a c x y (p+(u-x)) (q+(v-y)) s t S T Sbound Tbound coreS coreT coreBoth
      (decide (0<x)) (decide (0<y))
      (fun h => ⟨of_decide_eq_true h,sx (of_decide_eq_true h)⟩)
      (fun h => ⟨of_decide_eq_true h,ty (of_decide_eq_true h)⟩) cutX cutY
    obtain ⟨f,g,k,l,w,fs,gs,fg,ws,kf,lg,kn,ln,lower,minU,minV,cap⟩ := C.exterior_layer_profile X avoid indep finite
    have closure (noSix : ¬G.ContainsClique 6) (large : a=11 ∨ c=11) : z ≤ 5 := by
      have base (A : List (Fin n)) (ndA : A.Nodup) (la : A.length = 11)
          (indA : ∀ u ∈ A, ∀ v ∈ A, ¬G.Adj u v)
          (incl : A ⊆ core) : z ≤ 5 := by
        apply clique_of_slack A la _ noSix
        intro W ndW subW stable
        refine G.stable_slack indep A W ndA ndW ?_ indA stable ?_
        · intro x hx hw
          exact (X.typesZ x (subW hw)).1 (incl hx)
        · intro u hu v hv uv
          rcases List.mem_append.mp (incl hu) with h | h
          · exact G.no_adj_of_degreeIn_zero (X.typesZ v (subW hv)).2.1 h (G.symmetric uv)
          · exact G.no_adj_of_degreeIn_zero (X.typesZ v (subW hv)).2.2 h (G.symmetric uv)
      exact large.elim (fun h => base C.left C.left_nodup h C.left_stable
        (fun _ h => List.mem_append_left _ h))
        (fun h => base C.right C.right_nodup h C.right_stable (fun _ h => List.mem_append_right _ h))
    refine ⟨pNe,qNe,?_,?_,?_⟩
    · rw [← rsize,← zEq]
      exact closure
    · rw [← rsize]
      exact ext₂
    · refine ⟨x,y,f,g,k,l,w,xu,yv,?_,?_,?_,?_,?_,?_,kf,lg,kn,ln,?_,minU,minV,cap,?_⟩
      · exact fun h => Nat.le_trans (sx h) Sbound
      · exact fun h => Nat.le_trans (ty h) Tbound
      · rw [← rsize,← zEq]
        exact fs
      · rw [← rsize,← zEq]
        exact gs
      · rw [← rsize,← zEq]
        exact fg
      · rw [← rsize,← zEq]
        exact ws
      · rw [← rsize,← zEq]
        exact lower
      · have eq : G.edgeCount = G.edgeCountIn R + (G.edgeCountIn core +
            (X.left.map (G.degreeIn core)).sum + (X.right.map (G.degreeIn core)).sum) := by
          rw [whole,sides,Nat.add_assoc,Nat.add_assoc]
        change G.edgeCount ≤ G.edgeCountIn R + (a*c+p+q+(u-x)+(v-y)+attachmentGain x y S T)
        omega

set_option maxHeartbeats 750000 in
private theorem Graph.AlternatingCore.refined_order_restriction_of_extension {G : Graph n}
    (table : RefinedOrderTable) (C seed : G.AlternatingCore) (maximal : C.IsMaximal) (seedLeft : seed.left ⊆ C.left)
    (seedRight : seed.right ⊆ C.right) (ls : seed.left.length = 4) (rs : seed.right.length = 4)
    (crossSeed : ∀ a ∈ seed.left, ∀ b ∈ seed.right, G.Adj a b)
    (lo : 30 ≤ n) (hi : n ≤ 33) (conn : G.IsTwoConnected)
    (avoid : ¬G.ContainsC9) (indep : ¬G.HasIndependentSet 13)
    (dense : requiredBlockEdges n ≤ G.edgeCount) : refinedCoreOrderAllowed n C.order := by
  classical
  apply Classical.byContradiction
  intro forbidden
  have allowed := C.order_restriction_of_maximal maximal (by omega) hi conn avoid indep dense
  let a := C.left.length
  let c := C.right.length
  have size : (coreExterior C).length + a + c = n := by
    have h := C.exterior_partition.2.length_eq
    simpa only [List.length_finRange,List.length_append,Nat.add_assoc] using h.symm
  have small : (coreExterior C).length ≤ 24 := by
    have loA := C.left_size
    have loC := C.right_size
    have no : ¬ (n = 33 ∧ a + c ≤ 17) := fun h => forbidden (Or.inr h)
    change 4 ≤ a at loA
    change 4 ≤ c at loC
    omega
  obtain ⟨u,v,p,q,space,indepA,indepB,aCap,cCap,_,whole,ext₂,_⟩ :=
    C.seeded_edge_budget seed maximal seedLeft seedRight ls rs crossSeed (by omega) conn avoid indep (G.small_exterior_subsets C avoid small)
  have rsize : (coreExterior C).length = n - a - c := by omega
  have ext₁ := G.small_induced_edge_count avoid (coreExterior C) C.exterior_partition.1 small
  rw [rsize] at ext₁
  have ext := Nat.le_min.mpr ⟨ext₁,ext₂⟩
  change G.edgeCountIn (coreExterior C) ≤ splitExteriorBound (n-a-c) u v p q at ext
  have ub : u < 13 - c := by split at indepA <;> omega
  have vb : v < 13 - a := by split at indepB <;> omega
  let ord : Fin 4 := ⟨n - 30,by omega⟩
  have ordEq : ord.val + 30 = n := by change n - 30 + 30 = n; omega
  let aa : Fin 12 := ⟨a,by exact Nat.lt_succ_of_le aCap⟩
  let cc : Fin 12 := ⟨c,by exact Nat.lt_succ_of_le cCap⟩
  have tab := table ord aa cc C.left_size C.right_size
    (show denseCoreOrderAllowed (ord.val + 30) (a + c) by rw [ordEq]; exact allowed)
    (show ¬refinedCoreOrderAllowed (ord.val + 30) (a + c) by rw [ordEq]; exact forbidden)
    ⟨u,ub⟩ ⟨v,vb⟩
  have pb : p < ord.val + 30 - a - c - u - v := by rw [ordEq]; change p < _; omega
  have qb : q < ord.val + 30 - a - c - u - v - p := by rw [ordEq]; change q < _; omega
  have comp := tab ⟨p,pb⟩ ⟨q,qb⟩ indepA indepB
  change refinedCoreBound (ord.val + 30) a c u v p q < requiredBlockEdges (ord.val + 30) at comp
  rw [ordEq] at comp
  unfold refinedCoreBound at comp
  let cut := a * c + p + q + attachmentGain u v
    (a - (if c = 4 then 4 else 2)) (c - (if a = 4 then 4 else 2))
  change G.edgeCount ≤ G.edgeCountIn (coreExterior C) + cut at whole
  change cut + splitExteriorBound (n-a-c) u v p q < requiredBlockEdges n at comp
  omega

private def checkRefinedSides (b a c : Nat) : Bool :=
  let r := b - a - c
  if 4 ≤ a ∧ 4 ≤ c ∧ denseCoreOrderAllowed b (a + c) ∧ ¬ refinedCoreOrderAllowed b (a + c) then
    (List.range (13 - c)).all fun u =>
      (List.range (13 - a)).all fun v =>
        (List.range (r - u - v)).all fun p =>
          (List.range (r - u - v - p)).all fun q =>
            if u + c + (if p = 0 then 0 else 1) ≤ 12 ∧
                v + a + (if q = 0 then 0 else 1) ≤ 12 then
              decide (refinedCoreBound b a c u v p q < requiredBlockEdges b)
            else true
  else true

private def checkRefinedOrder (b : Nat) : Bool :=
  (List.range 12).all fun a => (List.range 12).all fun c => checkRefinedSides b a c

section

set_option maxRecDepth 24000
set_option maxHeartbeats 0

private theorem refinedCheck30 : checkRefinedOrder 30 = true := by decide +kernel
private theorem refinedCheck31 : checkRefinedOrder 31 = true := by decide +kernel
private theorem refinedCheck32 : checkRefinedOrder 32 = true := by decide +kernel
private theorem refinedCheck33 : checkRefinedOrder 33 = true := by decide +kernel

end

private theorem refined_order_table : RefinedOrderTable := by
  intro ord a c alo clo possible remaining u v
  dsimp only
  intro p q lu lv
  let b := ord.val + 30
  have checked : checkRefinedOrder b = true := by
    have h : b = 30 ∨ b = 31 ∨ b = 32 ∨ b = 33 := by
      have hi := ord.isLt
      change ord.val + 30 = 30 ∨ ord.val + 30 = 31 ∨
        ord.val + 30 = 32 ∨ ord.val + 30 = 33
      omega
    rcases h with h | h | h | h
    · rw [h]; exact refinedCheck30
    · rw [h]; exact refinedCheck31
    · rw [h]; exact refinedCheck32
    · rw [h]; exact refinedCheck33
  have x := List.all_eq_true.mp (List.all_eq_true.mp checked a.val (List.mem_range.mpr a.isLt))
    c.val (List.mem_range.mpr c.isLt)
  simp only [checkRefinedSides,ite_eq_left
    (show 4 ≤ a.val ∧ 4 ≤ c.val ∧ denseCoreOrderAllowed b (a.val + c.val) ∧
      ¬ refinedCoreOrderAllowed b (a.val + c.val) from ⟨alo,clo,possible,remaining⟩)] at x
  have hu := List.all_eq_true.mp x u.val (List.mem_range.mpr u.isLt)
  have hv := List.all_eq_true.mp hu v.val (List.mem_range.mpr v.isLt)
  have hp := List.all_eq_true.mp hv p.val (List.mem_range.mpr p.isLt)
  have hq := List.all_eq_true.mp hp q.val (List.mem_range.mpr q.isLt)
  simpa only [ite_eq_left
    (show u.val + c.val + (if p.val = 0 then 0 else 1) ≤ 12 ∧
      v.val + a.val + (if q.val = 0 then 0 else 1) ≤ 12 from ⟨lu,lv⟩),decide_eq_true_eq] using hq

/-- The classes of `answer-17` restrict a maximal extension of a
specified induced biclique, preserving that biclique in the count. -/
theorem Graph.inducedK44_refined_orders {G : Graph n} (biclique : G.ContainsInducedK44)
    (lo : 30 ≤ n) (hi : n ≤ 33) (conn : G.IsTwoConnected)
    (avoid : ¬G.ContainsC9) (indep : ¬G.HasIndependentSet 13)
    (dense : requiredBlockEdges n ≤ G.edgeCount) :
    ∃ C : G.AlternatingCore, C.IsMaximal ∧ refinedCoreOrderAllowed n C.order := by
  obtain ⟨seed,ls,rs,edges⟩ := G.inducedK44_core biclique
  obtain ⟨C,l,r,maximal⟩ := seed.exists_maximal_extension
  exact ⟨C,maximal,C.refined_order_restriction_of_extension refined_order_table seed maximal l r ls rs edges lo hi conn avoid indep dense⟩

theorem Graph.no_inducedK44_through31 {G : Graph n} (lo : 25 ≤ n) (hi : n ≤ 31)
    (conn : G.IsTwoConnected) (avoid : ¬G.ContainsC9) (indep : ¬G.HasIndependentSet 13)
    (dense : requiredBlockEdges n ≤ G.edgeCount) : ¬ G.ContainsInducedK44 := by
  by_cases small : n ≤ 29
  · exact G.no_inducedK44_of_small_dense_order lo small conn avoid indep dense
  · intro core
    obtain ⟨C,_,restriction⟩ := G.inducedK44_refined_orders core (by omega) (by omega) conn avoid indep dense
    unfold refinedCoreOrderAllowed at restriction
    omega

#print axioms Graph.inducedK44_refined_orders
#print axioms Graph.no_inducedK44_through31


/-- Nonempty subsets of the two attachment labels are encoded as 1, 2,
or 3. Each interior pair must collectively hit both labels. -/
private def earMask (m : Fin 3) : Nat := m.val + 1

private def twoEarEdge (profiles : Fin 4 → Fin 3) (i j : Fin 10) : Bool :=
  let a := min i.val j.val
  let b := max i.val j.val
  if b < 6 then a != b
  else if a < 6 then
    (a == 4 || a == 5) && (earMask (profiles ⟨b - 6,by have := i.isLt; have := j.isLt; omega⟩)).testBit (a - 4)
  else
    ((a == 6) && (b == 7)) || ((a == 8) && (b == 9))

private def twoEarPathChecked (profiles : Fin 4 → Fin 3) (i j : Fin 10) (d : Nat) : Bool :=
  checksPath (twoEarEdge profiles) i j d (finitePath (twoEarEdge profiles) i j d)

private def twoEarProfiles (a b c d : Fin 3) : Fin 4 → Fin 3 :=
  Fin.cases a (Fin.cases b (Fin.cases c (fun _ => d)))

private def minimalTwoEarProfiles : Fin 4 → Fin 3 := twoEarProfiles 0 1 0 1

private def labelsOtherThanEnds (i j : Fin 10) : Prop :=
  ¬ (i = 4 ∧ j = 5) ∧ ¬ (i = 5 ∧ j = 4)

private instance (i j : Fin 10) : Decidable (labelsOtherThanEnds i j) := by
  unfold labelsOtherThanEnds
  infer_instance

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem twoEar_paths_check : ∀ i j : Fin 10, i ≠ j →
    twoEarPathChecked minimalTwoEarProfiles i j 4 = true ∧
    twoEarPathChecked minimalTwoEarProfiles i j 5 = true ∧
    (labelsOtherThanEnds i j → twoEarPathChecked minimalTwoEarProfiles i j 6 = true) := by
  decide +kernel

private def addCrossToTwoEars (profile : Fin 4 → Fin 3) (u v i j : Fin 10) : Bool :=
  twoEarEdge profile i j || (i == u && j == v) || (i == v && j == u)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem twoEar_forbidden_cross_check :
    ∀ u v : Fin 2,
    let U : Fin 10 := ⟨u.val + 6, by omega⟩
    let V : Fin 10 := ⟨v.val + 8, by omega⟩
    let edge := addCrossToTwoEars minimalTwoEarProfiles U V
    checksPath edge U V 8 (finitePath edge U V 8) = true := by
  decide +kernel

/-- Two ears with disjoint interiors on the same attachment pair of a
six-clique. All prescribed edges are found in the ambient graph. -/
structure Graph.SixCliqueTwoEars (G : Graph n) where
  labels : Fin 10 → Fin n
  injective : Function.Injective labels
  edges : ∀ i j, twoEarEdge minimalTwoEarProfiles i j = true → G.Adj (labels i) (labels j)

private theorem Graph.SixCliqueTwoEars.path {G : Graph n} (E : G.SixCliqueTwoEars)
    {i j : Fin 10} {d : Nat}
    (check : twoEarPathChecked minimalTwoEarProfiles i j d = true) :
    G.PathIn d (E.labels i) (E.labels j) ((List.finRange 10).map E.labels) := by
  obtain ⟨P,mem⟩ := lift_checked_path E.labels E.injective (twoEarEdge minimalTwoEarProfiles)
    E.edges _ _ _ _ check
  exact ⟨P,fun t => by obtain ⟨i,eq⟩ := mem t; exact List.mem_map.mpr ⟨i,List.mem_finRange i,eq.symm⟩⟩

theorem Graph.SixCliqueTwoEars.short_paths {G : Graph n} (E : G.SixCliqueTwoEars)
    {i j : Fin 10} (ne : i ≠ j) :
    G.PathIn 4 (E.labels i) (E.labels j) ((List.finRange 10).map E.labels) ∧
    G.PathIn 5 (E.labels i) (E.labels j) ((List.finRange 10).map E.labels) ∧
    (labelsOtherThanEnds i j → G.PathIn 6 (E.labels i) (E.labels j) ((List.finRange 10).map E.labels)) := by
  obtain ⟨p4,p5,p6⟩ := twoEar_paths_check i j ne
  exact ⟨E.path p4,E.path p5,fun h => E.path (p6 h)⟩

/-- Different ears in the same family have no edges between their interiors. -/
theorem Graph.SixCliqueTwoEars.no_edge_between_interiors {G : Graph n} (E : G.SixCliqueTwoEars)
    (avoid : ¬G.ContainsC9) (u v : Fin 2) :
    ¬G.Adj (E.labels ⟨u.val + 6,by omega⟩) (E.labels ⟨v.val + 8,by omega⟩) := by
  intro adjacent
  let U : Fin 10 := ⟨u.val + 6, by omega⟩
  let V : Fin 10 := ⟨v.val + 8, by omega⟩
  let edge := addCrossToTwoEars minimalTwoEarProfiles U V
  have sound (i j) (hit : edge i j = true) : G.Adj (E.labels i) (E.labels j) := by
    simp only [edge,addCrossToTwoEars,Bool.or_eq_true_iff,Bool.and_eq_true_iff,beq_iff_eq] at hit
    rcases hit with (base | ⟨rfl,rfl⟩) | ⟨rfl,rfl⟩
    · exact E.edges _ _ base
    · exact adjacent
    · exact G.symmetric adjacent
  obtain ⟨P,_⟩ := lift_checked_path E.labels E.injective edge sound _ U V 8
    (twoEar_forbidden_cross_check u v)
  exact avoid (G.containsC9_of_eight_path P (G.symmetric adjacent))

#print axioms Graph.SixCliqueTwoEars.short_paths
#print axioms Graph.SixCliqueTwoEars.no_edge_between_interiors


/-- An exterior edge attached to the two ends of the first ear supplies
a second ear with disjoint interior, already in the required labelling. -/
private theorem Graph.SixCliqueEar.has_second_ear_on_labels {G : Graph n} (E : G.SixCliqueEar)
    {u v : Fin n} (uo : ∀ i, E.label i ≠ u) (vo : ∀ i, E.label i ≠ v)
    (left : G.Adj u (E.label 4)) (right : G.Adj v (E.label 5)) (edge : G.Adj u v) :
    ∃ F : G.SixCliqueTwoEars, (∀ i, F.labels i.castSucc.castSucc = E.label i) ∧
      F.labels 8 = u ∧ F.labels 9 = v := by
  let first : Fin 9 → Fin n := Fin.lastCases u E.label
  let labels : Fin 10 → Fin n := Fin.lastCases v first
  have inj₁ : Function.Injective first := injective_lastCases u E.injective uo
  have uv : u ≠ v := fun eq => G.loopless v (eq ▸ edge)
  have inj : Function.Injective labels := injective_lastCases v inj₁ (by
    intro i
    induction i using Fin.lastCases with
    | last => exact uv
    | cast i => simpa only [first,Fin.lastCases_castSucc] using vo i)
  have old (i : Fin 8) : labels i.castSucc.castSucc = E.label i := by
    simp only [labels,first,Fin.lastCases_castSucc]
  have hu : labels 8 = u := by
    have eq : (8 : Fin 10) = (Fin.last 8).castSucc := by decide
    calc
      labels 8 = labels (Fin.last 8).castSucc := congrArg labels eq
      _ = first (Fin.last 8) := Fin.lastCases_castSucc ..
      _ = u := Fin.lastCases_last ..
  have hv : labels 9 = v := Fin.lastCases_last ..
  have h4 : labels 4 = E.label 4 := old 4
  have h5 : labels 5 = E.label 5 := old 5
  refine ⟨⟨labels,inj,?_⟩,old,hu,hv⟩
  intro i j hit
  have tab : ∀ i j : Fin 10, twoEarEdge minimalTwoEarProfiles i j = true →
      (i.val < 8 ∧ j.val < 8 ∧ sixCliqueEarEdge (Fin.ofNat 8 i.val) (Fin.ofNat 8 j.val) = true) ∨
      (i = 4 ∧ j = 8) ∨ (i = 8 ∧ j = 4) ∨ (i = 5 ∧ j = 9) ∨ (i = 9 ∧ j = 5) ∨
      (i = 8 ∧ j = 9) ∨ (i = 9 ∧ j = 8) := by decide +kernel
  rcases tab i j hit with ⟨il,jl,oldEdge⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ |
      ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · have iEq : (Fin.ofNat 8 i.val).castSucc.castSucc = i := Fin.ext (Nat.mod_eq_of_lt il)
    have jEq : (Fin.ofNat 8 j.val).castSucc.castSucc = j := Fin.ext (Nat.mod_eq_of_lt jl)
    rw [← iEq,← jEq,old,old]
    exact E.edges _ _ oldEdge
  · simpa only [h4,hu] using G.symmetric left
  · simpa only [h4,hu] using left
  · simpa only [h5,hv] using G.symmetric right
  · simpa only [h5,hv] using right
  · simpa only [hu,hv] using edge
  · simpa only [hu,hv] using G.symmetric edge

theorem Graph.SixCliqueEar.has_second_ear {G : Graph n} (E : G.SixCliqueEar)
    {u v : Fin n} (uo : ∀ i, E.label i ≠ u) (vo : ∀ i, E.label i ≠ v)
    (left : G.Adj u (E.label 4)) (right : G.Adj v (E.label 5)) (edge : G.Adj u v) :
    Nonempty G.SixCliqueTwoEars := by
  obtain ⟨F,_,_,_⟩ := E.has_second_ear_on_labels uo vo left right edge
  exact ⟨F⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem twoEar_forbidden_clique_contact_check :
    ∀ u v : Fin 4,
    let U : Fin 10 := ⟨u.val + 6, by omega⟩
    let V : Fin 10 := ⟨v.val, by omega⟩
    let edge := twoEarEdge minimalTwoEarProfiles
    checksPath edge U V 8 (finitePath edge U V 8) = true := by
  decide +kernel

private theorem Graph.SixCliqueTwoEars.no_contact_outside_ends {G : Graph n} (E : G.SixCliqueTwoEars)
    (avoid : ¬G.ContainsC9) (u v : Fin 4) :
    ¬G.Adj (E.labels ⟨u.val + 6,by omega⟩) (E.labels ⟨v.val,by omega⟩) := by
  intro h
  obtain ⟨P,_⟩ := lift_checked_path E.labels E.injective (twoEarEdge minimalTwoEarProfiles)
    E.edges _ _ _ 8 (twoEar_forbidden_clique_contact_check u v)
  exact avoid (G.containsC9_of_eight_path P (G.symmetric h))

/-- A six-clique with two ears on one attachment pair has at most
25 induced edges. Its four interior vertices have no cross-ear edges. -/
theorem Graph.SixCliqueTwoEars.edge_budget {G : Graph n} (E : G.SixCliqueTwoEars)
    (avoid : ¬G.ContainsC9) : (G.induced E.labels).edgeCount ≤ 25 := by
  classical
  let allowed : Fin 10 × Fin 10 → Bool := fun e => twoEarEdge (fun _ => 2) e.1 e.2
  have count : (edgePairs 10).countP allowed = 25 := by decide +kernel
  have forces : ∀ i j : Fin 10, i < j → allowed (i,j) = false →
      (i.val < 4 ∧ 6 ≤ j.val) ∨ (6 ≤ i.val ∧ i.val < 8 ∧ 8 ≤ j.val) := by decide +kernel
  rw [← count]
  apply List.countP_mono_left
  intro e mem he
  by_cases ha : allowed e = true
  · exact ha
  · have f := forces e.1 e.2 (edgePairs_lt_of_mem mem) (Bool.eq_false_iff.mpr ha)
    have edge : G.Adj (E.labels e.1) (E.labels e.2) := of_decide_eq_true he
    rcases f with ⟨i,j⟩ | ⟨i,k,j⟩
    · let u : Fin 4 := ⟨e.2.val - 6,by have := e.2.isLt; omega⟩
      let v : Fin 4 := ⟨e.1.val,i⟩
      have eq : (⟨u.val + 6,by omega⟩ : Fin 10) = e.2 := Fin.ext (by change e.2.val - 6 + 6 = e.2.val; omega)
      exact False.elim (E.no_contact_outside_ends avoid u v (eq.symm ▸ G.symmetric edge))
    · let u : Fin 2 := ⟨e.1.val - 6,by omega⟩
      let v : Fin 2 := ⟨e.2.val - 8,by have := e.2.isLt; omega⟩
      have eqU : (⟨u.val + 6,by omega⟩ : Fin 10) = e.1 := Fin.ext (by change e.1.val - 6 + 6 = e.1.val; omega)
      have eqV : (⟨v.val + 8,by omega⟩ : Fin 10) = e.2 := Fin.ext (by change e.2.val - 8 + 8 = e.2.val; omega)
      exact False.elim (E.no_edge_between_interiors avoid u v (eqU.symm ▸ (eqV.symm ▸ edge)))

#print axioms Graph.SixCliqueEar.has_second_ear
#print axioms Graph.SixCliqueTwoEars.edge_budget


set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem two_ear_attachment_table : ∀ i j k : Fin 10, i < j → j < k →
    twoEarPathChecked minimalTwoEarProfiles i j 7 = true ∨
    twoEarPathChecked minimalTwoEarProfiles i k 7 = true ∨
    twoEarPathChecked minimalTwoEarProfiles j k 7 = true := by
  decide +kernel

private theorem Graph.SixCliqueTwoEars.exterior_degree {G : Graph n} (E : G.SixCliqueTwoEars)
    (avoid : ¬G.ContainsC9) {u : Fin n} (outside : ∀ i, E.labels i ≠ u) :
    G.degreeIn ((List.finRange 10).map E.labels) u ≤ 2 := by
  classical
  apply Classical.byContradiction
  intro high
  let N := (List.finRange 10).filter (fun i => decide (G.Adj u (E.labels i)))
  have count : N.length = G.degreeIn ((List.finRange 10).map E.labels) u := by
    rw [Graph.degreeIn,List.countP_map,List.countP_eq_length_filter]
    rfl
  have ordered : N.Pairwise (· < ·) := (List.pairwise_lt_finRange 10).filter _
  have big : 3 ≤ N.length := by omega
  let a := N[0]'(by omega)
  let b := N[1]'(by omega)
  let c := N[2]'(by omega)
  have ab : a < b := List.pairwise_iff_getElem.mp ordered 0 1 (by omega) (by omega) (by decide)
  have bc : b < c := List.pairwise_iff_getElem.mp ordered 1 2 (by omega) (by omega) (by decide)
  have endpoint {i : Nat} (lt : i < N.length) : G.Adj u (E.labels (N[i]'lt)) :=
    of_decide_eq_true (List.mem_filter.mp (List.getElem_mem lt)).2
  have close {i j : Fin 10} (check : twoEarPathChecked minimalTwoEarProfiles i j 7 = true)
      (ui : G.Adj u (E.labels i)) (uj : G.Adj u (E.labels j)) : False := by
    obtain ⟨Q,mem⟩ := E.path check
    apply avoid (G.containsC9_of_seven_path Q u ?_ ui (G.symmetric uj))
    intro t eq
    obtain ⟨k,_,he⟩ := List.mem_map.mp (mem t)
    exact outside k (he.trans eq)
  rcases two_ear_attachment_table a b c ab bc with h | h | h
  · exact close h (endpoint (by omega)) (endpoint (by omega))
  · exact close h (endpoint (by omega)) (endpoint (by omega))
  · exact close h (endpoint (by omega)) (endpoint (by omega))

/-- Counting the ten-vertex nucleus, the cut and its complement
excludes two ears on one attachment pair at orders 25 through 30. -/
theorem Graph.no_two_sixCliqueEars_through30 {G : Graph n} (lo : 25 ≤ n) (hi : n ≤ 30)
    (avoid : ¬G.ContainsC9) (dense : requiredBlockEdges n ≤ G.edgeCount) :
    ¬ Nonempty G.SixCliqueTwoEars := by
  rintro ⟨E⟩
  obtain ⟨R,ndR,outer,_,perm,len⟩ := Graph.partition_around E.labels E.injective
  let core := (List.finRange 10).map E.labels
  have coreCap := E.edge_budget avoid
  rw [← (G.induced E.labels).edgeCountIn_finRange,G.edgeCountIn_induced] at coreCap
  change G.edgeCountIn core ≤ 25 at coreCap
  have exterior := G.small_induced_edge_count avoid R ndR (by omega)
  have cut := sum_map_bound R (G.degreeIn core) 2 (fun x hx =>
    E.exterior_degree avoid (fun i => (outer x hx i).symm))
  have count := G.edgeCountIn_perm perm
  rw [G.edgeCountIn_finRange,G.edgeCountIn_append] at count
  change G.edgeCount = G.edgeCountIn R + G.edgeCountIn core + (R.map (G.degreeIn core)).sum at count
  have table : ∀ b : Fin 31, 25 ≤ b.val →
      25 + 2 * (b.val - 10) + cycleFreeEdgeBound (b.val - 10) < requiredBlockEdges b.val := by decide +kernel
  have strict := table ⟨n,by omega⟩ lo
  change 25 + 2 * (n - 10) + cycleFreeEdgeBound (n - 10) < requiredBlockEdges n at strict
  rw [show n - 10 = R.length by omega] at strict
  omega

#print axioms Graph.no_two_sixCliqueEars_through30


/-- With the inter-ear edges forbidden and at most two clique neighbours
per interior vertex, each further ear contributes at most five edges. -/
theorem Graph.sixClique_ear_family_edge_budget {G : Graph n}
    (avoid : ¬G.ContainsC9) (clique : List (Fin n)) (ln : clique.length = 6)
    (nd : clique.Nodup) (ears : List (Fin n × Fin n))
    (separated : ears.Pairwise (fun a b => ∀ u ∈ [a.1,a.2], ∀ v ∈ [b.1,b.2], ¬ G.Adj u v))
    (contacts : ∀ e ∈ ears, G.degreeIn clique e.1 ≤ 2 ∧ G.degreeIn clique e.2 ≤ 2) :
    G.edgeCountIn ((ears.flatMap fun e => [e.1,e.2]) ++ clique) ≤ 15 + 5 * ears.length := by
  classical
  let vertices (es : List (Fin n × Fin n)) := es.flatMap fun e => [e.1,e.2]
  have vlen (es) : (vertices es).length = 2 * es.length := by
    induction es with
    | nil => rfl
    | cons e es ih =>
      change ([e.1,e.2] ++ vertices es).length = 2 * (e :: es).length
      simp only [List.length_append,List.length_cons,List.length_nil,ih,Nat.mul_add,Nat.mul_one]
      omega
  have inside (es : List (Fin n × Fin n))
      (sep : es.Pairwise (fun a b => ∀ u ∈ [a.1,a.2], ∀ v ∈ [b.1,b.2], ¬ G.Adj u v)) :
      G.edgeCountIn (vertices es) ≤ es.length := by
    induction es with
    | nil => exact Nat.le_refl 0
    | cons e rest ih =>
      obtain ⟨cross,tail⟩ := List.pairwise_cons.mp sep
      have eRest := ih tail
      have ePair : G.edgeCountIn [e.1,e.2] ≤ 1 := by
        have d := G.degreeIn_le_length [e.2] e.1
        have zero : G.degreeIn [] e.2 = 0 := rfl
        simp only [Graph.edgeCountIn,zero,Nat.add_zero]
        exact d
      have empty (u) (hu : u ∈ [e.1,e.2]) : G.degreeIn (vertices rest) u = 0 := by
        apply G.degreeIn_zero_of_no_adj
        intro v hv
        obtain ⟨f,hf,hv'⟩ := List.mem_flatMap.mp hv
        exact cross f hf u hu v hv'
      have noCut := sum_map_bound [e.1,e.2] (G.degreeIn (vertices rest)) 0 (fun x hx =>
        Nat.le_of_eq (empty x hx))
      change G.edgeCountIn ([e.1,e.2] ++ vertices rest) ≤ (e :: rest).length
      rw [G.edgeCountIn_append]
      simp only [List.length_cons,Nat.mul_zero] at noCut ⊢
      omega
  have totalCut := sum_map_bound (vertices ears) (G.degreeIn clique) 2 (fun x hx => by
    obtain ⟨f,hf,inPair⟩ := List.mem_flatMap.mp hx
    rcases (show x = f.1 ∨ x = f.2 by simpa using inPair) with rfl | rfl
    · exact (contacts f hf).1
    · exact (contacts f hf).2)
  have coreCap := G.small_induced_edge_count avoid clique nd (by omega)
  rw [ln] at coreCap
  change G.edgeCountIn clique ≤ 15 at coreCap
  have earCap := inside ears separated
  rw [vlen] at totalCut
  change G.edgeCountIn (vertices ears ++ clique) ≤ _
  rw [G.edgeCountIn_append]
  omega

#print axioms Graph.sixClique_ear_family_edge_budget

/-- A shortest positive-length exterior path between vertices that can use
distinct attachment labels in the core. -/
structure Graph.ShortestAttachmentPath (G : Graph n) (core : List (Fin n)) where
  length : Nat
  positive : 0 < length
  start : Fin n
  finish : Fin n
  left : Fin n
  right : Fin n
  left_mem : left ∈ core
  right_mem : right ∈ core
  labels_distinct : left ≠ right
  left_edge : G.Adj start left
  right_edge : G.Adj finish right
  path : G.SimplePath length start finish
  exterior : ∀ i, path.vertex i ∉ core
  shortest : ∀ {d x y a b}, 0 < d → a ∈ core → b ∈ core → a ≠ b →
    G.Adj x a → G.Adj y b →
    (P : G.SimplePath d x y) → (∀ i, P.vertex i ∉ core) → length ≤ d

private theorem least_natural_with {p : Nat → Prop} (existsP : ∃ d, p d) :
    ∃ d, p d ∧ ∀ e, p e → d ≤ e := by
  classical
  obtain ⟨d, hd⟩ := existsP
  induction d using Nat.strongRecOn with
  | ind d ih =>
    by_cases small : ∃ e, e < d ∧ p e
    · obtain ⟨e, lt, he⟩ := small
      exact ih e lt he
    · exact ⟨d,hd,fun e he => Nat.le_of_not_gt (fun lt => small ⟨e,lt,he⟩)⟩

private theorem Graph.SimplePath.first_core_contact {G : Graph n} {d : Nat} {u v : Fin n}
    (P : G.SimplePath d u v) (core : List (Fin n)) (uo : u ∉ core) (vi : v ∈ core) :
    ∃ j : Fin d, P.vertex j.succ ∈ core ∧
        ∀ i : Fin (d + 1), i.val ≤ j.val → P.vertex i ∉ core := by
  let hit (j : Nat) : Prop := ∃ h : j < d + 1, P.vertex ⟨j,h⟩ ∈ core
  have last : hit d := ⟨Nat.lt_succ_self _,P.last.symm ▸ vi⟩
  obtain ⟨k,⟨hk,mem⟩,min⟩ := least_natural_with ⟨d,last⟩
  have pos : 0 < k := by
    apply Classical.byContradiction
    intro hp
    have eq : (⟨k,hk⟩ : Fin (d + 1)) = 0 := Fin.ext (by change k = 0; omega)
    have vu : P.vertex ⟨k,hk⟩ = u := (congrArg P.vertex eq).trans P.first
    exact uo (vu ▸ mem)
  let j : Fin d := ⟨k-1,by omega⟩
  have eq : j.succ = ⟨k,hk⟩ := Fin.ext (by change k - 1 + 1 = k; omega)
  refine ⟨j,by rw [eq]; exact mem,?_⟩
  intro i le inCore
  have lower := min i.val ⟨i.isLt,inCore⟩
  change i.val ≤ k - 1 at le
  omega

private theorem Graph.SimplePath.prefix_at {G : Graph n} {d : Nat} {u v : Fin n}
    (P : G.SimplePath d u v) (i : Fin (d + 1)) :
    ∃ Q : G.SimplePath i.val u (P.vertex i),
      ∀ j : Fin (i.val + 1), Q.vertex j = P.vertex ⟨j.val,by have := j.isLt; have := i.isLt; omega⟩ := by
  let Q := P.segment (0 : Fin (d + 1)) i (by simp)
  exact ⟨Q.reframe P.first rfl,fun j => congrArg P.vertex (Fin.ext (Nat.zero_add _))⟩

/-- An exterior edge in a two-connected graph guarantees an exterior path
with distinct attachment labels, as long as the core contains two vertices. -/
theorem Graph.exists_shortest_attachment_path {G : Graph n} (core : List (Fin n))
    (conn : G.IsTwoConnected) {a b u v : Fin n} (ha : a ∈ core) (hb : b ∈ core) (ab : a ≠ b)
    (uo : u ∉ core) (vo : v ∉ core) (uv : G.Adj u v) :
    Nonempty (G.ShortestAttachmentPath core) := by
  let spans (d : Nat) : Prop := 0 < d ∧ ∃ x y c f, c ∈ core ∧ f ∈ core ∧ c ≠ f ∧
    G.Adj x c ∧ G.Adj y f ∧ ∃ P : G.SimplePath d x y, ∀ i, P.vertex i ∉ core
  have initial : ∃ d, spans d := by
    obtain ⟨size,P,_⟩ := conn.2 b u a (fun h => uo (h ▸ hb)) ab
    obtain ⟨i,ic,hout⟩ := P.first_core_contact core uo ha
    let z := P.vertex i.castSucc
    let h := P.vertex i.succ
    have hz : z ∉ core := hout i.castSucc (Nat.le_refl i.val)
    have zh : G.Adj z h := P.consecutive i
    have neighbour : ∃ w, w ∉ core ∧ G.Adj z w := by
      by_cases first : i.val = 0
      · have pos : i.castSucc = 0 := Fin.ext first
        have eq : z = u := (congrArg P.vertex pos).trans P.first
        exact ⟨v,vo,eq.symm ▸ uv⟩
      · let j : Fin size := ⟨i.val-1,by have := i.isLt; omega⟩
        have e : j.succ = i.castSucc := Fin.ext (by change i.val - 1 + 1 = i.val; omega)
        refine ⟨P.vertex j.castSucc,hout j.castSucc (by change i.val - 1 ≤ i.val; omega), ?_⟩
        have edge := P.consecutive j
        rw [e] at edge
        exact G.symmetric edge
    obtain ⟨w,wo,zw⟩ := neighbour
    obtain ⟨_,Q,avoids⟩ := conn.2 z w a (fun h => G.loopless z (h ▸ zw)) (fun h => hz (h ▸ ha))
    obtain ⟨j,jc,qout⟩ := Q.first_core_contact core wo ha
    obtain ⟨Q',hq⟩ := Q.prefix_at j.castSucc
    have fresh (i : Fin (j.val + 1)) : Q'.reverse.vertex i ≠ z := by
      intro eq
      exact avoids _ ((hq i.rev).symm.trans eq)
    let U := Q'.reverse.snoc z fresh (G.symmetric zw)
    let T := U.reverse
    have to : ∀ i, T.vertex i ∉ core := by
      intro i
      change U.vertex i.rev ∉ core
      induction i.rev using Fin.lastCases with
      | last => simpa only [U.last] using hz
      | cast i =>
        simp only [U,Graph.SimplePath.snoc,Fin.lastCases_castSucc]
        change Q'.vertex i.rev ∉ core
        rw [hq]
        exact qout _ (Nat.le_of_lt_succ i.rev.isLt)
    by_cases different : h ≠ Q.vertex j.succ
    · exact ⟨j.val+1,by omega,z,Q.vertex j.castSucc,h,Q.vertex j.succ,ic,jc,different,zh,Q.consecutive j,T,to⟩
    have heq : h = Q.vertex j.succ := Classical.byContradiction different
    have jc' : G.Adj (Q.vertex j.castSucc) h := by rw [heq]; exact Q.consecutive j
    obtain ⟨s,hs,sne⟩ : ∃ s, s ∈ core ∧ s ≠ h := by
      by_cases ah : a = h
      · exact ⟨b,hb,fun bh => ab (ah.trans bh.symm)⟩
      · exact ⟨a,ha,ah⟩
    obtain ⟨_,L,lav⟩ := conn.2 h z s (fun eq => hz (eq ▸ ic)) sne
    obtain ⟨k,kc,lout⟩ := L.first_core_contact core hz hs
    have lh : L.vertex k.succ ≠ h := lav k.succ
    by_cases first : k.val = 0
    · have e : L.vertex k.castSucc = z :=
        (congrArg L.vertex (show k.castSucc = 0 from Fin.ext first)).trans L.first
      have zl : G.Adj z (L.vertex k.succ) := by simpa only [e] using L.consecutive k
      exact ⟨j.val+1,by omega,z,Q.vertex j.castSucc,L.vertex k.succ,h,kc,ic,lh,zl,jc',T,to⟩
    · obtain ⟨L',hl⟩ := L.prefix_at k.castSucc
      exact ⟨k.val,by omega,z,L.vertex k.castSucc,h,L.vertex k.succ,ic,kc,Ne.symm lh,
        zh,L.consecutive k,L',fun i => by rw [hl]; exact lout _ (Nat.le_of_lt_succ i.isLt)⟩
  obtain ⟨d,⟨pos,x,y,c,f,hc,hf,cf,xc,yf,P,Po⟩,smallest⟩ := least_natural_with initial
  exact ⟨⟨d,pos,x,y,c,f,hc,hf,cf,xc,yf,P,Po,fun dp ap bp ab xa yb P out =>
    smallest _ ⟨dp,_,_,_,_,ap,bp,ab,xa,yb,P,out⟩⟩⟩

private theorem Graph.SimplePath.segment_uses_positions {G : Graph n} {d : Nat} {u v : Fin n}
    (P : G.SimplePath d u v) {i j : Fin (d + 1)} (le : i.val ≤ j.val)
    (t : Fin (j.val - i.val + 1)) :
    ∃ k, (P.segment i j le).vertex t = P.vertex k ∧ i.val ≤ k.val ∧ k.val ≤ j.val := by
  have ht := t.isLt
  exact ⟨⟨i.val+t.val,by have := j.isLt; omega⟩,rfl,by change i.val ≤ i.val + t.val; omega,
    by change i.val + t.val ≤ j.val; omega⟩

/-- An interior vertex of a shortest exterior path has no attachment. -/
theorem Graph.ShortestAttachmentPath.no_internal_attachment {G : Graph n} {core : List (Fin n)}
    (S : G.ShortestAttachmentPath core) {i : Fin (S.length+1)}
    (lo : 0 < i.val) (hi : i.val < S.length) {c : Fin n} (hc : c ∈ core)
    (edge : G.Adj (S.path.vertex i) c) : False := by
  by_cases diff : S.left ≠ c
  · obtain ⟨P,hP⟩ := S.path.prefix_at i
    have lower := S.shortest lo S.left_mem hc diff S.left_edge edge P (fun t => hP t ▸ S.exterior _)
    omega
  have diff' : c ≠ S.right := fun h => diff (h ▸ S.labels_distinct)
  let le : i.val ≤ (Fin.last S.length).val := Nat.le_of_lt hi
  let P := S.path.segment i (Fin.last S.length) le
  have out (t) : P.vertex t ∉ core := by
    obtain ⟨k,hk,_,_⟩ := S.path.segment_uses_positions le t
    exact hk ▸ S.exterior k
  have lower := S.shortest (by change 0 < S.length - i.val; omega) hc S.right_mem diff'
    edge S.right_edge (P.reframe rfl S.path.last) out
  omega

private theorem Graph.SimplePath.join_outside {G : Graph n} {core : List (Fin n)}
    {d e : Nat} {a b c : Fin n} (P : G.SimplePath d a b) (Q : G.SimplePath e b c)
    (disjoint : ∀ i j, P.vertex i = Q.vertex j → P.vertex i = b)
    (pout : ∀ i, P.vertex i ∉ core) (qout : ∀ i, Q.vertex i ∉ core) :
    ∀ i, (P.join Q disjoint).vertex i ∉ core := by
  intro i
  by_cases lo : i.val < d
  · rw [P.join_vertex_left Q disjoint i lo]
    exact pout _
  · rw [P.join_vertex_right Q disjoint i (by omega)]
    exact qout _

private theorem Graph.ShortestAttachmentPath.splice_bound {G : Graph n} {core : List (Fin n)}
    (S : G.ShortestAttachmentPath core) {i j : Fin (S.length+1)} (lt : i.val < j.val)
    {d : Nat} (pos : 0 < d) (T : G.SimplePath d (S.path.vertex i) (S.path.vertex j))
    (Tout : ∀ k, T.vertex k ∉ core)
    (intersections : ∀ k t, T.vertex k = S.path.vertex t → t = i ∨ t = j) :
    j.val ≤ i.val + d := by
  obtain ⟨A,hA⟩ := S.path.prefix_at i
  let le : j.val ≤ (Fin.last S.length).val := Nat.le_of_lt_succ j.isLt
  let C := (S.path.segment j (Fin.last S.length) le).reframe rfl S.path.last
  have hC (t : Fin (S.length-j.val+1)) : ∃ k, C.vertex t = S.path.vertex k ∧ j.val ≤ k.val := by
    obtain ⟨k,hk,hlo,_⟩ := S.path.segment_uses_positions le t
    exact ⟨k,hk,hlo⟩
  have disAB (p q) (eq : A.vertex p = T.vertex q) : A.vertex p = S.path.vertex i := by
    rw [hA] at eq ⊢
    rcases intersections q _ eq.symm with hi | hj
    · exact congrArg S.path.vertex hi
    · have hjv := congrArg (fun t : Fin (S.length+1) => t.val) hj
      change p.val = j.val at hjv
      have := p.isLt
      omega
  let B := A.join T disAB
  have disBC (p q) (eq : B.vertex p = C.vertex q) : B.vertex p = S.path.vertex j := by
    obtain ⟨k,hk,hlo⟩ := hC q
    rw [hk] at eq
    by_cases low : p.val < i.val
    · rw [A.join_vertex_left T disAB p low,hA] at eq
      have same := congrArg (fun t : Fin (S.length+1) => t.val) (S.path.injective eq)
      change p.val = k.val at same
      omega
    · rw [A.join_vertex_right T disAB p (by omega)] at eq ⊢
      rcases intersections _ _ eq with hi | hj
      · have same := congrArg (fun t : Fin (S.length+1) => t.val) hi
        omega
      · exact eq.trans (congrArg S.path.vertex hj)
  have outA (p) : A.vertex p ∉ core := by rw [hA]; exact S.exterior _
  have outB := A.join_outside T disAB outA Tout
  have outC (q) : C.vertex q ∉ core := by obtain ⟨k,hk,_⟩ := hC q; exact hk ▸ S.exterior k
  have lower := S.shortest (by omega : 0 < i.val + d + (S.length-j.val))
    S.left_mem S.right_mem S.labels_distinct S.left_edge S.right_edge
    (B.join C disBC) (B.join_outside C disBC outB outC)
  omega

/-- Every edge of a shortest attachment path joins consecutive positions. -/
theorem Graph.ShortestAttachmentPath.no_chord {G : Graph n} {core : List (Fin n)}
    (S : G.ShortestAttachmentPath core) {i j : Fin (S.length+1)}
    (edge : G.Adj (S.path.vertex i) (S.path.vertex j)) : j.val ≤ i.val + 1 := by
  by_cases lt : i.val < j.val
  · refine S.splice_bound lt (by decide) (Graph.SimplePath.one edge) ?_ ?_
    · intro k
      change (if k.val = 0 then S.path.vertex i else S.path.vertex j) ∉ core
      split <;> exact S.exterior _
    · intro k t eq
      change (if k.val = 0 then S.path.vertex i else S.path.vertex j) = S.path.vertex t at eq
      split at eq
      · exact Or.inl (S.path.injective eq.symm)
      · exact Or.inr (S.path.injective eq.symm)
  · omega

/-- Neighbours on the path of a fresh exterior vertex lie within two positions. -/
theorem Graph.ShortestAttachmentPath.neighbour_span {G : Graph n} {core : List (Fin n)}
    (S : G.ShortestAttachmentPath core) {w : Fin n} (wo : w ∉ core)
    (fresh : ∀ k, S.path.vertex k ≠ w) {i j : Fin (S.length+1)}
    (left : G.Adj (S.path.vertex i) w) (right : G.Adj w (S.path.vertex j)) :
    j.val ≤ i.val + 2 := by
  by_cases lt : i.val < j.val
  · let Q := Graph.SimplePath.one left
    have qfresh (k : Fin 2) : Q.vertex k ≠ S.path.vertex j := by
      change (if k.val = 0 then S.path.vertex i else w) ≠ S.path.vertex j
      split
      · exact fun eq => (Nat.ne_of_lt lt) (congrArg Fin.val (S.path.injective eq))
      · exact (fresh j).symm
    let T := Q.snoc (S.path.vertex j) qfresh right
    refine S.splice_bound lt (by decide) T ?_ ?_
    · intro k
      induction k using Fin.lastCases with
      | last => simp only [T,Graph.SimplePath.snoc,Fin.lastCases_last]; exact S.exterior j
      | cast k =>
        simp only [T,Graph.SimplePath.snoc,Fin.lastCases_castSucc]
        change (if k.val = 0 then S.path.vertex i else w) ∉ core
        split
        · exact S.exterior i
        · exact wo
    · intro k t eq
      induction k using Fin.lastCases with
      | last =>
        simp only [T,Graph.SimplePath.snoc,Fin.lastCases_last] at eq
        exact Or.inr (S.path.injective eq.symm)
      | cast k =>
        simp only [T,Graph.SimplePath.snoc,Fin.lastCases_castSucc] at eq
        change (if k.val = 0 then S.path.vertex i else w) = S.path.vertex t at eq
        split at eq
        · exact Or.inl (S.path.injective eq.symm)
        · exact False.elim (fresh t eq.symm)
  · omega

theorem Graph.ShortestAttachmentPath.distance_from_left {G : Graph n} {core : List (Fin n)}
    (S : G.ShortestAttachmentPath core) {w c : Fin n} (wo : w ∉ core)
    (fresh : ∀ k, S.path.vertex k ≠ w) (hc : c ∈ core) (different : S.left ≠ c)
    (wc : G.Adj w c) {i : Fin (S.length+1)} (iw : G.Adj (S.path.vertex i) w) :
    S.length ≤ i.val + 1 := by
  obtain ⟨P,hP⟩ := S.path.prefix_at i
  have new (j) : P.vertex j ≠ w := fun eq => fresh _ ((hP j).symm.trans eq)
  let Q := P.snoc w new iw
  have out (j) : Q.vertex j ∉ core := by
    induction j using Fin.lastCases with
    | last => rw [Q.last]; exact wo
    | cast j =>
      simp only [Q,Graph.SimplePath.snoc,Fin.lastCases_castSucc,hP]
      exact S.exterior _
  exact S.shortest (Nat.succ_pos _) S.left_mem hc different S.left_edge wc Q out

theorem Graph.ShortestAttachmentPath.distance_from_right {G : Graph n} {core : List (Fin n)}
    (S : G.ShortestAttachmentPath core) {w c : Fin n} (wo : w ∉ core)
    (fresh : ∀ k, S.path.vertex k ≠ w) (hc : c ∈ core) (different : S.right ≠ c)
    (wc : G.Adj w c) {i : Fin (S.length+1)} (iw : G.Adj (S.path.vertex i) w) :
    i.val ≤ 1 := by
  let S' : G.ShortestAttachmentPath core :=
    ⟨S.length,S.positive,S.finish,S.start,S.right,S.left,S.right_mem,S.left_mem,
      S.labels_distinct.symm,S.right_edge,S.left_edge,S.path.reverse,fun i => S.exterior i.rev,
      fun pos ha hb diff xa yb P out => S.shortest pos ha hb diff xa yb P out⟩
  have bound := S'.distance_from_left wo (fun i => fresh i.rev) hc different wc
    (i := i.rev) (by simpa [S',Graph.SimplePath.reverse] using iw)
  change S.length ≤ (i.rev).val + 1 at bound
  rw [show (i.rev).val = S.length-i.val from by simp [Fin.rev]] at bound
  omega

theorem Graph.ShortestAttachmentPath.contact_count {G : Graph n} {core : List (Fin n)}
    (S : G.ShortestAttachmentPath core) {w : Fin n} {labels : List (Fin (S.length+1))}
    (all : ∀ i, G.Adj w (S.path.vertex i) → i ∈ labels) :
    G.degreeIn S.path.vertexList w ≤ labels.length := by
  classical
  let ns := (List.finRange (S.length+1)).filter (fun i => decide (G.Adj w (S.path.vertex i)))
  have sub : ns ⊆ labels := fun i hi => all i (of_decide_eq_true (List.mem_filter.mp hi).2)
  have nd : ns.Nodup := (List.nodup_finRange _).filter _
  have le := nd.length_le_of_subset sub
  rw [Graph.degreeIn,Graph.SimplePath.vertexList,List.countP_map,List.countP_eq_length_filter]
  exact le

/-- The cost of attaching a vertex outside the core and the path. It is at
most three unless its contacts are concentrated in the core. -/
theorem Graph.ShortestAttachmentPath.degree_to_core_and_path {G : Graph n} {core : List (Fin n)}
    (S : G.ShortestAttachmentPath core) (nd : core.Nodup) (long : 4 ≤ S.length)
    {w : Fin n} (wo : w ∉ core) (fresh : ∀ k, S.path.vertex k ≠ w) :
    G.degreeIn (S.path.vertexList ++ core) w ≤ max 3 (G.degreeIn core w) := by
  classical
  rw [G.degreeIn_append]
  by_cases ht : ∃ c ∈ core, G.Adj w c
  · obtain ⟨c,hc,wc⟩ := ht
    by_cases multiple : ∃ b ∈ core, G.Adj w b ∧ b ≠ c
    · obtain ⟨b,hb,wb,bc⟩ := multiple
      have different (label : Fin n) : ∃ a ∈ core, G.Adj w a ∧ label ≠ a := by
        by_cases eq : label = c
        · exact ⟨b,hb,wb,fun h => bc (h.symm.trans eq)⟩
        · exact ⟨c,hc,wc,eq⟩
      have no (i) (wi : G.Adj w (S.path.vertex i)) : False := by
        obtain ⟨x,hx,ex,dx⟩ := different S.left
        obtain ⟨y,hy,ey,dy⟩ := different S.right
        have l := S.distance_from_left wo fresh hx dx ex (G.symmetric wi)
        have r := S.distance_from_right wo fresh hy dy ey (G.symmetric wi)
        omega
      have cap := S.contact_count (labels := []) (fun i wi => (no i wi).elim)
      simp only [List.length_nil] at cap
      have := Nat.le_max_right 3 (G.degreeIn core w)
      omega
    have one : G.degreeIn core w ≤ 1 := by
      let ns := core.filter (fun i => decide (G.Adj w i))
      have sub : ns ⊆ [c] := by
        intro b hb
        obtain ⟨hb,edge⟩ := List.mem_filter.mp hb
        by_cases eq : b = c
        · simp [eq]
        · exact (multiple ⟨b,hb,of_decide_eq_true edge,eq⟩).elim
      have hnd : ns.Nodup := nd.filter _
      have le := hnd.length_le_of_subset sub
      simpa only [ns,Graph.degreeIn,List.countP_eq_length_filter,List.length_cons,List.length_nil] using le
    have two : G.degreeIn S.path.vertexList w ≤ 2 := by
      by_cases dif : S.right ≠ c
      · have lt : 1 < S.length + 1 := by omega
        have bound := S.contact_count (labels := [⟨0,by omega⟩,⟨1,lt⟩]) (fun i wi => by
          have val := S.distance_from_right wo fresh hc dif wc (G.symmetric wi)
          rcases (show i.val = 0 ∨ i.val = 1 from by omega) with h | h
          · exact List.mem_cons.mpr (Or.inl (Fin.ext h))
          · exact List.mem_cons.mpr (Or.inr (List.mem_singleton.mpr (Fin.ext h))))
        exact bound
      · have dl : S.left ≠ c := fun h => S.labels_distinct (h.trans (Classical.byContradiction dif).symm)
        have bound := S.contact_count (labels := [⟨S.length-1,by omega⟩,Fin.last S.length]) (fun i wi => by
          have val := S.distance_from_left wo fresh hc dl wc (G.symmetric wi)
          rcases (show i.val = S.length-1 ∨ i.val = S.length from by have := i.isLt; omega) with h | h
          · exact List.mem_cons.mpr (Or.inl (Fin.ext h))
          · exact List.mem_cons.mpr (Or.inr (List.mem_singleton.mpr (Fin.ext h))))
        exact bound
    have := Nat.le_max_left 3 (G.degreeIn core w)
    omega
  have zero : G.degreeIn core w = 0 := List.countP_eq_zero.mpr (fun c hc eq =>
    ht ⟨c,hc,of_decide_eq_true eq⟩)
  rw [zero]
  simp only [Nat.add_zero,Nat.max_zero]
  let has (i : Nat) : Prop := ∃ hi : i < S.length+1, G.Adj w (S.path.vertex ⟨i,hi⟩)
  by_cases h : ∃ i, has i
  · obtain ⟨k,⟨hk,wk⟩,least⟩ := least_natural_with h
    let range := ([k,k+1,k+2] : List Nat).filterMap (fun j => if h : j < S.length+1 then some (⟨j,h⟩ : Fin (S.length+1)) else none)
    have total : G.degreeIn S.path.vertexList w ≤ range.length := S.contact_count (labels := range) (fun i wi => by
      have hlo := least i.val ⟨i.isLt,wi⟩
      have hhi := S.neighbour_span wo fresh (G.symmetric wk) wi
      change i.val ≤ k + 2 at hhi
      apply List.mem_filterMap.mpr
      refine ⟨i.val,?_,by simp [i.isLt]⟩
      simp only [List.mem_cons]
      omega)
    have cap : range.length ≤ 3 := List.length_filterMap_le ..
    omega
  · have bound := S.contact_count (labels := []) (fun i wi => (h ⟨i.val,i.isLt,wi⟩).elim)
    simp at bound
    omega

private theorem Graph.ShortestAttachmentPath.path_edge_budget {G : Graph n} {core : List (Fin n)}
    (S : G.ShortestAttachmentPath core) : G.edgeCountIn S.path.vertexList ≤ S.length := by
  classical
  have count (L : List (Fin (S.length+1))) (ordered : L.Pairwise (· < ·)) :
      G.edgeCountIn (L.map S.path.vertex) ≤ L.length-1 := by
    induction L with
    | nil => simp [Graph.edgeCountIn]
    | cons i tail ih =>
      obtain ⟨greater, ord⟩ := List.pairwise_cons.mp ordered
      have prev := ih ord
      let ns := tail.filter (fun j => decide (G.Adj (S.path.vertex i) (S.path.vertex j)))
      have nd : ns.Nodup := (ord.imp fun h => Fin.ne_of_lt h).filter _
      let successor : Fin (S.length+1) := ⟨(i.val+1) % (S.length+1), Nat.mod_lt _ (Nat.succ_pos _)⟩
      have sub : ns ⊆ [successor] := by
        intro j hj
        obtain ⟨ht,he⟩ := List.mem_filter.mp hj
        have min := greater j ht
        have max := S.no_chord (of_decide_eq_true he)
        have eq : j.val = i.val+1 := by change i.val < j.val at min; omega
        apply List.mem_singleton.mpr
        apply Fin.ext
        change j.val = (i.val+1) % (S.length+1)
        rw [← eq,Nat.mod_eq_of_lt j.isLt]
      have nsle := nd.length_le_of_subset sub
      have one : G.degreeIn (tail.map S.path.vertex) (S.path.vertex i) ≤ 1 := by
        rw [Graph.degreeIn,List.countP_map,List.countP_eq_length_filter]
        exact nsle
      cases tail with
      | nil => simp [Graph.edgeCountIn,Graph.degreeIn]
      | cons j tail =>
        change G.degreeIn ((j :: tail).map S.path.vertex) (S.path.vertex i) +
          G.edgeCountIn ((j :: tail).map S.path.vertex) ≤ (i :: j :: tail).length - 1
        simp only [List.length_cons] at prev ⊢
        omega
  have bound := count (List.finRange (S.length+1)) (List.pairwise_lt_finRange _)
  simpa only [Graph.SimplePath.vertexList,List.length_finRange,Nat.add_sub_cancel] using bound

private theorem Graph.ShortestAttachmentPath.cut_to_core {G : Graph n} {core : List (Fin n)}
    (S : G.ShortestAttachmentPath core) :
    (S.path.vertexList.map (G.degreeIn core)).sum = G.degreeIn core S.start + G.degreeIn core S.finish := by
  classical
  have onlyEnds (L : List (Fin (S.length+1))) (nd : L.Nodup) :
      (L.map (fun j => G.degreeIn core (S.path.vertex j))).sum =
      (if (0 : Fin (S.length+1)) ∈ L then G.degreeIn core S.start else 0) +
      (if Fin.last S.length ∈ L then G.degreeIn core S.finish else 0) := by
    induction L with
    | nil => simp
    | cons i tail ih =>
      obtain ⟨fresh,small⟩ := List.nodup_cons.mp nd
      have rest := ih small
      have ends : (0 : Fin (S.length+1)) ≠ Fin.last S.length := by
        intro h
        have eq := congrArg (fun t : Fin (S.length+1) => t.val) h
        change 0 = S.length at eq
        exact Nat.ne_of_gt S.positive eq.symm
      by_cases l : i = 0
      · subst i
        have first : S.path.vertex (0 : Fin (S.length+1)) = S.start := S.path.first
        simp [List.mem_cons, fresh, rest,first,Ne.symm ends]
      · by_cases r : i = Fin.last S.length
        · subst i
          simp [List.mem_cons,fresh,rest,S.path.last,Ne.symm l,Nat.add_comm]
        · have low : 0 < i.val := by
            apply Nat.pos_of_ne_zero
            exact fun h => l (Fin.ext h)
          have hi : i.val < S.length := by
            exact Nat.lt_of_le_of_ne (Nat.le_of_lt_succ i.isLt) (fun h => r (Fin.ext h))
          have hzero : G.degreeIn core (S.path.vertex i) = 0 := by
            apply List.countP_eq_zero.mpr
            exact fun c hc edge => S.no_internal_attachment low hi hc (of_decide_eq_true edge)
          simp [List.mem_cons,rest,Ne.symm l,Ne.symm r,hzero]
  have yes := onlyEnds (List.finRange (S.length+1)) (List.nodup_finRange _)
  rw [Graph.SimplePath.vertexList,List.map_map]
  change (List.finRange (S.length+1) |>.map fun i => G.degreeIn core (S.path.vertex i)).sum = _
  simpa using yes

#print axioms Graph.exists_shortest_attachment_path
#print axioms Graph.ShortestAttachmentPath.degree_to_core_and_path

private theorem Graph.six_clique_path_length {G : Graph n} (K : Fin 6 → Fin n)
    (inj : Function.Injective K) (clique : ∀ i j, i ≠ j → G.Adj (K i) (K j))
    (avoid : ¬ G.ContainsC9) (noEar : ¬ Nonempty G.SixCliqueEar)
    (S : G.ShortestAttachmentPath ((List.finRange 6).map K)) : 7 ≤ S.length := by
  let core := (List.finRange 6).map K
  obtain ⟨a,ea⟩ := exists_inList_of_mem S.left_mem
  obtain ⟨b,eb⟩ := exists_inList_of_mem S.right_mem
  have label (i : Fin core.length) : ∃ j, K j = inList core i := by
    obtain ⟨j,_,heq⟩ := List.mem_map.mp (inList_mem core i)
    exact ⟨j,heq⟩
  obtain ⟨i,hi⟩ := label a
  obtain ⟨j,hj⟩ := label b
  have eL : K i = S.left := hi.trans ea
  have eR : K j = S.right := hj.trans eb
  have ne : i ≠ j := fun h => S.labels_distinct (eL.symm.trans ((congrArg K h).trans eR))
  have pos := S.positive
  by_cases one : S.length = 1
  · have edge := S.path.consecutive ⟨0,pos⟩
    have first : (⟨0,pos⟩ : Fin S.length).castSucc = ⟨0,Nat.succ_pos _⟩ := Fin.ext rfl
    have last : (⟨0,pos⟩ : Fin S.length).succ = Fin.last S.length := Fin.ext (by change 1 = S.length; omega)
    rw [first,last,S.path.first,S.path.last] at edge
    have ex1 : S.start ∉ core := S.path.first ▸ S.exterior ⟨0,Nat.succ_pos _⟩
    have ex2 : S.finish ∉ core := S.path.last ▸ S.exterior (Fin.last _)
    exact (noEar (G.hasSixCliqueEar K inj clique ne
      (fun j (eq : K j = S.start) => ex1 (List.mem_map.mpr ⟨j,List.mem_finRange _,eq⟩))
      (fun j (eq : K j = S.finish) => ex2 (List.mem_map.mpr ⟨j,List.mem_finRange _,eq⟩))
      (eL.symm ▸ G.symmetric S.left_edge) edge (eR.symm ▸ S.right_edge))).elim
  by_cases short : S.length < 7
  · obtain ⟨Q,mem⟩ := G.clique_paths K inj clique j i ne.symm
      (length := 7-S.length) (by omega) (by omega)
    have contain : G.PathIn (7-S.length) S.right S.left core :=
      ⟨Q.reframe eR eL,fun k => by
        obtain ⟨l,eq⟩ := mem k
        exact List.mem_map.mpr ⟨l,List.mem_finRange _,eq.symm⟩⟩
    exact (avoid (G.cycle_of_exterior_and_interior_paths ((List.nodup_finRange 6).map _
      (fun x y h eq => h (inj eq))) S.left_mem S.right_mem S.labels_distinct S.path S.exterior
      (G.symmetric S.left_edge) S.right_edge contain (by omega) (by omega))).elim
  · omega

private theorem Graph.six_clique_attachment_cap {G : Graph n} (K : Fin 6 → Fin n)
    (inj : Function.Injective K) (clique : ∀ i j, i ≠ j → G.Adj (K i) (K j))
    (noSeven : ¬ G.ContainsClique 7) {w : Fin n} (wo : w ∉ (List.finRange 6).map K) :
    G.degreeIn ((List.finRange 6).map K) w ≤ 5 := by
  classical
  apply Classical.byContradiction
  intro high
  apply noSeven
  refine G.contains_clique_of_complete_attachment K inj clique w (fun i eq => ?_) (fun i => ?_)
  · exact wo (List.mem_map.mpr ⟨i,List.mem_finRange _,eq⟩)
  · let core := (List.finRange 6).map K
    let contacts := core.filter (fun v => decide (G.Adj w v))
    change ¬G.degreeIn core w ≤ 5 at high
    have hlen : 6 ≤ contacts.length := by simpa [contacts,core,Graph.degreeIn,List.countP_eq_length_filter] using
      (show 6 ≤ G.degreeIn core w by omega)
    have cp : contacts ⊆ core := fun _ h => (List.mem_filter.mp h).1
    have nodup : contacts.Nodup := (List.nodup_finRange 6).map _ (fun i j ne e => ne (inj e)) |>.filter _
    by_cases h : G.Adj w (K i)
    · exact h
    have sub : contacts ⊆ core.erase (K i) := by
      intro x hx
      have ne : x ≠ K i := fun eq => h (eq ▸ of_decide_eq_true (List.mem_filter.mp hx).2)
      exact (List.mem_erase_of_ne ne).mpr (cp hx)
    have len := nodup.length_le_of_subset sub
    rw [List.length_erase_of_mem (List.mem_map.mpr ⟨i,List.mem_finRange _,rfl⟩ : K i ∈ core)] at len
    change contacts.length ≤ core.length - 1 at len
    have cl : core.length = 6 := by simp [core]
    omega

private theorem map_inList_over_finRange (xs : List α) :
    (List.finRange xs.length).map (inList xs) = xs := by
  apply List.ext_getElem
  · simp
  · intro i h1 h2
    simp [inList]

private theorem exterior_list {n : Nat} (core : List (Fin n)) (nd : core.Nodup) :
    ∃ R : List (Fin n), R.Nodup ∧ (∀ x ∈ R, x ∉ core) ∧ (∀ x ∉ core, x ∈ R) ∧
      (List.finRange n).Perm (R ++ core) ∧ core.length + R.length = n := by
  obtain ⟨R,ndr,fresh,cover,perm,len⟩ := Graph.partition_around (inList core) (inList_injective core nd)
  rw [map_inList_over_finRange] at perm
  exact ⟨R,ndr,fun x hx hc => by obtain ⟨i,eq⟩ := exists_inList_of_mem hc; exact fresh x hx i eq.symm,
    fun x hx => cover x (fun i eq => hx (eq ▸ inList_mem core i)),perm,len⟩

private theorem Graph.six_clique_with_exterior_edge {G : Graph n} (K : Fin 6 → Fin n)
    (inj : Function.Injective K) (clique : ∀ i j, i ≠ j → G.Adj (K i) (K j))
    (lo : 25 ≤ n) (hi : n ≤ 33) (avoid : ¬ G.ContainsC9) (noSeven : ¬ G.ContainsClique 7)
    (dense : requiredBlockEdges n ≤ G.edgeCount) :
    ∃ u v : Fin n, u ∉ (List.finRange 6).map K ∧ v ∉ (List.finRange 6).map K ∧ G.Adj u v := by
  let core := (List.finRange 6).map K
  have kn : core.Nodup := (List.nodup_finRange 6).map _ (fun i j ne e => ne (inj e))
  have kl : core.length = 6 := by simp [core]
  obtain ⟨R,nd,outer,_,perm,len⟩ := exterior_list core kn
  apply Classical.byContradiction
  intro none
  have eR : G.edgeCountIn R = 0 := G.edgeCountIn_zero_of_stable
    (fun u hu v hv uv => none ⟨u,v,outer u hu,outer v hv,uv⟩)
  have eK := G.small_induced_edge_count avoid core kn (by omega)
  rw [kl] at eK
  change G.edgeCountIn core ≤ 15 at eK
  have cut := sum_map_bound R (G.degreeIn core) 5 (fun x hx => G.six_clique_attachment_cap K inj clique noSeven (outer x hx))
  have total := G.edgeCountIn_perm perm
  rw [G.edgeCountIn_finRange,G.edgeCountIn_append,eR,Nat.zero_add] at total
  have table : ∀ m : Fin 34, 25 ≤ m.val → 15 + 5 * (m.val-6) < requiredBlockEdges m.val := by decide +kernel
  have h := table ⟨n,by omega⟩ lo
  change 15 + 5*(n-6) < requiredBlockEdges n at h
  omega

private theorem Graph.ShortestAttachmentPath.whole_edge_budget_with_endpoints {G : Graph n}
    {core : List (Fin n)} (S : G.ShortestAttachmentPath core) (kn : core.Nodup)
    (long : 4 ≤ S.length) :
    ∃ R : List (Fin n), R.Nodup ∧ R.length + S.length + 1 + core.length = n ∧
      (∀ w ∈ R, w ∉ core ∧ ∀ i, S.path.vertex i ≠ w) ∧
      G.edgeCount ≤ G.edgeCountIn core + S.length + G.edgeCountIn R +
        G.degreeIn core S.start + G.degreeIn core S.finish +
        (R.map (fun w => max 3 (G.degreeIn core w))).sum := by
  let rim := S.path.vertexList
  have rn : rim.Nodup := S.path.vertexList_nodup
  have dis (x) (hx : x ∈ rim) (y) (hy : y ∈ core) : x ≠ y := by
    intro eq
    obtain ⟨i,he⟩ := (S.path.mem_vertexList x).mp hx
    exact S.exterior i (he.trans eq ▸ hy)
  have dn : (rim ++ core).Nodup := List.nodup_append.mpr ⟨rn,kn,dis⟩
  obtain ⟨R,nd,ext,_,perm,len⟩ := exterior_list (rim ++ core) dn
  have rl : rim.length = S.length+1 := by simp [rim,Graph.SimplePath.vertexList]
  have rlen : R.length + S.length + 1 + core.length = n := by
    rw [List.length_append,rl] at len
    omega
  have rtype (w) (rw : w ∈ R) : w ∉ core ∧ ∀ i, S.path.vertex i ≠ w := by
    constructor
    · exact fun hw => ext w rw (List.mem_append_right _ hw)
    · intro i eq
      exact ext w rw (List.mem_append_left _ ((S.path.mem_vertexList w).mpr ⟨i,eq⟩))
  refine ⟨R,nd,rlen,rtype,?_⟩
  have p := S.path_edge_budget
  have bound (L : List (Fin n)) (sub : L ⊆ R) :
      (L.map (G.degreeIn (rim ++ core))).sum ≤ (L.map (fun w => max 3 (G.degreeIn core w))).sum := by
    induction L with
    | nil => simp
    | cons x tail ih =>
      exact Nat.add_le_add (S.degree_to_core_and_path kn (by omega)
        (rtype x (sub (List.mem_cons_self ..))).1 (rtype x (sub (List.mem_cons_self ..))).2)
        (ih (fun _ ht => sub (List.mem_cons_of_mem _ ht)))
  have rc := bound R (fun _ h => h)
  have total := G.edgeCountIn_perm perm
  rw [G.edgeCountIn_finRange,G.edgeCountIn_append,G.edgeCountIn_append,S.cut_to_core] at total
  change G.edgeCountIn rim ≤ S.length at p
  change (R.map (G.degreeIn (rim ++ core))).sum ≤ (R.map (fun w => max 3 (G.degreeIn core w))).sum at rc
  omega

private theorem Graph.ShortestAttachmentPath.whole_edge_budget {G : Graph n} {core : List (Fin n)}
    (S : G.ShortestAttachmentPath core) (avoid : ¬ G.ContainsC9) (kn : core.Nodup) (kl : core.length = 6)
    (long : 7 ≤ S.length) :
    ∃ R : List (Fin n), R.Nodup ∧ R.length + S.length + 7 = n ∧
      (∀ w ∈ R, w ∉ core ∧ ∀ i, S.path.vertex i ≠ w) ∧
      G.edgeCount ≤ 15 + S.length + G.edgeCountIn R +
        ((S.start :: S.finish :: R).map (fun w => max 3 (G.degreeIn core w))).sum := by
  obtain ⟨R,nd,len,ext,total⟩ := S.whole_edge_budget_with_endpoints kn (by omega)
  have interior := G.small_induced_edge_count avoid core kn (by omega)
  rw [kl] at interior
  change G.edgeCountIn core ≤ 15 at interior
  have left := Nat.le_max_right 3 (G.degreeIn core S.start)
  have right := Nat.le_max_right 3 (G.degreeIn core S.finish)
  refine ⟨R,nd,by omega,ext,?_⟩
  simp only [List.map_cons,List.sum_cons]
  omega

private theorem Graph.two_contacts_avoiding_pair {G : Graph n} {core : List (Fin n)}
    (nd : core.Nodup) {u : Fin n} (large : 4 ≤ G.degreeIn core u) (a b : Fin n) :
    ∃ x ∈ core, ∃ y ∈ core, G.Adj u x ∧ G.Adj u y ∧ x ≠ y ∧
      x ≠ a ∧ x ≠ b ∧ y ≠ a ∧ y ≠ b := by
  classical
  let ns := core.filter (fun x => decide (G.Adj u x))
  have nsn : ns.Nodup := nd.filter _
  have big : 4 ≤ ns.length := by simpa only [ns,Graph.degreeIn,List.countP_eq_length_filter] using large
  have first : ∃ x ∈ ns, x ≠ a ∧ x ≠ b := by
    apply Classical.byContradiction
    intro no
    have sub : ns ⊆ [a,b] := by
      intro x hx
      by_cases ha : x = a
      · simp [ha]
      · by_cases hb : x = b
        · simp [hb]
        · exact (no ⟨x,hx,ha,hb⟩).elim
    have cap := nsn.length_le_of_subset sub
    simp at cap
    omega
  obtain ⟨x,hx,xa,xb⟩ := first
  have other : ∃ y ∈ ns, y ≠ a ∧ y ≠ b ∧ y ≠ x := by
    apply Classical.byContradiction
    intro no
    have sub : ns ⊆ [a,b,x] := by
      intro y hy
      simp only [List.mem_cons]
      by_cases ea : y = a
      · exact Or.inl ea
      · by_cases eb : y = b
        · exact Or.inr (Or.inl eb)
        · by_cases ex : y = x
          · simp [ex]
          · exact (no ⟨y,hy,ea,eb,ex⟩).elim
    have cap := nsn.length_le_of_subset sub
    simp at cap
    omega
  obtain ⟨y,hy,ya,yb,yx⟩ := other
  obtain ⟨hx',adjx⟩ := List.mem_filter.mp hx
  obtain ⟨hy',adjy⟩ := List.mem_filter.mp hy
  exact ⟨x,hx',y,hy',of_decide_eq_true adjx,of_decide_eq_true adjy,yx.symm,xa,xb,ya,yb⟩

private def threeAttachedEdges (a b : Fin 6) (x y : Fin 9) : Bool :=
  let i := min x.val y.val
  let j := max x.val y.val
  decide ((i < j ∧ j < 6) ∨ (j = 6 ∧ (i = 0 ∨ i = 1)) ∨
    (j = 7 ∧ (i = 2 ∨ i = 3)) ∨ (j = 8 ∧ (i = a.val ∨ i = b.val)))

set_option maxRecDepth 8192 in
private theorem threeAttachedEdges_check : ∀ a b : Fin 6, a ≠ b → a.val ≠ 0 → a.val ≠ 2 →
    b.val ≠ 0 → b.val ≠ 2 →
    checksPath (threeAttachedEdges a b) ⟨a.val,by omega⟩ 8 8
      (finitePath (threeAttachedEdges a b) ⟨a.val,by omega⟩ 8 8) = true := by decide +kernel

/-- Three independent choices of outside vertices with four contacts each
already give a cycle using the six clique vertices. -/
theorem Graph.no_three_large_sixClique_attachments {G : Graph n} (K : Fin 6 → Fin n)
    (inj : Function.Injective K) (clique : ∀ i j, i ≠ j → G.Adj (K i) (K j))
    (avoid : ¬ G.ContainsC9) {u v w : Fin n} (uv : u ≠ v) (uw : u ≠ w) (vw : v ≠ w)
    (uo : u ∉ (List.finRange 6).map K) (vo : v ∉ (List.finRange 6).map K)
    (wo : w ∉ (List.finRange 6).map K)
    (u4 : 4 ≤ G.degreeIn ((List.finRange 6).map K) u)
    (v4 : 4 ≤ G.degreeIn ((List.finRange 6).map K) v)
    (w4 : 4 ≤ G.degreeIn ((List.finRange 6).map K) w) : False := by
  classical
  let core := (List.finRange 6).map K
  have nd : core.Nodup := (List.nodup_finRange _).map _ (fun i j ne e => ne (inj e))
  have cl : core.length = 6 := by simp [core]
  obtain ⟨a,ha,b,hb,ua,ub,ab,_,_,_,_⟩ := G.two_contacts_avoiding_pair nd u4 u u
  obtain ⟨c,hc,d,hd,vc,vd,cd,ca,cb,da,db⟩ := G.two_contacts_avoiding_pair nd v4 a b
  obtain ⟨e,he,f,hf,we,wf,ef,ea,ec,fa,fc⟩ := G.two_contacts_avoiding_pair nd w4 a c
  let first : List (Fin n) := [a,b,c,d]
  let L := first ++ core.filter (fun x => decide (x ∉ first))
  have ndf : first.Nodup := by simp [first,ab,ca.symm,cb.symm,da.symm,db.symm,cd]
  have subset : first ⊆ core := by
    intro x hx
    simp only [first,List.mem_cons,List.mem_nil_iff,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl <;> assumption
  have nL : L.Nodup := List.nodup_append.mpr ⟨ndf,nd.filter _,fun x hx y hy eq =>
    (of_decide_eq_true (List.mem_filter.mp hy).2) (eq ▸ hx)⟩
  have perm : core.Perm L := (List.perm_ext_iff_of_nodup nd nL).mpr (by
    intro x
    constructor
    · intro hx
      by_cases yes : x ∈ first
      · exact List.mem_append_left _ yes
      · exact List.mem_append_right _ (List.mem_filter.mpr ⟨hx,decide_eq_true yes⟩)
    · intro hx
      exact (List.mem_append.mp hx).elim (fun m => subset m) (fun m => (List.mem_filter.mp m).1))
  have len : L.length = 6 := perm.length_eq.symm.trans cl
  let label (i : Fin 6) : Fin n := inList L (i.cast len.symm)
  have li : Function.Injective label := fun i j eq => Fin.ext
    (congrArg (fun t : Fin L.length => t.val) (inList_injective L nL eq))
  have l0 : label 0 = a := rfl
  have l1 : label 1 = b := rfl
  have l2 : label 2 = c := rfl
  have l3 : label 3 = d := rfl
  have lcore (i) : label i ∈ core := perm.mem_iff.mpr (inList_mem _ _)
  have all (x : Fin n) (hx : x ∈ core) : ∃ i, label i = x := by
    obtain ⟨i,hi⟩ := exists_inList_of_mem (perm.mem_iff.mp hx)
    exact ⟨i.cast len,hi⟩
  obtain ⟨i,ei⟩ := all e he
  obtain ⟨j,fj⟩ := all f hf
  have ij : i ≠ j := fun eq => ef (ei.symm.trans ((congrArg label eq).trans fj))
  have i0 : i.val ≠ 0 := fun eq => ea (ei.symm.trans ((congrArg label (Fin.ext eq)).trans l0))
  have i2 : i.val ≠ 2 := fun eq => ec (ei.symm.trans ((congrArg label (Fin.ext eq)).trans l2))
  have j0 : j.val ≠ 0 := fun eq => fa (fj.symm.trans ((congrArg label (Fin.ext eq)).trans l0))
  have j2 : j.val ≠ 2 := fun eq => fc (fj.symm.trans ((congrArg label (Fin.ext eq)).trans l2))
  let lab7 : Fin 7 → Fin n := Fin.lastCases u label
  let lab8 : Fin 8 → Fin n := Fin.lastCases v lab7
  let lab9 : Fin 9 → Fin n := Fin.lastCases w lab8
  have lbase (k : Fin 6) : lab9 ⟨k.val,by have := k.isLt; omega⟩ = label k := by
    have eq : (⟨k.val,by have := k.isLt; omega⟩ : Fin 9) = k.castSucc.castSucc.castSucc := Fin.ext rfl
    simp only [eq,lab9,lab8,lab7,Fin.lastCases_castSucc]
  have lu : lab9 6 = u := by
    rw [show (6 : Fin 9) = (Fin.last 6).castSucc.castSucc from Fin.ext rfl]
    simp only [lab9,lab8,lab7,Fin.lastCases_castSucc,Fin.lastCases_last]
  have lv : lab9 7 = v := by
    rw [show (7 : Fin 9) = (Fin.last 7).castSucc from Fin.ext rfl]
    simp only [lab9,lab8,Fin.lastCases_castSucc,Fin.lastCases_last]
  have lw : lab9 8 = w := Fin.lastCases_last ..
  have l0' : lab9 0 = a := (lbase 0).trans l0
  have l1' : lab9 1 = b := (lbase 1).trans l1
  have l2' : lab9 2 = c := (lbase 2).trans l2
  have l3' : lab9 3 = d := (lbase 3).trans l3
  have fresh7 (x : Fin 7) : lab7 x ≠ v := by
    induction x using Fin.lastCases with
    | last => simpa only [lab7,Fin.lastCases_last] using uv
    | cast x =>
      intro eq
      have same : label x = v := by simpa only [lab7,Fin.lastCases_castSucc] using eq
      exact vo (same ▸ lcore x)
  have fresh8 (x : Fin 8) : lab8 x ≠ w := by
    induction x using Fin.lastCases with
    | last => simpa only [lab8,Fin.lastCases_last] using vw
    | cast x =>
      simp only [lab8,Fin.lastCases_castSucc]
      induction x using Fin.lastCases with
      | last => simpa only [lab7,Fin.lastCases_last] using uw
      | cast x =>
        intro eq
        have same : label x = w := by simpa only [lab7,Fin.lastCases_castSucc] using eq
        exact wo (same ▸ lcore x)
  have labinj : Function.Injective lab9 := injective_lastCases w
    (injective_lastCases v (injective_lastCases u li (fun k eq => uo (eq ▸ lcore k))) fresh7) fresh8
  have edges (x y : Fin 9) (ok : threeAttachedEdges i j x y = true) : G.Adj (lab9 x) (lab9 y) := by
    have ascending (x y : Fin 9) (le : x.val ≤ y.val)
        (ok : threeAttachedEdges i j x y = true) : G.Adj (lab9 x) (lab9 y) := by
      have facts := of_decide_eq_true ok
      change (min x.val y.val < max x.val y.val ∧ max x.val y.val < 6) ∨
        (max x.val y.val = 6 ∧ (min x.val y.val = 0 ∨ min x.val y.val = 1)) ∨
        (max x.val y.val = 7 ∧ (min x.val y.val = 2 ∨ min x.val y.val = 3)) ∨
        (max x.val y.val = 8 ∧ (min x.val y.val = i.val ∨ min x.val y.val = j.val)) at facts
      rw [Nat.min_eq_left le,Nat.max_eq_right le] at facts
      rcases facts with ⟨lt,hi⟩ | ⟨h6,h0 | h1⟩ | ⟨h7,h2 | h3⟩ | ⟨h8,ei' | fj'⟩
      · let x' : Fin 6 := ⟨x.val,by omega⟩
        let y' : Fin 6 := ⟨y.val,hi⟩
        have eeX : lab9 x = label x' := lbase x'
        have eeY : lab9 y = label y' := lbase y'
        rw [eeX,eeY]
        obtain ⟨s,_,es⟩ := List.mem_map.mp (lcore x')
        obtain ⟨t,_,et⟩ := List.mem_map.mp (lcore y')
        rw [← es,← et]
        apply clique
        intro eq
        have q := li (es.symm.trans ((congrArg K eq).trans et))
        exact Nat.ne_of_lt lt (congrArg (fun z : Fin 6 => z.val) q)
      · rw [show y = 6 from Fin.ext h6,show x = 0 from Fin.ext h0,lu,l0']; exact G.symmetric ua
      · rw [show y = 6 from Fin.ext h6,show x = 1 from Fin.ext h1,lu,l1']; exact G.symmetric ub
      · rw [show y = 7 from Fin.ext h7,show x = 2 from Fin.ext h2,lv,l2']; exact G.symmetric vc
      · rw [show y = 7 from Fin.ext h7,show x = 3 from Fin.ext h3,lv,l3']; exact G.symmetric vd
      · rw [show y = 8 from Fin.ext h8,show x = ⟨i.val,by have := i.isLt; omega⟩ from Fin.ext ei',lw,lbase i,ei]; exact G.symmetric we
      · rw [show y = 8 from Fin.ext h8,show x = ⟨j.val,by have := j.isLt; omega⟩ from Fin.ext fj',lw,lbase j,fj]; exact G.symmetric wf
    by_cases le : x.val ≤ y.val
    · exact ascending x y le ok
    · exact G.symmetric (ascending y x (by omega) (by simpa only [threeAttachedEdges,Nat.min_comm,Nat.max_comm] using ok))
  obtain ⟨P,_⟩ := lift_checked_path lab9 labinj (threeAttachedEdges i j) edges _ _ _ _
    (threeAttachedEdges_check i j ij i0 i2 j0 j2)
  exact avoid (G.containsC9_of_eight_path P (by rw [lw,lbase i,ei]; exact we))

private theorem attachment_sum_bound {α : Type} (xs : List α) (degree : α → Nat) (bonus : Nat)
    (cap : ∀ w ∈ xs, degree w ≤ 3 + bonus) :
    (xs.map (fun w => max 3 (degree w))).sum ≤
      3 * xs.length + bonus * (xs.filter (fun w => decide (4 ≤ degree w))).length := by
  induction xs with
  | nil => simp
  | cons w tail ih =>
    have hw := cap w (List.mem_cons_self ..)
    have ht := ih (fun v hv => cap v (List.mem_cons_of_mem w hv))
    by_cases high : 4 ≤ degree w
    · simp only [List.map_cons,List.sum_cons,List.length_cons,List.filter_cons,decide_eq_true high,
        ite_true,Nat.max_eq_right (show 3 ≤ degree w by omega)]
      rw [Nat.mul_succ bonus]
      omega
    · simp only [List.map_cons,List.sum_cons,List.length_cons,List.filter_cons,decide_eq_false high,
        Bool.false_eq_true,ite_false,Nat.max_eq_left (show degree w ≤ 3 by omega)]
      omega

private theorem Graph.six_clique_attachment_budget {G : Graph n} (K : Fin 6 → Fin n)
    (inj : Function.Injective K) (clique : ∀ i j, i ≠ j → G.Adj (K i) (K j))
    (avoid : ¬G.ContainsC9) (noSeven : ¬G.ContainsClique 7) (xs : List (Fin n))
    (nd : xs.Nodup) (outer : ∀ x ∈ xs, x ∉ (List.finRange 6).map K) :
    (xs.map (fun w => max 3 (G.degreeIn ((List.finRange 6).map K) w))).sum ≤ 3 * xs.length + 4 := by
  let core := (List.finRange 6).map K
  let large := xs.filter (fun a => decide (4 ≤ G.degreeIn core a))
  have atMost : large.length ≤ 2 := by
    apply Classical.byContradiction
    intro more
    have hf : large.Nodup := nd.filter _
    let a := large[0]'(by omega)
    let b := large[1]'(by omega)
    let c := large[2]'(by omega)
    have data (i : Nat) (hi : i < large.length) :
        large[i] ∉ core ∧ 4 ≤ G.degreeIn core large[i] := by
      obtain ⟨xin,xdeg⟩ := List.mem_filter.mp (List.getElem_mem (l := large) hi)
      exact ⟨outer _ xin,of_decide_eq_true xdeg⟩
    have ab : a ≠ b := fun e => by have neq := hf.eq_of_getElem_eq (i := 0) (j := 1) _ _ e; omega
    have ac : a ≠ c := fun e => by have neq := hf.eq_of_getElem_eq (i := 0) (j := 2) _ _ e; omega
    have bc : b ≠ c := fun e => by have neq := hf.eq_of_getElem_eq (i := 1) (j := 2) _ _ e; omega
    exact G.no_three_large_sixClique_attachments K inj clique avoid ab ac bc
      (data 0 (by omega)).1 (data 1 (by omega)).1 (data 2 (by omega)).1
      (data 0 (by omega)).2 (data 1 (by omega)).2 (data 2 (by omega)).2
  have bound := attachment_sum_bound xs (G.degreeIn core) 2 (fun w hw =>
    G.six_clique_attachment_cap K inj clique noSeven (outer w hw))
  change (xs.map (fun w => max 3 (G.degreeIn core w))).sum ≤ 3 * xs.length + 2 * large.length at bound
  change (xs.map (fun w => max 3 (G.degreeIn core w))).sum ≤ 3 * xs.length + 4
  omega

set_option maxRecDepth 8192 in
private theorem sixClique_no_ear_threshold : ∀ (order : Fin 34) (d : Fin 27),
    25 ≤ order.val → 7 ≤ d.val → d.val + 7 ≤ order.val →
    requiredBlockEdges order.val ≤ 25 + d.val + 3 * (order.val - d.val - 7) +
      cycleFreeEdgeBound (order.val - d.val - 7) → order.val = 33 ∧ d.val = 7 := by
  decide +kernel

/-- Without a three-edge ear, the only remaining dense case with a six-clique
and no seven-clique leaves nineteen vertices with at least 87 edges. -/
theorem Graph.six_clique_no_ear_reduction {G : Graph n} (lo : 25 ≤ n) (hi : n ≤ 33)
    (conn : G.IsTwoConnected) (avoid : ¬G.ContainsC9) (noSeven : ¬G.ContainsClique 7)
    (noEar : ¬Nonempty G.SixCliqueEar) (hasSix : G.ContainsClique 6)
    (dense : requiredBlockEdges n ≤ G.edgeCount) :
    n = 33 ∧ ∃ (K : Fin 6 → Fin n) (S : G.ShortestAttachmentPath ((List.finRange 6).map K))
      (R : List (Fin n)), Function.Injective K ∧
      (∀ i j, i ≠ j → G.Adj (K i) (K j)) ∧ S.length = 7 ∧ R.Nodup ∧ R.length = 19 ∧
      (∀ w ∈ R, w ∉ (List.finRange 6).map K ∧ ∀ i, S.path.vertex i ≠ w) ∧
      87 ≤ G.edgeCountIn R := by
  obtain ⟨K,inj,clique⟩ := hasSix
  let core := (List.finRange 6).map K
  have inCore (i : Fin 6) : K i ∈ core := List.mem_map.mpr ⟨i,List.mem_finRange _,rfl⟩
  have kn : core.Nodup := (List.nodup_finRange _).map _ (fun i j ne e => ne (inj e))
  have kl : core.length = 6 := by simp [core]
  obtain ⟨u,v,uo,vo,uv⟩ := G.six_clique_with_exterior_edge K inj clique lo hi avoid noSeven dense
  obtain ⟨S⟩ := G.exists_shortest_attachment_path core conn (inCore 0) (inCore 1)
    (fun h => (by decide : (0 : Fin 6) ≠ 1) (inj h)) uo vo uv
  have long := G.six_clique_path_length K inj clique avoid noEar S
  obtain ⟨R,nd,count,ext,budget⟩ := S.whole_edge_budget avoid kn kl long
  have outsideStart : S.start ∉ core := S.path.first ▸ S.exterior ⟨0,Nat.succ_pos _⟩
  have outsideFinish : S.finish ∉ core := S.path.last ▸ S.exterior (Fin.last _)
  have neq : S.start ≠ S.finish := by
    intro eq
    have vs := S.path.injective (S.path.first.trans (eq.trans S.path.last.symm))
    have := congrArg (fun i : Fin (S.length+1) => i.val) vs
    change 0 = S.length at this
    omega
  have nf : S.finish ∉ R := fun h => (ext _ h).2 (Fin.last _) S.path.last
  have ns : S.start ∉ R := fun h => (ext _ h).2 ⟨0,Nat.succ_pos _⟩ S.path.first
  have fresh : (S.start :: S.finish :: R).Nodup := by simp [neq,ns,nf,nd]
  have attach := G.six_clique_attachment_budget K inj clique avoid noSeven _ fresh
    (fun w hw => by
      simp only [List.mem_cons] at hw
      rcases hw with rfl | rfl | rest
      · exact outsideStart
      · exact outsideFinish
      · exact (ext _ rest).1)
  change ((S.start :: S.finish :: R).map (fun w => max 3 (G.degreeIn core w))).sum ≤
    3 * (S.start :: S.finish :: R).length + 4 at attach
  simp only [List.length_cons] at attach
  have eR := G.small_induced_edge_count avoid R nd (by omega)
  have ar := sixClique_no_ear_threshold ⟨n,by omega⟩ ⟨S.length,by omega⟩ lo long (by change S.length + 7 ≤ n; omega)
  have direct : requiredBlockEdges n ≤ 25 + S.length + 3 * (n - S.length - 7) +
      cycleFreeEdgeBound (n - S.length - 7) := by
    rw [show n - S.length - 7 = R.length by omega]
    omega
  obtain ⟨n33,d7⟩ := ar direct
  change n = 33 at n33
  change S.length = 7 at d7
  refine ⟨n33,K,S,R,inj,clique,d7,nd,by omega,ext,?_⟩
  have threshold : requiredBlockEdges n = 176 := by rw [n33]; decide
  omega

#print axioms Graph.no_three_large_sixClique_attachments
#print axioms Graph.six_clique_no_ear_reduction

/-- In dense blocks through order 32, the six-clique branch without a
three-edge ear is impossible once seven-cliques have been excluded. -/
theorem Graph.no_sixClique_without_ear_through32 {G : Graph n} (lo : 25 ≤ n) (hi : n ≤ 32)
    (conn : G.IsTwoConnected) (avoid : ¬G.ContainsC9) (noSeven : ¬G.ContainsClique 7)
    (noEar : ¬Nonempty G.SixCliqueEar) (dense : requiredBlockEdges n ≤ G.edgeCount) :
    ¬G.ContainsClique 6 := by
  intro hasSix
  have order := (G.six_clique_no_ear_reduction lo (by omega) conn avoid noSeven noEar hasSix dense).1
  omega

#print axioms Graph.no_sixClique_without_ear_through32

private def twoDisjointInsertions (x y : Fin 9) : Bool :=
  let i := min x.val y.val
  let j := max x.val y.val
  decide ((i < j ∧ j < 7) ∨ (j = 7 ∧ (i = 0 ∨ i = 1)) ∨ (j = 8 ∧ (i = 2 ∨ i = 3)))

/-- Two disjoint edges of a seven-clique can each accommodate an exterior
vertex. Profiles of size at least four ensure the edges can be chosen disjoint. -/
private theorem Graph.no_two_large_sevenClique_attachments {G : Graph n} (K : Fin 7 → Fin n)
    (inj : Function.Injective K) (clique : ∀ i j, i ≠ j → G.Adj (K i) (K j))
    (avoid : ¬ G.ContainsC9) {u v : Fin n} (uv : u ≠ v)
    (uo : u ∉ (List.finRange 7).map K) (vo : v ∉ (List.finRange 7).map K)
    (u4 : 4 ≤ G.degreeIn ((List.finRange 7).map K) u)
    (v4 : 4 ≤ G.degreeIn ((List.finRange 7).map K) v) : False := by
  classical
  let core := (List.finRange 7).map K
  have nd : core.Nodup := (List.nodup_finRange _).map _ (fun i j ne e => ne (inj e))
  have cl : core.length = 7 := by simp [core]
  obtain ⟨a,ha,b,hb,ua,ub,ab,_,_,_,_⟩ := G.two_contacts_avoiding_pair nd u4 u u
  obtain ⟨c,hc,d,hd,vc,vd,cd,ca,cb,da,db⟩ := G.two_contacts_avoiding_pair nd v4 a b
  let first : List (Fin n) := [a,b,c,d]
  let L := first ++ core.filter (fun x => decide (x ∉ first))
  have ndf : first.Nodup := by simp [first,ab,ca.symm,cb.symm,da.symm,db.symm,cd]
  have subset : first ⊆ core := by
    intro x hx
    simp only [first,List.mem_cons,List.mem_nil_iff,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl <;> assumption
  have nL : L.Nodup := List.nodup_append.mpr ⟨ndf,nd.filter _,fun x hx y hy eq =>
    (of_decide_eq_true (List.mem_filter.mp hy).2) (eq ▸ hx)⟩
  have perm : core.Perm L := (List.perm_ext_iff_of_nodup nd nL).mpr (by
    intro x
    constructor
    · intro hx
      by_cases yes : x ∈ first
      · exact List.mem_append_left _ yes
      · exact List.mem_append_right _ (List.mem_filter.mpr ⟨hx,decide_eq_true yes⟩)
    · intro hx
      exact (List.mem_append.mp hx).elim (fun m => subset m) (fun m => (List.mem_filter.mp m).1))
  have len : L.length = 7 := perm.length_eq.symm.trans cl
  let label (i : Fin 7) : Fin n := inList L (i.cast len.symm)
  have li : Function.Injective label := fun i j eq => Fin.ext
    (congrArg (fun t : Fin L.length => t.val) (inList_injective L nL eq))
  have lcore (i) : label i ∈ core := perm.mem_iff.mpr (inList_mem _ _)
  let lab8 : Fin 8 → Fin n := Fin.lastCases u label
  let lab9 : Fin 9 → Fin n := Fin.lastCases v lab8
  have lbase (k : Fin 7) : lab9 ⟨k.val,by have := k.isLt; omega⟩ = label k := by
    have eq : (⟨k.val,by have := k.isLt; omega⟩ : Fin 9) = k.castSucc.castSucc := Fin.ext rfl
    simp only [eq,lab9,lab8,Fin.lastCases_castSucc]
  have lu : lab9 7 = u := by
    rw [show (7 : Fin 9) = (Fin.last 7).castSucc from Fin.ext rfl]
    simp only [lab9,lab8,Fin.lastCases_castSucc,Fin.lastCases_last]
  have lv : lab9 8 = v := Fin.lastCases_last ..
  have l0 : lab9 0 = a := (lbase 0).trans rfl
  have l1 : lab9 1 = b := (lbase 1).trans rfl
  have l2 : lab9 2 = c := (lbase 2).trans rfl
  have l3 : lab9 3 = d := (lbase 3).trans rfl
  have fresh (x : Fin 8) : lab8 x ≠ v := by
    induction x using Fin.lastCases with
    | last => simpa only [lab8,Fin.lastCases_last] using uv
    | cast x =>
      intro eq
      have same : label x = v := by simpa only [lab8,Fin.lastCases_castSucc] using eq
      exact vo (same ▸ lcore x)
  have labinj : Function.Injective lab9 := injective_lastCases v
    (injective_lastCases u li (fun k eq => uo (eq ▸ lcore k))) fresh
  have coreEdges (i j : Fin 7) (ne : i ≠ j) : G.Adj (label i) (label j) := by
    obtain ⟨s,_,es⟩ := List.mem_map.mp (lcore i)
    obtain ⟨t,_,et⟩ := List.mem_map.mp (lcore j)
    rw [← es,← et]
    exact clique s t (fun eq => ne (li (es.symm.trans ((congrArg K eq).trans et))))
  have edges (x y : Fin 9) (ok : twoDisjointInsertions x y = true) : G.Adj (lab9 x) (lab9 y) := by
    have ascending (x y : Fin 9) (le : x.val ≤ y.val)
        (ok : twoDisjointInsertions x y = true) : G.Adj (lab9 x) (lab9 y) := by
      have facts := of_decide_eq_true ok
      change (min x.val y.val < max x.val y.val ∧ max x.val y.val < 7) ∨
        (max x.val y.val = 7 ∧ (min x.val y.val = 0 ∨ min x.val y.val = 1)) ∨
        (max x.val y.val = 8 ∧ (min x.val y.val = 2 ∨ min x.val y.val = 3)) at facts
      rw [Nat.min_eq_left le,Nat.max_eq_right le] at facts
      rcases facts with ⟨lt,hi⟩ | ⟨h7,h0 | h1⟩ | ⟨h8,h2 | h3⟩
      · let x' : Fin 7 := ⟨x.val,by omega⟩
        let y' : Fin 7 := ⟨y.val,hi⟩
        have eeX : lab9 x = label x' := lbase x'
        have eeY : lab9 y = label y' := lbase y'
        rw [eeX,eeY]
        exact coreEdges x' y' (fun eq => Nat.ne_of_lt lt (congrArg (fun z : Fin 7 => z.val) eq))
      · rw [show y = 7 from Fin.ext h7,show x = 0 from Fin.ext h0,lu,l0]; exact G.symmetric ua
      · rw [show y = 7 from Fin.ext h7,show x = 1 from Fin.ext h1,lu,l1]; exact G.symmetric ub
      · rw [show y = 8 from Fin.ext h8,show x = 2 from Fin.ext h2,lv,l2]; exact G.symmetric vc
      · rw [show y = 8 from Fin.ext h8,show x = 3 from Fin.ext h3,lv,l3]; exact G.symmetric vd
    by_cases le : x.val ≤ y.val
    · exact ascending x y le ok
    · exact G.symmetric (ascending y x (by omega)
        (by simpa only [twoDisjointInsertions,Nat.min_comm,Nat.max_comm] using ok))
  obtain ⟨P,_⟩ := lift_checked_path lab9 labinj twoDisjointInsertions edges
    [0,7,1,2,8,3,4,5,6] 0 6 8 (by decide)
  exact avoid (G.containsC9_of_eight_path P (edges 6 0 (by decide)))

private theorem Graph.seven_clique_attachment_budget {G : Graph n} (K : Fin 7 → Fin n)
    (inj : Function.Injective K) (clique : ∀ i j, i ≠ j → G.Adj (K i) (K j))
    (avoid : ¬G.ContainsC9) (xs : List (Fin n)) (nd : xs.Nodup)
    (outer : ∀ x ∈ xs, x ∉ (List.finRange 7).map K) :
    (xs.map (fun w => max 3 (G.degreeIn ((List.finRange 7).map K) w))).sum ≤ 3 * xs.length + 4 := by
  let core := (List.finRange 7).map K
  let large := xs.filter (fun a => decide (4 ≤ G.degreeIn core a))
  have atMost : large.length ≤ 1 := by
    apply Classical.byContradiction
    intro more
    have hf : large.Nodup := nd.filter _
    let a := large[0]'(by omega)
    let b := large[1]'(by omega)
    have data (i : Nat) (hi : i < large.length) :
        large[i] ∉ core ∧ 4 ≤ G.degreeIn core large[i] := by
      obtain ⟨xin,xdeg⟩ := List.mem_filter.mp (List.getElem_mem (l := large) hi)
      exact ⟨outer _ xin,of_decide_eq_true xdeg⟩
    have ab : a ≠ b := fun e => by have neq := hf.eq_of_getElem_eq (i := 0) (j := 1) _ _ e; omega
    exact G.no_two_large_sevenClique_attachments K inj clique avoid ab
      (data 0 (by omega)).1 (data 1 (by omega)).1 (data 0 (by omega)).2 (data 1 (by omega)).2
  have cl : core.length = 7 := by simp [core]
  have bound := attachment_sum_bound xs (G.degreeIn core) 4 (fun w _ => by
    simpa only [cl] using G.degreeIn_le_length core w)
  change (xs.map (fun w => max 3 (G.degreeIn core w))).sum ≤ 3 * xs.length + 4 * large.length at bound
  change (xs.map (fun w => max 3 (G.degreeIn core w))).sum ≤ 3 * xs.length + 4
  omega

private theorem Graph.large_clique_attachment_path_length {G : Graph n} {k : Nat} (K : Fin k → Fin n)
    (inj : Function.Injective K) (clique : ∀ i j, i ≠ j → G.Adj (K i) (K j))
    (avoid : ¬G.ContainsC9) (size : 7 ≤ k)
    (S : G.ShortestAttachmentPath ((List.finRange k).map K)) : 7 ≤ S.length := by
  let core := (List.finRange k).map K
  obtain ⟨i,_,eL⟩ := List.mem_map.mp S.left_mem
  obtain ⟨j,_,eR⟩ := List.mem_map.mp S.right_mem
  have ne : i ≠ j := fun h => S.labels_distinct (eL.symm.trans ((congrArg K h).trans eR))
  have pos := S.positive
  by_cases short : S.length < 7
  · obtain ⟨Q,mem⟩ := G.clique_paths K inj clique j i ne.symm
      (length := 7-S.length) (by omega) (by omega)
    have contain : G.PathIn (7-S.length) S.right S.left core :=
      ⟨Q.reframe eR eL,fun t => by
        obtain ⟨s,eq⟩ := mem t
        exact List.mem_map.mpr ⟨s,List.mem_finRange _,eq.symm⟩⟩
    exact (avoid (G.cycle_of_exterior_and_interior_paths ((List.nodup_finRange k).map _
      (fun x y h eq => h (inj eq))) S.left_mem S.right_mem S.labels_distinct S.path S.exterior
      (G.symmetric S.left_edge) S.right_edge contain (by omega) (by omega))).elim
  · omega

set_option maxRecDepth 8192 in
private theorem sevenClique_exterior_budget_check : ∀ (b : Fin 34) (d : Fin 27),
    25 ≤ b.val → 7 ≤ d.val → d.val + 8 ≤ b.val →
    21 + d.val + 10 + 3 * (b.val-d.val-8) + cycleFreeEdgeBound (b.val-d.val-8) <
      requiredBlockEdges b.val := by decide +kernel

/-- A dense two-connected C9-free block of order 25 to 33 has no K7. -/
theorem Graph.no_sevenClique_of_dense_order {G : Graph n} (lo : 25 ≤ n) (hi : n ≤ 33)
    (conn : G.IsTwoConnected) (avoid : ¬G.ContainsC9) (dense : requiredBlockEdges n ≤ G.edgeCount) :
    ¬G.ContainsClique 7 := by
  rintro ⟨K,inj,clique⟩
  let core := (List.finRange 7).map K
  have inCore (i : Fin 7) : K i ∈ core := List.mem_map.mpr ⟨i,List.mem_finRange _,rfl⟩
  have kn : core.Nodup := (List.nodup_finRange _).map _ (fun i j ne e => ne (inj e))
  have kl : core.length = 7 := by simp [core]
  have coreEdges := G.small_induced_edge_count avoid core kn (by omega)
  rw [kl] at coreEdges
  change G.edgeCountIn core ≤ 21 at coreEdges
  by_cases edge : ∃ u v : Fin n, u ∉ core ∧ v ∉ core ∧ G.Adj u v
  · obtain ⟨u,v,uo,vo,uv⟩ := edge
    obtain ⟨S⟩ := G.exists_shortest_attachment_path core conn (inCore 0) (inCore 1)
      (fun h => (by decide : (0 : Fin 7) ≠ 1) (inj h)) uo vo uv
    have long := G.large_clique_attachment_path_length K inj clique avoid (by decide) S
    obtain ⟨R,nd,count,ext,budget⟩ := S.whole_edge_budget_with_endpoints kn (by omega)
    have outsideStart : S.start ∉ core := S.path.first ▸ S.exterior ⟨0,Nat.succ_pos _⟩
    have outsideFinish : S.finish ∉ core := S.path.last ▸ S.exterior (Fin.last _)
    have neq : S.start ≠ S.finish := by
      intro eq
      have vs := S.path.injective (S.path.first.trans (eq.trans S.path.last.symm))
      have := congrArg (fun i : Fin (S.length+1) => i.val) vs
      change 0 = S.length at this
      omega
    have nf : S.finish ∉ R := fun h => (ext _ h).2 (Fin.last _) S.path.last
    have ns : S.start ∉ R := fun h => (ext _ h).2 ⟨0,Nat.succ_pos _⟩ S.path.first
    have fresh : (S.start :: S.finish :: R).Nodup := by simp [neq,ns,nf,nd]
    have attach := G.seven_clique_attachment_budget K inj clique avoid _ fresh
      (fun w hw => by
        simp only [List.mem_cons] at hw
        rcases hw with rfl | rfl | rest
        · exact outsideStart
        · exact outsideFinish
        · exact (ext _ rest).1)
    change ((S.start :: S.finish :: R).map (fun w => max 3 (G.degreeIn core w))).sum ≤
      3*(S.start :: S.finish :: R).length+4 at attach
    simp only [List.map_cons,List.sum_cons,List.length_cons] at attach
    have eR := G.small_induced_edge_count avoid R nd (by omega)
    have split := sevenClique_exterior_budget_check ⟨n,by omega⟩ ⟨S.length,by omega⟩ lo long
      (by change S.length+8 ≤ n; omega)
    change 21 + S.length + 10 + 3 * (n-S.length-8) +
      cycleFreeEdgeBound (n-S.length-8) < requiredBlockEdges n at split
    rw [show n-S.length-8 = R.length by omega] at split
    have left := Nat.le_max_right 3 (G.degreeIn core S.start)
    have right := Nat.le_max_right 3 (G.degreeIn core S.finish)
    omega
  · obtain ⟨R,nd,outer,_,perm,len⟩ := exterior_list core kn
    have eR : G.edgeCountIn R = 0 := G.edgeCountIn_zero_of_stable
      (fun u hu v hv uv => edge ⟨u,v,outer u hu,outer v hv,uv⟩)
    have attach := G.seven_clique_attachment_budget K inj clique avoid R nd outer
    change (R.map (fun w => max 3 (G.degreeIn core w))).sum ≤ 3*R.length+4 at attach
    have contacts (xs : List (Fin n)) :
        (xs.map (G.degreeIn core)).sum ≤ (xs.map (fun w => max 3 (G.degreeIn core w))).sum := by
      induction xs with
      | nil => simp
      | cons w tail ih => exact Nat.add_le_add (Nat.le_max_right 3 _) ih
    have cut := contacts R
    have total := G.edgeCountIn_perm perm
    rw [G.edgeCountIn_finRange,G.edgeCountIn_append,eR,Nat.zero_add] at total
    have table : ∀ b : Fin 34, 25 ≤ b.val → 21 + 3 * (b.val-7) + 4 < requiredBlockEdges b.val := by decide
    have lt := table ⟨n,by omega⟩ lo
    change 21 + 3*(n-7)+4 < requiredBlockEdges n at lt
    omega

theorem Graph.no_sixClique_without_ear_through32_of_dense_order {G : Graph n} (lo : 25 ≤ n) (hi : n ≤ 32)
    (conn : G.IsTwoConnected) (avoid : ¬G.ContainsC9)
    (noEar : ¬Nonempty G.SixCliqueEar) (dense : requiredBlockEdges n ≤ G.edgeCount) :
    ¬G.ContainsClique 6 :=
  G.no_sixClique_without_ear_through32 lo hi conn avoid
    (G.no_sevenClique_of_dense_order lo (by omega) conn avoid dense) noEar dense

#print axioms Graph.no_sevenClique_of_dense_order
#print axioms Graph.no_sixClique_without_ear_through32_of_dense_order


private noncomputable def Graph.rowMisses {G : Graph n} (right : List (Fin n)) (x : Fin n) : Bool :=
  @decide (∃ y ∈ right, ¬G.Adj x y) (Classical.propDecidable _)

private theorem Graph.unclean_rows_le_missing_edges {G : Graph n}
    (left right : List (Fin n)) :
    (left.filter (G.rowMisses right)).length +
      (left.map (G.degreeIn right)).sum ≤ left.length * right.length := by
  classical
  induction left with
  | nil => simp
  | cons u tail ih =>
    by_cases hole : ∃ y ∈ right, ¬G.Adj u y
    · have flag : G.rowMisses right u = true := @decide_eq_true _ (Classical.propDecidable _) hole
      obtain ⟨y,hy,miss⟩ := hole
      have sum := List.length_eq_countP_add_countP (fun x => decide (G.Adj u x)) (l := right)
      have pos : 0 < right.countP (fun x => decide (¬decide (G.Adj u x) = true)) := by
        apply Nat.pos_of_ne_zero
        intro zero
        exact List.countP_eq_zero.mp zero y hy (by simp [miss])
      have degree : G.degreeIn right u = right.countP (fun x => decide (G.Adj u x)) := rfl
      simp only [List.filter_cons,flag,
        ite_true,List.length_cons,List.map_cons,List.sum_cons,Nat.add_mul,Nat.one_mul] at ⊢
      omega
    · have deg := G.degreeIn_le_length right u
      have flag : G.rowMisses right u = false := @decide_eq_false _ (Classical.propDecidable _) hole
      simp only [List.filter_cons,flag,Bool.false_eq_true,ite_false,
        List.length_cons,List.map_cons,List.sum_cons,Nat.add_mul,Nat.one_mul]
      omega

private theorem Graph.inducedK44_seed_of_complete_cut {G : Graph n}
    (left right : List (Fin n)) (nl : left.Nodup) (nr : right.Nodup)
    (ll : 4 ≤ left.length) (rl : 4 ≤ right.length)
    (disj : ∀ x ∈ left, ∀ y ∈ right, x ≠ y)
    (ls : ∀ x ∈ left, ∀ y ∈ left, ¬G.Adj x y)
    (rs : ∀ x ∈ right, ∀ y ∈ right, ¬G.Adj x y)
    (cross : ∀ x ∈ left, ∀ y ∈ right, G.Adj x y) :
    ∃ C : G.AlternatingCore, C.left.length = 4 ∧ C.right.length = 4 ∧
      (∀ u ∈ C.left, ∀ v ∈ C.right, G.Adj u v) ∧ C.left ⊆ left ∧ C.right ⊆ right := by
  let L := left.take 4
  let R := right.take 4
  have lenL : L.length = 4 := by rw [List.length_take]; omega
  have lenR : R.length = 4 := by rw [List.length_take]; omega
  let f (i : Fin 4) := inList L (i.cast lenL.symm)
  let g (i : Fin 4) := inList R (i.cast lenR.symm)
  have fi : Function.Injective f := fun i j eq => Fin.ext
    (congrArg (fun k : Fin L.length => k.val) (inList_injective L (List.Pairwise.take nl) eq))
  have gi : Function.Injective g := fun i j eq => Fin.ext
    (congrArg (fun k : Fin R.length => k.val) (inList_injective R (List.Pairwise.take nr) eq))
  have fl (i : Fin 4) : f i ∈ left := List.mem_of_mem_take (inList_mem _ _)
  have gr (i : Fin 4) : g i ∈ right := List.mem_of_mem_take (inList_mem _ _)
  let label (i : Fin (4+4)) := Fin.addCases (m := 4) (n := 4) (motive := fun _ => Fin n) f g i
  refine G.inducedK44_core_with_sides label ?_ ?_ left right ?_ ?_
  · intro i j
    change Fin (4+4) at i j
    induction i using Fin.addCases <;> induction j using Fin.addCases <;>
      simp only [label,Fin.addCases_left,Fin.addCases_right]
    · intro eq; exact congrArg _ (fi eq)
    · exact fun eq => (disj _ (fl _) _ (gr _) eq).elim
    · exact fun eq => (disj _ (fl _) _ (gr _) eq.symm).elim
    · intro eq; exact congrArg _ (gi eq)
  · intro i j
    change Fin (4+4) at i j
    induction i using Fin.addCases <;> induction j using Fin.addCases <;>
      simp only [label,Fin.addCases_left,Fin.addCases_right,Fin.val_castAdd,Fin.val_natAdd]
    · rename_i i j
      have hi := i.isLt
      have hj := j.isLt
      constructor
      · intro h; exact (ls _ (fl _) _ (fl _) h).elim
      · intro h; omega
    · rename_i i j
      constructor
      · intro _; exact Or.inl ⟨i.isLt,by omega⟩
      · intro _; exact cross _ (fl _) _ (gr _)
    · rename_i i j
      constructor
      · intro _; exact Or.inr ⟨j.isLt,by omega⟩
      · intro _; exact G.symmetric (cross _ (fl _) _ (gr _))
    · constructor
      · intro h; exact (rs _ (gr _) _ (gr _) h).elim
      · intro h; omega
  · intro i hi
    change Fin (4+4) at i
    induction i using Fin.addCases
    · rename_i i
      simpa only [label,Fin.addCases_left] using fl i
    · rename_i i
      change 4 + i.val < 4 at hi
      omega
  · intro i hi
    change Fin (4+4) at i
    induction i using Fin.addCases
    · rename_i i
      have h := i.isLt
      change 4 ≤ i.val at hi
      omega
    · rename_i i
      simpa only [label,Fin.addCases_right] using gr i

private theorem Graph.AlternatingCore.cover_left_with_two_anchors {G : Graph n}
    (seed : G.AlternatingCore) (avoid : ¬G.ContainsC9) (A : List (Fin n))
    (incl : seed.left ⊆ A) (outside : ∀ x ∈ A, x ∉ seed.right) {a b : Fin n}
    (ha : a ∈ seed.right) (hb : b ∈ seed.right) (ab : a ≠ b)
    (sees : ∀ x ∈ A, G.Adj x a ∧ G.Adj x b) :
    ∃ C : G.AlternatingCore, A ⊆ C.left ∧ C.left ⊆ A ∧ seed.left ⊆ C.left ∧ C.right = seed.right := by
  let p (m : Nat) : Prop := ∃ C : G.AlternatingCore, C.order = m ∧ C.right = seed.right ∧
    C.left ⊆ A ∧ seed.left ⊆ C.left
  have bounded (m : Nat) (hm : p m) : m ≤ n := by
    obtain ⟨C,rfl,_,_,_⟩ := hm
    have h := C.nodup.length_le_of_subset (show C.left ++ C.right ⊆ List.finRange n from fun x _ => List.mem_finRange x)
    simpa only [List.length_append,List.length_finRange,Graph.AlternatingCore.order] using h
  obtain ⟨m,⟨C,ord,keep,subset,carry⟩,largest⟩ := exists_maximal_nat_of_bound p n
    ⟨seed.order,seed,rfl,rfl,incl,fun _ h => h⟩ bounded
  refine ⟨C,?_,subset,carry,keep⟩
  intro x hx
  apply Classical.byContradiction
  intro no
  have fresh : x ∉ C.left ++ C.right := by
    intro h
    exact (List.mem_append.mp h).elim no (fun hr => outside x hx (keep ▸ hr))
  have ha' : a ∈ C.right := keep.symm ▸ ha
  have hb' : b ∈ C.right := keep.symm ▸ hb
  have contacts := sees x hx
  let D := C.extendLeft x fresh avoid ha' hb' ab contacts.1 contacts.2
    (fun v hv => ⟨a,ha',contacts.1,(sees v (subset hv)).1⟩)
  have bigger : D.order = m+1 := by
    unfold D Graph.AlternatingCore.extendLeft Graph.AlternatingCore.order
    change (x :: C.left).length + C.right.length = m+1
    simp only [List.length_cons]
    unfold Graph.AlternatingCore.order at ord
    omega
  have impossible := largest D.order ⟨D,rfl,keep,fun v hv =>
    (List.mem_cons.mp hv).elim (fun eq => eq.symm ▸ hx) (fun old => subset old),
    fun _ h => List.mem_cons_of_mem x (carry h)⟩
  omega

private theorem Graph.AlternatingCore.cover_both_sides {G : Graph n}
    (seed : G.AlternatingCore) (avoid : ¬G.ContainsC9) (A B : List (Fin n))
    (left : seed.left ⊆ A) (right : seed.right ⊆ B)
    (disj : ∀ x ∈ A, ∀ y ∈ B, x ≠ y)
    (leftClean : ∀ v ∈ seed.left, ∀ w ∈ B, G.Adj v w)
    (rightClean : ∀ v ∈ seed.right, ∀ w ∈ A, G.Adj w v) :
    ∃ C : G.AlternatingCore, seed.left ⊆ C.left ∧ seed.right ⊆ C.right ∧ A ⊆ C.left ∧ B ⊆ C.right := by
  have pair (L : List (Fin n)) (nd : L.Nodup) (sz : 4 ≤ L.length) :
      ∃ a ∈ L, ∃ b ∈ L, a ≠ b := by
    let a := L[0]'(by omega)
    let b := L[1]'(by omega)
    exact ⟨a,List.getElem_mem _,b,List.getElem_mem _,fun eq => by
      have h := nd.eq_of_getElem_eq (i := 0) (j := 1) _ _ eq
      omega⟩
  obtain ⟨a,ha,b,hb,ab⟩ := pair seed.right seed.right_nodup seed.right_size
  obtain ⟨C,allA,csub,kept,rC⟩ := seed.cover_left_with_two_anchors avoid A left
    (fun x hx y => disj x hx x (right y) rfl) ha hb ab
    (fun x hx => ⟨rightClean a ha x hx,rightClean b hb x hx⟩)
  obtain ⟨c,hc,d,hd,cd⟩ := pair seed.left seed.left_nodup seed.left_size
  obtain ⟨D,allB,_,keptB,rD⟩ := C.swap.cover_left_with_two_anchors avoid B
    (fun _ h => right (rC ▸ h))
    (fun y hy h => disj y (csub h) y hy rfl)
    (kept hc) (kept hd) cd (fun w hw => ⟨G.symmetric (leftClean c hc w hw),G.symmetric (leftClean d hd w hw)⟩)
  refine ⟨D.swap,?_,?_,?_,allB⟩
  · intro x h
    change x ∈ D.right
    rw [rD]
    exact kept h
  · intro x h
    apply keptB
    change x ∈ C.right
    rwa [rC]
  · intro x h
    change x ∈ D.right
    rw [rD]
    exact allA h

private structure Graph.BipartiteParts (G : Graph n) (vertices : List (Fin n)) where
  left : List (Fin n)
  right : List (Fin n)
  perm : (left ++ right).Perm vertices
  leftStable : ∀ x ∈ left, ∀ y ∈ left, ¬G.Adj x y
  rightStable : ∀ x ∈ right, ∀ y ∈ right, ¬G.Adj x y

private theorem Graph.bipartiteParts {G : Graph n} (vertices : List (Fin n)) (nd : vertices.Nodup)
    (bip : (G.induced (inList vertices)).Bipartite) : Nonempty (G.BipartiteParts vertices) := by
  classical
  obtain ⟨side,proper⟩ := bip
  let part (v : Fin n) : Bool := decide (∃ i, inList vertices i = v ∧ side i = true)
  have colour (i : Fin vertices.length) : part (inList vertices i) = side i := by
    cases hs : side i
    · apply decide_eq_false
      rintro ⟨j,eq,t⟩
      obtain rfl := inList_injective vertices nd eq
      simp [hs] at t
    · exact decide_eq_true ⟨i,rfl,hs⟩
  have good (a b : Fin n) (ha : a ∈ vertices) (hb : b ∈ vertices) (edge : G.Adj a b) : part a ≠ part b := by
    obtain ⟨i,rfl⟩ := exists_inList_of_mem ha
    obtain ⟨j,rfl⟩ := exists_inList_of_mem hb
    rw [colour,colour]
    exact proper i j edge
  let left := vertices.filter part
  let right := vertices.filter fun u => ! part u
  have ndL : left.Nodup := nd.filter _
  have ndR : right.Nodup := nd.filter _
  have lm (u) (hu : u ∈ left) : u ∈ vertices ∧ part u = true := List.mem_filter.mp hu
  have rm (u) (hu : u ∈ right) : u ∈ vertices ∧ part u = false := by
    obtain ⟨mem,flag⟩ := List.mem_filter.mp hu
    exact ⟨mem,by cases h : part u <;> simp_all⟩
  have ls (u) (hu : u ∈ left) (v) (hv : v ∈ left) (edge : G.Adj u v) : False :=
    good u v (lm u hu).1 (lm v hv).1 edge ((lm u hu).2.trans (lm v hv).2.symm)
  have rs (u) (hu : u ∈ right) (v) (hv : v ∈ right) (edge : G.Adj u v) : False :=
    good u v (rm u hu).1 (rm v hv).1 edge ((rm u hu).2.trans (rm v hv).2.symm)
  have perm : (left ++ right).Perm vertices := List.filter_append_perm part vertices
  exact ⟨⟨left,right,perm,ls,rs⟩⟩

private theorem Graph.BipartiteParts.extend_clean_cut {G : Graph n}
    {vertices : List (Fin n)} (P : G.BipartiteParts vertices) (nd : vertices.Nodup)
    (avoid : ¬G.ContainsC9)
    (missing :
      P.left.length * P.right.length + 4 ≤ G.edgeCountIn vertices + min P.left.length P.right.length) :
    ∃ seed C : G.AlternatingCore, seed.left.length = 4 ∧ seed.right.length = 4 ∧
      (∀ u ∈ seed.left, ∀ v ∈ seed.right, G.Adj u v) ∧ seed.left ⊆ C.left ∧ seed.right ⊆ C.right ∧
      vertices.length ≤ C.order := by
  let left := P.left
  let right := P.right
  have perm : (left ++ right).Perm vertices := P.perm
  have ⟨ndL,ndR,disj⟩ := List.nodup_append.mp (perm.nodup_iff.mpr nd)
  have ls := P.leftStable
  have rs := P.rightStable
  have count := G.unclean_rows_le_missing_edges left right
  rw [← G.edgeCountIn_eq_cross_sum left right ls rs,G.edgeCountIn_perm perm] at count
  change left.length * right.length + 4 ≤ G.edgeCountIn vertices + min left.length right.length at missing
  have cleanSize (A B : List (Fin n)) :
      (A.filter (fun x => ! G.rowMisses B x)).length + (A.filter (G.rowMisses B)).length = A.length := by
    rw [Nat.add_comm,← List.length_append]
    exact (List.filter_append_perm (G.rowMisses B) A).length_eq
  let cleanL := left.filter (fun x => ! G.rowMisses right x)
  let cleanR := right.filter (fun x => ! G.rowMisses left x)
  have sizeL := cleanSize left right
  have sizeR := cleanSize right left
  change cleanL.length + _ = _ at sizeL
  change cleanR.length + _ = _ at sizeR
  have countR := G.unclean_rows_le_missing_edges right left
  have permR : (right ++ left).Perm vertices := (List.perm_append_comm).trans perm
  rw [← G.edgeCountIn_eq_cross_sum right left rs ls,G.edgeCountIn_perm permR,Nat.mul_comm right.length left.length] at countR
  have cleanLenL : 4 ≤ cleanL.length := by
    have lower := Nat.le_trans missing (Nat.add_le_add_left (Nat.min_le_left left.length right.length) _)
    omega
  have cleanLenR : 4 ≤ cleanR.length := by
    have lower := Nat.le_trans missing (Nat.add_le_add_left (Nat.min_le_right left.length right.length) _)
    omega
  have subL : cleanL ⊆ left := fun _ h => (List.mem_filter.mp h).1
  have subR : cleanR ⊆ right := fun _ h => (List.mem_filter.mp h).1
  have complete (A B : List (Fin n)) (x) (hx : x ∈ A.filter (fun x => ! G.rowMisses B x))
      (y) (hy : y ∈ B) : G.Adj x y := by
    have bit := (List.mem_filter.mp hx).2
    apply Classical.byContradiction
    intro no
    have flag : G.rowMisses B x = true := @decide_eq_true _ (Classical.propDecidable _) ⟨y,hy,no⟩
    simp [flag] at bit
  obtain ⟨seed,ll,rr,edges,incL,incR⟩ := G.inducedK44_seed_of_complete_cut cleanL cleanR
    (ndL.filter _) (ndR.filter _) cleanLenL cleanLenR
    (fun x hx y hy => disj x (subL hx) y (subR hy))
    (fun x hx y hy => ls x (subL hx) y (subL hy)) (fun x hx y hy => rs x (subR hx) y (subR hy))
    (fun x hx y hy => complete left right x hx y (subR hy))
  obtain ⟨C,keepL,keepR,allL,allR⟩ := seed.cover_both_sides avoid left right
    (fun _ h => subL (incL h)) (fun _ h => subR (incR h)) disj
    (fun x hx y hy => complete left right x (incL hx) y hy)
    (fun y hy x hx => G.symmetric (complete right left y (incR hy) x hx))
  have nL := ndL.length_le_of_subset allL
  have nR := ndR.length_le_of_subset allR
  refine ⟨seed,C,ll,rr,edges,keepL,keepR,?_⟩
  unfold Graph.AlternatingCore.order
  have size := perm.length_eq
  simp only [List.length_append] at size
  omega

private theorem Graph.alternatingCore_of_dense_bipartite_nineteen {G : Graph n}
    (avoid : ¬G.ContainsC9) (vertices : List (Fin n)) (nd : vertices.Nodup) (ln : vertices.length = 19)
    (dense : 87 ≤ G.edgeCountIn vertices) (bip : (G.induced (inList vertices)).Bipartite) :
    ∃ seed C : G.AlternatingCore, seed.left.length = 4 ∧ seed.right.length = 4 ∧
      (∀ u ∈ seed.left, ∀ v ∈ seed.right, G.Adj u v) ∧ seed.left ⊆ C.left ∧ seed.right ⊆ C.right ∧
      19 ≤ C.order := by
  obtain ⟨P⟩ := G.bipartiteParts vertices nd bip
  have size : P.left.length + P.right.length = 19 := by
    simpa only [List.length_append,ln] using P.perm.length_eq
  have count := G.unclean_rows_le_missing_edges P.left P.right
  rw [← G.edgeCountIn_eq_cross_sum P.left P.right P.leftStable P.rightStable,G.edgeCountIn_perm P.perm] at count
  have table : ∀ a b : Fin 20, a.val + b.val = 19 → 87 ≤ a.val * b.val →
      8 ≤ min a.val b.val ∧ a.val * b.val ≤ 90 := by decide +kernel
  obtain ⟨low,prod⟩ := table ⟨P.left.length,by omega⟩ ⟨P.right.length,by omega⟩ size (by
    change 87 ≤ P.left.length * P.right.length
    omega)
  change 8 ≤ min P.left.length P.right.length at low
  change P.left.length * P.right.length ≤ 90 at prod
  obtain ⟨seed,C,ll,rr,edges,l,r,big⟩ := P.extend_clean_cut nd avoid (by omega)
  exact ⟨seed,C,ll,rr,edges,l,r,by omega⟩

/-- A near-complete exterior cut would extend an induced biclique beyond
the maximal orders allowed by the first attachment count. -/
private theorem Graph.no_large_clean_cut {G : Graph n} (lo : 32 ≤ n) (hi : n ≤ 33)
    (conn : G.IsTwoConnected) (avoid : ¬G.ContainsC9) (indep : ¬G.HasIndependentSet 13)
    (dense : requiredBlockEdges n ≤ G.edgeCount) (R : List (Fin n)) (nd : R.Nodup)
    (P : G.BipartiteParts R) (large : n - 15 ≤ R.length)
    (missing :
      P.left.length * P.right.length + 4 ≤ G.edgeCountIn R + min P.left.length P.right.length) : False := by
  obtain ⟨seed,C,ll,rr,cross,left,right,big⟩ := P.extend_clean_cut nd avoid missing
  obtain ⟨D,dl,dr,maximal⟩ := C.exists_maximal_extension
  have largeL := C.left_nodup.length_le_of_subset dl
  have largeR := C.right_nodup.length_le_of_subset dr
  have Dlarge : R.length ≤ D.order := by unfold Graph.AlternatingCore.order at *; omega
  have cap := D.refined_order_restriction_of_extension refined_order_table seed maximal
    (fun _ h => dl (left h)) (fun _ h => dr (right h)) ll rr cross (by omega) hi conn avoid indep dense
  simp only [refinedCoreOrderAllowed,List.mem_cons,List.not_mem_nil,or_false] at cap
  omega

private def permittedCutBound (b a c : Nat) : Nat :=
  if b - 15 ≤ a + c then
    min (a * c) (a * c + 3 - min a c)
  else a * c

private def bipartiteExteriorBound (b m : Nat) : Nat :=
  ((List.range (m + 1)).filter fun a =>
    decide (a ≤ 12 ∧ m - a ≤ 12 ∧ ¬(b = 32 ∧ a = 12 ∧ m - a = 12))).foldl
      (fun cap a => max cap (permittedCutBound b a (m - a))) 0

private theorem bound_foldl_max (f : Nat → Nat) (xs : List Nat) (seed : Nat) {x : Nat}
    (hx : x ∈ xs) : f x ≤ xs.foldl (fun cap a => max cap (f a)) seed := by
  have all (ys : List Nat) (a : Nat) : a ≤ ys.foldl (fun cap u => max cap (f u)) a := by
    induction ys generalizing a with
    | nil => exact Nat.le_refl _
    | cons u ys ih =>
      exact Nat.le_trans (Nat.le_max_left _ _) (ih _)
  induction xs generalizing seed with
  | nil => simp at hx
  | cons y ys ih =>
    rcases List.mem_cons.mp hx with rfl | inTail
    · exact Nat.le_trans (Nat.le_max_right _ _) (all ys _)
    · exact ih _ inTail

private theorem Graph.bipartite_exterior_budget {G : Graph n} (lo : 32 ≤ n) (hi : n ≤ 33)
    (conn : G.IsTwoConnected) (avoid : ¬G.ContainsC9) (indep : ¬G.HasIndependentSet 13)
    (dense : requiredBlockEdges n ≤ G.edgeCount) (pointed : n = 32 → G.NoDisjointStableTwelves)
    (R : List (Fin n)) (nd : R.Nodup) (bip : (G.induced (inList R)).Bipartite) :
    G.edgeCountIn R ≤ bipartiteExteriorBound n R.length := by
  obtain ⟨P⟩ := G.bipartiteParts R nd bip
  let a := P.left.length
  let c := P.right.length
  have size : a + c = R.length := by simpa only [List.length_append] using P.perm.length_eq
  obtain ⟨left, right, disj⟩ := List.nodup_append.mp (P.perm.nodup_iff.mpr nd)
  have aCap : a ≤ 12 := by
    apply Classical.byContradiction
    intro h
    exact indep (G.hasIndependentSet_of_list _ left (by omega) P.leftStable)
  have cCap : c ≤ 12 := by
    apply Classical.byContradiction
    intro h
    exact indep (G.hasIndependentSet_of_list _ right (by omega) P.rightStable)
  have special : ¬ (n = 32 ∧ a = 12 ∧ c = 12) := fun ⟨order,la,lc⟩ =>
    pointed order P.left P.right left right la lc P.leftStable P.rightStable
      (fun x hx hy => disj x hx x hy rfl)
  have prod := G.unclean_rows_le_missing_edges P.left P.right
  rw [← G.edgeCountIn_eq_cross_sum P.left P.right P.leftStable P.rightStable,G.edgeCountIn_perm P.perm] at prod
  change _ + G.edgeCountIn R ≤ a * c at prod
  have rect : G.edgeCountIn R ≤ permittedCutBound n a c := by
    unfold permittedCutBound
    split
    · rename_i large
      have notClean := G.no_large_clean_cut lo hi conn avoid indep dense R nd P (by omega)
      change ¬ (a * c + 4 ≤ G.edgeCountIn R + min a c) at notClean
      apply Nat.le_min.mpr
      omega
    · omega
  unfold bipartiteExteriorBound
  refine Nat.le_trans rect ?_
  rw [show c = R.length - a by omega]
  apply bound_foldl_max (fun t => permittedCutBound n t (R.length - t)) _ 0
  exact List.mem_filter.mpr ⟨List.mem_range.mpr (by omega), decide_eq_true (by
    rw [show R.length - a = c by omega]
    exact ⟨aCap,cCap,special⟩)⟩

private theorem Graph.average_degree_budget {G : Graph n} (R : List (Fin n)) (size : 2 < R.length)
    (cap : Nat) (smaller : ∀ x ∈ R, G.edgeCountIn (R.erase x) ≤ cap) :
    G.edgeCountIn R ≤ R.length * cap / (R.length - 2) := by
  let e := G.edgeCountIn R
  have low : ∃ x ∈ R, R.length * G.degreeIn R x ≤ 2 * e := by
    apply Classical.byContradiction
    intro h
    have all : ∀ x ∈ R, 2 * e / R.length + 1 ≤ G.degreeIn R x := by
      intro x hx
      have large : 2 * e < R.length * G.degreeIn R x := by
        apply Classical.byContradiction
        intro no
        exact h ⟨x,hx,by omega⟩
      have d : 2 * e / R.length < G.degreeIn R x :=
        (Nat.div_lt_iff_lt_mul (show 0 < R.length by omega)).mpr
          (by simpa only [Nat.mul_comm R.length (G.degreeIn R x)] using large)
      omega
    have lower (S : List (Fin n)) (sub : S ⊆ R) :
        S.length * (2 * e / R.length + 1) ≤ (S.map (G.degreeIn R)).sum := by
      induction S with
      | nil => simp
      | cons x xs ih =>
        simp only [List.length_cons,Nat.add_mul,Nat.one_mul,List.map_cons,List.sum_cons]
        have ht := ih (fun y hy => sub (List.mem_cons_of_mem _ hy))
        have hd := all x (sub (by simp))
        omega
    have bound := lower R (fun _ h => h)
    rw [G.degree_sum] at bound
    change R.length * (2 * e / R.length + 1) ≤ 2 * e at bound
    have contra := (Nat.div_lt_iff_lt_mul (show 0 < R.length by omega)).mp
      (Nat.lt_succ_self (2 * e / R.length))
    have strict : 2 * e < R.length * (2 * e / R.length + 1) := by
      simpa only [Nat.mul_comm R.length (2 * e / R.length + 1)] using contra
    change R.length * (2 * e / R.length + 1) ≤ 2 * e at bound
    omega
  obtain ⟨x,hx,xd⟩ := low
  have eEq : e = G.edgeCountIn (R.erase x) + G.degreeIn R x := G.edgeCountIn_erase hx
  have eProduct := congrArg (R.length * ·) eEq
  rw [Nat.mul_add] at eProduct
  have mCap := Nat.mul_le_mul_left R.length (smaller x hx)
  have split : (R.length - 2) + 2 = R.length := by omega
  have exp := congrArg (· * e) split
  rw [Nat.add_mul] at exp
  change e ≤ R.length * cap / (R.length - 2)
  exact (Nat.le_div_iff_mul_le (by omega : 0 < R.length - 2)).2 (by rw [Nat.mul_comm]; omega)

private def exteriorPeelingBound (b : Nat) : Nat → Nat
  | 0 => 0
  | m + 1 =>
    max (bipartiteExteriorBound b (m + 1))
      (if m + 1 ≤ 19 then max (4 * m) (brandtThreshold (m + 1))
       else (m + 1) * exteriorPeelingBound b m / (m + 1 - 2))

/-- The whole exterior is bounded by its two-part cut or by peeling
a vertex of at most average degree and retaining the induced remainder. -/
private theorem Graph.exterior_peeling_budget {G : Graph n} (lo : 32 ≤ n) (hi : n ≤ 33)
    (conn : G.IsTwoConnected) (avoid : ¬G.ContainsC9) (indep : ¬G.HasIndependentSet 13)
    (dense : requiredBlockEdges n ≤ G.edgeCount) (pointed : n = 32 → G.NoDisjointStableTwelves)
    (R : List (Fin n)) (nd : R.Nodup) :
    G.edgeCountIn R ≤ exteriorPeelingBound n R.length := by
  generalize hm : R.length = m
  induction m using Nat.strongRecOn generalizing R with
  | ind m ih =>
    cases m with
    | zero =>
      have empty := List.length_eq_zero_iff.mp hm
      simp [empty,Graph.edgeCountIn,exteriorPeelingBound]
    | succ m =>
      rw [exteriorPeelingBound]
      by_cases bip : (G.induced (inList R)).Bipartite
      · have cap := G.bipartite_exterior_budget lo hi conn avoid indep dense pointed R nd bip
        rw [hm] at cap
        exact Nat.le_trans cap (Nat.le_max_left _ _)
      apply Nat.le_trans _ (Nat.le_max_right _ _)
      split
      · rename_i shortOrder
        let H := G.induced (inList R)
        have havoid : ¬H.ContainsC9 := fun h => avoid (G.containsC9_of_induced _ (inList_injective R nd) h)
        have eEq : H.edgeCount = G.edgeCountIn R := G.edgeCount_induced_by_list R nd
        by_cases long : H.HasLongCycle
        · have bound : H.edgeCount ≤ brandtThreshold R.length := by
            apply Classical.byContradiction
            intro h
            exact havoid (brandtNineThrough19 _ H (by omega) bip long (by omega))
          rw [eEq,hm] at bound
          exact Nat.le_trans bound (Nat.le_max_right _ _)
        · have cap := H.edgeCount_le_four_mul_pred_of_no_long_cycle long
          simp only [eEq,hm,Nat.add_sub_cancel] at cap
          exact Nat.le_trans cap (Nat.le_max_left _ _)
      · rename_i large
        have cap := G.average_degree_budget R (by omega) (exteriorPeelingBound n m) (fun x hx => by
          have size : (R.erase x).length = m := by rw [List.length_erase_of_mem hx,hm]; omega
          exact ih m (Nat.lt_succ_self _) _ (nd.erase _) size)
        simpa only [hm] using cap

/-- At order 21 the only borderline bipartite rectangle is ten by
eleven. Removing a column with a missing entry leaves a clean enough
ten-by-ten rectangle for the existing alternating-core exclusion. -/
private theorem Graph.exterior_at21_budget {G : Graph 33}
    (conn : G.IsTwoConnected) (avoid : ¬G.ContainsC9) (indep : ¬G.HasIndependentSet 13)
    (dense : requiredBlockEdges 33 ≤ G.edgeCount) (R : List (Fin 33)) (nd : R.Nodup)
    (sz : R.length = 21) : G.edgeCountIn R ≤ 102 := by
  classical
  apply Classical.byContradiction
  intro high
  have denseR : 103 ≤ G.edgeCountIn R := by omega
  have point : 33 = 32 → G.NoDisjointStableTwelves := fun eq => by omega
  by_cases bip : (G.induced (inList R)).Bipartite
  · obtain ⟨P⟩ := G.bipartiteParts R nd bip
    have plen : P.left.length + P.right.length = 21 := by
      simpa only [List.length_append,sz] using P.perm.length_eq
    have ⟨nl,nr,_⟩ := List.nodup_append.mp (P.perm.nodup_iff.mpr nd)
    have partCap (L : List (Fin 33)) (ndL : L.Nodup) (st : ∀ u ∈ L, ∀ v ∈ L, ¬G.Adj u v) :
        L.length ≤ 12 := by
      apply Classical.byContradiction
      intro bad
      exact indep (G.hasIndependentSet_of_list L ndL (by omega) st)
    have al := partCap P.left nl P.leftStable
    have cr := partCap P.right nr P.rightStable
    have case21 : ∀ a c : Fin 13, a.val+c.val=21 → 103 ≤ permittedCutBound 33 a.val c.val →
        (a.val=10 ∧ c.val=11) ∨ (a.val=11 ∧ c.val=10) := by decide +kernel
    have allowed : G.edgeCountIn R ≤ permittedCutBound 33 P.left.length P.right.length := by
      have rect := G.unclean_rows_le_missing_edges P.left P.right
      rw [← G.edgeCountIn_eq_cross_sum P.left P.right P.leftStable P.rightStable,G.edgeCountIn_perm P.perm] at rect
      have miss : ¬ (P.left.length * P.right.length + 4 ≤
          G.edgeCountIn R + min P.left.length P.right.length) :=
        G.no_large_clean_cut (by decide) (by decide) conn avoid indep dense R nd P (by omega)
      have big : 33-15 ≤ P.left.length+P.right.length := by omega
      rw [permittedCutBound,ite_eq_left big]
      exact Nat.le_min.mpr ⟨by omega,by omega⟩
    have need : 103 ≤ permittedCutBound 33 P.left.length P.right.length := Nat.le_trans denseR allowed
    have dim := case21 ⟨P.left.length,by omega⟩ ⟨P.right.length,by omega⟩ plen need
    have exclude (Q : G.BipartiteParts R) (a : Q.left.length = 10) (c : Q.right.length = 11) : False := by
      have missing : ∃ x ∈ Q.left, ∃ y ∈ Q.right, ¬G.Adj x y := by
        apply Classical.byContradiction
        intro no
        have full (x) (hx : x ∈ Q.left) : G.degreeIn Q.right x = 11 := by
          unfold Graph.degreeIn
          rw [List.countP_eq_length_filter,List.filter_eq_self.mpr]
          · exact c
          · intro y hy
            exact decide_eq_true (Classical.byContradiction (fun xy => no ⟨x,hx,y,hy,xy⟩))
        have const (xs : List (Fin 33)) : (xs.map (fun _ => (11 : Nat))).sum =
            xs.length * 11 := by
          induction xs with
          | nil => rfl
          | cons x xs ih =>
            simp only [List.map_cons,List.sum_cons,List.length_cons,ih]
            omega
        have eqmap : Q.left.map (G.degreeIn Q.right) = Q.left.map (fun _ => (11 : Nat)) :=
          List.map_congr_left (fun x hx => full x hx)
        have sum : (Q.left.map (G.degreeIn Q.right)).sum = 110 := by
          rw [eqmap,const,a]
        have cap := G.edgeCountIn_eq_cross_sum Q.left Q.right Q.leftStable Q.rightStable
        rw [G.edgeCountIn_perm Q.perm,sum] at cap
        apply G.no_large_clean_cut (by decide) (by decide) conn avoid indep dense R nd Q (by omega)
        rw [a,c]
        omega
      obtain ⟨x,hx,y,hy,off⟩ := missing
      let Z := Q.right.erase y
      let T := Q.left ++ Z
      have nT : T.Nodup := (Q.perm.nodup_iff.mpr nd).sublist (List.erase_sublist.append_left _)
      let Q' : G.BipartiteParts T :=
        ⟨Q.left,Z,List.Perm.refl T,Q.leftStable,fun u hu v hv => Q.rightStable u
          (List.erase_sublist.subset hu) v (List.erase_sublist.subset hv)⟩
      have ten : Z.length = 10 := (List.length_erase_of_mem hy).trans (by rw [c])
      have tlen : T.length = 20 := by simp [T,a,ten]
      have trim : G.degreeIn Q.left y ≤ 9 := by
        have absent := G.degreeIn_zero_of_no_adj (xs := [x]) (v := y) (fun u hu => by
          rw [List.mem_singleton.mp hu]
          exact fun e => off (G.symmetric e))
        have same := (List.perm_cons_erase hx).countP_eq (fun u => decide (G.Adj y u))
        change G.degreeIn Q.left y = G.degreeIn ([x] ++ Q.left.erase x) y at same
        rw [G.degreeIn_append,absent,Nat.zero_add] at same
        have cap := G.degreeIn_le_length (Q.left.erase x) y
        rw [List.length_erase_of_mem hx,a] at cap
        omega
      have all := G.edgeCountIn_eq_cross_sum Q.right Q.left Q.rightStable Q.leftStable
      have smaller := G.edgeCountIn_eq_cross_sum Z Q.left Q'.rightStable Q.leftStable
      have same := ((List.perm_cons_erase hy).map (G.degreeIn Q.left)).sum_nat
      rw [G.edgeCountIn_perm (List.perm_append_comm.trans Q.perm)] at all
      rw [G.edgeCountIn_perm List.perm_append_comm] at smaller
      simp only [List.map_cons,List.sum_cons] at same
      change (Q.right.map (G.degreeIn Q.left)).sum =
        G.degreeIn Q.left y + (Z.map (G.degreeIn Q.left)).sum at same
      change G.edgeCountIn T = (Z.map (G.degreeIn Q.left)).sum at smaller
      have eEq : G.edgeCountIn R = G.degreeIn Q.left y + G.edgeCountIn T := by
        rw [all,same,smaller]
      apply G.no_large_clean_cut (by decide) (by decide) conn avoid indep dense T nT Q' (by omega)
      change Q.left.length * Z.length + 4 ≤ G.edgeCountIn T + min Q.left.length Z.length
      rw [a,ten]
      omega
    rcases dim with ⟨a,c⟩ | ⟨a,c⟩
    · exact exclude P a c
    · exact exclude ⟨P.right,P.left,List.perm_append_comm.trans P.perm,P.rightStable,P.leftStable⟩ c a
  · have cap := G.average_degree_budget R (by omega) 93 (fun u hu => by
      have sm := G.exterior_peeling_budget (by decide) (by decide) conn avoid indep dense point (R.erase u) (nd.erase _)
      rwa [List.length_erase_of_mem hu,sz,show 21-1=20 by decide,
        show exteriorPeelingBound 33 20 = 93 by decide +kernel] at sm)
    rw [sz] at cap
    change G.edgeCountIn R ≤ 102 at cap
    omega

private theorem Graph.no_dense_nineteen_remainder {G : Graph n} (order : n = 33)
    (conn : G.IsTwoConnected) (avoid : ¬G.ContainsC9) (indep : ¬G.HasIndependentSet 13)
    (dense : requiredBlockEdges n ≤ G.edgeCount) (R : List (Fin n)) (nd : R.Nodup)
    (rl : R.length = 19) (edges : 87 ≤ G.edgeCountIn R) : False := by
  have hi : n ≤ 33 := by omega
  let H := G.induced (inList R)
  have denseH : 87 ≤ H.edgeCount := by
    change 87 ≤ (G.induced (inList R)).edgeCount
    rw [G.edgeCount_induced_by_list R nd]
    exact edges
  have noCycle : ¬H.ContainsC9 := fun h => avoid (G.containsC9_of_induced _ (inList_injective R nd) h)
  by_cases bip : H.Bipartite
  · obtain ⟨seed,C,ll,rr,cross,left,right,big⟩ := G.alternatingCore_of_dense_bipartite_nineteen
      avoid R nd rl edges bip
    obtain ⟨D,dl,dr,maximal⟩ := C.exists_maximal_extension
    have largeL := C.left_nodup.length_le_of_subset dl
    have largeR := C.right_nodup.length_le_of_subset dr
    have Dlarge : 19 ≤ D.order := by unfold Graph.AlternatingCore.order at *; omega
    have cap := D.refined_order_restriction_of_extension refined_order_table seed maximal
      (fun _ h => dl (left h)) (fun _ h => dr (right h)) ll rr cross (by omega) hi conn avoid indep dense
    unfold refinedCoreOrderAllowed at cap
    omega
  have long : H.HasLongCycle := by
    apply Classical.byContradiction
    intro short
    have cap := H.edgeCount_le_four_mul_pred_of_no_long_cycle short
    omega
  have threshold : brandtThreshold R.length < H.edgeCount := by
    have eq := congrArg brandtThreshold rl
    change brandtThreshold R.length = 82 at eq
    omega
  exact noCycle (brandtNineThrough19 R.length H (by omega) bip long threshold)

/-- The short-path and core counts exclude the no-ear branch at every
candidate order. At order 33 the bipartite remainder would be a core of
order 19, whereas the maximal-core count permits order at most 17. -/
theorem Graph.no_sixClique_without_ear_of_dense_order {G : Graph n}
    (lo : 25 ≤ n) (hi : n ≤ 33) (conn : G.IsTwoConnected) (avoid : ¬G.ContainsC9)
    (indep : ¬G.HasIndependentSet 13) (noEar : ¬Nonempty G.SixCliqueEar)
    (dense : requiredBlockEdges n ≤ G.edgeCount) : ¬G.ContainsClique 6 := by
  intro six
  obtain ⟨order,K,S,R,inj,clique,d7,nd,rl,ext,edges⟩ := G.six_clique_no_ear_reduction lo hi conn avoid
    (G.no_sevenClique_of_dense_order lo hi conn avoid dense) noEar six dense
  exact G.no_dense_nineteen_remainder order conn avoid indep dense R nd rl edges

#print axioms Graph.no_sixClique_without_ear_of_dense_order


private def Graph.SixCliqueEar.cliqueVertices {G : Graph n} (E : G.SixCliqueEar) : List (Fin n) :=
  (List.finRange 6).map (fun i => E.label i.castSucc.castSucc)

private theorem Graph.SixCliqueEar.cliqueVertices_nodup {G : Graph n} (E : G.SixCliqueEar) :
    E.cliqueVertices.Nodup :=
  (List.nodup_finRange 6).map _ (fun _ _ ne eq => ne (Fin.ext (congrArg (fun t : Fin 8 => t.val) (E.injective eq))))

private theorem Graph.SixCliqueEar.mem_cliqueVertices {G : Graph n} (E : G.SixCliqueEar) (i : Fin 6) :
    E.label i.castSucc.castSucc ∈ E.cliqueVertices := List.mem_map.mpr ⟨i,List.mem_finRange _,rfl⟩

private def earInterior {n : Nat} (e : Fin n × Fin n) : List (Fin n) := [e.1,e.2]

/-- Oriented disjoint ears on one fixed pair of clique vertices. -/
private structure SixCliqueEarFamily {G : Graph n} (E : G.SixCliqueEar) where
  ears : List (Fin n × Fin n)
  distinct : ((ears.flatMap earInterior) ++ E.cliqueVertices).Nodup
  valid : ∀ e ∈ ears, G.Adj e.1 (E.label 4) ∧ G.Adj e.2 (E.label 5) ∧ G.Adj e.1 e.2

private def SixCliqueEarFamily.core {G : Graph n} {E : G.SixCliqueEar} (F : SixCliqueEarFamily E) :=
  (F.ears.flatMap earInterior) ++ E.cliqueVertices

private theorem earInterior_length {n : Nat} (es : List (Fin n × Fin n)) :
    (es.flatMap earInterior).length = 2 * es.length := by
  induction es with
  | nil => rfl
  | cons e t ih => simp [earInterior,ih,Nat.mul_succ]

private theorem SixCliqueEarFamily.core_length {G : Graph n} {E : G.SixCliqueEar} (F : SixCliqueEarFamily E) :
    F.core.length = 6 + 2 * F.ears.length := by
  rw [SixCliqueEarFamily.core,List.length_append,earInterior_length]
  simp [Graph.SixCliqueEar.cliqueVertices,Nat.add_comm]

private theorem SixCliqueEarFamily.ear_mem_core {G : Graph n} {E : G.SixCliqueEar}
    (F : SixCliqueEarFamily E) {e : Fin n × Fin n} (he : e ∈ F.ears) {x : Fin n} (hx : x ∈ earInterior e) :
    x ∈ F.core := List.mem_append_left _ (List.mem_flatMap.mpr ⟨e,he,hx⟩)

private theorem SixCliqueEarFamily.ear_outside_clique {G : Graph n} {E : G.SixCliqueEar}
    (F : SixCliqueEarFamily E) {e : Fin n × Fin n} (he : e ∈ F.ears) {x : Fin n} (hx : x ∈ earInterior e) :
    x ∉ E.cliqueVertices := fun xc => (List.nodup_append.mp F.distinct).2.2 x
      (List.mem_flatMap.mpr ⟨e,he,hx⟩) x xc rfl

private theorem earPairwise_of_distinct_mem {α : Type} {r : α → α → Prop} {L : List α}
    (pw : L.Pairwise r) (symm : ∀ x y, r x y → r y x) {e f : α} (he : e ∈ L) (hf : f ∈ L)
    (ne : e ≠ f) : r e f := by
  obtain ⟨i,hi,ei⟩ := List.getElem_of_mem he
  obtain ⟨j,hj,fj⟩ := List.getElem_of_mem hf
  have neq : i ≠ j := fun h => ne (ei.symm.trans (h ▸ fj))
  by_cases lt : i < j
  · exact ei ▸ fj ▸ (List.pairwise_iff_getElem.mp pw i j hi hj lt)
  · exact symm _ _ (fj ▸ ei ▸ (List.pairwise_iff_getElem.mp pw j i hj hi (by omega)))

private theorem SixCliqueEarFamily.ears_separate {G : Graph n} {E : G.SixCliqueEar}
    (F : SixCliqueEarFamily E) {e f : Fin n × Fin n} (he : e ∈ F.ears) (hf : f ∈ F.ears) (ne : e ≠ f)
    {u v : Fin n} (hu : u ∈ earInterior e) (hv : v ∈ earInterior f) : u ≠ v := by
  obtain ⟨_,hs⟩ := List.pairwise_flatMap.mp (List.nodup_append.mp F.distinct).1
  exact earPairwise_of_distinct_mem hs (fun _ _ h u hu v hv => (h v hv u hu).symm) he hf ne u hu v hv

private theorem SixCliqueEarFamily.ears_nodup {G : Graph n} {E : G.SixCliqueEar} (F : SixCliqueEarFamily E) :
    F.ears.Nodup := by
  obtain ⟨_,hs⟩ := List.pairwise_flatMap.mp (List.nodup_append.mp F.distinct).1
  exact hs.imp (fun {e f} h ef => h e.1 (by simp [earInterior]) f.1 (by simp [earInterior]) (congrArg Prod.fst ef))

private theorem SixCliqueEarFamily.other_ear {G : Graph n} {E : G.SixCliqueEar}
    (F : SixCliqueEarFamily E) (many : 2 ≤ F.ears.length) {e : Fin n × Fin n} (he : e ∈ F.ears) :
    ∃ f ∈ F.ears, e ≠ f := by
  let tail := F.ears.erase e
  have len : tail.length = F.ears.length - 1 := List.length_erase_of_mem he
  have h : 0 < tail.length := by omega
  let f := tail[0]'h
  obtain ⟨ne,mem⟩ := F.ears_nodup.mem_erase_iff.mp (List.getElem_mem (l := tail) h)
  exact ⟨f,mem,ne.symm⟩

private theorem Graph.SixCliqueEar.relabel_ear {G : Graph n} (E : G.SixCliqueEar)
    {u v : Fin n} (uo : u ∉ E.cliqueVertices) (vo : v ∉ E.cliqueVertices)
    (u4 : G.Adj u (E.label 4)) (v5 : G.Adj v (E.label 5)) (edge : G.Adj u v) :
    ∃ P : G.SixCliqueEar, (∀ i : Fin 6, P.label i.castSucc.castSucc = E.label i.castSucc.castSucc) ∧
      P.label 6 = u ∧ P.label 7 = v := by
  let middle (i : Fin 6) := E.label i.castSucc.castSucc
  let first : Fin 7 → Fin n := Fin.lastCases u middle
  let labels : Fin 8 → Fin n := Fin.lastCases v first
  have mInj : Function.Injective middle := fun a b h =>
    Fin.ext (congrArg (fun t : Fin 8 => t.val) (E.injective h))
  have inj : Function.Injective labels := injective_lastCases v
    (injective_lastCases u mInj (fun i h => uo (h ▸ E.mem_cliqueVertices i))) (by
      intro i
      induction i using Fin.lastCases with
      | last => simpa only [first,Fin.lastCases_last] using (fun h : u = v => G.loopless v (h ▸ edge))
      | cast i =>
        simp only [first,Fin.lastCases_castSucc]
        exact fun h => vo (h ▸ E.mem_cliqueVertices i))
  have old (i : Fin 6) : labels i.castSucc.castSucc = E.label i.castSucc.castSucc := by
    simp only [labels,first,middle,Fin.lastCases_castSucc]
  have h4 : labels 4 = E.label 4 := old 4
  have h5 : labels 5 = E.label 5 := old 5
  have h6 : labels 6 = u := by
    rw [show (6 : Fin 8) = (Fin.last 6).castSucc from Fin.ext rfl]
    simp only [labels,first,Fin.lastCases_castSucc,Fin.lastCases_last]
  have h7 : labels 7 = v := Fin.lastCases_last ..
  refine ⟨⟨labels,inj,?_⟩,old,h6,h7⟩
  intro i j req
  have tab : ∀ a b : Fin 8, sixCliqueEarEdge a b = true →
      (a.val < 6 ∧ b.val < 6) ∨
      (a = 4 ∧ b = 6) ∨ (a = 6 ∧ b = 4) ∨ (a = 5 ∧ b = 7) ∨ (a = 7 ∧ b = 5) ∨
      (a = 6 ∧ b = 7) ∨ (a = 7 ∧ b = 6) := by decide +kernel
  rcases tab i j req with ⟨il,jl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ |
      ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · have iEq : (⟨i.val,il⟩ : Fin 6).castSucc.castSucc = i := Fin.ext rfl
    have jEq : (⟨j.val,jl⟩ : Fin 6).castSucc.castSucc = j := Fin.ext rfl
    rw [← iEq,← jEq,old,old,iEq,jEq]
    exact E.edges _ _ req
  · simpa only [h4,h6] using G.symmetric u4
  · simpa only [h4,h6] using u4
  · simpa only [h5,h7] using G.symmetric v5
  · simpa only [h5,h7] using v5
  · simpa only [h6,h7] using edge
  · simpa only [h6,h7] using G.symmetric edge

private theorem SixCliqueEarFamily.two_ear_subcore {G : Graph n} {E : G.SixCliqueEar}
    (F : SixCliqueEarFamily E) {e f : Fin n × Fin n} (he : e ∈ F.ears) (hf : f ∈ F.ears) (ne : e ≠ f) :
    ∃ P : G.SixCliqueTwoEars, (∀ i : Fin 6, P.labels ⟨i.val,by have := i.isLt; omega⟩ = E.label i.castSucc.castSucc) ∧
      P.labels 6 = e.1 ∧ P.labels 7 = e.2 ∧ P.labels 8 = f.1 ∧ P.labels 9 = f.2 ∧
      ((List.finRange 10).map P.labels) ⊆ F.core ∧
      (∀ x ∈ E.cliqueVertices ++ earInterior e ++ earInterior f, ∃ i, P.labels i = x) := by
  have mem1 (z : Fin n × Fin n) : z.1 ∈ earInterior z := by simp [earInterior]
  have mem2 (z : Fin n × Fin n) : z.2 ∈ earInterior z := by simp [earInterior]
  obtain ⟨au,av,ae⟩ := F.valid e he
  obtain ⟨bu,bv,be⟩ := F.valid f hf
  obtain ⟨Q,inside,qu,qv⟩ := E.relabel_ear (F.ear_outside_clique he (mem1 e)) (F.ear_outside_clique he (mem2 e)) au av ae
  have fresh {z : Fin n} (hz : z ∈ earInterior f) (i : Fin 8) : Q.label i ≠ z := by
    by_cases lt : i.val < 6
    · let j : Fin 6 := ⟨i.val,lt⟩
      have eq : j.castSucc.castSucc = i := Fin.ext rfl
      rw [← eq,inside]
      exact fun eq => F.ear_outside_clique hf hz (eq ▸ E.mem_cliqueVertices j)
    · have range := i.isLt
      have h : i = 6 ∨ i = 7 := by
        rcases (show i.val = 6 ∨ i.val = 7 by omega) with h | h
        · exact Or.inl (Fin.ext h)
        · exact Or.inr (Fin.ext h)
      rcases h with rfl | rfl
      · rw [qu]; exact F.ears_separate he hf ne (mem1 e) hz
      · rw [qv]; exact F.ears_separate he hf ne (mem2 e) hz
  have l4 : Q.label 4 = E.label 4 := inside 4
  have l5 : Q.label 5 = E.label 5 := inside 5
  obtain ⟨P,old,pu,pv⟩ := Q.has_second_ear_on_labels (fresh (mem1 f)) (fresh (mem2 f))
    (l4.symm ▸ bu) (l5.symm ▸ bv) be
  have pl (i : Fin 6) : P.labels ⟨i.val,by have := i.isLt; omega⟩ = E.label i.castSucc.castSucc :=
    (old i.castSucc.castSucc).trans (inside i)
  have p6 : P.labels 6 = e.1 := (old 6).trans qu
  have p7 : P.labels 7 = e.2 := (old 7).trans qv
  refine ⟨P,pl,p6,p7,pu,pv,?_,?_⟩
  · intro x hx
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp hx
    by_cases lt : i.val < 6
    · let j : Fin 6 := ⟨i.val,lt⟩
      have eq : (⟨j.val,by have := j.isLt; omega⟩ : Fin 10) = i := Fin.ext rfl
      rw [← eq,pl]
      exact List.mem_append_right _ (E.mem_cliqueVertices j)
    · have range := i.isLt
      rcases (show i.val = 6 ∨ i.val = 7 ∨ i.val = 8 ∨ i.val = 9 by omega) with eq | eq | eq | eq
      · rw [show i = 6 from Fin.ext eq,p6]; exact F.ear_mem_core he (mem1 e)
      · rw [show i = 7 from Fin.ext eq,p7]; exact F.ear_mem_core he (mem2 e)
      · rw [show i = 8 from Fin.ext eq,pu]; exact F.ear_mem_core hf (mem1 f)
      · rw [show i = 9 from Fin.ext eq,pv]; exact F.ear_mem_core hf (mem2 f)
  · intro x hx
    rcases List.mem_append.mp hx with inside | last
    · rcases List.mem_append.mp inside with hc | hi
      · obtain ⟨i,_,eq⟩ := List.mem_map.mp hc
        exact ⟨⟨i.val,by have := i.isLt; omega⟩,(pl i).trans eq⟩
      · rcases (show x = e.1 ∨ x = e.2 by simpa [earInterior] using hi) with rfl | rfl
        · exact ⟨6,p6⟩
        · exact ⟨7,p7⟩
    · rcases (show x = f.1 ∨ x = f.2 by simpa [earInterior] using last) with rfl | rfl
      · exact ⟨8,pu⟩
      · exact ⟨9,pv⟩

private theorem SixCliqueEarFamily.subcore_covering_pair {G : Graph n} {E : G.SixCliqueEar}
    (F : SixCliqueEarFamily E) (many : 2 ≤ F.ears.length) {x y : Fin n} (hx : x ∈ F.core) (hy : y ∈ F.core) :
    ∃ P : G.SixCliqueTwoEars, ∃ i j : Fin 10, P.labels i = x ∧ P.labels j = y ∧
      P.labels 4 = E.label 4 ∧ P.labels 5 = E.label 5 ∧ ((List.finRange 10).map P.labels) ⊆ F.core := by
  have hit (z : Fin n) (hz : z ∈ F.core) : ∃ e ∈ F.ears, z ∈ E.cliqueVertices ∨ z ∈ earInterior e := by
    rcases List.mem_append.mp hz with here | there
    · obtain ⟨e,he,ez⟩ := List.mem_flatMap.mp here
      exact ⟨e,he,Or.inr ez⟩
    · exact ⟨F.ears[0]'(by omega),List.getElem_mem _,Or.inl there⟩
  obtain ⟨e,he,ex⟩ := hit x hx
  obtain ⟨f,hf,fy⟩ := hit y hy
  have choose (f) (hf : f ∈ F.ears) (ne : e ≠ f)
      (ys : y ∈ E.cliqueVertices ∨ y ∈ earInterior e ∨ y ∈ earInterior f) :
      ∃ P : G.SixCliqueTwoEars, ∃ i j : Fin 10, P.labels i = x ∧ P.labels j = y ∧
        P.labels 4 = E.label 4 ∧ P.labels 5 = E.label 5 ∧ ((List.finRange 10).map P.labels) ⊆ F.core := by
    obtain ⟨P,pl,_,_,_,_,sub,seen⟩ := F.two_ear_subcore he hf ne
    obtain ⟨i,hi⟩ := seen x (List.mem_append_left _ (List.mem_append.mpr ex))
    obtain ⟨j,hj⟩ := seen y (by
      rcases ys with h | h | h
      · exact List.mem_append_left _ (List.mem_append_left _ h)
      · exact List.mem_append_left _ (List.mem_append_right _ h)
      · exact List.mem_append_right _ h)
    exact ⟨P,i,j,hi,hj,pl 4,pl 5,sub⟩
  by_cases eq : e = f
  · subst f
    obtain ⟨f,hf,ne⟩ := F.other_ear many he
    exact choose f hf ne (fy.elim Or.inl (fun h => Or.inr (Or.inl h)))
  · exact choose f hf eq (fy.elim Or.inl (fun h => Or.inr (Or.inr h)))

private theorem SixCliqueEarFamily.paths {G : Graph n} {E : G.SixCliqueEar}
    (F : SixCliqueEarFamily E) (many : 2 ≤ F.ears.length) {x y : Fin n}
    (hx : x ∈ F.core) (hy : y ∈ F.core) (ne : x ≠ y) :
    G.PathIn 4 x y F.core ∧ G.PathIn 5 x y F.core ∧
      (¬(x = E.label 4 ∧ y = E.label 5) → ¬(x = E.label 5 ∧ y = E.label 4) → G.PathIn 6 x y F.core) := by
  obtain ⟨P,i,j,ix,jy,p4,p5,sub⟩ := F.subcore_covering_pair many hx hy
  have diff : i ≠ j := fun h => ne (ix.symm.trans (h ▸ jy))
  obtain ⟨q4,q5,q6⟩ := P.short_paths diff
  exact ⟨ix ▸ jy ▸ q4.mono sub,ix ▸ jy ▸ q5.mono sub,fun bad bad' =>
    ix ▸ jy ▸ (q6 ⟨fun ⟨il,jr⟩ => bad ⟨ix.symm.trans (il ▸ p4),jy.symm.trans (jr ▸ p5)⟩,
      fun ⟨il,jr⟩ => bad' ⟨ix.symm.trans (il ▸ p5),jy.symm.trans (jr ▸ p4)⟩⟩).mono sub⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem twoEar_seven_outside_ends : ∀ i j : Fin 10, i ≠ j → i ≠ 4 → i ≠ 5 → j ≠ 4 → j ≠ 5 →
    twoEarPathChecked minimalTwoEarProfiles i j 7 = true := by decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem twoEar_seven_to_an_end : ∀ i : Fin 10, i ≠ 4 → i ≠ 5 →
    twoEarPathChecked minimalTwoEarProfiles i 4 7 = true ∨
    twoEarPathChecked minimalTwoEarProfiles i 5 7 = true := by decide +kernel

private theorem SixCliqueEarFamily.degree_le_two {G : Graph n} {E : G.SixCliqueEar}
    (F : SixCliqueEarFamily E) (many : 2 ≤ F.ears.length) (avoid : ¬G.ContainsC9) {w : Fin n} (wo : w ∉ F.core) :
    G.degreeIn F.core w ≤ 2 := by
  classical
  let N := F.core.filter (fun z => decide (G.Adj w z))
  have nn : N.Nodup := F.distinct.filter _
  have facts {z : Fin n} (hz : z ∈ N) : z ∈ F.core ∧ G.Adj w z :=
    ⟨(List.mem_filter.mp hz).1,of_decide_eq_true (List.mem_filter.mp hz).2⟩
  have close (P : G.SixCliqueTwoEars) (sub : ((List.finRange 10).map P.labels) ⊆ F.core)
      (i j : Fin 10) (valid : twoEarPathChecked minimalTwoEarProfiles i j 7 = true)
      (wi : G.Adj w (P.labels i)) (wj : G.Adj w (P.labels j)) : False := by
    obtain ⟨Q,mem⟩ := P.path valid
    exact avoid (G.containsC9_of_seven_path Q w (fun t eq => wo (eq ▸ sub (mem t))) wi (G.symmetric wj))
  apply Classical.byContradiction
  intro big
  have len : 3 ≤ N.length := by
    simpa only [N,Graph.degreeIn,List.countP_eq_length_filter] using (show 3 ≤ G.degreeIn F.core w by omega)
  obtain ⟨x,hx,x4,x5⟩ : ∃ x ∈ N, x ≠ E.label 4 ∧ x ≠ E.label 5 := by
    apply Classical.byContradiction
    intro all
    have short : N ⊆ [E.label 4,E.label 5] := by
      intro z hz
      by_cases h4 : z = E.label 4
      · simp [h4]
      · by_cases h5 : z = E.label 5
        · simp [h5]
        · exact (all ⟨z,hz,h4,h5⟩).elim
    have cap := nn.length_le_of_subset short
    simp at cap
    omega
  have only (z : Fin n) (hz : z ∈ N) : z = x ∨ z = E.label 4 ∨ z = E.label 5 := by
    by_cases eq : z = x
    · exact Or.inl eq
    by_cases h4 : z = E.label 4
    · exact Or.inr (Or.inl h4)
    by_cases h5 : z = E.label 5
    · exact Or.inr (Or.inr h5)
    obtain ⟨P,i,j,ix,jz,p4,p5,sub⟩ := F.subcore_covering_pair many (facts hx).1 (facts hz).1
    have ne : i ≠ j := fun h => eq (jz.symm.trans (h ▸ ix))
    exact (close P sub i j (twoEar_seven_outside_ends i j ne
      (fun h => x4 (ix.symm.trans (h ▸ p4))) (fun h => x5 (ix.symm.trans (h ▸ p5)))
      (fun h => h4 (jz.symm.trans (h ▸ p4))) (fun h => h5 (jz.symm.trans (h ▸ p5))))
      (ix.symm ▸ (facts hx).2) (jz.symm ▸ (facts hz).2)).elim
  have h4 : E.label 4 ∈ N := by
    apply Classical.byContradiction
    intro no
    have bound := nn.length_le_of_subset (show N ⊆ [x,E.label 5] from fun z hz => by
      rcases only z hz with h | h | h
      · simp [h]
      · exact (no (h ▸ hz)).elim
      · simp [h])
    simp at bound
    omega
  have h5 : E.label 5 ∈ N := by
    apply Classical.byContradiction
    intro no
    have bound := nn.length_le_of_subset (show N ⊆ [x,E.label 4] from fun z hz => by
      rcases only z hz with h | h | h
      · simp [h]
      · simp [h]
      · exact (no (h ▸ hz)).elim)
    simp at bound
    omega
  obtain ⟨P,i,_,ix,_,p4,p5,sub⟩ := F.subcore_covering_pair many (facts hx).1 (facts h4).1
  have wi : G.Adj w (P.labels i) := ix.symm ▸ (facts hx).2
  rcases twoEar_seven_to_an_end i (fun h => x4 (ix.symm.trans (h ▸ p4)))
    (fun h => x5 (ix.symm.trans (h ▸ p5))) with q | q
  · exact close P sub i 4 q wi (p4.symm ▸ (facts h4).2)
  · exact close P sub i 5 q wi (p5.symm ▸ (facts h5).2)

private theorem SixCliqueEarFamily.edge_budget {G : Graph n} {E : G.SixCliqueEar}
    (F : SixCliqueEarFamily E) (many : 2 ≤ F.ears.length) (avoid : ¬G.ContainsC9) :
    G.edgeCountIn F.core ≤ 15 + 5 * F.ears.length := by
  apply G.sixClique_ear_family_edge_budget avoid E.cliqueVertices (by simp [Graph.SixCliqueEar.cliqueVertices]) E.cliqueVertices_nodup
  · obtain ⟨_,hs⟩ := List.pairwise_flatMap.mp (List.nodup_append.mp F.distinct).1
    have withMem : ∀ (L : List (Fin n × Fin n)), L ⊆ F.ears →
      L.Pairwise (fun e f => ∀ u ∈ earInterior e, ∀ v ∈ earInterior f, u ≠ v) →
      L.Pairwise (fun e f => ∀ u ∈ earInterior e, ∀ v ∈ earInterior f, ¬ G.Adj u v) := by
      intro L
      induction L with
      | nil => simp
      | cons e t ih =>
        intro sub rel
        obtain ⟨sep,tail⟩ := List.pairwise_cons.mp rel
        refine List.pairwise_cons.mpr ⟨?_,ih (fun _ h => sub (List.mem_cons_of_mem _ h)) tail⟩
        intro f hf u hu v hv edge
        have distinct : e ≠ f := fun eq => (sep f hf e.1 (by simp [earInterior]) e.1 (by simp [← eq,earInterior])) rfl
        obtain ⟨P,_,p6,p7,p8,p9,_,_⟩ := F.two_ear_subcore (sub (List.mem_cons_self ..))
          (sub (List.mem_cons_of_mem _ hf)) distinct
        rcases (show u = e.1 ∨ u = e.2 by simpa [earInterior] using hu) with rfl | rfl <;>
          rcases (show v = f.1 ∨ v = f.2 by simpa [earInterior] using hv) with rfl | rfl
        · exact P.no_edge_between_interiors avoid 0 0 (p6.symm ▸ p8.symm ▸ edge)
        · exact P.no_edge_between_interiors avoid 0 1 (p6.symm ▸ p9.symm ▸ edge)
        · exact P.no_edge_between_interiors avoid 1 0 (p7.symm ▸ p8.symm ▸ edge)
        · exact P.no_edge_between_interiors avoid 1 1 (p7.symm ▸ p9.symm ▸ edge)
    exact withMem F.ears (fun _ h => h) hs
  · intro e he
    obtain ⟨f,hf,ne⟩ := F.other_ear many he
    obtain ⟨P,pl,p6,p7,_,_,_,_⟩ := F.two_ear_subcore he hf ne
    have cap (w : Fin n) (row : ∀ i : Fin 4, ¬G.Adj w (E.label ⟨i.val,by have := i.isLt; omega⟩)) :
        G.degreeIn E.cliqueVertices w ≤ 2 := by
      classical
      let N := E.cliqueVertices.filter (fun z => decide (G.Adj w z))
      have nd : N.Nodup := E.cliqueVertices_nodup.filter _
      have sub : N ⊆ [E.label 4,E.label 5] := by
        intro z hz
        obtain ⟨mem,edge⟩ := List.mem_filter.mp hz
        obtain ⟨i,_,rfl⟩ := List.mem_map.mp mem
        by_cases sm : i.val < 4
        · let idx : Fin 4 := ⟨i.val,sm⟩
          exact (row idx (of_decide_eq_true edge)).elim
        · have hi := i.isLt
          rcases (show i.val = 4 ∨ i.val = 5 by omega) with eq | eq
          · rw [show i = 4 from Fin.ext eq]; simp
          · rw [show i = 5 from Fin.ext eq]; simp
      have size := nd.length_le_of_subset sub
      simpa [N,Graph.degreeIn,List.countP_eq_length_filter] using size
    constructor
    · apply cap
      intro i edge
      let idx : Fin 6 := ⟨i.val,by have := i.isLt; omega⟩
      exact P.no_contact_outside_ends avoid 0 i (p6.symm ▸ (pl idx).symm ▸ edge)
    · apply cap
      intro i edge
      let idx : Fin 6 := ⟨i.val,by have := i.isLt; omega⟩
      exact P.no_contact_outside_ends avoid 1 i (p7.symm ▸ (pl idx).symm ▸ edge)

private def SixCliqueEarFamily.add {G : Graph n} {E : G.SixCliqueEar}
    (F : SixCliqueEarFamily E) {u v : Fin n} (uo : u ∉ F.core) (vo : v ∉ F.core)
    (u4 : G.Adj u (E.label 4)) (v5 : G.Adj v (E.label 5)) (edge : G.Adj u v) : SixCliqueEarFamily E := by
  have uv : u ≠ v := fun h => G.loopless v (h ▸ edge)
  refine ⟨(u,v) :: F.ears,?_,?_⟩
  · change (u :: v :: F.core).Nodup
    exact List.nodup_cons.mpr ⟨by simp [uv,uo],List.nodup_cons.mpr ⟨vo,F.distinct⟩⟩
  · intro e he
    rcases List.mem_cons.mp he with rfl | he
    · exact ⟨u4,v5,edge⟩
    · exact F.valid e he

private def Graph.SixCliqueEar.initial_family {G : Graph n} (E : G.SixCliqueEar) : SixCliqueEarFamily E := by
  refine ⟨[(E.label 6,E.label 7)],?_,?_⟩
  · change (E.label 6 :: E.label 7 :: E.cliqueVertices).Nodup
    have diff : E.label 6 ≠ E.label 7 := fun eq => (by decide : (6 : Fin 8) ≠ 7) (E.injective eq)
    have no6 : E.label 6 ∉ E.cliqueVertices := by
      intro h
      obtain ⟨i,_,eq⟩ := List.mem_map.mp h
      have e := congrArg (fun t : Fin 8 => t.val) (E.injective eq)
      change i.val = 6 at e
      omega
    have no7 : E.label 7 ∉ E.cliqueVertices := by
      intro h
      obtain ⟨i,_,eq⟩ := List.mem_map.mp h
      have e := congrArg (fun t : Fin 8 => t.val) (E.injective eq)
      change i.val = 7 at e
      omega
    simp [diff,no6,no7,E.cliqueVertices_nodup]
  · intro e he
    obtain rfl := List.mem_singleton.mp he
    exact ⟨E.edges 6 4 (by decide),E.edges 7 5 (by decide),E.edges 6 7 (by decide)⟩

private theorem Graph.SixCliqueEar.initial_family_subset {G : Graph n} (E : G.SixCliqueEar) :
    E.initial_family.core ⊆ (List.finRange 8).map E.label := by
  intro w mem
  change w ∈ E.label 6 :: E.label 7 :: E.cliqueVertices at mem
  rcases List.mem_cons.mp mem with rfl | mem
  · exact List.mem_map.mpr ⟨6,List.mem_finRange _,rfl⟩
  rcases List.mem_cons.mp mem with rfl | mem
  · exact List.mem_map.mpr ⟨7,List.mem_finRange _,rfl⟩
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp mem
  exact List.mem_map.mpr ⟨i.castSucc.castSucc,List.mem_finRange _,rfl⟩

private theorem SixCliqueEarFamily.exists_maximal {G : Graph n} {E : G.SixCliqueEar}
    (F : SixCliqueEarFamily E) : ∃ M : SixCliqueEarFamily E,
      F.ears.length ≤ M.ears.length ∧ ∀ N : SixCliqueEarFamily E, N.ears.length ≤ M.ears.length := by
  let p (t : Nat) := ∃ M : SixCliqueEarFamily E, M.ears.length = t
  have bound (t) (hp : p t) : t ≤ n := by
    obtain ⟨M,rfl⟩ := hp
    have le := M.distinct.length_le_of_subset (show M.core ⊆ List.finRange n from fun x _ => List.mem_finRange x)
    change M.core.length ≤ (List.finRange n).length at le
    rw [M.core_length,List.length_finRange] at le
    omega
  obtain ⟨_,⟨M,rfl⟩,maximal⟩ := exists_maximal_nat_of_bound p n ⟨F.ears.length,F,rfl⟩ bound
  exact ⟨M,maximal _ ⟨F,rfl⟩,fun N => maximal _ ⟨N,rfl⟩⟩

private theorem SixCliqueEarFamily.shortest_length {G : Graph n} {E : G.SixCliqueEar}
    (F : SixCliqueEarFamily E) (many : 2 ≤ F.ears.length) (avoid : ¬G.ContainsC9)
    (maximal : ∀ N : SixCliqueEarFamily E, N.ears.length ≤ F.ears.length)
    (S : G.ShortestAttachmentPath F.core) : 4 ≤ S.length := by
  have pos := S.positive
  have paths := F.paths many S.right_mem S.left_mem S.labels_distinct.symm
  apply Classical.byContradiction
  intro short
  have close {d : Nat} (q : G.PathIn d S.right S.left F.core) (p : 0 < d) (total : S.length + 2 + d = 9) : False :=
    avoid (G.cycle_of_exterior_and_interior_paths F.distinct S.left_mem S.right_mem S.labels_distinct S.path S.exterior
      (G.symmetric S.left_edge) S.right_edge q p total)
  by_cases one : S.length = 1
  · have a : (S.right = E.label 4 ∧ S.left = E.label 5) ∨ (S.right = E.label 5 ∧ S.left = E.label 4) := by
      apply Classical.byContradiction
      intro no
      exact close (paths.2.2 (fun h => no (Or.inl h)) (fun h => no (Or.inr h))) (by decide) (by omega)
    have edge := S.path.consecutive ⟨0,pos⟩
    have first : (⟨0,pos⟩ : Fin S.length).castSucc = ⟨0,Nat.succ_pos _⟩ := Fin.ext rfl
    have last : (⟨0,pos⟩ : Fin S.length).succ = Fin.last S.length := Fin.ext (by change 1 = S.length; omega)
    rw [first,last,S.path.first,S.path.last] at edge
    have o₁ : S.start ∉ F.core := S.path.first ▸ S.exterior ⟨0,Nat.succ_pos _⟩
    have o₂ : S.finish ∉ F.core := S.path.last ▸ S.exterior (Fin.last _)
    rcases a with ⟨a,b⟩ | ⟨a,b⟩
    · have bad := maximal (F.add o₂ o₁ (a ▸ S.right_edge) (b ▸ S.left_edge) (G.symmetric edge))
      change F.ears.length+1 ≤ F.ears.length at bad
      omega
    · have bad := maximal (F.add o₁ o₂ (b ▸ S.left_edge) (a ▸ S.right_edge) edge)
      change F.ears.length+1 ≤ F.ears.length at bad
      omega
  · by_cases two : S.length = 2
    · exact close paths.2.1 (by decide) (by omega)
    · exact close paths.1 (by decide) (by omega)

#print axioms SixCliqueEarFamily.shortest_length

private theorem Graph.ear_core_budget_of_no_exterior_edge {G : Graph n} (core : List (Fin n)) (nd : core.Nodup)
    (degree : ∀ w ∉ core, G.degreeIn core w ≤ 2)
    (none : ¬ ∃ u v : Fin n, u ∉ core ∧ v ∉ core ∧ G.Adj u v) :
    G.edgeCount ≤ G.edgeCountIn core + 2 * (n - core.length) := by
  obtain ⟨R,rnd,out,_,perm,len⟩ := exterior_list core nd
  have zero : G.edgeCountIn R = 0 := G.edgeCountIn_zero_of_stable
    (fun u hu v hv uv => none ⟨u,v,out u hu,out v hv,uv⟩)
  have count := sum_map_bound R (G.degreeIn core) 2 (fun w hw => degree w (out w hw))
  have e := G.edgeCountIn_perm perm
  rw [G.edgeCountIn_finRange,G.edgeCountIn_append,zero,Nat.zero_add] at e
  omega

private theorem Graph.ShortestAttachmentPath.ear_cut_bound {G : Graph n} {core : List (Fin n)}
    (S : G.ShortestAttachmentPath core) (nd : core.Nodup) (long : 4 ≤ S.length)
    (degree : ∀ w ∉ core, G.degreeIn core w ≤ 2) :
    ∃ R : List (Fin n), R.Nodup ∧ R.length + S.length + 1 + core.length = n ∧
      G.edgeCount ≤ G.edgeCountIn core + S.length + 4 + 3 * R.length + G.edgeCountIn R := by
  obtain ⟨R,rnd,len,outer,budget⟩ := S.whole_edge_budget_with_endpoints nd long
  have uout : S.start ∉ core := S.path.first ▸ S.exterior ⟨0,Nat.succ_pos _⟩
  have vout : S.finish ∉ core := S.path.last ▸ S.exterior (Fin.last _)
  have l := degree S.start uout
  have r := degree S.finish vout
  have cut := sum_map_bound R (fun w => max 3 (G.degreeIn core w)) 3 (fun w hw =>
    Nat.max_le.mpr ⟨by decide,Nat.le_trans (degree w (outer _ hw).1) (by decide)⟩)
  exact ⟨R,rnd,len,by omega⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem multi_ear_table : ∀ (b : Fin 34) (t : Fin 14) (d : Fin 28),
    25 ≤ b.val → 2 ≤ t.val → 4 ≤ d.val → 6 + 2*t.val + d.val + 1 ≤ b.val →
    let r := b.val - (6 + 2*t.val + d.val + 1)
    15 + 5*t.val + d.val + 4 + 3*r + cycleFreeEdgeBound r < requiredBlockEdges b.val := by
  decide +kernel

private theorem SixCliqueEarFamily.no_dense_of_many {G : Graph n} {E : G.SixCliqueEar}
    (F : SixCliqueEarFamily E) (many : 2 ≤ F.ears.length) (lo : 25 ≤ n) (hi : n ≤ 33)
    (conn : G.IsTwoConnected) (avoid : ¬G.ContainsC9) (dense : requiredBlockEdges n ≤ G.edgeCount) : False := by
  obtain ⟨M,le,maximal⟩ := F.exists_maximal
  have manyM : 2 ≤ M.ears.length := by omega
  have dc (w : Fin n) (h : w ∉ M.core) : G.degreeIn M.core w ≤ 2 := M.degree_le_two manyM avoid h
  have eCore := M.edge_budget manyM avoid
  have sz := M.core_length
  have size := M.distinct.length_le_of_subset (show M.core ⊆ List.finRange n from fun w _ => List.mem_finRange w)
  change M.core.length ≤ (List.finRange n).length at size
  rw [List.length_finRange] at size
  let t : Fin 14 := ⟨M.ears.length,by omega⟩
  by_cases edges : ∃ u v : Fin n, u ∉ M.core ∧ v ∉ M.core ∧ G.Adj u v
  · obtain ⟨u,v,uo,vo,uv⟩ := edges
    have sub : E.cliqueVertices ⊆ M.core := fun _ h => List.mem_append_right _ h
    obtain ⟨S⟩ := G.exists_shortest_attachment_path M.core conn
      (sub (E.mem_cliqueVertices 0)) (sub (E.mem_cliqueVertices 1))
      (fun eq => (by decide : (0 : Fin 8) ≠ 1) (E.injective eq)) uo vo uv
    have long := M.shortest_length manyM avoid maximal S
    obtain ⟨R,nd,len,budget⟩ := S.ear_cut_bound M.distinct long dc
    have eR := G.small_induced_edge_count avoid R nd (by omega)
    have limit := multi_ear_table ⟨n,by omega⟩ t ⟨S.length,by omega⟩ lo manyM long
      (by change 6 + 2*M.ears.length + S.length + 1 ≤ n; omega)
    change 15 + 5*M.ears.length + S.length + 4 + 3*(n-(6+2*M.ears.length+S.length+1)) +
      cycleFreeEdgeBound (n-(6+2*M.ears.length+S.length+1)) < requiredBlockEdges n at limit
    rw [show n-(6+2*M.ears.length+S.length+1) = R.length by omega] at limit
    omega
  · have bound := G.ear_core_budget_of_no_exterior_edge M.core M.distinct dc edges
    have table : ∀ (b : Fin 34) (t : Fin 14), 25 ≤ b.val → 6+2*t.val ≤ b.val →
        15 + 5*t.val + 2*(b.val-(6+2*t.val)) < requiredBlockEdges b.val := by decide +kernel
    have strict := table ⟨n,by omega⟩ t lo (by change 6+2*M.ears.length ≤ n; omega)
    change 15 + 5*M.ears.length + 2*(n-(6+2*M.ears.length)) < requiredBlockEdges n at strict
    rw [← sz] at strict
    omega

private theorem Graph.SixCliqueEar.clique_edges {G : Graph n} (E : G.SixCliqueEar)
    (i j : Fin 6) (ne : i ≠ j) : G.Adj (E.label i.castSucc.castSucc) (E.label j.castSucc.castSucc) := by
  apply E.edges
  have ff : (i.castSucc.castSucc : Fin 8) ≠ j.castSucc.castSucc := fun h => ne (Fin.ext (congrArg (fun t : Fin 8 => t.val) h))
  simp [sixCliqueEarEdge,i.isLt,j.isLt,ff]

private theorem Graph.SixCliqueEar.nucleus_perm {G : Graph n} (E : G.SixCliqueEar) :
    E.initial_family.core.Perm ((List.finRange 8).map E.label) := by
  refine (List.perm_ext_iff_of_nodup E.initial_family.distinct
    ((List.nodup_finRange 8).map _ (fun _ _ ne h => ne (E.injective h)))).mpr ?_
  intro x
  refine ⟨fun h => E.initial_family_subset h,?_⟩
  intro hx
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp hx
  change E.label i ∈ E.label 6 :: E.label 7 :: E.cliqueVertices
  by_cases low : i.val < 6
  · let j : Fin 6 := ⟨i.val,low⟩
    have eq : j.castSucc.castSucc = i := Fin.ext rfl
    rw [← eq]
    exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (E.mem_cliqueVertices j))
  · have hi := i.isLt
    rcases (show i.val = 6 ∨ i.val = 7 by omega) with eq | eq
    · rw [show i = 6 from Fin.ext eq]; simp
    · rw [show i = 7 from Fin.ext eq]; simp

private theorem Graph.SixCliqueEar.nucleus_contacts {G : Graph n} (E : G.SixCliqueEar)
    (avoid : ¬G.ContainsC9) (noSeven : ¬G.ContainsClique 7) :
    let core := (List.finRange 8).map E.label
    let a := G.degreeIn E.cliqueVertices (E.label 6)
    let b := G.degreeIn E.cliqueVertices (E.label 7)
    a ≤ 5 ∧ b ≤ 5 ∧ G.edgeCountIn core ≤ 16 + a + b := by
  let K (i : Fin 6) := E.label i.castSucc.castSucc
  have ki : Function.Injective K := fun i j eq => Fin.ext (congrArg (fun x : Fin 8 => x.val) (E.injective eq))
  have out (i : Fin 8) (hi : 6 ≤ i.val) : E.label i ∉ E.cliqueVertices := by
    intro mem
    obtain ⟨j,_,e⟩ := List.mem_map.mp mem
    have eq := congrArg (fun x : Fin 8 => x.val) (E.injective e)
    change j.val = i.val at eq
    have := j.isLt
    omega
  have a := G.six_clique_attachment_cap K ki E.clique_edges noSeven (out 6 (by decide))
  have b := G.six_clique_attachment_cap K ki E.clique_edges noSeven (out 7 (by decide))
  refine ⟨a,b,?_⟩
  have count := G.edgeCountIn_perm E.nucleus_perm
  change G.edgeCountIn ([E.label 6,E.label 7] ++ E.cliqueVertices) = G.edgeCountIn ((List.finRange 8).map E.label) at count
  rw [G.edgeCountIn_append] at count
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Nat.add_zero] at count
  have pair : G.edgeCountIn [E.label 6,E.label 7] ≤ 1 := by
    have d := G.degreeIn_le_length [E.label 7] (E.label 6)
    have zero : G.degreeIn [] (E.label 7) = 0 := rfl
    simp only [Graph.edgeCountIn,zero,Nat.add_zero]
    exact d
  have Kedges := G.small_induced_edge_count avoid E.cliqueVertices E.cliqueVertices_nodup (by simp [Graph.SixCliqueEar.cliqueVertices])
  have lk : E.cliqueVertices.length = 6 := by simp [Graph.SixCliqueEar.cliqueVertices]
  rw [lk] at Kedges
  change G.edgeCountIn E.cliqueVertices ≤ 15 at Kedges
  omega

private theorem Graph.two_path_within {G : Graph n} {core : List (Fin n)} {x z y : Fin n}
    (hx : x ∈ core) (hz : z ∈ core) (hy : y ∈ core) (xy : x ≠ y) (zy : z ≠ y)
    (xz : G.Adj x z) (edge : G.Adj z y) : G.PathIn 2 x y core := by
  let Q := Graph.SimplePath.one xz
  have fresh (i : Fin 2) : Q.vertex i ≠ y := by
    change (if i.val=0 then x else z) ≠ y
    split <;> assumption
  have inside (i : Fin 3) : (Q.snoc y fresh edge).vertex i ∈ core := by
    induction i using Fin.lastCases with
    | last => simpa only [Graph.SimplePath.snoc,Fin.lastCases_last] using hy
    | cast i =>
      simp only [Graph.SimplePath.snoc,Fin.lastCases_castSucc]
      change (if i.val=0 then x else z) ∈ core
      split <;> assumption
  exact ⟨Q.snoc y fresh edge,inside⟩

private theorem Graph.SixCliqueEar.two_paths_of_large_nucleus {G : Graph n} (E : G.SixCliqueEar)
    (avoid : ¬G.ContainsC9) (noSeven : ¬G.ContainsClique 7)
    (large : 22 < G.edgeCountIn ((List.finRange 8).map E.label)) {i j : Fin 8} (ne : i ≠ j) :
    G.PathIn 2 (E.label i) (E.label j) ((List.finRange 8).map E.label) := by
  classical
  let core := (List.finRange 8).map E.label
  let a := E.label 6
  let b := E.label 7
  obtain ⟨da,db,total⟩ := E.nucleus_contacts avoid noSeven
  change G.degreeIn E.cliqueVertices a ≤ 5 at da
  change G.degreeIn E.cliqueVertices b ≤ 5 at db
  change G.edgeCountIn core ≤ 16 + G.degreeIn E.cliqueVertices a + G.degreeIn E.cliqueVertices b at total
  change 22 < G.edgeCountIn core at large
  have a2 : 2 ≤ G.degreeIn E.cliqueVertices a := by omega
  have b2 : 2 ≤ G.degreeIn E.cliqueVertices b := by omega
  let N (v : Fin n) := E.cliqueVertices.filter (fun z => decide (G.Adj v z))
  have props (v : Fin n) (z : Fin n) : z ∈ N v ↔ z ∈ E.cliqueVertices ∧ G.Adj v z := by simp [N]
  have nd (v : Fin n) : (N v).Nodup := E.cliqueVertices_nodup.filter _
  have nLen (v : Fin n) : (N v).length = G.degreeIn E.cliqueVertices v := by simp [N,Graph.degreeIn,List.countP_eq_length_filter]
  have common : ∃ x ∈ E.cliqueVertices, G.Adj a x ∧ G.Adj b x := by
    apply Classical.byContradiction
    intro none
    have both : (N a ++ N b).Nodup := List.nodup_append.mpr ⟨nd _,nd _,fun x hx y hy eq => by
      subst y
      exact none ⟨x,((props _ _).mp hx).1,((props _ _).mp hx).2,((props _ _).mp hy).2⟩⟩
    have max := both.length_le_of_subset (show N a ++ N b ⊆ E.cliqueVertices from fun x hx =>
      (List.mem_append.mp hx).elim (fun h => ((props _ _).mp h).1) (fun h => ((props _ _).mp h).1))
    rw [List.length_append,nLen,nLen] at max
    have l : E.cliqueVertices.length = 6 := by simp [Graph.SixCliqueEar.cliqueVertices]
    omega
  have coreMem (k : Fin 8) : E.label k ∈ core := List.mem_map.mpr ⟨k,List.mem_finRange _,rfl⟩
  have sub : E.cliqueVertices ⊆ core := fun x hx => by
    obtain ⟨k,_,e⟩ := List.mem_map.mp hx
    exact e ▸ coreMem k.castSucc.castSucc
  let K (k : Fin 6) := E.label k.castSucc.castSucc
  have inj : Function.Injective K := fun x y h => Fin.ext (congrArg (fun x : Fin 8 => x.val) (E.injective h))
  have fromEar {u : Fin n} (uo : u ∈ core) (outside : u ∉ E.cliqueVertices)
      (two : 2 ≤ G.degreeIn E.cliqueVertices u) (k : Fin 6) : G.PathIn 2 u (K k) core := by
    obtain ⟨z,hz,ne,uz⟩ := G.exists_other_neighbour (v := K k) E.cliqueVertices_nodup two
    obtain ⟨t,_,et⟩ := List.mem_map.mp hz
    have zk : G.Adj z (K k) := by
      rw [← et]
      exact E.clique_edges t k (fun h => ne (et.symm.trans (congrArg K h)))
    exact G.two_path_within uo (sub hz) (coreMem k.castSucc.castSucc)
      (fun h => outside (h.symm ▸ E.mem_cliqueVertices k)) ne uz zk
  have out (k : Fin 8) (hi : 6 ≤ k.val) : E.label k ∉ E.cliqueVertices := by
    intro mem
    obtain ⟨z,_,e⟩ := List.mem_map.mp mem
    have eq := congrArg (fun x : Fin 8 => x.val) (E.injective e)
    change z.val = k.val at eq
    have := z.isLt
    omega
  have classify (k : Fin 8) : (∃ p : Fin 6, p.castSucc.castSucc = k) ∨ k = 6 ∨ k = 7 := by
    have h := k.isLt
    by_cases low : k.val < 6
    · exact Or.inl ⟨⟨k.val,low⟩,Fin.ext rfl⟩
    · rcases (show k.val = 6 ∨ k.val = 7 by omega) with q | q
      · exact Or.inr (Or.inl (Fin.ext q))
      · exact Or.inr (Or.inr (Fin.ext q))
  obtain ⟨x,hx,ax,bx⟩ := common
  have ab : G.PathIn 2 a b core := G.two_path_within (coreMem 6) (sub hx) (coreMem 7)
    (fun h => (by decide : (6 : Fin 8) ≠ 7) (E.injective h))
    (fun h => out 7 (by decide) (by simpa only [show x = E.label 7 from h] using hx)) ax (G.symmetric bx)
  rcases classify i with ⟨p,rfl⟩ | rfl | rfl <;> rcases classify j with ⟨q,rfl⟩ | rfl | rfl
  · obtain ⟨P,mem⟩ := G.clique_paths K inj E.clique_edges p q
      (fun h => ne (congrArg (fun t : Fin 6 => t.castSucc.castSucc) h)) (length := 2) (by decide) (by decide)
    exact ⟨P,fun i => by obtain ⟨k,eq⟩ := mem i; exact eq.symm ▸ coreMem k.castSucc.castSucc⟩
  · exact (fromEar (coreMem 6) (out 6 (by decide)) a2 p).reverse
  · exact (fromEar (coreMem 7) (out 7 (by decide)) b2 p).reverse
  · exact fromEar (coreMem 6) (out 6 (by decide)) a2 q
  · exact (ne rfl).elim
  · exact ab
  · exact fromEar (coreMem 7) (out 7 (by decide)) b2 q
  · exact ab.reverse
  · exact (ne rfl).elim

set_option maxRecDepth 10000 in
private theorem single_ear_table : ∀ (b : Fin 34) (d : Fin 28), 25 ≤ b.val → 5 ≤ d.val → d.val+9 ≤ b.val →
    let r := b.val-(d.val+9)
    requiredBlockEdges b.val ≤ (if d.val = 5 then 22 else 26) + d.val + 4 + 3*r + cycleFreeEdgeBound r →
      b.val = 33 ∧ d.val = 5 := by decide +kernel

/-- A three-edge ear on a six-clique is impossible in a dense candidate.
The maximal-family count handles further ears around the same two labels. -/
theorem Graph.no_sixCliqueEar_of_dense_order {G : Graph n} (lo : 25 ≤ n) (hi : n ≤ 33)
    (conn : G.IsTwoConnected) (avoid : ¬G.ContainsC9) (indep : ¬G.HasIndependentSet 13)
    (dense : requiredBlockEdges n ≤ G.edgeCount) : ¬ Nonempty G.SixCliqueEar := by
  rintro ⟨E⟩
  let core := (List.finRange 8).map E.label
  have nd : core.Nodup := (List.nodup_finRange 8).map _ (fun _ _ ne eq => ne (E.injective eq))
  have clen : core.length = 8 := by simp [core]
  have labelMem (i : Fin 8) : E.label i ∈ core := List.mem_map.mpr ⟨i,List.mem_finRange _,rfl⟩
  have outsideLabel {u : Fin n} (h : u ∉ core) (i : Fin 8) : E.label i ≠ u := fun eq => h (eq ▸ labelMem i)
  have dc (w : Fin n) (h : w ∉ core) : G.degreeIn core w ≤ 2 := E.attachment_degree_le_two avoid (outsideLabel h)
  obtain ⟨u,v,uo,vo,uv⟩ := E.exterior_has_edge_of_dense lo hi avoid dense
  have out {w : Fin n} (fresh : ∀ i, E.label i ≠ w) : w ∉ core := by
    intro h
    obtain ⟨i,_,eq⟩ := List.mem_map.mp h
    exact fresh i eq
  obtain ⟨S⟩ := G.exists_shortest_attachment_path core conn (labelMem 0) (labelMem 1)
    (fun eq => (by decide : (0 : Fin 8) ≠ 1) (E.injective eq)) (out uo) (out vo) uv
  have pos := S.positive
  obtain ⟨a,_,ha⟩ := List.mem_map.mp S.left_mem
  obtain ⟨b,_,hb⟩ := List.mem_map.mp S.right_mem
  have ne : a ≠ b := fun eq => S.labels_distinct (ha.symm.trans ((congrArg E.label eq).trans hb))
  have ha' : G.Adj S.start (E.label a) := ha.symm ▸ S.left_edge
  have hb' : G.Adj S.finish (E.label b) := hb.symm ▸ S.right_edge
  have outside (t : Fin (S.length+1)) (j : Fin 8) : S.path.vertex t ≠ E.label j :=
    fun eq => S.exterior t (eq.symm ▸ labelMem j)
  by_cases one : S.length = 1
  · have e := S.path.consecutive ⟨0,pos⟩
    have first : (⟨0,pos⟩ : Fin S.length).castSucc = ⟨0,Nat.succ_pos _⟩ := Fin.ext rfl
    have last : (⟨0,pos⟩ : Fin S.length).succ = Fin.last S.length := Fin.ext (by change 1 = S.length; omega)
    rw [first,last,S.path.first,S.path.last] at e
    have uout : S.start ∉ core := S.path.first ▸ S.exterior ⟨0,Nat.succ_pos _⟩
    have vout : S.finish ∉ core := S.path.last ▸ S.exterior (Fin.last _)
    have uo₁ : S.start ∉ E.initial_family.core := fun h => uout (E.initial_family_subset h)
    have vo₁ : S.finish ∉ E.initial_family.core := fun h => vout (E.initial_family_subset h)
    rcases E.external_edge_labels avoid (outsideLabel uout) (outsideLabel vout) ne ha' hb' e with
      ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact (E.initial_family.add uo₁ vo₁ ha' hb' e).no_dense_of_many (by change 2 ≤ 2; decide) lo hi conn avoid dense
    · exact (E.initial_family.add vo₁ uo₁ hb' ha' (G.symmetric e)).no_dense_of_many (by change 2 ≤ 2; decide) lo hi conn avoid dense
  have long : 5 ≤ S.length := by
    apply Classical.byContradiction
    intro short
    exact E.no_external_short_path avoid ne S.path (by omega) (by omega) outside ha' hb'
  have noSeven := G.no_sevenClique_of_dense_order lo hi conn avoid dense
  obtain ⟨da,db,bound⟩ := E.nucleus_contacts avoid noSeven
  change G.edgeCountIn core ≤ 16 + G.degreeIn E.cliqueVertices (E.label 6) + G.degreeIn E.cliqueVertices (E.label 7) at bound
  have coreCap : G.edgeCountIn core ≤ if S.length = 5 then 22 else 26 := by
    by_cases eq : S.length = 5
    · rw [ite_eq_left eq]
      apply Nat.le_of_not_gt
      intro large
      have inside := E.two_paths_of_large_nucleus avoid noSeven large ne.symm
      have inside' : G.PathIn 2 S.right S.left core := hb ▸ ha ▸ inside
      exact avoid (G.cycle_of_exterior_and_interior_paths nd S.left_mem S.right_mem S.labels_distinct
        S.path S.exterior (G.symmetric S.left_edge) S.right_edge inside' (by decide) (by omega))
    · rw [ite_eq_right eq]
      omega
  obtain ⟨R,rnd,len,budget⟩ := S.ear_cut_bound nd (by omega) dc
  have eR := G.small_induced_edge_count avoid R rnd (by omega)
  have result := single_ear_table ⟨n,by omega⟩ ⟨S.length,by omega⟩ lo long (by change S.length+9 ≤ n; omega)
  change (requiredBlockEdges n ≤ (if S.length = 5 then 22 else 26) + S.length + 4 +
    3*(n-(S.length+9)) + cycleFreeEdgeBound (n-(S.length+9))) → n = 33 ∧ S.length = 5 at result
  rw [show n-(S.length+9) = R.length by omega] at result
  obtain ⟨order,lenP⟩ := result (by omega)
  rw [ite_eq_left lenP] at coreCap
  have threshold : requiredBlockEdges n = 176 := by rw [order]; decide
  exact G.no_dense_nineteen_remainder order conn avoid indep dense R rnd (by omega) (by omega)

/-- All branches of the six-clique exclusion in the dense-block reduction. -/
theorem Graph.no_sixClique_of_dense_order {G : Graph n} (lo : 25 ≤ n) (hi : n ≤ 33)
    (conn : G.IsTwoConnected) (avoid : ¬G.ContainsC9) (indep : ¬G.HasIndependentSet 13)
    (dense : requiredBlockEdges n ≤ G.edgeCount) : ¬G.ContainsClique 6 :=
  G.no_sixClique_without_ear_of_dense_order lo hi conn avoid indep
    (G.no_sixCliqueEar_of_dense_order lo hi conn avoid indep dense) dense

#print axioms Graph.no_sixCliqueEar_of_dense_order
#print axioms Graph.no_sixClique_of_dense_order

private def exteriorPeelingTable (b m : Nat) : Nat :=
  if b = 32 ∧ m = 17 then 67
  else #[0,1,4,8,12,16,20,24,28,32,36,40,44,48,52,56,64,72,75,84,93,103,113,124,135,146][m]?.getD 0

private theorem exteriorPeelingTable_correct {b : Nat} (order : b = 32 ∨ b = 33)
    (m : Fin 26) : exteriorPeelingTable b m.val = exteriorPeelingBound b m.val := by
  rcases order with rfl | rfl
  · have check : ∀ i : Fin 26, exteriorPeelingTable 32 i.val = exteriorPeelingBound 32 i.val := by decide +kernel
    exact check m
  · have check : ∀ i : Fin 26, exteriorPeelingTable 33 i.val = exteriorPeelingBound 33 i.val := by decide +kernel
    exact check m

private def checkExteriorSides (b a c : Nat) : Bool :=
  let r := b - a - c
  if 4 ≤ a ∧ 4 ≤ c ∧ refinedCoreOrderAllowed b (a+c) ∧ (b = 32 ∨ a+c = 15 ∨ a+c = 17) then
    let outer := exteriorPeelingTable b r
    let cutA := a - (if c = 4 then 4 else 2)
    let cutC := c - (if a = 4 then 4 else 2)
    (List.range (13-c)).all fun u =>
      (List.range (13-a)).all fun v =>
        (List.range (r-u-v)).all fun p =>
          (List.range (r-u-v-p)).all fun q =>
            let I := u + c + (if p = 0 then 0 else 1)
            let J := v + a + (if q = 0 then 0 else 1)
            if I ≤ 12 ∧ J ≤ 12 ∧ ¬(I = 12 ∧ J = 12) ∧
                (((I = 11 ∧ J = 12) ∨ (I = 12 ∧ J = 11)) → r-u-v-p-q ≤ 5) then
              decide (a*c+p+q+attachmentGain u v cutA cutC +
                min outer (splitExteriorBound r u v p q) ≤ 174)
            else true
  else true

private def checkExteriorOrder (b : Nat) : Bool :=
  (List.range 12).all (fun a => (List.range 12).all (checkExteriorSides b a))

section

set_option maxRecDepth 24000
set_option maxHeartbeats 0

private theorem exteriorCheck32 : checkExteriorOrder 32 = true := by decide +kernel
private theorem exteriorCheck33 : checkExteriorOrder 33 = true := by decide +kernel

end

private theorem exterior_table {b : Nat} (order : b = 32 ∨ b = 33) (a c : Fin 12)
    (alo : 4 ≤ a.val) (clo : 4 ≤ c.val) (allowed : refinedCoreOrderAllowed b (a.val+c.val))
    (sizes : b = 32 ∨ a.val+c.val = 15 ∨ a.val+c.val = 17)
    (u : Fin (13-c.val)) (v : Fin (13-a.val))
    (p : Fin (b-a.val-c.val-u.val-v.val)) (q : Fin (b-a.val-c.val-u.val-v.val-p.val))
    (hi : u.val+c.val+(if p.val = 0 then 0 else 1) ≤ 12)
    (hj : v.val+a.val+(if q.val = 0 then 0 else 1) ≤ 12)
    (saturation :
      let I := u.val+c.val+(if p.val = 0 then 0 else 1)
      let J := v.val+a.val+(if q.val = 0 then 0 else 1)
      ¬(I = 12 ∧ J = 12) ∧ (((I = 11 ∧ J = 12) ∨ (I = 12 ∧ J = 11)) →
        b-a.val-c.val-u.val-v.val-p.val-q.val ≤ 5)) :
    let r := b-a.val-c.val
    a.val*c.val+p.val+q.val+attachmentGain u.val v.val
      (a.val-(if c.val = 4 then 4 else 2)) (c.val-(if a.val = 4 then 4 else 2)) +
      min (exteriorPeelingBound b r) (splitExteriorBound r u.val v.val p.val q.val) ≤ 174 := by
  have check : checkExteriorOrder b = true := by
    rcases order with rfl | rfl
    · exact exteriorCheck32
    · exact exteriorCheck33
  have h := List.all_eq_true.mp (List.all_eq_true.mp check _ (List.mem_range.mpr a.isLt))
    _ (List.mem_range.mpr c.isLt)
  simp only [checkExteriorSides,ite_eq_left
    (show 4 ≤ a.val ∧ 4 ≤ c.val ∧ refinedCoreOrderAllowed b (a.val+c.val) ∧
        (b = 32 ∨ a.val+c.val = 15 ∨ a.val+c.val = 17)
      from ⟨alo,clo,allowed,sizes⟩)] at h
  have hu := List.all_eq_true.mp h _ (List.mem_range.mpr u.isLt)
  have hv := List.all_eq_true.mp hu _ (List.mem_range.mpr v.isLt)
  have hp := List.all_eq_true.mp hv _ (List.mem_range.mpr p.isLt)
  have hq := List.all_eq_true.mp hp _ (List.mem_range.mpr q.isLt)
  have bound := exteriorPeelingTable_correct order (⟨b-a.val-c.val,by omega⟩ : Fin 26)
  change exteriorPeelingTable b (b-a.val-c.val) = exteriorPeelingBound b (b-a.val-c.val) at bound
  simpa only [ite_eq_left (show _ ∧ _ ∧ _ from ⟨hi,hj,saturation⟩),decide_eq_true_eq,bound] using hq

set_option maxHeartbeats 750000 in
private theorem Graph.AlternatingCore.exterior_table_contradiction {G : Graph n}
    (order : n = 32 ∨ n = 33) (C seed : G.AlternatingCore) (maximal : C.IsMaximal)
    (left : seed.left ⊆ C.left) (right : seed.right ⊆ C.right)
    (ls : seed.left.length = 4) (rs : seed.right.length = 4)
    (edges : ∀ u ∈ seed.left, ∀ v ∈ seed.right, G.Adj u v)
    (sizes : n = 32 ∨ C.order = 15 ∨ C.order = 17)
    (conn : G.IsTwoConnected) (avoid : ¬G.ContainsC9) (indep : ¬G.HasIndependentSet 13)
    (dense : requiredBlockEdges n ≤ G.edgeCount) (pointed : n = 32 → G.NoDisjointStableTwelves) :
    False := by
  have allowed := C.refined_order_restriction_of_extension refined_order_table seed maximal
    left right ls rs edges (by omega) (by omega) conn avoid indep dense
  let a := C.left.length
  let c := C.right.length
  let R := coreExterior C
  have ⟨nd,perm⟩ := C.exterior_partition
  have len : n = R.length + a + c := by
    simpa only [List.length_finRange,List.length_append,Nat.add_assoc] using perm.length_eq
  have alo : 4 ≤ a := C.left_size
  have clo : 4 ≤ c := C.right_size
  have extLen : R.length = n-a-c := by omega
  change n = 32 ∨ a+c = 15 ∨ a+c = 17 at sizes
  have small : R.length ≤ 24 := by omega
  obtain ⟨u,v,p,q,space,hi,hj,aCap,cCap,saturation,core,sep,_⟩ :=
    C.seeded_edge_budget seed maximal left right ls rs edges (by omega) conn avoid indep (G.small_exterior_subsets C avoid small)
  change u+c+(if p = 0 then 0 else 1) ≤ 12 at hi
  change v+a+(if q = 0 then 0 else 1) ≤ 12 at hj
  have ub : u < 13-c := by omega
  have vb : v < 13-a := by omega
  change u+v+p+q < n-a-c at space
  have pb : p < n-a-c-u-v := by omega
  have qb : q < n-a-c-u-v-p := by omega
  have noSix := G.no_sixClique_of_dense_order (by omega) (by omega) conn avoid indep dense
  have integer := exterior_table order ⟨a,by omega⟩ ⟨c,by omega⟩ alo clo allowed sizes
    ⟨u,ub⟩ ⟨v,vb⟩ ⟨p,pb⟩ ⟨q,qb⟩ hi hj
    ⟨saturation.1,saturation.2 noSix⟩
  let cut := a*c+p+q+attachmentGain u v (a-(if c = 4 then 4 else 2)) (c-(if a = 4 then 4 else 2))
  change cut + min (exteriorPeelingBound n (n-a-c)) (splitExteriorBound (n-a-c) u v p q) ≤ 174 at integer
  change G.edgeCount ≤ G.edgeCountIn R + cut at core
  have peel := G.exterior_peeling_budget (by omega) (by omega) conn avoid indep dense pointed R nd
  have exterior := G.small_induced_edge_count avoid R nd small
  rw [extLen] at peel exterior
  have eCap : G.edgeCountIn R ≤ min (exteriorPeelingBound n (n-a-c)) (splitExteriorBound (n-a-c) u v p q) :=
    Nat.le_min.mpr ⟨peel,Nat.le_min.mpr ⟨exterior,sep⟩⟩
  have threshold : 175 ≤ requiredBlockEdges n := by rcases order with rfl | rfl <;> decide
  omega

/-- The order-32 case of the induced biclique exclusion, using the two
disjoint independent sets and an exact count of the peeled exterior. -/
theorem Graph.no_inducedK44_at32 {G : Graph n} (order : n = 32)
    (conn : G.IsTwoConnected) (avoid : ¬G.ContainsC9) (indep : ¬G.HasIndependentSet 13)
    (dense : requiredBlockEdges n ≤ G.edgeCount) (pointed : G.NoDisjointStableTwelves) :
    ¬G.ContainsInducedK44 := by
  intro biclique
  obtain ⟨seed,ls,rs,edges⟩ := G.inducedK44_core biclique
  obtain ⟨C,l,r,maximal⟩ := seed.exists_maximal_extension
  exact C.exterior_table_contradiction (Or.inl order) seed maximal l r ls rs edges
    (Or.inl order) conn avoid indep dense (fun _ => pointed)

private def remainderAfterLayers (r : Nat) : Nat :=
  if r=21 then 102 else if r=22 then 112 else exteriorPeelingTable 33 r

private def firstLayerArithmetic (z u v p q : Nat) : Nat :=
  u*v+z*max (u+p) (v+q)+min (cycleFreeEdgeBound p) (3*p)+
    min (cycleFreeEdgeBound q) (3*q)+cycleFreeEdgeBound z

private def mainLayerConditions (a c p q z u v : Nat) : Prop :=
  let I := u+c+(if p=0 then 0 else 1)
  let J := v+a+(if q=0 then 0 else 1)
  I ≤ 12 ∧ J ≤ 12 ∧ p ≠ 1 ∧ q ≠ 1 ∧ ¬(I=12 ∧ J=12) ∧
    ((a=11 ∨ c=11 ∨ (I=11 ∧ J=12) ∨ (I=12 ∧ J=11)) → z≤5)

private instance (a c p q z u v) : Decidable (mainLayerConditions a c p q z u v) := by
  unfold mainLayerConditions
  infer_instance

private def secondLayerConditions (a c z u v x y f g k l : Nat) : Prop :=
  let i := u-x
  let j := v-y
  let s := 12-a-y
  let t := 12-c-x
  (0 < x → 2 ≤ a-(if c=4 then 4 else 2)) ∧
  (0 < y → 2 ≤ c-(if a=4 then 4 else 2)) ∧
  (f-j)+(g-i) ≤ z ∧ k ≠ 1 ∧ l ≠ 1 ∧
  z ≤ f + verticesWithSlack 33 t ∧ z ≤ g + verticesWithSlack 33 s ∧
  f-j ≤ k+s ∧ (s=1 → 2 ≤ f-j → f-j ≤ k) ∧
  g-i ≤ l+t ∧ (t=1 → 2 ≤ g-i → g-i ≤ l)

private instance (a c z u v x y f g k l) : Decidable (secondLayerConditions a c z u v x y f g k l) := by
  unfold secondLayerConditions verticesWithSlack
  infer_instance

private def secondCoreCut (a c u v p q x y : Nat) : Nat :=
  a*c+p+q+(u-x)+(v-y)+attachmentGain x y
    (a-(if c=4 then 4 else 2)) (c-(if a=4 then 4 else 2))

private def coarseCoreCut (a c u v p q : Nat) : Nat :=
  a*c+p+q+attachmentGain u v (a-(if c=4 then 4 else 2)) (c-(if a=4 then 4 else 2))

private def checkLayersOfQuiet (cap a c u v p q : Nat) : Bool :=
  let r := 33-a-c
  let z := r-u-v-p-q
  let e := min cap (firstLayerArithmetic z u v p q)
  if mainLayerConditions a c p q z u v ∧ 176 ≤ e+coarseCoreCut a c u v p q then
    (List.range (u+1)).all fun x =>
    (List.range (v+1)).all fun y =>
      let i := u-x
      let j := v-y
      let cut := secondCoreCut a c u v p q x y
      if 176 ≤ e+cut then
        (List.range ((if x=0 then 0 else j+z)+1)).all fun f =>
        (List.range ((if y=0 then 0 else i+z)+1)).all fun g =>
        (List.range (f+1)).all fun k =>
        (List.range (g+1)).all fun l =>
          if secondLayerConditions a c z u v x y f g k l then
            decide (layerBudget x y f g k l (i+j+p+q+z-f-g) p q+cut < 176)
          else true
      else true
  else true

private def checkLayers33 (h cap : Nat) : Bool :=
  (List.range 12).all fun a =>
  (List.range 12).all fun c =>
    if 4 ≤ a ∧ 4 ≤ c ∧ a+c=h then
      let r := 33-a-c
      (List.range (13-c)).all fun u =>
      (List.range (13-a)).all fun v =>
      (List.range (r-u-v)).all fun p =>
      (List.range (r-u-v-p)).all fun q =>
        checkLayersOfQuiet cap a c u v p q
    else true

section
set_option maxRecDepth 24000
set_option maxHeartbeats 0

private theorem layerCheck8 : checkLayers33 8 138 = true := by decide +kernel
private theorem layerCheck9 : checkLayers33 9 132 = true := by decide +kernel
private theorem layerCheck10 : checkLayers33 10 117 = true := by decide +kernel
private theorem layerCheck11 : checkLayers33 11 (remainderAfterLayers 22) = true := by decide +kernel
private theorem layerCheck12 : checkLayers33 12 (remainderAfterLayers 21) = true := by decide +kernel
private theorem layerCheck13 : checkLayers33 13 (remainderAfterLayers 20) = true := by decide +kernel
private theorem layerCheck14 : checkLayers33 14 (remainderAfterLayers 19) = true := by decide +kernel
private theorem layerCheck16 : checkLayers33 16 (remainderAfterLayers 17) = true := by decide +kernel

end

set_option maxHeartbeats 1200000 in
private theorem Graph.AlternatingCore.layer_order_contradiction {G : Graph 33}
    (C seed : G.AlternatingCore) (maximal : C.IsMaximal)
    (left : seed.left ⊆ C.left) (right : seed.right ⊆ C.right)
    (ls : seed.left.length = 4) (rs : seed.right.length = 4)
    (edges : ∀ u ∈ seed.left, ∀ v ∈ seed.right, G.Adj u v)
    (cap : Nat) (checked : checkLayers33 C.order cap = true)
    (outerCap : G.edgeCountIn (coreExterior C) ≤ cap) (capLimit : cap ≤ 156)
    (conn : G.IsTwoConnected) (avoid : ¬G.ContainsC9) (indep : ¬G.HasIndependentSet 13)
    (dense : requiredBlockEdges 33 ≤ G.edgeCount) : False := by
  let a := C.left.length
  let c := C.right.length
  let R := coreExterior C
  let r := 33-a-c
  have ⟨nd,perm⟩ := C.exterior_partition
  have len : 33 = R.length+a+c := by
    simpa only [List.length_finRange,List.length_append,Nat.add_assoc] using perm.length_eq
  have alo : 4 ≤ a := C.left_size
  have clo : 4 ≤ c := C.right_size
  have RL : R.length = r := by omega
  have finite (L : List (Fin 33)) (sub : L ⊆ R) (ndL : L.Nodup) :
      G.edgeCountIn L ≤ cycleFreeEdgeBound L.length := by
    by_cases small : L.length ≤ 24
    · exact G.small_induced_edge_count avoid L ndL small
    have le := ndL.length_le_of_subset sub
    have maximum : R.length ≤ 25 := by omega
    have size : L.length = 25 := by omega
    have permLR : L.Perm R := by
      apply (List.perm_ext_iff_of_nodup ndL nd).mpr
      intro x
      refine ⟨fun h => sub h,fun h => ?_⟩
      apply Classical.byContradiction
      intro off
      have subset : L ⊆ R.erase x := by
        intro y hy
        have distinct : y ≠ x := fun eq => off (eq ▸ hy)
        exact (List.mem_erase_of_ne distinct).mpr (sub hy)
      have tooSmall := ndL.length_le_of_subset subset
      rw [List.length_erase_of_mem h] at tooSmall
      change L.length ≤ R.length - 1 at tooSmall
      omega
    rw [G.edgeCountIn_perm permLR,size]
    exact Nat.le_trans outerCap (by
      have eq : cycleFreeEdgeBound 25 = 156 := by decide
      omega)
  obtain ⟨u,v,p,q,space,Lt,Rt,aCap,cCap,satur,coarse,_,layer⟩ :=
    C.seeded_edge_budget seed maximal left right ls rs edges (by decide) conn avoid indep finite
  change u+v+p+q<r at space
  change u+c+(if p=0 then 0 else 1)≤12 at Lt
  change v+a+(if q=0 then 0 else 1)≤12 at Rt
  let z := r-u-v-p-q
  let e := min cap (firstLayerArithmetic z u v p q)
  have hi : a<12 := Nat.lt_succ_of_le aCap
  have hj : c<12 := Nat.lt_succ_of_le cCap
  have hu : u<13-c := by omega
  have hv : v<13-a := by omega
  have hp : p<r-u-v := by omega
  have hq : q<r-u-v-p := by omega
  have nc := G.no_sixClique_of_dense_order (by decide) (by decide) conn avoid indep dense
  have stage1 : G.edgeCountIn R ≤ firstLayerArithmetic z u v p q := layer.first
  have outer : G.edgeCountIn R ≤ e := Nat.le_min.mpr ⟨outerCap,stage1⟩
  have hcoarse : G.edgeCount ≤ G.edgeCountIn R + coarseCoreCut a c u v p q := coarse
  change 176 ≤ G.edgeCount at dense
  have flag : mainLayerConditions a c p q z u v := by
    unfold mainLayerConditions
    intro I J
    refine ⟨Lt,Rt,layer.pNe,layer.qNe,satur.1,?_⟩
    intro h
    rcases h with l | r | both
    · exact layer.zCap nc (Or.inl l)
    · exact layer.zCap nc (Or.inr r)
    · exact satur.2 nc both
  obtain ⟨x,y,f,g,k,l,w,xu,yv,xS,yT,fs,gs,fg,ws,kf,lg,kn,ln,lower,minU,minV,sec,cut⟩ := layer.second
  let A := secondCoreCut a c u v p q x y
  have hcut : G.edgeCount ≤ G.edgeCountIn R + A := cut
  have numeric : checkLayersOfQuiet cap a c u v p q = true := by
    unfold checkLayers33 at checked
    have sides := List.all_eq_true.mp (List.all_eq_true.mp checked a (List.mem_range.mpr hi))
      c (List.mem_range.mpr hj)
    rw [ite_eq_left (show 4≤a ∧ 4≤c ∧ a+c=C.order from ⟨alo,clo,rfl⟩)] at sides
    have cU := List.all_eq_true.mp sides u (List.mem_range.mpr hu)
    have cV := List.all_eq_true.mp cU v (List.mem_range.mpr hv)
    have cP := List.all_eq_true.mp cV p (List.mem_range.mpr hp)
    exact List.all_eq_true.mp cP q (List.mem_range.mpr hq)
  have search := numeric
  unfold checkLayersOfQuiet at search
  have use : mainLayerConditions a c p q z u v ∧ 176 ≤ e+coarseCoreCut a c u v p q :=
    ⟨flag,by omega⟩
  rw [ite_eq_left use] at search
  have row := List.all_eq_true.mp (List.all_eq_true.mp search x (List.mem_range.mpr (by omega : x<u+1)))
    y (List.mem_range.mpr (by omega : y<v+1))
  have second : 176 ≤ e+A := by omega
  rw [ite_eq_left second] at row
  have cf := List.all_eq_true.mp row f (List.mem_range.mpr (Nat.lt_succ_of_le fs))
  have cg := List.all_eq_true.mp cf g (List.mem_range.mpr (Nat.lt_succ_of_le gs))
  have ck := List.all_eq_true.mp cg k (List.mem_range.mpr (Nat.lt_succ_of_le kf))
  have cl := List.all_eq_true.mp ck l (List.mem_range.mpr (Nat.lt_succ_of_le lg))
  have admissible : secondLayerConditions a c z u v x y f g k l :=
    ⟨xS,yT,fg,kn,ln,(lower nc).1,(lower nc).2,minU.1,minU.2,minV.1,minV.2⟩
  have final : layerBudget x y f g k l (u-x+(v-y)+p+q+z-f-g) p q+A < 176 := by
    rw [ite_eq_left admissible,decide_eq_true_eq] at cl
    exact cl
  change w+f+g = u-x+(v-y)+p+q+z at ws
  rw [show u-x+(v-y)+p+q+z-f-g=w by omega] at final
  have actual : G.edgeCountIn R ≤ layerBudget x y f g k l w p q := sec
  exact (Nat.not_lt_of_ge dense) (Nat.lt_of_le_of_lt (Nat.le_trans hcut (Nat.add_le_add_right actual A)) final)

/-- At order 33, an induced biclique can only extend to a maximal
core of order at most sixteen, with order fifteen also excluded. -/
theorem Graph.inducedK44_reduced_orders_at33 {G : Graph 33}
    (biclique : G.ContainsInducedK44) (conn : G.IsTwoConnected) (avoid : ¬G.ContainsC9)
    (indep : ¬G.HasIndependentSet 13) (dense : requiredBlockEdges 33 ≤ G.edgeCount) :
    ∃ C : G.AlternatingCore, C.IsMaximal ∧ 8 ≤ C.order ∧ C.order ≤ 16 ∧ C.order ≠ 15 := by
  obtain ⟨seed,ls,rs,edges⟩ := G.inducedK44_core biclique
  obtain ⟨C,l,r,maximal⟩ := seed.exists_maximal_extension
  have allowed := C.refined_order_restriction_of_extension refined_order_table seed maximal
    l r ls rs edges (by decide) (by decide) conn avoid indep dense
  have reject (h : C.order = 15 ∨ C.order = 17) : False :=
    C.exterior_table_contradiction (Or.inr rfl) seed maximal l r ls rs edges
      (Or.inr h) conn avoid indep dense (fun h => by omega)
  have limit : C.order ≤ 17 := by simpa [refinedCoreOrderAllowed] using allowed
  have low : 8 ≤ C.order := Nat.add_le_add C.left_size C.right_size
  refine ⟨C,maximal,low,?_,fun h => reject (Or.inl h)⟩
  have notSeventeen : C.order ≠ 17 := fun h => reject (Or.inr h)
  omega

private theorem Graph.AlternatingCore.order_le_ten_of_seed {G : Graph 33}
    (C seed : G.AlternatingCore) (maximal : C.IsMaximal)
    (left : seed.left ⊆ C.left) (right : seed.right ⊆ C.right)
    (ls : seed.left.length = 4) (rs : seed.right.length = 4)
    (edges : ∀ u ∈ seed.left, ∀ v ∈ seed.right, G.Adj u v)
    (conn : G.IsTwoConnected) (avoid : ¬G.ContainsC9) (indep : ¬G.HasIndependentSet 13)
    (dense : requiredBlockEdges 33 ≤ G.edgeCount) : C.order ≤ 10 := by
  have allowed := C.refined_order_restriction_of_extension refined_order_table seed maximal
    left right ls rs edges (by decide) (by decide) conn avoid indep dense
  have reject (h : C.order = 15 ∨ C.order = 17) : False :=
    C.exterior_table_contradiction (Or.inr rfl) seed maximal left right ls rs edges
      (Or.inr h) conn avoid indep dense (fun h => by omega)
  have rejectLayer (h : C.order ∈ [11,12,13,14,16]) : False := by
    let a := C.left.length
    let c := C.right.length
    let R := coreExterior C
    let r := 33-a-c
    have ⟨nd,perm⟩ := C.exterior_partition
    have len : 33 = R.length+a+c := by
      simpa only [List.length_finRange,List.length_append,Nat.add_assoc] using perm.length_eq
    have RL : R.length = r := by omega
    simp only [Graph.AlternatingCore.order,List.mem_cons,List.not_mem_nil,or_false] at h
    change a+c=11 ∨ a+c=12 ∨ a+c=13 ∨ a+c=14 ∨ a+c=16 at h
    have checked : checkLayers33 (a+c) (remainderAfterLayers r) = true ∧
        remainderAfterLayers r ≤ 156 := by
      have form : r = 33-(a+c) := by omega
      rw [form]
      rcases h with h | h | h | h | h
      · rw [h]; exact ⟨layerCheck11,by decide⟩
      · rw [h]; exact ⟨layerCheck12,by decide⟩
      · rw [h]; exact ⟨layerCheck13,by decide⟩
      · rw [h]; exact ⟨layerCheck14,by decide⟩
      · rw [h]; exact ⟨layerCheck16,by decide⟩
    have cap : G.edgeCountIn R ≤ remainderAfterLayers r := by
      unfold remainderAfterLayers
      split
      · rename_i at21
        exact G.exterior_at21_budget conn avoid indep dense R nd (RL.trans at21)
      · split
        · rename_i at22
          have len : R.length = 22 := RL.trans at22
          have peeled := G.average_degree_budget R (by omega) 102 (fun x hx =>
            G.exterior_at21_budget conn avoid indep dense _ (nd.erase _) (by
              rw [List.length_erase_of_mem hx,len]))
          simpa only [len] using peeled
        · have peel := G.exterior_peeling_budget (by decide) (by decide) conn avoid indep dense (fun _ => by omega) R nd
          rw [RL,← exteriorPeelingTable_correct (Or.inr rfl) ⟨r,by omega⟩] at peel
          exact peel
    exact C.layer_order_contradiction seed maximal left right ls rs edges
      _ checked.1 cap checked.2 conn avoid indep dense
  have limit : C.order ≤ 17 := by simpa [refinedCoreOrderAllowed] using allowed
  have low : 8 ≤ C.order := Nat.add_le_add C.left_size C.right_size
  have ab : C.order ≠ 15 := fun h => reject (Or.inl h)
  have ac : C.order ≠ 17 := fun h => reject (Or.inr h)

  apply Classical.byContradiction
  intro bad
  apply rejectLayer
  simp only [List.mem_cons,List.not_mem_nil,or_false]
  omega

/-- After charging the second attachment layer and peeling the remainder,
only three core orders remain at order 33. -/
theorem Graph.inducedK44_layer_orders_at33 {G : Graph n} (order : n = 33)
    (biclique : G.ContainsInducedK44) (conn : G.IsTwoConnected) (avoid : ¬G.ContainsC9)
    (indep : ¬G.HasIndependentSet 13) (dense : requiredBlockEdges n ≤ G.edgeCount) :
    ∃ seed C : G.AlternatingCore, seed.left.length = 4 ∧ seed.right.length = 4 ∧
      (∀ u ∈ seed.left, ∀ v ∈ seed.right, G.Adj u v) ∧
      seed.left ⊆ C.left ∧ seed.right ⊆ C.right ∧ C.IsMaximal ∧ C.order ∈ [8,9,10] := by
  subst n
  obtain ⟨seed,ls,rs,edges⟩ := G.inducedK44_core biclique
  obtain ⟨C,l,rSub,maximal⟩ := seed.exists_maximal_extension
  have limit := C.order_le_ten_of_seed seed maximal l rSub ls rs edges conn avoid indep dense
  have low : 8 ≤ C.order := Nat.add_le_add C.left_size C.right_size
  refine ⟨seed,C,ls,rs,edges,l,rSub,maximal,?_⟩
  simp only [List.mem_cons,List.not_mem_nil,or_false]
  omega

/-- These three bounds on the induced remainder suffice to discharge the
last dense-block cases. The Boolean checks are evaluated by the kernel. -/
theorem Graph.no_inducedK44_at33_of_remainder_bounds {G : Graph 33}
    (conn : G.IsTwoConnected) (avoid : ¬G.ContainsC9) (indep : ¬G.HasIndependentSet 13)
    (dense : requiredBlockEdges 33 ≤ G.edgeCount)
    (remainder : ∀ R : List (Fin 33), R.Nodup →
      (R.length = 25 → G.edgeCountIn R ≤ 138) ∧
      (R.length = 24 → G.edgeCountIn R ≤ 132) ∧
      (R.length = 23 → G.edgeCountIn R ≤ 117)) :
    ¬ G.ContainsInducedK44 := by
  intro biclique
  obtain ⟨seed,C,ls,rs,edges,left,right,maximal,orders⟩ :=
    G.inducedK44_layer_orders_at33 rfl biclique conn avoid indep dense
  let R := coreExterior C
  have ⟨nd,perm⟩ := C.exterior_partition
  have len : 33 = R.length+C.order := by
    simpa only [List.length_finRange,List.length_append,Graph.AlternatingCore.order,Nat.add_assoc] using perm.length_eq
  simp only [List.mem_cons,List.not_mem_nil,or_false] at orders
  have applyBound (bound : Nat) (check : checkLayers33 C.order bound = true)
      (cap : G.edgeCountIn R ≤ bound) (limit : bound ≤ 156) : False :=
    C.layer_order_contradiction seed maximal left right ls rs edges bound check cap limit
      conn avoid indep dense
  obtain ⟨at25,at24,at23⟩ := remainder R nd
  rcases orders with h | h | h
  · exact applyBound 138 (h.symm ▸ layerCheck8) (at25 (by omega)) (by decide)
  · exact applyBound 132 (h.symm ▸ layerCheck9) (at24 (by omega)) (by decide)
  · exact applyBound 117 (h.symm ▸ layerCheck10) (at23 (by omega)) (by decide)

private noncomputable def Graph.holes (G : Graph n) (A B : List (Fin n)) : Nat := by
  classical
  exact (A.map (fun u => B.countP (fun v => decide (¬G.Adj u v)))).sum

private theorem Graph.holes_add_cut (G : Graph n) (A B : List (Fin n)) :
    G.holes A B + G.cutEdges A B = A.length * B.length := by
  classical
  induction A with
  | nil => simp [Graph.holes,Graph.cutEdges]
  | cons a as ih =>
    have row := List.length_eq_countP_add_countP (fun v => decide (G.Adj a v)) (l := B)
    have eq : B.countP (fun v => decide (¬decide (G.Adj a v) = true)) =
        B.countP (fun v => decide (¬G.Adj a v)) := by
      apply List.countP_congr
      simp
    rw [eq] at row
    change B.length = G.degreeIn B a + _ at row
    simp only [Graph.holes,Graph.cutEdges,List.map_cons,List.sum_cons,List.length_cons,
      Nat.add_mul,Nat.one_mul] at ih ⊢
    omega

private theorem Graph.holes_comm (G : Graph n) (A B : List (Fin n)) :
    G.holes A B = G.holes B A := by
  have h := G.holes_add_cut A B
  have h' := G.holes_add_cut B A
  rw [G.cutEdges_comm B A,Nat.mul_comm B.length A.length] at h'
  omega

private theorem Graph.holes_append_left (G : Graph n) (A B C : List (Fin n)) :
    G.holes (A ++ B) C = G.holes A C + G.holes B C := by
  simp [Graph.holes]

private theorem Graph.holes_perm_left (G : Graph n) {A B : List (Fin n)} (p : A.Perm B) (C : List (Fin n)) :
    G.holes A C = G.holes B C := by
  classical
  exact (p.map _).sum_nat

private theorem Graph.holes_append_right (G : Graph n) (A B C : List (Fin n)) :
    G.holes A (B ++ C) = G.holes A B + G.holes A C := by
  rw [G.holes_comm A _,G.holes_append_left,G.holes_comm B A,G.holes_comm C A]

private theorem Graph.holes_perm_right (G : Graph n) (A : List (Fin n))
    {B C : List (Fin n)} (p : B.Perm C) : G.holes A B = G.holes A C := by
  rw [G.holes_comm A B,G.holes_perm_left p A,G.holes_comm C A]

private theorem Graph.has_hole_of_positive (G : Graph n) (A B : List (Fin n))
    (positive : 0 < G.holes A B) : ∃ a ∈ A, ∃ b ∈ B, ¬G.Adj a b := by
  classical
  apply Classical.byContradiction
  intro none
  have zero := sum_map_bound A (fun a => B.countP (fun b => decide (¬G.Adj a b))) 0 (fun a ha =>
    Nat.le_of_eq (List.countP_eq_zero.mpr (fun b hb off => none ⟨a,ha,b,hb,of_decide_eq_true off⟩)))
  change G.holes A B ≤ A.length * 0 at zero
  omega

private theorem Graph.row_has_hole (G : Graph n) {a b : Fin n} {B : List (Fin n)}
    (hb : b ∈ B) (off : ¬G.Adj a b) : 0 < G.holes [a] B := by
  classical
  apply Nat.pos_of_ne_zero
  intro zero
  have none : B.countP (fun v => decide (¬G.Adj a v)) = 0 := by simpa [Graph.holes] using zero
  exact List.countP_eq_zero.mp none b hb (decide_eq_true off)

private theorem Graph.erase_cut_holes (G : Graph n) (A B : List (Fin n))
    (many : 2 ≤ G.holes A B) :
    ∃ a ∈ A, ∃ b ∈ B, G.holes (A.erase a) (B.erase b) + 2 ≤ G.holes A B := by
  obtain ⟨a,ha,b,hb,ab⟩ := G.has_hole_of_positive A B (by omega)
  have sum := G.holes_perm_left (List.perm_cons_erase ha) B
  change G.holes A B = G.holes ([a] ++ A.erase a) B at sum
  rw [G.holes_append_left] at sum
  have col (b) (hb : b ∈ B) :
      G.holes (A.erase a) B =
        G.holes (A.erase a) [b] + G.holes (A.erase a) (B.erase b) := by
    have h := G.holes_perm_right (A.erase a) (List.perm_cons_erase hb)
    change _ = G.holes (A.erase a) ([b] ++ B.erase b) at h
    rwa [G.holes_append_right] at h
  by_cases row : 2 ≤ G.holes [a] B
  · have := col b hb
    exact ⟨a,ha,b,hb,by omega⟩
  · have pos := G.row_has_hole hb ab
    obtain ⟨x,hx,y,hy,xy⟩ := G.has_hole_of_positive (A.erase a) B (by omega)
    have rowY := G.row_has_hole hx (fun h => xy (G.symmetric h))
    rw [G.holes_comm] at rowY
    have := col y hy
    exact ⟨a,ha,y,hy,by omega⟩

private theorem Graph.clean_rows_of_holes {G : Graph n} (A B : List (Fin n)) :
    let cleaned := A.filter (fun a => !G.rowMisses B a)
    A.length ≤ cleaned.length + G.holes A B ∧
    (∀ a ∈ cleaned, ∀ b ∈ B, G.Adj a b) := by
  let cleaned := A.filter (fun a => !G.rowMisses B a)
  have count := G.unclean_rows_le_missing_edges A B
  change _ + G.cutEdges A B ≤ _ at count
  have sum := G.holes_add_cut A B
  have len := (List.filter_append_perm (G.rowMisses B) A).length_eq
  rw [List.length_append] at len
  change _ + cleaned.length = A.length at len
  change A.length ≤ cleaned.length + G.holes A B ∧ _
  refine ⟨by omega,?_⟩
  intro a ha b hb
  have bit := (List.mem_filter.mp ha).2
  apply Classical.byContradiction
  intro off
  have miss : G.rowMisses B a = true := @decide_eq_true _ (Classical.propDecidable _) ⟨b,hb,off⟩
  simp [miss] at bit

/-- Two clean rows and columns can anchor an alternating core even
when the two other seed rows have holes. -/
private theorem Graph.BipartiteParts.extend_two_clean_cut {G : Graph n} {vertices : List (Fin n)}
    (P : G.BipartiteParts vertices) (nd : vertices.Nodup) (avoid : ¬G.ContainsC9)
    (size : 6 ≤ min P.left.length P.right.length)
    (few : G.holes P.left P.right ≤ min P.left.length P.right.length - 2) :
    ∃ seed C : G.AlternatingCore, seed.left.length = 4 ∧ seed.right.length = 4 ∧
      (∀ u ∈ seed.left, ∀ v ∈ seed.right, G.Adj u v) ∧ seed.left ⊆ C.left ∧ seed.right ⊆ C.right ∧
      vertices.length ≤ C.order := by
  classical
  let A := P.left
  let B := P.right
  change 6 ≤ min A.length B.length at size
  change G.holes A B ≤ min A.length B.length-2 at few
  obtain ⟨ndA,ndB,disj⟩ := List.nodup_append.mp (P.perm.nodup_iff.mpr nd)
  let Aclean := A.filter (fun a => !G.rowMisses B a)
  let Bclean := B.filter (fun b => !G.rowMisses A b)
  obtain ⟨lenA,cleanA⟩ := G.clean_rows_of_holes A B
  obtain ⟨lenB,cleanB⟩ := G.clean_rows_of_holes B A
  rw [G.holes_comm B A] at lenB
  change A.length ≤ Aclean.length + _ at lenA
  change B.length ≤ Bclean.length + _ at lenB
  have aClean : 2 ≤ Aclean.length := by omega
  have bClean : 2 ≤ Bclean.length := by omega
  let L := Aclean.take 2
  let R := Bclean.take 2
  have l2 : L.length = 2 := by simp [L,Nat.min_eq_left aClean]
  have r2 : R.length = 2 := by simp [R,Nat.min_eq_left bClean]
  have subL : L ⊆ A := fun _ h => (List.mem_filter.mp (List.mem_of_mem_take h)).1
  have subR : R ⊆ B := fun _ h => (List.mem_filter.mp (List.mem_of_mem_take h)).1
  have ndL : L.Nodup := (ndA.filter _).take
  have ndR : R.Nodup := (ndB.filter _).take
  let X := A.filter (fun a => decide (a ∉ L))
  let Y := B.filter (fun b => decide (b ∉ R))
  have separate (S S' : List (Fin n)) (ndS : S.Nodup) (ndS' : S'.Nodup) (sub : S' ⊆ S) :
      (S' ++ S.filter (fun a => decide (a ∉ S'))).Perm S := by
    apply (List.perm_ext_iff_of_nodup
      (List.nodup_append.mpr ⟨ndS',ndS.filter _,fun a ha b hb eq =>
        (of_decide_eq_true (List.mem_filter.mp hb).2 : b ∉ S') (eq ▸ ha)⟩) ndS).mpr
    intro x
    simp only [List.mem_append,List.mem_filter,decide_eq_true_eq]
    exact ⟨fun h => h.elim (fun z => sub z) And.left,fun h => by
      by_cases hx : x ∈ S'
      · exact Or.inl hx
      · exact Or.inr ⟨h,hx⟩⟩
  have aSize := (separate A L ndA ndL subL).length_eq
  have bSize := (separate B R ndB ndR subR).length_eq
  change (L ++ X).length = A.length at aSize
  change (R ++ Y).length = B.length at bSize
  rw [List.length_append,l2] at aSize
  rw [List.length_append,r2] at bSize
  change 2 + X.length = A.length at aSize
  change 2 + Y.length = B.length at bSize
  have four : 4 ≤ X.length := by omega
  have ndX : X.Nodup := ndA.filter _
  have ndY : Y.Nodup := ndB.filter _
  let F := X.take 4
  have f4 : F.length = 4 := by simp [F,Nat.min_eq_left four]
  let U := F.take 2
  let V := F.drop 2
  have u2 : U.length = 2 := by simp [U,f4]
  have v2 : V.length = 2 := by simp [V,f4]
  have split : U ++ V = F := List.take_append_drop ..
  have holesF : G.holes F Y ≤ G.holes A B := by
    have hl := G.holes_perm_left (separate A L ndA ndL subL) B
    change G.holes (L ++ X) B = G.holes A B at hl
    rw [G.holes_append_left] at hl
    have hr := G.holes_perm_right X (separate B R ndB ndR subR)
    change G.holes X (R ++ Y) = _ at hr
    rw [G.holes_append_right] at hr
    have ht := G.holes_append_left F (X.drop 4) Y
    rw [show F ++ X.drop 4 = X from List.take_append_drop ..] at ht
    omega
  rw [← split,G.holes_append_left] at holesF
  let Z := if G.holes U Y ≤ G.holes V Y then U else V
  have z2 : Z.length = 2 := by
    simp only [Z]; split <;> assumption
  have zBound : G.holes Z Y + 2 ≤ Y.length := by
    change G.holes (if _ then U else V) Y + 2 ≤ _
    split <;> omega
  have zSub : Z ⊆ X := by
    intro a ha
    simp only [Z] at ha
    have inside : a ∈ F := by
      split at ha
      · exact List.mem_of_mem_take ha
      · exact List.mem_of_mem_drop ha
    exact List.mem_of_mem_take inside
  have ndZ : Z.Nodup := by
    simp only [Z]
    split
    · exact ndX.take.take
    · exact ndX.take.drop
  let extra := Y.filter (fun b => !G.rowMisses Z b)
  obtain ⟨lenExtra,cleanExtra⟩ := G.clean_rows_of_holes Y Z
  change Y.length ≤ extra.length + G.holes Y Z at lenExtra
  rw [G.holes_comm] at lenExtra
  have can : 2 ≤ extra.length := by omega
  let E := extra.take 2
  have twoE : E.length = 2 := by simp [E,Nat.min_eq_left can]
  have subE : E ⊆ Y := fun _ h => (List.mem_filter.mp (List.mem_of_mem_take h)).1
  have subP : L ++ Z ⊆ A := fun x h => (List.mem_append.mp h).elim (fun hh => subL hh)
    (fun hh => (List.mem_filter.mp (zSub hh)).1)
  have subQ : R ++ E ⊆ B := fun x h => (List.mem_append.mp h).elim (fun hh => subR hh)
    (fun hh => (List.mem_filter.mp (subE hh)).1)
  have ndP : (L ++ Z).Nodup := List.nodup_append.mpr
    ⟨ndL,ndZ,fun x hx y hy e => (of_decide_eq_true (List.mem_filter.mp (zSub hy)).2 : y ∉ L) (e ▸ hx)⟩
  have ndQ : (R ++ E).Nodup := List.nodup_append.mpr
    ⟨ndR,(ndY.filter _).take,fun x hx y hy e =>
      (of_decide_eq_true (List.mem_filter.mp (subE hy)).2 : y ∉ R) (e ▸ hx)⟩
  have cross x (hx : x ∈ L ++ Z) y (hy : y ∈ R ++ E) : G.Adj x y := by
    rcases List.mem_append.mp hx with xL | xZ
    · exact cleanA x (List.mem_of_mem_take xL) y (subQ hy)
    · rcases List.mem_append.mp hy with yR | yE
      · exact G.symmetric (cleanB y (List.mem_of_mem_take yR) x (subP hx))
      · exact G.symmetric (cleanExtra y (List.mem_of_mem_take yE) x xZ)
  obtain ⟨seed,ll,rr,edges,incP,incQ⟩ := G.inducedK44_seed_of_complete_cut (L ++ Z) (R ++ E)
    ndP ndQ (by simp [l2,z2]) (by simp [r2,twoE])
    (fun x hx y hy => disj x (subP hx) y (subQ hy))
    (fun x hx y hy => P.leftStable x (subP hx) y (subP hy))
    (fun x hx y hy => P.rightStable x (subQ hx) y (subQ hy)) cross
  have sideP : L ++ Z ⊆ seed.left := by
    intro x hx
    apply Classical.byContradiction
    intro off
    have st : seed.left ⊆ (L ++ Z).erase x := by
      intro u hu
      have ne : u ≠ x := fun eq => off (eq ▸ hu)
      exact (List.mem_erase_of_ne ne).mpr (incP hu)
    have ct := seed.left_nodup.length_le_of_subset st
    rw [List.length_erase_of_mem hx,List.length_append,l2,z2,ll] at ct
    omega
  have sideQ : R ++ E ⊆ seed.right := by
    intro x hx
    apply Classical.byContradiction
    intro off
    have st : seed.right ⊆ (R ++ E).erase x := by
      intro u hu
      have ne : u ≠ x := fun eq => off (eq ▸ hu)
      exact (List.mem_erase_of_ne ne).mpr (incQ hu)
    have ct := seed.right_nodup.length_le_of_subset st
    rw [List.length_erase_of_mem hx,List.length_append,r2,twoE,rr] at ct
    omega
  have two (S : List (Fin n)) (nd : S.Nodup) (len : S.length = 2) :
      ∃ x ∈ S, ∃ y ∈ S, x ≠ y := by
    let x := S[0]'(by omega)
    let y := S[1]'(by omega)
    exact ⟨x,List.getElem_mem _,y,List.getElem_mem _,fun e => by
      have h := nd.eq_of_getElem_eq (i := 0) (j := 1) _ _ e
      omega⟩
  obtain ⟨b,bR,b',bR',bne⟩ := two R ndR r2
  have inSeedB x (h : x ∈ R) : x ∈ seed.right := sideQ (List.mem_append_left _ h)
  obtain ⟨C,allA,stayA,keepA,keepR⟩ := seed.cover_left_with_two_anchors avoid A
    (fun _ h => subP (incP h)) (fun x hx hy => disj x hx x (subQ (incQ hy)) rfl)
    (inSeedB b bR) (inSeedB b' bR') bne (fun x hx =>
      ⟨G.symmetric (cleanB b (List.mem_of_mem_take bR) x hx),
       G.symmetric (cleanB b' (List.mem_of_mem_take bR') x hx)⟩)
  obtain ⟨a,aL,a',aL',ane⟩ := two L ndL l2
  have inCoreA x (h : x ∈ L) : x ∈ C.left := keepA (sideP (List.mem_append_left _ h))
  obtain ⟨D,allB,_,keepB,keepL⟩ := C.swap.cover_left_with_two_anchors avoid B
    (fun _ h => subQ (incQ (keepR ▸ h))) (fun y hy hx => disj y (stayA hx) y hy rfl)
    (inCoreA a aL) (inCoreA a' aL') ane (fun y hy =>
      ⟨G.symmetric (cleanA a (List.mem_of_mem_take aL) y hy),
       G.symmetric (cleanA a' (List.mem_of_mem_take aL') y hy)⟩)
  have keptLeft : C.left ⊆ D.right := fun _ h => keepL.symm ▸ h
  have keptRight : seed.right ⊆ D.left := by
    intro x hx
    apply keepB
    change x ∈ C.right
    rwa [keepR]
  have nA := ndA.length_le_of_subset (fun u hu => keptLeft (allA hu))
  have nB := ndB.length_le_of_subset allB
  have total := P.perm.length_eq
  simp only [List.length_append] at total
  refine ⟨seed,D.swap,ll,rr,edges,fun _ h => keptLeft (keepA h),keptRight,?_⟩
  change vertices.length ≤ D.right.length + D.left.length
  omega

private def cutTrimCondition (a c holes k : Nat) : Prop :=
  11 + 2*k ≤ a+c ∧
    ((4+k ≤ min a c ∧ holes ≤ min a c-k-4+2*k) ∨
      (6+k ≤ min a c ∧ holes ≤ min a c-k-2+2*k))

private instance (a c holes k : Nat) : Decidable (cutTrimCondition a c holes k) := by
  unfold cutTrimCondition
  infer_instance

private theorem Graph.BipartiteParts.find_core_after_trimming {G : Graph n}
    (avoid : ¬G.ContainsC9) (k : Nat) {vertices : List (Fin n)}
    (P : G.BipartiteParts vertices) (nd : vertices.Nodup)
    (trim : cutTrimCondition P.left.length P.right.length (G.holes P.left P.right) k) :
    ∃ seed C : G.AlternatingCore, seed.left.length = 4 ∧ seed.right.length = 4 ∧
      (∀ u ∈ seed.left, ∀ v ∈ seed.right, G.Adj u v) ∧ seed.left ⊆ C.left ∧ seed.right ⊆ C.right ∧
      11 ≤ C.order := by
  classical
  induction k generalizing vertices with
  | zero =>
    have size := P.perm.length_eq
    simp only [List.length_append] at size
    obtain ⟨large,plain | anchors⟩ := trim
    · have rect := G.holes_add_cut P.left P.right
      have cross := G.edgeCountIn_eq_cross_sum P.left P.right P.leftStable P.rightStable
      rw [G.edgeCountIn_perm P.perm] at cross
      change G.edgeCountIn vertices = G.cutEdges P.left P.right at cross
      obtain ⟨seed,C,ll,rr,edges,left,right,order⟩ := P.extend_clean_cut nd avoid (by omega)
      exact ⟨seed,C,ll,rr,edges,left,right,by omega⟩
    · obtain ⟨seed,C,ll,rr,edges,left,right,order⟩ := P.extend_two_clean_cut nd avoid
        (by omega) (by omega)
      exact ⟨seed,C,ll,rr,edges,left,right,by omega⟩
  | succ k ih =>
    by_cases enough : 2 ≤ G.holes P.left P.right
    · obtain ⟨x,xl,y,yr,removed⟩ := G.erase_cut_holes P.left P.right enough
      let L := P.left.erase x
      let R := P.right.erase y
      have smallList : (L ++ R).Sublist (P.left ++ P.right) :=
        List.Sublist.append List.erase_sublist List.erase_sublist
      have stillNd : (L ++ R).Nodup := (P.perm.nodup_iff.mpr nd).sublist smallList
      let Q : G.BipartiteParts (L ++ R) :=
        ⟨L,R,List.Perm.refl _,fun u hu v hv => P.leftStable u (List.mem_of_mem_erase hu) v (List.mem_of_mem_erase hv),
          fun u hu v hv => P.rightStable u (List.mem_of_mem_erase hu) v (List.mem_of_mem_erase hv)⟩
      have a : L.length = P.left.length - 1 := List.length_erase_of_mem xl
      have c : R.length = P.right.length - 1 := List.length_erase_of_mem yr
      apply ih Q stillNd
      change cutTrimCondition L.length R.length (G.holes L R) k
      change G.holes L R + 2 ≤ G.holes P.left P.right at removed
      rw [a,c]
      rcases trim with ⟨large,plain | anchors⟩
      · exact ⟨by omega,Or.inl ⟨by omega,by omega⟩⟩
      · exact ⟨by omega,Or.inr ⟨by omega,by omega⟩⟩
    · have size := P.perm.length_eq
      simp only [List.length_append] at size
      have large : 11 ≤ vertices.length := by have := trim.1; omega
      have small : G.holes P.left P.right + 4 ≤ min P.left.length P.right.length := by
        rcases trim.2 with h | h <;> omega
      have rect := G.holes_add_cut P.left P.right
      have cross := G.edgeCountIn_eq_cross_sum P.left P.right P.leftStable P.rightStable
      rw [G.edgeCountIn_perm P.perm] at cross
      change G.edgeCountIn vertices = G.cutEdges P.left P.right at cross
      obtain ⟨seed,C,ll,rr,edges,left,right,order⟩ := P.extend_clean_cut nd avoid (by omega)
      exact ⟨seed,C,ll,rr,edges,left,right,by omega⟩

private def trimmedRemainderBound (r : Nat) : Nat :=
  (#[57,64,72,80,88,97,107,117,127,138] : Array Nat)[r-16]?.getD 0

private theorem trim_table :
    ∀ a c : Fin 13, 16 ≤ a.val+c.val →
      trimmedRemainderBound (a.val+c.val) < a.val*c.val →
      ∃ k : Fin 13, cutTrimCondition a.val c.val
        (a.val*c.val-(trimmedRemainderBound (a.val+c.val)+1)) k.val := by decide +kernel

private theorem trim_step_table : ∀ r : Fin 26, 17 ≤ r.val →
    r.val * trimmedRemainderBound (r.val-1) / (r.val-2) ≤ trimmedRemainderBound r.val := by
  decide +kernel

private theorem Graph.trimmed_bipartite_budget {G : Graph 33}
    (conn : G.IsTwoConnected) (avoid : ¬G.ContainsC9) (indep : ¬G.HasIndependentSet 13)
    (dense : requiredBlockEdges 33 ≤ G.edgeCount) (R : List (Fin 33)) (nd : R.Nodup)
    (large : 16 ≤ R.length) (bip : (G.induced (inList R)).Bipartite) :
    G.edgeCountIn R ≤ trimmedRemainderBound R.length := by
  classical
  obtain ⟨P⟩ := G.bipartiteParts R nd bip
  have len : P.left.length + P.right.length = R.length := by
    simpa only [List.length_append] using P.perm.length_eq
  obtain ⟨ndL,ndR,_⟩ := List.nodup_append.mp (P.perm.nodup_iff.mpr nd)
  have sides (L : List (Fin 33)) (nodup : L.Nodup)
      (stable : ∀ x ∈ L, ∀ y ∈ L, ¬G.Adj x y) : L.length < 13 := by
    apply Classical.byContradiction
    intro h
    exact indep (G.hasIndependentSet_of_list _ nodup (by omega) stable)
  apply Classical.byContradiction
  intro h
  have count := G.holes_add_cut P.left P.right
  have cross := G.edgeCountIn_eq_cross_sum P.left P.right P.leftStable P.rightStable
  rw [G.edgeCountIn_perm P.perm] at cross
  change G.edgeCountIn R = G.cutEdges P.left P.right at cross
  let a : Fin 13 := ⟨P.left.length,sides _ ndL P.leftStable⟩
  let c : Fin 13 := ⟨P.right.length,sides _ ndR P.rightStable⟩
  have range : 16 ≤ a.val+c.val := by change 16 ≤ P.left.length+P.right.length; omega
  have many : trimmedRemainderBound (a.val+c.val) < a.val*c.val := by
    change trimmedRemainderBound (P.left.length+P.right.length) < P.left.length*P.right.length
    rw [len]
    omega
  obtain ⟨k,cert⟩ := trim_table a c range many
  change cutTrimCondition P.left.length P.right.length
    (P.left.length*P.right.length-(trimmedRemainderBound (P.left.length+P.right.length)+1)) k.val at cert
  rw [len] at cert
  have cert' : cutTrimCondition P.left.length P.right.length (G.holes P.left P.right) k.val := by
    rcases cert with ⟨s,r | r⟩
    · exact ⟨s,Or.inl ⟨r.1,by omega⟩⟩
    · exact ⟨s,Or.inr ⟨r.1,by omega⟩⟩
  obtain ⟨seed,C,ls,rs,edges,left,right,order⟩ := P.find_core_after_trimming avoid k.val nd cert'
  obtain ⟨D,l,r,maximal⟩ := C.exists_maximal_extension
  have small := D.order_le_ten_of_seed seed maximal (fun _ h => l (left h))
    (fun _ h => r (right h)) ls rs edges conn avoid indep dense
  have growLeft := C.left_nodup.length_le_of_subset l
  have growRight := C.right_nodup.length_le_of_subset r
  unfold Graph.AlternatingCore.order at small order
  omega

private theorem Graph.trimmed_remainder_budget {G : Graph 33}
    (conn : G.IsTwoConnected) (avoid : ¬G.ContainsC9) (indep : ¬G.HasIndependentSet 13)
    (dense : requiredBlockEdges 33 ≤ G.edgeCount) (R : List (Fin 33)) (nd : R.Nodup)
    (large : 16 ≤ R.length) (small : R.length ≤ 25) :
    G.edgeCountIn R ≤ trimmedRemainderBound R.length := by
  generalize hlen : R.length = m
  have lo : 16 ≤ m := hlen ▸ large
  have hi : m ≤ 25 := hlen ▸ small
  clear large small
  induction m using Nat.strongRecOn generalizing R with
  | ind m ih =>
    by_cases bip : (G.induced (inList R)).Bipartite
    · rw [← hlen]
      exact G.trimmed_bipartite_budget conn avoid indep dense R nd (by omega) bip
    by_cases base : m = 16
    · let H := G.induced (inList R)
      have eEq : H.edgeCount = G.edgeCountIn R := G.edgeCount_induced_by_list R nd
      have baseSize : R.length = 16 := hlen.trans base
      have noCycle : ¬H.ContainsC9 := fun h =>
        avoid (G.containsC9_of_induced _ (inList_injective R nd) h)
      have ecap : H.edgeCount ≤ 57 := by
        by_cases long : H.HasLongCycle
        · apply Classical.byContradiction
          intro h
          exact noCycle (brandtNineThrough19 _ H (by omega) bip long (by
            have threshold : brandtThreshold R.length = 57 := by rw [baseSize]; decide
            omega))
        · have short (n : Nat) (hn : n = 16) (H : Graph n) (hc : ¬H.HasLongCycle) :
              H.edgeCount ≤ 57 := by
            subst n
            exact H.edgeCount_le_densityBound16_of_no_long_cycle hc
          exact short _ baseSize H long
      rw [eEq] at ecap
      rw [base]
      exact ecap
    have peel := G.average_degree_budget R (by omega) (trimmedRemainderBound (m-1)) (fun x hx => by
      have size : (R.erase x).length = m-1 := by rw [List.length_erase_of_mem hx,hlen]
      exact ih (m-1) (by omega) _ (nd.erase _) size (by omega) (by omega))
    rw [hlen] at peel
    let i : Fin 26 := ⟨m,by omega⟩
    have inRange : 17 ≤ i.val := by change 17 ≤ m; omega
    exact Nat.le_trans peel (trim_step_table i inRange)

/-- The sole remaining induced-biclique case in the dense-block argument.
Every finite comparison is checked by Lean's kernel. -/
theorem Graph.no_inducedK44_at33 {G : Graph n} (order : n = 33)
    (conn : G.IsTwoConnected) (avoid : ¬G.ContainsC9) (indep : ¬G.HasIndependentSet 13)
    (dense : requiredBlockEdges n ≤ G.edgeCount) : ¬G.ContainsInducedK44 := by
  subst n
  apply G.no_inducedK44_at33_of_remainder_bounds conn avoid indep dense
  intro R nd
  have cap (m : Nat) (size : R.length = m) (large : 16 ≤ m) (small : m ≤ 25) :
      G.edgeCountIn R ≤ trimmedRemainderBound m := by
    rw [← size]
    exact G.trimmed_remainder_budget conn avoid indep dense R nd (by omega) (by omega)
  exact ⟨fun h => cap 25 h (by decide) (by decide),
    fun h => Nat.le_trans (cap 24 h (by decide) (by decide)) (by decide),
    fun h => cap 23 h (by decide) (by decide)⟩

#print axioms Graph.no_inducedK44_at33

#print axioms Graph.no_inducedK44_at33_of_remainder_bounds

#print axioms Graph.inducedK44_layer_orders_at33

#print axioms Graph.no_inducedK44_at32
#print axioms Graph.inducedK44_reduced_orders_at33

end RamseyC9
