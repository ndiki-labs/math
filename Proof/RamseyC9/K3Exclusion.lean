module
import all RamseyC9.K4Exclusion

/-!
In the last Ramsey case, a triangle has at least 19 incident edges to the
exterior. Each exterior vertex has at most two triangle neighbours and
therefore has at least six exterior neighbours. The short-ear and induced
path arguments reduce the remaining cases to the eight-vertex kernels of
answer-51. Kernel checks validate the finite profile exclusions and their
coverage.
-/

namespace RamseyC9

theorem AttachmentFrame.triangle_cut {G : Graph n} {f : Fin 3 → Fin n}
    (A : AttachmentFrame f) (lo : 23 ≤ n) (dense : densityBound n < G.edgeCount)
    (minimal : ∀ (m : Nat) (p : Fin m → Fin n), 16 ≤ m → m < n →
      Function.Injective p → (G.induced p).edgeCount ≤ densityBound m) :
    19 ≤ A.cut G := by
  have size := A.size
  have lower := A.density_cut G dense minimal (by omega) (by decide)
  rw [ite_eq_right (by omega : A.out.length ≠ 16)] at lower
  have cap (x : Fin n) (hx : x ∈ labelList f) : G.degreeIn (labelList f) x ≤ 2 := by
    simpa [labelList] using G.degreeIn_le_pred_length hx
  have rowBudget := sum_bounded cap
  rw [G.degree_sum] at rowBudget
  have len : (labelList f).length = 3 := by simp [labelList]
  rw [len] at rowBudget
  omega

theorem AttachmentFrame.triangle_contact_le_two {G : Graph n} {f : Fin 3 → Fin n}
    (A : AttachmentFrame f) (clique : ∀ i j, i ≠ j → G.Adj (f i) (f j))
    (noFour : ¬ G.ContainsClique 4) {x : Fin n} (hx : x ∈ A.out) :
    G.degreeIn (labelList f) x ≤ 2 := by
  classical
  obtain ⟨j,missing⟩ : ∃ j, ¬ G.Adj x (f j) := by
    apply Classical.byContradiction
    intro no
    exact noFour (G.contains_clique_of_complete_attachment f A.injective clique x
      (fun j => (A.fresh x hx j).symm) (fun j => by
        apply Classical.byContradiction
        exact fun bad => no ⟨j,bad⟩))
  have nd : ((List.finRange 3).filter (fun i => decide (G.Adj x (f i)))).Nodup := (List.nodup_finRange 3).filter _
  have cap := nd.length_le_of_subset
    (show (List.finRange 3).filter (fun i => decide (G.Adj x (f i))) ⊆
          (List.finRange 3).filter (fun i => decide (i ≠ j)) from fun i hi =>
      List.mem_filter.mpr ⟨List.mem_finRange _,decide_eq_true (fun e =>
        missing (e ▸ of_decide_eq_true (List.mem_filter.mp hi).2))⟩)
  have all : ∀ j : Fin 3, ((List.finRange 3).filter (fun i => decide (i ≠ j))).length = 2 := by decide
  rw [all j] at cap
  unfold Graph.degreeIn labelList
  rw [List.countP_map,List.countP_eq_length_filter]
  exact cap

theorem AttachmentFrame.triangle_exterior_degree {G : Graph n} {f : Fin 3 → Fin n}
    (A : AttachmentFrame f) (clique : ∀ i j, i ≠ j → G.Adj (f i) (f j))
    (noFour : ¬ G.ContainsClique 4) (degree : ∀ x, 8 ≤ G.degreeIn (List.finRange n) x)
    (x : Fin n) (hx : x ∈ A.out) : 6 ≤ G.degreeIn A.out x := by
  have d := degree x
  rw [A.degree_split] at d
  have cap := A.triangle_contact_le_two clique noFour hx
  omega

private theorem AttachmentFrame.no_triangle_long_ear {G : Graph n} {f : Fin 3 → Fin n}
    (A : AttachmentFrame f) (clique : ∀ i j, i ≠ j → G.Adj (f i) (f j))
    (avoid : ¬ G.ContainsC9) {d : Nat} (low : 5 ≤ d) (high : d ≤ 6) :
    ¬ A.HasEarPath G d := by
  rintro ⟨x,y,i,j,diff,xi,yj,P,inside⟩
  obtain ⟨ear,fresh⟩ := G.attach_exterior_path f A.injective diff P
    (fun v k => A.fresh _ (inside v) k) (G.symmetric xi) yj
  exact avoid (G.containsC9_of_clique_ear f A.injective clique diff
    (by omega) (by omega) (by omega) ear fresh)

private theorem triangle_contact_budget {α : Type} (xs : List α) (q : α → Nat)
    (cap : ∀ x ∈ xs, q x ≤ 2) :
    (xs.map q).sum + (xs.filter (fun x => decide (q x = 0))).length =
      xs.length + (xs.filter (fun x => decide (2 ≤ q x))).length := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    have top := cap x (List.mem_cons_self ..)
    have h := ih (fun y hy => cap y (List.mem_cons_of_mem _ hy))
    have three : q x = 0 ∨ q x = 1 ∨ q x = 2 := by omega
    rcases three with h | h | h <;> simp [h] <;> omega

/-- When the lengths 2–6 are absent, doubly marked vertices require
disjoint reserves of six unmarked vertices. -/
private theorem AttachmentFrame.triangle_unmarked_bound {G : Graph n} {f : Fin 3 → Fin n}
    (A : AttachmentFrame f) (hi : n ≤ 33)
    (clique : ∀ i j, i ≠ j → G.Adj (f i) (f j)) (noFour : ¬ G.ContainsClique 4)
    (degree : ∀ x, 8 ≤ G.degreeIn (List.finRange n) x)
    (cut : 19 ≤ A.cut G)
    (absent : ∀ d, 2 ≤ d → d ≤ 6 → ¬ A.HasEarPath G d) :
    (A.out.filter (fun x => decide (G.degreeIn (labelList f) x = 0))).length ≤ 13 := by
  classical
  let R := A.out
  let q := G.degreeIn (labelList f)
  let D := R.filter (fun x => decide (2 ≤ q x))
  let Z := R.filter (fun x => decide (q x = 0))
  have dMem (x : Fin n) : x ∈ D ↔ x ∈ R ∧ 2 ≤ q x := by simp [D]
  have zMem (x : Fin n) : x ∈ Z ↔ x ∈ R ∧ q x = 0 := by simp [Z]
  have dSub : D ⊆ R := fun x hx => ((dMem x).mp hx).1
  have zSub : Z ⊆ R := fun x hx => ((zMem x).mp hx).1
  have fromDouble (x : Fin n) (hx : x ∈ D) (z : Fin n) (pos : 0 < q z)
      (d : Nat) (low : 2 ≤ d) (high : d ≤ 6) : ¬ G.HasPathIn d x z R := by
    intro path
    obtain ⟨j,zj⟩ := A.contact_of_positive pos
    obtain ⟨i,ij,xi⟩ := A.different_contact_of_double ((dMem x).mp hx).2 j
    exact absent d low high ⟨x,z,i,j,ij,xi,zj,path⟩
  have fewD (x : Fin n) (hx : x ∈ R) : G.degreeIn D x ≤ 1 := by
    apply degree_le_one_of_unique (A.nodup.filter _)
    intro y hy z hz xy xz
    by_cases eq : y = z
    · exact eq
    · have pos := ((dMem z).mp hz).2
      exact (fromDouble y hy z (by omega) 2 (by decide) (by decide)
        (G.pathIn_two eq (G.symmetric xy) xz (dSub hy) hx (dSub hz))).elim
  have chosen (x : Fin n) (hx : x ∈ D) :
      ∃ y ∈ R, y ∉ D ∧ G.Adj x y ∧ 7 ≤ G.degreeIn R y := by
    have nD := fewD x (dSub hx)
    have nR := A.triangle_exterior_degree clique noFour degree x (dSub hx)
    obtain ⟨y,hy,e,outside⟩ := G.neighbour_outside_given_list A.nodup
      (D.filter (fun y => decide (G.Adj x y))) (x := x) (by
        rw [← List.countP_eq_length_filter]
        change G.degreeIn D x < G.degreeIn R x
        change 6 ≤ G.degreeIn R x at nR
        omega)
    have noD : y ∉ D := fun h => outside (List.mem_filter.mpr ⟨h,decide_eq_true e⟩)
    have small : ¬ 2 ≤ q y := fun h => noD ((dMem y).mpr ⟨hy,h⟩)
    have b := degree y
    rw [A.degree_split] at b
    change 8 ≤ G.degreeIn R y + q y at b
    exact ⟨y,hy,noD,e,by omega⟩
  have reserves := G.six_empty_neighbours_per_multiple A.nodup (A.nodup.filter _) dSub zSub
    (by intro x hx hz; have a := ((dMem x).mp hx).2; have b := ((zMem x).mp hz).2; omega)
    chosen (fun x hx y hy noZ =>
      fromDouble x hx y (Nat.pos_of_ne_zero fun z => noZ ((zMem y).mpr ⟨hy,z⟩)) 2 (by decide) (by decide))
    (fun x hx y hy => fromDouble x hx y
      (Nat.lt_of_lt_of_le (by decide) ((dMem y).mp hy).2) 4 (by decide) (by decide))
  change 6 * D.length ≤ Z.length at reserves
  have budget := triangle_contact_budget R q (fun x hx => A.triangle_contact_le_two clique noFour hx)
  change A.cut G + Z.length = R.length + D.length at budget
  have size := A.size
  change 3 + R.length = n at size
  change Z.length ≤ 13
  omega

private theorem AttachmentFrame.mem_out_iff {f : Fin m → Fin n} (A : AttachmentFrame f) (x : Fin n) :
    x ∈ A.out ↔ x ∉ labelList f := by
  refine ⟨?_,?_⟩
  · intro h l
    obtain ⟨i,_,eq⟩ := List.mem_map.mp l
    exact A.fresh x h i eq.symm
  · intro h
    have all := A.partition.mem_iff.mp (List.mem_finRange x)
    exact (List.mem_append.mp all).resolve_right h

private theorem triangle_degree_zero_iff {G : Graph n} {f : Fin m → Fin n}
    (x : Fin n) : G.degreeIn (labelList f) x = 0 ↔ ∀ i, ¬ G.Adj x (f i) := by
  classical
  rw [Graph.degreeIn,List.countP_eq_zero]
  constructor
  · intro h i a
    exact h _ (List.mem_map.mpr ⟨i,List.mem_finRange _,rfl⟩) (decide_eq_true a)
  · intro h y test
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp test
    exact fun e => h i (of_decide_eq_true e)


private theorem AttachmentFrame.no_triangle_without_short_ear {G : Graph n} {f : Fin 3 → Fin n}
    (A : AttachmentFrame f) (lo : 23 ≤ n) (hi : n ≤ 33) (connected : G.IsThreeConnected)
    (clique : ∀ i j, i ≠ j → G.Adj (f i) (f j)) (noFour : ¬ G.ContainsClique 4)
    (degree : ∀ x, 8 ≤ G.degreeIn (List.finRange n) x) (cut : 19 ≤ A.cut G)
    (absent : ∀ d, 1 ≤ d → d ≤ 6 → ¬ A.HasEarPath G d) : False := by
  classical
  let core := labelList f
  let R := A.out
  let q := G.degreeIn core
  let Z := R.filter (fun x => decide (q x = 0))
  have size := A.size
  have memCore (i : Fin 3) : f i ∈ core := List.mem_map.mpr ⟨i,List.mem_finRange _,rfl⟩
  have outs (x : Fin n) : x ∈ R ↔ x ∉ core := A.mem_out_iff x
  have ndC : core.Nodup := (List.nodup_finRange 3).map f (fun a b ne e => ne (A.injective e))
  have zMem (x : Fin n) : x ∈ Z ↔ x ∈ R ∧ q x = 0 := by simp [Z]
  have top : Z.length ≤ 13 := A.triangle_unmarked_bound hi clique noFour degree cut
    (fun d low high => absent d (by omega) high)
  obtain ⟨x,hx⟩ : ∃ x, x ∈ R := by
    cases h : R with
    | nil => change 3 + R.length = n at size; rw [h] at size; simp at size; omega
    | cons x xs => exact ⟨x,by simp⟩
  obtain ⟨y,hy,xy,_⟩ := G.neighbour_outside_given_list A.nodup [] (x := x) (by
    have bound := A.triangle_exterior_degree clique noFour degree x hx
    simp only [List.length_nil]
    omega)
  obtain ⟨S⟩ := G.exists_shortest_attachment_path core connected.isTwoConnected (memCore 0) (memCore 1)
    (fun e => (by decide : (0 : Fin 3) ≠ 1) (A.injective e)) ((outs x).mp hx) ((outs y).mp hy) xy
  have long : 7 ≤ S.length := by
    by_cases h : S.length ≤ 6
    · obtain ⟨i,_,he⟩ := List.mem_map.mp S.left_mem
      obtain ⟨j,_,hf⟩ := List.mem_map.mp S.right_mem
      exact (absent S.length S.positive h ⟨S.start,S.finish,i,j,
        fun eq => S.labels_distinct (he.symm.trans (eq ▸ hf)),he.symm ▸ S.left_edge,
        hf.symm ▸ S.right_edge,S.path,fun k => (outs _).mpr (S.exterior k)⟩).elim
    · omega
  let idx (j : Fin (S.length-3)) : Fin (S.length+1) := ⟨j.val+2,by have := j.isLt; omega⟩
  let M := labelList (S.path.vertex ∘ idx)
  let W := Z.filter (fun w => decide (w ∉ S.path.vertexList))
  let I := labelList (fun (j : Fin (S.length-1)) =>
    S.path.vertex ⟨j.val+1,by have := j.isLt; omega⟩)
  have zOf {i : Fin (S.length+1)} (low : 0 < i.val) (high : i.val < S.length) :
      S.path.vertex i ∈ Z := (zMem _).mpr ⟨(outs _).mpr (S.exterior i),
        (triangle_degree_zero_iff (S.path.vertex i)).mpr (fun j e => S.no_internal_attachment low high (memCore j) e)⟩
  have ndI : I.Nodup := (List.nodup_finRange (S.length-1)).map _ (fun i j ne e => ne (Fin.ext (by
    have h := congrArg (fun k : Fin (S.length+1) => k.val) (S.path.injective e)
    change i.val+1 = j.val+1 at h
    omega)))
  have dis (a : Fin n) (ha : a ∈ I) : a ∉ W := by
    obtain ⟨j,_,rfl⟩ := List.mem_map.mp ha
    intro w
    exact (of_decide_eq_true (List.mem_filter.mp w).2) (List.mem_map.mpr ⟨_,List.mem_finRange _,rfl⟩)
  have wSmall : I.length + W.length ≤ Z.length := by
    have nd : (I ++ W).Nodup := List.nodup_append.mpr ⟨ndI,(A.nodup.filter _).filter _,fun a ha b hb e =>
      dis a ha (e.symm ▸ hb)⟩
    have sub : I ++ W ⊆ Z := by
      intro a ha
      rcases List.mem_append.mp ha with left | right
      · obtain ⟨i,_,rfl⟩ := List.mem_map.mp left
        let k : Fin (S.length+1) := ⟨i.val+1,by have := i.isLt; omega⟩
        exact zOf (i := k) (by change 0 < i.val+1; omega)
          (by change i.val+1 < S.length; have := i.isLt; omega)
      · exact (List.mem_filter.mp right).1
    simpa only [List.length_append] using nd.length_le_of_subset sub
  have allLow (u : Fin n) (hu : u ∈ M) : 6 ≤ G.degreeIn W u := by
    obtain ⟨j,_,rfl⟩ := List.mem_map.mp hu
    let i := idx j
    have place : 2 ≤ i.val ∧ i.val + 2 ≤ S.length := by
      dsimp [i,idx]
      have := j.isLt
      omega
    have zero := ((zMem _).mp (zOf (i := i) (by omega) (by omega))).2
    have dr := degree (S.path.vertex i)
    rw [A.degree_split] at dr
    change 8 ≤ G.degreeIn R (S.path.vertex i) + q (S.path.vertex i) at dr
    let near : List (Fin (S.length+1)) := [⟨i.val-1,by omega⟩,⟨i.val+1,by omega⟩]
    have pathCap : G.degreeIn S.path.vertexList (S.path.vertex i) ≤ 2 := by
      apply Nat.le_trans (S.contact_count (labels := near) ?_) (Nat.le_refl 2)
      intro k ik
      have a := S.no_chord ik
      have b := S.no_chord (G.symmetric ik)
      have ne : i.val ≠ k.val := fun e => G.loopless _ ((Fin.ext e : i = k) ▸ ik)
      have pick : k.val = i.val-1 ∨ k.val = i.val+1 := by omega
      rcases pick with x | x
      · exact List.mem_cons.mpr (Or.inl (Fin.ext x))
      · exact List.mem_cons.mpr (Or.inr (List.mem_singleton.mpr (Fin.ext x)))
    have cap' :=
      G.degreeIn_le_of_subset (xs := R.filter (fun v => decide (G.Adj (S.path.vertex i) v)))
        (ys := S.path.vertexList ++ W) (A.nodup.filter _) (by
          intro w hw
          have e := of_decide_eq_true (List.mem_filter.mp hw).2
          have mem := (List.mem_filter.mp hw).1
          by_cases p : w ∈ S.path.vertexList
          · exact List.mem_append_left _ p
          · apply List.mem_append_right
            apply List.mem_filter.mpr
            refine ⟨(zMem w).mpr ⟨mem,?_⟩,decide_eq_true p⟩
            apply Nat.eq_zero_of_not_pos
            intro pos
            obtain ⟨t,wt⟩ := A.contact_of_positive pos
            have fresh (k) : S.path.vertex k ≠ w := fun eq => p (List.mem_map.mpr ⟨k,List.mem_finRange _,eq⟩)
            by_cases diff : S.left ≠ f t
            · have a := S.distance_from_left ((outs w).mp mem) fresh (memCore t) diff wt e
              omega
            · have same : S.left = f t := Classical.byContradiction diff
              have a := S.distance_from_right ((outs w).mp mem) fresh (memCore t)
                (fun e => S.labels_distinct (same.trans e.symm)) wt e
              omega) (S.path.vertex i)
    have cap : G.degreeIn R (S.path.vertex i) ≤ G.degreeIn (S.path.vertexList ++ W) (S.path.vertex i) := by
      rw [degree_eq_filter (fun v => decide (G.Adj (S.path.vertex i) v))
        (fun _ _ e => decide_eq_true e)]
      exact cap'
    rw [G.degreeIn_append] at cap
    change 6 ≤ G.degreeIn W (S.path.vertex i)
    omega
  have allHigh (w : Fin n) (hw : w ∈ W) : G.degreeIn M w ≤ 3 := by
    have mem := List.mem_filter.mp hw
    have hz := (zMem w).mp mem.1
    have noP : w ∉ S.path.vertexList := of_decide_eq_true mem.2
    have fresh (k) : S.path.vertex k ≠ w := fun e => noP (List.mem_map.mpr ⟨k,List.mem_finRange _,e⟩)
    have bound := S.degree_to_core_and_path ndC (by omega) ((outs w).mp hz.1) fresh
    rw [G.degreeIn_append] at bound
    have hzero := hz.2
    change G.degreeIn S.path.vertexList w + q w ≤ max 3 (q w) at bound
    rw [hzero] at bound
    have ndM : M.Nodup := (List.nodup_finRange (S.length-3)).map _ (fun i j ne e =>
      ne (Fin.ext (by
        have h := congrArg (fun k : Fin (S.length+1) => k.val) (S.path.injective e)
        change i.val+2 = j.val+2 at h
        omega)))
    have sub : M ⊆ S.path.vertexList := by
      intro u hu
      obtain ⟨i,_,rfl⟩ := List.mem_map.mp hu
      exact List.mem_map.mpr ⟨idx i,List.mem_finRange _,rfl⟩
    have le := G.degreeIn_le_of_subset ndM sub w
    omega
  have below := sum_bounded allHigh
  have above := sum_le_pointwise M (fun _ => 6) (G.degreeIn W) allLow
  have const : (M.map (fun _ => 6)).sum = 6 * M.length := by
    induction M with
    | nil => simp
    | cons x xs ih => simp [ih]; omega
  rw [const,cut_sum_comm] at above
  have mLen : M.length = S.length - 3 := by simp [M,labelList]
  have iLen : I.length = S.length - 1 := by simp [I,labelList]
  omega


private def AttachmentFrame.noMediumEar {f : Fin 3 → Fin n} (A : AttachmentFrame f)
    (G : Graph n) : Prop := ∀ d, 2 ≤ d → d ≤ 6 → ¬ A.HasEarPath G d

private theorem distinct_attachments_conflict {G : Graph n} {f : Fin 3 → Fin n}
    {A : AttachmentFrame f} (absent : A.noMediumEar G) {x y : Fin n} {d : Nat}
    (lo : 2 ≤ d) (hi : d ≤ 6) (P : G.HasPathIn d x y A.out) {i j : Fin 3}
    (xi : G.Adj x (f i)) (yj : G.Adj y (f j)) : i = j := by
  apply Classical.byContradiction
  intro ne
  exact absent d lo hi ⟨x,y,i,j,ne,xi,yj,P⟩

private theorem three_disjoint_degree_bound {G : Graph n} {Z : List (Fin n)}
    (nd : Z.Nodup) (a b c : Fin n)
    (ab : ∀ w ∈ Z, G.Adj a w → G.Adj b w → False)
    (ac : ∀ w ∈ Z, G.Adj a w → G.Adj c w → False)
    (bc : ∀ w ∈ Z, G.Adj b w → G.Adj c w → False) :
    G.degreeIn Z a + G.degreeIn Z b + G.degreeIn Z c ≤ Z.length := by
  classical
  let N x := Z.filter (fun w => decide (G.Adj x w))
  have member (x w : Fin n) : w ∈ N x ↔ w ∈ Z ∧ G.Adj x w := by simp [N]
  have dis {x y : Fin n} (h : ∀ w ∈ Z, G.Adj x w → G.Adj y w → False) :
      ∀ u ∈ N x, ∀ v ∈ N y, u ≠ v := by
    intro u hu v hv e
    subst v
    exact h u ((member _ _).mp hu).1 ((member _ _).mp hu).2 ((member _ _).mp hv).2
  have top : ((N a ++ N b) ++ N c).Nodup := List.nodup_append.mpr
    ⟨List.nodup_append.mpr ⟨nd.filter _,nd.filter _,dis ab⟩,nd.filter _,by
      intro u hu v hv
      rcases List.mem_append.mp hu with h | h
      · exact dis ac u h v hv
      · exact dis bc u h v hv⟩
  have sub : (N a ++ N b) ++ N c ⊆ Z := by
    intro u hu
    rcases List.mem_append.mp hu with h | h
    · rcases List.mem_append.mp h with h | h
      · exact ((member _ _).mp h).1
      · exact ((member _ _).mp h).1
    · exact ((member _ _).mp h).1
  simpa only [N,List.length_append,Graph.degreeIn,List.countP_eq_length_filter] using
    top.length_le_of_subset sub

/-- An edge joining different triangle labels has no second marked
neighbour at either end. The degree and cut bounds exclude a star of
two marked leaves by counting disjoint unmarked neighbourhoods. -/
private theorem AttachmentFrame.cross_edge_pure {G : Graph n} {f : Fin 3 → Fin n}
    (A : AttachmentFrame f) (absent : A.noMediumEar G)
    (degree : ∀ x, 8 ≤ G.degreeIn (List.finRange n) x)
    (outDegree : ∀ x ∈ A.out, 6 ≤ G.degreeIn A.out x)
    (Z : List (Fin n)) (ndZ : Z.Nodup) (bound : Z.length ≤ 13)
    (zMem : ∀ x, x ∈ Z ↔ x ∈ A.out ∧ G.degreeIn (labelList f) x = 0)
    {x y : Fin n} (hx : x ∈ A.out) (hy : y ∈ A.out) (xy : G.Adj x y)
    {i j : Fin 3} (ij : i ≠ j) (xi : G.Adj x (f i)) (yj : G.Adj y (f j))
    {z : Fin n} (hz : z ∈ A.out) (xz : G.Adj x z) (zy : z ≠ y) : z ∈ Z := by
  classical
  let R := A.out
  let q := G.degreeIn (labelList f)
  have marked (v : Fin n) (hv : v ∈ R) (outside : v ∉ Z) : ∃ k, G.Adj v (f k) :=
    A.contact_of_positive (Nat.pos_of_ne_zero (fun e => outside ((zMem v).mpr ⟨hv,e⟩)))
  apply Classical.byContradiction
  intro zNo
  obtain ⟨k,zk⟩ := marked z hz zNo
  have yzK : j = k := distinct_attachments_conflict absent (by decide) (by decide)
    (G.pathIn_two zy.symm (G.symmetric xy) xz hy hx hz) yj zk
  have zj : G.Adj z (f j) := yzK.symm ▸ zk
  have neq (v : Fin n) (hv : v ∈ Z) {w : Fin n} {k : Fin 3} (wk : G.Adj w (f k)) : v ≠ w :=
    fun e => (triangle_degree_zero_iff v).mp ((zMem v).mp hv).2 k (e.symm ▸ wk)
  have leafMark {v : Fin n} (hv : v ∈ R) (xv : G.Adj x v) (mark : v ∉ Z) :
      G.Adj v (f j) ∧ ∀ k, G.Adj v (f k) → k = j := by
    obtain ⟨k,vk⟩ := marked v hv mark
    by_cases eq : v = y
    · subst v
      exact ⟨yj,fun t vt => distinct_attachments_conflict absent (by decide) (by decide)
        (G.pathIn_two zy.symm (G.symmetric xy) xz hy hx hz) vt zj⟩
    · have unique (t : Fin 3) (vt : G.Adj v (f t)) : t = j :=
        distinct_attachments_conflict absent (by decide) (by decide)
          (G.pathIn_two eq (G.symmetric xv) xy hv hx hy) vt yj
      exact ⟨(unique k vk) ▸ vk,unique⟩
  have leafDeg {v : Fin n} (hv : v ∈ R) (xv : G.Adj x v) (vj : G.Adj v (f j))
      (only : ∀ k, G.Adj v (f k) → k = j) : 6 ≤ G.degreeIn Z v := by
    obtain ⟨s,hs,xs,sj,vs⟩ : ∃ s, s ∈ R ∧ G.Adj x s ∧ G.Adj s (f j) ∧ v ≠ s := by
      by_cases eq : v = y
      · exact ⟨z,hz,xz,zj,fun e => zy (e.symm.trans eq)⟩
      · exact ⟨y,hy,xy,yj,eq⟩
    have one : q v ≤ 1 := by
      let test := (List.finRange 3).filter (fun k => decide (G.Adj v (f k)))
      have nd : test.Nodup := (List.nodup_finRange 3).filter _
      have le := nd.length_le_of_subset (show test ⊆ [j] from fun k h => List.mem_singleton.mpr (only k
          (of_decide_eq_true (List.mem_filter.mp h).2)))
      unfold q Graph.degreeIn labelList
      rw [List.countP_map,List.countP_eq_length_filter]
      exact le
    have allow (w : Fin n) (hw : w ∈ R) (vw : G.Adj v w) : w ∈ Z ∨ w = x := by
      by_cases wx : w = x
      · exact Or.inr wx
      · apply Or.inl
        apply Classical.byContradiction
        intro other
        obtain ⟨t,wt⟩ := marked w hw other
        have it := distinct_attachments_conflict absent (by decide) (by decide)
          (G.pathIn_two (Ne.symm wx) xv vw hx hv hw) xi wt
        have sw : s ≠ w := fun e => ij (it.trans
          ((leafMark hs xs (fun h => neq s h sj rfl)).2 t (e.symm ▸ wt)))
        exact ij (it.trans (distinct_attachments_conflict absent (by decide) (by decide)
          (G.pathIn_three vs.symm sw (Ne.symm wx) (G.symmetric xs) xv vw hs hx hv hw) sj wt).symm)
    have compare' : G.degreeIn R v ≤ G.degreeIn (Z ++ [x]) v := by
      let N := R.filter (fun w => decide (G.Adj v w))
      have e := G.degreeIn_le_of_subset (xs := N) (ys := Z ++ [x]) (A.nodup.filter _)
        (by
          intro w hw
          rcases allow w (List.mem_filter.mp hw).1 (of_decide_eq_true (List.mem_filter.mp hw).2) with a | b
          · exact List.mem_append_left _ a
          · exact List.mem_append_right _ (List.mem_singleton.mpr b)) v
      simpa only [N,Graph.degreeIn,List.countP_eq_length_filter,List.filter_filter,Bool.and_self] using e
    rw [G.degreeIn_append] at compare'
    have small : G.degreeIn [x] v ≤ 1 := List.countP_le_length
    have total := degree v
    rw [A.degree_split] at total
    change 8 ≤ G.degreeIn R v + q v at total
    omega
  have py : y ∉ Z := fun h => neq y h yj rfl
  have yz := leafMark hy xy py
  have zz := leafMark hz xz zNo
  have dy := leafDeg hy xy yz.1 yz.2
  have dz := leafDeg hz xz zz.1 zz.2
  have leavesDis {a b : Fin n} (ha : a ∈ R) (hb : b ∈ R)
      (xa : G.Adj x a) (xb : G.Adj x b) (bj : G.Adj b (f j)) (ab : a ≠ b) :
      ∀ w ∈ Z, G.Adj a w → G.Adj b w → False := by
    intro w hw aw bw
    exact ij (distinct_attachments_conflict absent (by decide) (by decide)
      (G.pathIn_three (neq w hw xi).symm (adj_ne xb) ab xa aw (G.symmetric bw)
        hx ha ((zMem w).mp hw).1 hb) xi bj)
  have centerDis {a : Fin n} (ha : a ∈ R) (xa : G.Adj x a) (aj : G.Adj a (f j)) :
      ∀ w ∈ Z, G.Adj x w → G.Adj a w → False := by
    intro w hw xw aw
    exact ij (distinct_attachments_conflict absent (by decide) (by decide)
      (G.pathIn_two (adj_ne xa) xw (G.symmetric aw) hx ((zMem w).mp hw).1 ha) xi aj)
  have twoLeaves (w : Fin n) (hw : w ∈ R) (xw : G.Adj x w) :
      w ∈ Z ∨ w = y ∨ w = z := by
    by_cases eq : w = y ∨ w = z
    · exact Or.inr eq
    · apply Or.inl
      apply Classical.byContradiction
      intro wNo
      have wj := leafMark hw xw wNo
      have dw := leafDeg hw xw wj.1 wj.2
      have total := three_disjoint_degree_bound ndZ y z w
        (leavesDis hy hz xy xz zj zy.symm)
        (leavesDis hy hw xy xw wj.1 (fun h => eq (Or.inl h.symm)))
        (leavesDis hz hw xz xw wj.1 (fun h => eq (Or.inr h.symm)))
      omega
  have limit' := G.degreeIn_le_of_subset (xs := R.filter (fun w => decide (G.Adj x w)))
    (ys := Z ++ [y,z]) (A.nodup.filter _) (by
      intro w hw
      rcases twoLeaves w (List.mem_filter.mp hw).1 (of_decide_eq_true (List.mem_filter.mp hw).2) with a | a
      · exact List.mem_append_left _ a
      · exact List.mem_append_right _ (by simpa using a)) x
  have limit : G.degreeIn R x ≤ G.degreeIn (Z ++ [y,z]) x := by
    simpa only [Graph.degreeIn,List.countP_eq_length_filter,List.filter_filter,Bool.and_self] using limit'
  rw [G.degreeIn_append] at limit
  have small : G.degreeIn [y,z] x ≤ 2 := List.countP_le_length
  have dx : 6 ≤ G.degreeIn R x := outDegree x hx
  have total := three_disjoint_degree_bound ndZ x y z
    (centerDis hy xy yj) (centerDis hz xz zj) (leavesDis hy hz xy xz zj zy.symm)
  omega


/-- A length-three ear is incompatible with the cut when all longer
short ears have been excluded. -/
private theorem AttachmentFrame.no_triangle_with_only_three_ear {G : Graph n} {f : Fin 3 → Fin n}
    (A : AttachmentFrame f) (hi : n ≤ 33)
    (clique : ∀ i j, i ≠ j → G.Adj (f i) (f j)) (noFour : ¬ G.ContainsClique 4)
    (degree : ∀ x, 8 ≤ G.degreeIn (List.finRange n) x) (cut : 19 ≤ A.cut G)
    (absent : A.noMediumEar G) : ¬ A.HasEarPath G 1 := by
  classical
  rintro ⟨x,y,i,j,ij,xi,yj,P,inside⟩
  have hx : x ∈ A.out := P.first ▸ inside 0
  have hy : y ∈ A.out := P.last ▸ inside 1
  have xy : G.Adj x y := by
    have e := P.consecutive 0
    change G.Adj (P.vertex 0) (P.vertex 1) at e
    have a : P.vertex 0 = x := P.first
    have b : P.vertex 1 = y := P.last
    rw [a,b] at e
    exact e
  let R := A.out
  let q := G.degreeIn (labelList f)
  let Z := R.filter (fun v => decide (q v = 0))
  have ndZ : Z.Nodup := A.nodup.filter _
  have zMem (x : Fin n) : x ∈ Z ↔ x ∈ R ∧ q x = 0 := by simp [Z]
  have bound : Z.length ≤ 13 := A.triangle_unmarked_bound hi clique noFour degree cut absent
  have od := A.triangle_exterior_degree clique noFour degree
  have fresh (v : Fin n) (hz : v ∈ Z) {t : Fin n} {i : Fin 3} (e : G.Adj t (f i)) : v ≠ t :=
    fun h => (triangle_degree_zero_iff v).mp ((zMem v).mp hz).2 i (h.symm ▸ e)
  have countNeighbours {a b : Fin n} (ab : G.Adj a b)
      (pure : ∀ w ∈ R, G.Adj a w → w ≠ b → w ∈ Z) :
      G.degreeIn R a ≤ G.degreeIn Z a + 1 := by
    let ns := R.filter (fun w => decide (G.Adj a w))
    have v := G.degreeIn_le_of_subset (xs := ns) (ys := Z ++ [b]) (A.nodup.filter _)
      (by
        intro w hw
        by_cases e : w = b
        · exact List.mem_append_right _ (List.mem_singleton.mpr e)
        · exact List.mem_append_left _ (pure w (List.mem_filter.mp hw).1
            (of_decide_eq_true (List.mem_filter.mp hw).2) e)) a
    have e : G.degreeIn R a ≤ G.degreeIn (Z ++ [b]) a := by
      simpa only [ns,Graph.degreeIn,List.countP_eq_length_filter,List.filter_filter,Bool.and_self] using v
    rw [G.degreeIn_append] at e
    have cap : G.degreeIn [b] a ≤ 1 := List.countP_le_length
    omega
  have pureX (w : Fin n) (hw : w ∈ R) (xw : G.Adj x w) (wy : w ≠ y) : w ∈ Z :=
    A.cross_edge_pure absent degree od Z ndZ bound zMem hx hy xy ij xi yj hw xw wy
  have pureY (w : Fin n) (hw : w ∈ R) (yw : G.Adj y w) (wx : w ≠ x) : w ∈ Z :=
    A.cross_edge_pure absent degree od Z ndZ bound zMem hy hx (G.symmetric xy) ij.symm yj xi hw yw wx
  let X := Z.filter (fun w => decide (G.Adj x w))
  let Y := Z.filter (fun w => decide (G.Adj y w))
  have xMem (z : Fin n) : z ∈ X ↔ z ∈ Z ∧ G.Adj x z := by simp [X]
  have yMem (z : Fin n) : z ∈ Y ↔ z ∈ Z ∧ G.Adj y z := by simp [Y]
  have xMin : 5 ≤ X.length := by
    have e := countNeighbours xy pureX
    have h : 6 ≤ G.degreeIn R x := od x hx
    have eq : X.length = G.degreeIn Z x := by simp [X,Graph.degreeIn,List.countP_eq_length_filter]
    omega
  have yMin : 5 ≤ Y.length := by
    have e := countNeighbours (G.symmetric xy) pureY
    have h : 6 ≤ G.degreeIn R y := od y hy
    have eq : Y.length = G.degreeIn Z y := by simp [Y,Graph.degreeIn,List.countP_eq_length_filter]
    omega
  have noBoth {z : Fin n} (zx : z ∈ X) (zy : z ∈ Y) : False := by
    have ⟨zz,xz⟩ := (xMem z).mp zx
    exact ij (distinct_attachments_conflict absent (by decide) (by decide)
      (G.pathIn_two (adj_ne xy) xz (G.symmetric ((yMem z).mp zy).2) hx ((zMem z).mp zz).1 hy) xi yj)
  let W := Z.filter (fun z => decide (z ∉ Y))
  have wMem (z : Fin n) : z ∈ W ↔ z ∈ Z ∧ z ∉ Y := by simp [W]
  have xSub : X ⊆ W := fun z zx => (wMem z).mpr ⟨((xMem z).mp zx).1,noBoth zx⟩
  have parts : W.length + Y.length = Z.length := by
    have n : (Z.filter (fun w => !decide (G.Adj y w))) = W := by
      apply List.filter_congr
      intro w hw
      simp [Y,hw]
    rw [← n]
    have h := (List.filter_append_perm (fun w => decide (G.Adj y w)) Z).length_eq
    simpa [Y,Nat.add_comm] using h
  have place {z : Fin n} (zx : z ∈ X) {w : Fin n} (hw : w ∈ R) (zw : G.Adj z w) :
      w ∈ W ∨ w = x := by
    have ⟨zz,xz⟩ := (xMem z).mp zx
    have hz := ((zMem z).mp zz).1
    by_cases wx : w = x
    · exact Or.inr wx
    · apply Or.inl
      have wy : w ≠ y := fun eq => noBoth zx ((yMem z).mpr ⟨zz,eq ▸ G.symmetric zw⟩)
      have wz : w ∈ Z := by
        apply Classical.byContradiction
        intro no
        obtain ⟨k,wk⟩ := A.contact_of_positive (Nat.pos_of_ne_zero (fun e => no ((zMem w).mpr ⟨hw,e⟩)))
        have ik := distinct_attachments_conflict absent (by decide) (by decide)
          (G.pathIn_two (Ne.symm wx) xz zw hx hz hw) xi wk
        have jk := distinct_attachments_conflict absent (by decide) (by decide)
          (G.pathIn_three (fresh z zz yj).symm (Ne.symm wy) (Ne.symm wx) (G.symmetric xy) xz zw hy hx hz hw) yj wk
        exact ij (ik.trans jk.symm)
      apply (wMem w).mpr
      refine ⟨wz,fun wy' => ?_⟩
      exact ij (distinct_attachments_conflict absent (by decide) (by decide)
        (G.pathIn_three (Ne.symm wx) (adj_ne xy) (fresh z zz yj) xz zw (G.symmetric ((yMem w).mp wy').2)
          hx hz hw hy) xi yj)
  have degrees (z : Fin n) (zx : z ∈ X) : 7 ≤ G.degreeIn W z := by
    have zz := ((xMem z).mp zx).1
    have dz := degree z
    rw [A.degree_split] at dz
    change 8 ≤ G.degreeIn R z + q z at dz
    rw [((zMem z).mp zz).2,Nat.add_zero] at dz
    let ns := R.filter (fun w => decide (G.Adj z w))
    have le := G.degreeIn_le_of_subset (xs := ns) (ys := W ++ [x]) (A.nodup.filter _)
      (by
        intro w hw
        rcases place zx (List.mem_filter.mp hw).1 (of_decide_eq_true (List.mem_filter.mp hw).2) with p | p
        · exact List.mem_append_left _ p
        · exact List.mem_append_right _ (List.mem_singleton.mpr p)) z
    have compare : G.degreeIn R z ≤ G.degreeIn (W ++ [x]) z := by
      simpa only [ns,Graph.degreeIn,List.countP_eq_length_filter,List.filter_filter,Bool.and_self] using le
    rw [G.degreeIn_append] at compare
    have cap : G.degreeIn [x] z ≤ 1 := List.countP_le_length
    omega
  have wBound : W.length ≤ 8 := by omega
  have complete : ∀ z ∈ X, ∀ w ∈ X, z ≠ w → G.Adj z w := by
    intro z zx w wx diff
    apply Classical.byContradiction
    intro missing
    let sub := W.filter (fun t => decide (t ≠ w))
    have perm : (sub ++ (W.filter (fun t => decide (t = w)))).Perm W := by
      have v := List.filter_append_perm (fun t => decide (t ≠ w)) W
      have eq : (fun t => !decide (t ≠ w)) = (fun t => decide (t = w)) := by
        funext t
        by_cases e : t = w <;> simp [e]
      simpa only [sub,eq] using v
    have e := perm.length_eq
    have mem : w ∈ W.filter (fun t => decide (t = w)) :=
      List.mem_filter.mpr ⟨xSub wx,by simp⟩
    have atLeast : 1 ≤ (W.filter (fun t => decide (t = w))).length :=
      (by simp : ([w] : List (Fin n)).Nodup).length_le_of_subset
        (fun t ht => (List.mem_singleton.mp ht).symm ▸ mem)
    have upper := G.degreeIn_le_pred_length (xs := sub)
      (show z ∈ sub from List.mem_filter.mpr ⟨xSub zx,decide_eq_true diff⟩)
    have cmp : G.degreeIn W z = G.degreeIn sub z :=
      degree_eq_filter (fun t => decide (t ≠ w)) (fun t _ e =>
        decide_eq_true (fun h => missing (h ▸ e)))
    have g := degrees z zx
    rw [cmp] at g
    rw [List.length_append] at e
    omega
  let c (i : Fin 4) := inList X (i.castLE (by omega))
  have cinj : Function.Injective c := fun _ _ he =>
    Fin.ext (congrArg (fun i : Fin X.length => i.val) (inList_injective X (ndZ.filter _) he))
  have cmem (i : Fin 4) : c i ∈ X := List.getElem_mem _
  exact noFour ⟨c,cinj,fun a b ab => complete _ (cmem a) _ (cmem b) (fun e => ab (cinj e))⟩


private def firstThree (m : Nat) (wide : 3 ≤ m) : Fin 3 → Fin m := fun i => i.castLE wide

private def triangleEarTest {m : Nat} (wide : 3 ≤ m)
    (edge : Fin m → Fin m → Bool) (largest : Nat) : Bool :=
  let labels := firstThree m wide
  let forbidden := labelList labels
  (List.finRange 3).any fun a => (List.finRange 3).any fun b =>
    decide (a ≠ b) && (List.range 5).any fun d =>
      decide (largest < d) && (List.finRange m).any fun x =>
        edge (labels a) x && searchPath edge (fun y => edge y (labels b)) d x forbidden

private def NoLargerTriangleEar (G : Graph n) (f : Fin 3 → Fin n) (largest : Nat) : Prop :=
  ∀ {x y : Fin n} {a b : Fin 3} {d : Nat}, largest < d → d ≤ 4 →
    a ≠ b → G.Adj x (f a) → G.Adj y (f b) →
    ∀ P : G.SimplePath d x y, (∀ i j, P.vertex i ≠ f j) → False

private theorem triangleEarTest_sound {G : Graph n} {m : Nat} (wide : 3 ≤ m)
    (f : Fin m → Fin n) (inj : Function.Injective f) (edge : Fin m → Fin m → Bool)
    (keep : ∀ i j, edge i j = true → G.Adj (f i) (f j)) (largest : Nat)
    (absent : NoLargerTriangleEar G (f ∘ firstThree m wide) largest)
    (test : triangleEarTest wide edge largest = true) : False := by
  obtain ⟨a,_,ha⟩ := List.any_eq_true.mp test
  obtain ⟨b,_,hb⟩ := List.any_eq_true.mp ha
  obtain ⟨ab,tail⟩ := Bool.and_eq_true_iff.mp hb
  obtain ⟨d,hd,hh⟩ := List.any_eq_true.mp tail
  obtain ⟨big,find⟩ := Bool.and_eq_true_iff.mp hh
  obtain ⟨x,_,hit⟩ := List.any_eq_true.mp find
  obtain ⟨ax,path⟩ := Bool.and_eq_true_iff.mp hit
  obtain ⟨y,yb,P,out⟩ := searchPath_sound f inj keep _ _ _ _ path
  exact absent (of_decide_eq_true big) (by have := List.mem_range.mp hd; omega)
    (of_decide_eq_true ab) (G.symmetric (keep _ _ ax)) (keep _ _ yb) P (by
      intro i j same
      obtain ⟨z,nz,e⟩ := out i
      exact nz (List.mem_map.mpr ⟨j,List.mem_finRange _,inj (same.symm.trans e)⟩))

private def fourCliqueTest {m : Nat} (edge : Fin m → Fin m → Bool) : Bool :=
  (compatibleSubsets (fun i j => edge i j && edge j i) (List.finRange m)).any
    (fun labels => decide (4 ≤ labels.length))

private theorem fourCliqueTest_sound {G : Graph n} {m : Nat}
    (f : Fin m → Fin n) (inj : Function.Injective f)
    (edge : Fin m → Fin m → Bool) (keep : ∀ i j, edge i j = true → G.Adj (f i) (f j))
    (test : fourCliqueTest edge = true) : G.ContainsClique 4 := by
  obtain ⟨L,mem,cap⟩ := List.any_eq_true.mp test
  obtain ⟨_,nd,pair⟩ := compatibleSubsets_valid _ (List.nodup_finRange m) mem
  let idx (i : Fin 4) := i.castLE (of_decide_eq_true cap)
  let r (i : Fin 4) := inList L (idx i)
  have ri : Function.Injective r := fun _ _ e =>
    Fin.ext (congrArg (fun i : Fin L.length => i.val) (inList_injective L nd e))
  refine ⟨f ∘ r,fun _ _ h => ri (inj h),fun i j ne => ?_⟩
  have diff : i.val ≠ j.val := fun e => ne (Fin.ext e)
  by_cases lt : i.val < j.val
  · have exactEdge := List.pairwise_iff_getElem.mp pair
      (i := i.val) (j := j.val) (idx i).isLt (idx j).isLt lt
    exact keep _ _ (Bool.and_eq_true_iff.mp exactEdge).1
  · have exactEdge := List.pairwise_iff_getElem.mp pair
      (i := j.val) (j := i.val) (idx j).isLt (idx i).isLt (by omega)
    exact keep _ _ (Bool.and_eq_true_iff.mp exactEdge).2

private def nineTest {m : Nat} (edge : Fin m → Fin m → Bool) : Bool :=
  (List.finRange m).any fun i => searchPath edge (edge i) 8 i []

private theorem nineTest_sound {G : Graph n} {m : Nat} (f : Fin m → Fin n)
    (inj : Function.Injective f) (edge : Fin m → Fin m → Bool)
    (keep : ∀ i j, edge i j = true → G.Adj (f i) (f j)) (test : nineTest edge = true) :
    G.ContainsC9 := by
  obtain ⟨i,_,hi⟩ := List.any_eq_true.mp test
  obtain ⟨j,e,P,_⟩ := searchPath_sound f inj keep _ _ _ _ hi
  exact G.containsC9_of_eight_path P (G.symmetric (keep _ _ e))

-- Each length has a 64-bit table indexed by the two endpoint labels.
private def routeBit (rows : List Nat) (d : Nat) (i j : Fin 8) : Bool :=
  decide (d < 5) && (rows[d]?.getD 0).testBit (8*i.val+j.val)

private def routeCheck (edge : Fin 8 → Fin 8 → Bool) (rows : List Nat) : Bool :=
  (List.range 5).all fun d => (List.finRange 8).all fun i => (List.finRange 8).all fun j =>
    !routeBit rows d i j || searchPath edge (fun k => k == j) (7-d) i []

private theorem routeBit_sound {edge : Fin 8 → Fin 8 → Bool} {rows : List Nat}
    (check : routeCheck edge rows = true) {d : Nat} {i j : Fin 8}
    (hit : routeBit rows d i j = true) :
    searchPath edge (fun k => k == j) (7-d) i [] = true := by
  have small : d < 5 := of_decide_eq_true (Bool.and_eq_true_iff.mp hit).1
  have q := List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp check d
    (List.mem_range.mpr small)) i (List.mem_finRange _)) j (List.mem_finRange _)
  rwa [hit,Bool.not_true,Bool.false_or] at q

private def cachedGraphRules (rows : List Nat) : ProfileRules where
  allowed := compatibleSubsets (fun i j => !routeBit rows 0 i j) (List.finRange 8)
  blocked P Q d := P.any (fun i => Q.any (fun j => routeBit rows d i j))

private theorem cachedGraphRules_sound {G : Graph n} {f : Fin 8 → Fin n} (F : AttachmentFrame f)
    (edge : Fin 8 → Fin 8 → Bool) (keep : ∀ i j, edge i j = true → G.Adj (f i) (f j))
    (avoid : ¬ G.ContainsC9) (rows : List Nat) (table : routeCheck edge rows = true) :
    ProfileSound (G := G) F (cachedGraphRules rows) := by
  classical
  have s := graphRules_sound F edge keep avoid
  have path {x y : Fin n} {d : Nat} (small : d < 7) (P : G.HasPathIn d x y F.out)
      {i j : Fin 8} (xi : G.Adj x (f i)) (yj : G.Adj y (f j)) (hit : routeBit rows d i j = true) :
      False := by
    apply s.blockMarked [i] [j] small P
      (fun a h => (List.mem_singleton.mp h).symm ▸ xi)
      (fun a h => (List.mem_singleton.mp h).symm ▸ yj)
    apply List.any_eq_true.mpr
    refine ⟨i,List.mem_finRange _,Bool.and_eq_true_iff.mpr ⟨by simp,?_⟩⟩
    have eq : (fun k : Fin 8 => ([j] : Profile).contains k) = (fun k => k == j) := by
      funext k
      apply Bool.eq_iff_iff.mpr
      simp
    simpa only [eq] using routeBit_sound table hit
  have marked {x y : Fin n} {d : Nat} (P Q : Profile) (sd : d < 7) (p : G.HasPathIn d x y F.out)
      (xP : ∀ i ∈ P, G.Adj x (f i)) (yQ : ∀ j ∈ Q, G.Adj y (f j))
      (hit : (cachedGraphRules rows).blocked P Q d = true) : False := by
    obtain ⟨i,hi,hj⟩ := List.any_eq_true.mp hit
    obtain ⟨j,hj,found⟩ := List.any_eq_true.mp hj
    exact path sd p (xP i hi) (yQ j hj) found
  refine ⟨?_,?_,marked⟩
  · intro x hx
    apply filter_mem_compatibleSubsets
    intro i _ j _ ei ej
    cases hit : routeBit rows 0 i j
    · rfl
    · exact (path (by decide) ⟨Graph.SimplePath.single G x,fun _ => hx⟩
        (of_decide_eq_true ei) (of_decide_eq_true ej) hit).elim
  · exact fun d p hit => marked _ _ d p
      (fun i hi => (externalProfile_mem f _ i).mp hi)
      (fun i hi => (externalProfile_mem f _ i).mp hi) hit

private def trianglePlain (mode : Nat) (P : Profile) : Bool :=
  !P.contains 4 || P.all (fun i => i == 4 || decide (mode < i.val))

private def triangleRules (edge : Fin 8 → Fin 8 → Bool) (largest : Nat)
    (plain : Option Nat) (rows : List Nat) : ProfileRules where
  allowed := (cachedGraphRules rows).allowed.filter fun P =>
    let aug := extendedEdges edge 0 P P
    (plain.isNone || trianglePlain (plain.getD 7) P) &&
      !fourCliqueTest aug && !triangleEarTest (by decide) aug largest
  blocked P Q d :=
    let aug := extendedEdges edge d P Q
    (cachedGraphRules rows).blocked P Q d ||
      (decide (largest < 4) && triangleEarTest (by omega : 3 ≤ 8+d+1) aug largest)

private theorem triangleRules_sound {G : Graph n} {f : Fin 8 → Fin n} (F : AttachmentFrame f)
    (edge : Fin 8 → Fin 8 → Bool) (keep : ∀ i j, edge i j = true → G.Adj (f i) (f j))
    (avoid : ¬ G.ContainsC9) (noFour : ¬ G.ContainsClique 4)
    (largest : Nat) (absent : NoLargerTriangleEar G (f ∘ firstThree 8 (by decide)) largest)
    (plain : Option Nat) (rows : List Nat) (table : routeCheck edge rows = true)
    (plainOK : ∀ x ∈ F.out, plain.isNone || trianglePlain (plain.getD 7) (externalProfile (G := G) f x)) :
    ProfileSound (G := G) F (triangleRules edge largest plain rows) := by
  classical
  have rules := cachedGraphRules_sound F edge keep avoid rows table
  have lifted {x y d} (P : G.SimplePath d x y) :
      extendLabel f P ∘ firstThree (8+d+1) (by omega) = f ∘ firstThree 8 (by decide) := by
    funext i
    change extendLabel f P ((firstThree 8 (by decide) i).castAdd (d+1)) = _
    exact Fin.addCases_left ..
  have block {x y : Fin n} {d : Nat} (first last : Profile) (small : d < 7)
      (path : G.HasPathIn d x y F.out) (a : ∀ i ∈ first, G.Adj x (f i))
      (b : ∀ i ∈ last, G.Adj y (f i))
      (h : (triangleRules edge largest plain rows).blocked first last d = true) : False := by
    rcases Bool.or_eq_true_iff.mp h with bad | bad
    · exact rules.blockMarked _ _ small path a b bad
    · obtain ⟨P,out⟩ := path
      exact triangleEarTest_sound _ _ (extendLabel_injective F P out) _
        (extendLabel_preserve P edge keep first last a b) _ ((lifted P).symm ▸ absent)
        (Bool.and_eq_true_iff.mp bad).2
  refine ⟨?_,?_,block⟩
  · intro x hx
    let Q := externalProfile (G := G) f x
    let P := Graph.SimplePath.single G x
    let aug := extendedEdges edge 0 Q Q
    have nd := extendLabel_injective F P (fun _ => hx)
    have marks (i : Fin 8) (h : i ∈ Q) := (externalProfile_mem f x i).mp h
    have preserve := extendLabel_preserve P edge keep Q Q marks marks
    have noClique : fourCliqueTest aug = false := by
      cases e : fourCliqueTest aug
      · rfl
      · exact (noFour (fourCliqueTest_sound _ nd _ preserve e)).elim
    have noEar : triangleEarTest (by decide) aug largest = false := by
      cases e : triangleEarTest (by decide) aug largest
      · rfl
      · exact (triangleEarTest_sound _ _ nd _ preserve _ ((lifted P).symm ▸ absent) e).elim
    apply List.mem_filter.mpr
    refine ⟨rules.admitted x hx,?_⟩
    change ((plain.isNone || trianglePlain (plain.getD 7) Q) &&
      !fourCliqueTest aug && !triangleEarTest (by decide) aug largest) = true
    rw [plainOK x hx,noClique,noEar]
    rfl
  · exact fun d P h => block _ _ d P
      (fun i hi => (externalProfile_mem f _ i).mp hi)
      (fun i hi => (externalProfile_mem f _ i).mp hi) h


private def apartEdges (edge : Fin 8 → Fin 8 → Bool) (P Q : Profile) :
    Fin 10 → Fin 10 → Bool :=
  let touch (i : Fin 2) (j : Fin 8) := if i.val = 0 then P.contains j else Q.contains j
  fun i j => Fin.addCases (m := 8) (n := 2) (motive := fun _ => Bool)
    (fun a => Fin.addCases (m := 8) (n := 2) (motive := fun _ => Bool) (edge a) (fun b => touch b a) j)
    (fun a => Fin.addCases (m := 8) (n := 2) (motive := fun _ => Bool) (touch a) (fun _ => false) j) i

private def incompatibleTriangleProfiles (edge : Fin 8 → Fin 8 → Bool)
    (largest : Nat) (P Q : Profile) : Bool :=
  let sub := apartEdges edge P Q
  fourCliqueTest sub || triangleEarTest (by decide) sub largest || nineTest sub

set_option maxHeartbeats 2000000 in
private theorem incompatibleTriangleProfiles_sound {G : Graph n} {f : Fin 8 → Fin n}
    (F : AttachmentFrame f) (edge : Fin 8 → Fin 8 → Bool)
    (keep : ∀ i j, edge i j = true → G.Adj (f i) (f j)) (avoid : ¬ G.ContainsC9)
    (noFour : ¬ G.ContainsClique 4) (largest : Nat)
    (absent : NoLargerTriangleEar G (f ∘ firstThree 8 (by decide)) largest)
    {x y : Fin n} (hx : x ∈ F.out) (hy : y ∈ F.out) (ne : x ≠ y)
    (P Q : Profile) (px : ∀ i ∈ P, G.Adj x (f i)) (qy : ∀ i ∈ Q, G.Adj y (f i))
    (test : incompatibleTriangleProfiles edge largest P Q = true) : False := by
  let external (i : Fin 2) := if i.val = 0 then x else y
  let g (i : Fin 10) := Fin.addCases (m := 8) (n := 2) (motive := fun _ => Fin n) f external i
  have externalInj : Function.Injective external := by
    intro i j e
    unfold external at e
    split at e <;> split at e <;> first | exact (ne e).elim | exact (ne e.symm).elim | exact Fin.ext (by omega)
  have out (i) : external i ∈ F.out := by
    unfold external
    split
    · exact hx
    · exact hy
  have inj : Function.Injective g := by
    intro i j e
    change Fin (8+2) at i j
    induction i using Fin.addCases <;> induction j using Fin.addCases <;>
      simp only [g,Fin.addCases_left,Fin.addCases_right] at e
    · exact congrArg _ (F.injective e)
    · exact (F.fresh _ (out _) _ e.symm).elim
    · exact (F.fresh _ (out _) _ e).elim
    · exact congrArg _ (externalInj e)
  have touch (i : Fin 2) (j : Fin 8)
      (h : (if i.val = 0 then P.contains j else Q.contains j) = true) :
      G.Adj (external i) (f j) := by
    by_cases c : i.val = 0
    · simp only [external,c,ite_true]
      exact px j (by simpa [c] using h)
    · simp only [external,c,ite_false]
      exact qy j (by simpa [c] using h)
  have embed (i j : Fin 10) (e : apartEdges edge P Q i j = true) : G.Adj (g i) (g j) := by
    change Fin (8+2) at i j
    induction i using Fin.addCases <;> induction j using Fin.addCases <;>
      simp only [g,apartEdges,Fin.addCases_left,Fin.addCases_right] at e ⊢
    · exact keep _ _ e
    · exact G.symmetric (touch _ _ e)
    · exact touch _ _ e
    · contradiction
  have orig : g ∘ firstThree 10 (by decide) = f ∘ firstThree 8 (by decide) := by
    funext i
    change g ((firstThree 8 (by decide) i).castAdd 2) = _
    exact Fin.addCases_left ..
  rcases Bool.or_eq_true_iff.mp test with s | s
  · rcases Bool.or_eq_true_iff.mp s with s | s
    · exact noFour (fourCliqueTest_sound g inj _ embed s)
    · exact triangleEarTest_sound _ g inj _ embed largest (orig.symm ▸ absent) s
  · exact avoid (nineTest_sound g inj _ embed s)

private def ProfileRules.restrict (rules : ProfileRules) (p : Profile → Bool) : ProfileRules :=
  {rules with allowed := rules.allowed.filter p}

private theorem ProfileSound.restrict {G : Graph n} {f : Fin 8 → Fin n} {F : AttachmentFrame f}
    {rules : ProfileRules} (s : ProfileSound (G := G) F rules) (p : Profile → Bool)
    (h : ∀ x ∈ F.out, p (externalProfile (G := G) f x) = true) :
    ProfileSound (G := G) F (rules.restrict p) :=
  ⟨fun x hx => List.mem_filter.mpr ⟨s.admitted x hx,h x hx⟩,s.block,s.blockMarked⟩

private theorem cut_upper_from_profile_cap {G : Graph n} {f : Fin 8 → Fin n}
    {F : AttachmentFrame f} {rules : ProfileRules} (s : ProfileSound (G := G) F rules) :
    F.cut G ≤ profileCap rules.allowed * F.out.length := by
  apply sum_bounded
  intro x hx
  rw [← externalProfile_length]
  exact profileCap_ge (s.admitted x hx)

private theorem no_small_cut {G : Graph n} {f : Fin 8 → Fin n} {F : AttachmentFrame f}
    {rules : ProfileRules} (s : ProfileSound (G := G) F rules)
    (lo : 23 ≤ n) (hi : n ≤ 33) (need : incidentNeed n ≤ G.edgeCountIn (labelList f) + F.cut G)
    (edges : Nat) (coreCap : G.edgeCountIn (labelList f) ≤ edges)
    (check : incidentCheck edges (profileCap rules.allowed) 0 = true) : False := by
  have upper := cut_upper_from_profile_cap s
  have no := incidentCheck_sound lo hi check
  have h : n - 8 = F.out.length := by have := F.size; omega
  rw [h] at no
  omega

private theorem no_missing_label {G : Graph n} {f : Fin 8 → Fin n}
    {F : AttachmentFrame f} {rules : ProfileRules} (s : ProfileSound (G := G) F rules)
    (degree : ∀ x, 8 ≤ G.degreeIn (List.finRange n) x) (i : Fin 8)
    (missing : rules.allowed.all (fun P => !P.contains i) = true) : False := by
  obtain ⟨x,hx,e⟩ := exists_label_neighbour F degree i
  have bad := List.all_eq_true.mp missing _ (s.admitted x hx)
  have yes : (externalProfile (G := G) f x).contains i = true := by
    simpa using (externalProfile_mem f x i).mpr e
  simp only [yes,Bool.not_true,Bool.false_eq_true] at bad

private theorem low_profile_deficit {G : Graph n} {f : Fin 8 → Fin n}
    {F : AttachmentFrame f} {rules : ProfileRules} (s : ProfileSound (G := G) F rules)
    (degree : ∀ x, 8 ≤ G.degreeIn (List.finRange n) x) {x : Fin n} (hx : x ∈ F.out) :
    F.cut G + profileDeficit rules (externalProfile (G := G) f x) ≤
      profileCap rules.allowed * F.out.length := by
  classical
  let R := F.out
  let cap := profileCap rules.allowed
  let P := externalProfile (G := G) f
  let score (w : Fin n) := cap - (P w).length
  let N := R.filter (fun z => decide (G.Adj x z))
  let B := x :: N
  have ndN : N.Nodup := F.nodup.filter _
  have xNot : x ∉ N := fun e => G.loopless _ (of_decide_eq_true (List.mem_filter.mp e).2)
  have ndB : B.Nodup := List.nodup_cons.mpr ⟨xNot,ndN⟩
  have part : B ⊆ R := by
    intro a ha
    rcases List.mem_cons.mp ha with rfl | ha
    · exact hx
    · exact (List.mem_filter.mp ha).1
  have lower : 8 - (P x).length ≤ N.length := by
    have d := degree x
    rw [F.degree_split,← externalProfile_length] at d
    change 8 ≤ G.degreeIn R x + (P x).length at d
    have eq : N.length = G.degreeIn R x := by simp [N,Graph.degreeIn,List.countP_eq_length_filter]
    omega
  have neighbour (z : Fin n) (hz : z ∈ N) : cap-neighbourCap rules (P x) ≤ score z := by
    have ⟨inside,xz⟩ := List.mem_filter.mp hz
    let T := Graph.SimplePath.one (of_decide_eq_true xz)
    have path : G.HasPathIn 1 x z R := ⟨T,fun i => by
      change (if i.val = 0 then x else z) ∈ R
      split
      · exact hx
      · exact inside⟩
    have yes : (!rules.blocked (P x) (P z) 1) = true := by
      cases h : rules.blocked (P x) (P z) 1
      · rfl
      · exact (s.block (by decide) path h).elim
    have admitted : P z ∈ rules.allowed.filter (fun p => !rules.blocked (P x) p 1) :=
      List.mem_filter.mpr ⟨s.admitted z inside,yes⟩
    have top : (P z).length ≤ neighbourCap rules (P x) := profileCap_ge admitted
    dsimp only [score]
    omega
  have onN := sum_le_pointwise N (fun _ => cap-neighbourCap rules (P x)) score neighbour
  have constant (L : List (Fin n)) :
      (L.map (fun _ => cap-neighbourCap rules (P x))).sum = (cap-neighbourCap rules (P x))*L.length := by
    induction L with
    | nil => simp
    | cons a L h => simp [Nat.mul_succ,h,Nat.add_comm]
  rw [constant] at onN
  have more := Nat.mul_le_mul_left (cap-neighbourCap rules (P x)) lower
  have sums := sum_map_of_nodup_subset score ndB part
  change score x + (N.map score).sum ≤ (R.map score).sum at sums
  have capSum : (R.map score).sum + (R.map (fun x => (P x).length)).sum ≤ cap * R.length := by
    rw [← sum_add_pointwise]
    apply sum_bounded
    intro y hy
    have top : (P y).length ≤ cap := profileCap_ge (s.admitted y hy)
    dsimp only [score]
    omega
  have eq : (R.map (fun x => (P x).length)).sum = F.cut G := by
    unfold AttachmentFrame.cut
    congr 1
    apply List.map_congr_left
    exact fun x _ => externalProfile_length f x
  rw [eq] at capSum
  unfold profileDeficit
  change F.cut G + (score x + (8 - (P x).length)*(cap-neighbourCap rules (P x))) ≤
    cap * R.length
  rw [Nat.mul_comm (8 - (P x).length)]
  omega

private def discardLow (edges : Nat) (rules : ProfileRules) : ProfileRules :=
  rules.restrict (fun P => !incidentCheck edges (profileCap rules.allowed) (profileDeficit rules P))

private theorem discardLow_sound {G : Graph n} {f : Fin 8 → Fin n} {F : AttachmentFrame f}
    {rules : ProfileRules} (s : ProfileSound (G := G) F rules)
    (lo : 23 ≤ n) (hi : n ≤ 33) (degree : ∀ x, 8 ≤ G.degreeIn (List.finRange n) x)
    (need : incidentNeed n ≤ G.edgeCountIn (labelList f) + F.cut G)
    (edges : Nat) (coreCap : G.edgeCountIn (labelList f) ≤ edges) :
    ProfileSound (G := G) F (discardLow edges rules) := by
  apply s.restrict
  intro x hx
  cases h : incidentCheck edges (profileCap rules.allowed)
      (profileDeficit rules (externalProfile (G := G) f x))
  · rfl
  · have counts := low_profile_deficit s degree hx
    have bad := incidentCheck_sound lo hi h
    have size : n - 8 = F.out.length := by have := F.size; omega
    rw [size] at bad
    omega


private theorem pathIn_one {G : Graph n} {R : List (Fin n)} {x y : Fin n}
    (edge : G.Adj x y) (hx : x ∈ R) (hy : y ∈ R) : G.HasPathIn 1 x y R :=
  ⟨Graph.SimplePath.one edge,fun i => by
    change (if i.val = 0 then x else y) ∈ R
    split <;> assumption⟩

private theorem pathIn_four {G : Graph n} {R : List (Fin n)} {a b c d e : Fin n}
    (ac : a ≠ c) (ad : a ≠ d) (ae : a ≠ e) (bd : b ≠ d) (be : b ≠ e) (ce : c ≠ e)
    (ab : G.Adj a b) (bc : G.Adj b c) (cd : G.Adj c d) (de : G.Adj d e)
    (ha : a ∈ R) (hb : b ∈ R) (hc : c ∈ R) (hd : d ∈ R) (he : e ∈ R) :
    G.HasPathIn 4 a e R := by
  let xs := [a,b,c,d,e]
  have nd : xs.Nodup := by simp [xs,adj_ne ab,adj_ne bc,adj_ne cd,adj_ne de,ac,ad,ae,bd,be,ce]
  let f (i : Fin 5) := inList xs (i.cast (by rfl))
  refine ⟨⟨f,fun _ _ p => Fin.ext (congrArg Fin.val (inList_injective xs nd p)),rfl,rfl,?_⟩,?_⟩
  · intro i
    have all : ∀ i : Fin 4, i=0 ∨ i=1 ∨ i=2 ∨ i=3 := by decide
    rcases all i with rfl|rfl|rfl|rfl <;> assumption
  · intro i
    have all : ∀ i : Fin 5, i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 := by decide
    rcases all i with rfl|rfl|rfl|rfl|rfl <;> assumption

private theorem close_neighbourhoods_conflict {G : Graph n} {R : List (Fin n)}
    {x y z t w : Fin n} (hx : x ∈ R) (hy : y ∈ R) (hz : z ∈ R) (ht : t ∈ R) (hw : w ∈ R)
    (xy : x ≠ y) (xz : G.Adj x z) (yt : G.Adj y t)
    (wz : w = z ∨ G.Adj z w) (wt : w = t ∨ G.Adj t w)
    (absent : ∀ d, 1 ≤ d → d ≤ 4 → ¬ G.HasPathIn d x y R) : False := by
  have noXY : ¬G.Adj x y := fun e => absent 1 (by decide) (by decide) (pathIn_one e hx hy)
  have xt : x ≠ t := fun e => noXY (G.symmetric (e.symm ▸ yt))
  have zy : z ≠ y := fun e => noXY (e ▸ xz)
  have zt : z ≠ t := fun e => absent 2 (by decide) (by decide)
    (G.pathIn_two xy xz (G.symmetric (e.symm ▸ yt)) hx hz hy)
  have noZY : ¬G.Adj z y := fun e => absent 2 (by decide) (by decide)
    (G.pathIn_two xy xz e hx hz hy)
  have noXT : ¬G.Adj x t := fun e => absent 2 (by decide) (by decide)
    (G.pathIn_two xy e (G.symmetric yt) hx ht hy)
  have noZT : ¬G.Adj z t := fun e => absent 3 (by decide) (by decide)
    (G.pathIn_three xt xy zy xz e (G.symmetric yt) hx hz ht hy)
  have zw : G.Adj z w := wz.resolve_left (fun eq =>
    wt.elim (fun p => zt (eq.symm.trans p)) (fun e => noZT (G.symmetric (eq ▸ e))))
  have tw : G.Adj t w := wt.resolve_left (fun eq => noZT (eq ▸ zw))
  have xw : x ≠ w := fun e => noXT (G.symmetric (e.symm ▸ tw))
  have wy : w ≠ y := fun e => noZY (e ▸ zw)
  exact absent 4 (by decide) (by decide)
    (pathIn_four xw xt xy zt zy wy xz zw (G.symmetric tw) (G.symmetric yt) hx hz hw ht hy)

private def atDistanceCap (rules : ProfileRules) (P : Profile) (d : Nat) : Nat :=
  profileCap (rules.allowed.filter (fun Q => !rules.blocked P Q d))

private def highProfile (P : Profile) : Bool := decide (3 ≤ P.length)

private def highRegionCheck (rules : ProfileRules) : Bool :=
  let high := rules.allowed.filter highProfile
  decide (profileCap rules.allowed ≤ 7) && high.all (fun p =>
    decide (atDistanceCap rules p 1 ≤ 2 ∧ atDistanceCap rules p 2 ≤ 2) &&
      high.all (fun q => ([1,2,3,4] : List Nat).all (rules.blocked p q)))

private def regionLoss (rules : ProfileRules) (P : Profile) : Nat :=
  let c := atDistanceCap rules P 1
  (2-c) + (7-c)*(2-atDistanceCap rules P 2)

private def regionExcess (rules : ProfileRules) (P : Profile) : Int :=
  (P.length : Int) - 2 - regionLoss rules P

private def maxExtra (rules : ProfileRules) : Nat :=
  ((rules.allowed.filter highProfile).map (fun p => (regionExcess rules p).toNat)).foldr max 0

private theorem maxExtra_ge {rules : ProfileRules} {p : Profile} (mem : p ∈ rules.allowed)
    (high : 3 ≤ p.length) : regionExcess rules p ≤ (maxExtra rules : Int) := by
  have h : (regionExcess rules p).toNat ∈ ((rules.allowed.filter highProfile).map
      (fun p => (regionExcess rules p).toNat)) :=
    List.mem_map.mpr ⟨p,List.mem_filter.mpr ⟨mem,decide_eq_true high⟩,rfl⟩
  have max_larger (xs : List Nat) (i : Nat) (inList : i ∈ xs) : i ≤ xs.foldr max 0 := by
    induction xs with
    | nil => simp at inList
    | cons a xs ih =>
      rcases List.mem_cons.mp inList with rfl | t
      · exact Nat.le_max_left ..
      · exact Nat.le_trans (ih t) (Nat.le_max_right ..)
  have le := max_larger _ _ h
  change (regionExcess rules p).toNat ≤ maxExtra rules at le
  omega

private theorem high_region_number_and_loss {G : Graph n} {f : Fin 8 → Fin n}
    {F : AttachmentFrame f} {rules : ProfileRules} (s : ProfileSound (G := G) F rules)
    (hi : n ≤ 33) (degree : ∀ x, 8 ≤ G.degreeIn (List.finRange n) x)
    (check : highRegionCheck rules = true)
    {x : Fin n} (hx : x ∈ F.out) (highX : 3 ≤ (externalProfile (G := G) f x).length) :
    (F.cut G : Int) ≤ 2*(F.out.length : Int) + regionExcess rules (externalProfile (G := G) f x) +
      2*(maxExtra rules : Int) := by
  classical
  let R := F.out
  let P := externalProfile (G := G) f
  let T := R.filter (fun v => decide (3 ≤ (P v).length))
  let deficit (v : Fin n) := 2 - (P v).length
  have inT (a) : a ∈ T ↔ a ∈ R ∧ 3 ≤ (P a).length := by simp [T]
  have uT : x ∈ T := (inT x).mpr ⟨hx,highX⟩
  have rT {a} (aT : a ∈ T) : a ∈ R := ((inT a).mp aT).1
  have admittedHigh {a} (aT : a ∈ T) : P a ∈ rules.allowed.filter highProfile :=
    List.mem_filter.mpr ⟨s.admitted a (rT aT),decide_eq_true ((inT a).mp aT).2⟩
  have degreeOut (a : Fin n) : 8 ≤ G.degreeIn R a+(P a).length := by
    have h := degree a
    rwa [F.degree_split,← externalProfile_length] at h
  have all := (Bool.and_eq_true_iff.mp check).2
  have pick (a : Fin n) (aT : a ∈ T) : ∃ b, b ∈ R ∧ G.Adj a b := by
    have cap : (P a).length ≤ 7 := Nat.le_trans (profileCap_ge (s.admitted a (rT aT)))
      (of_decide_eq_true (Bool.and_eq_true_iff.mp check).1)
    obtain ⟨b,hb,e,_⟩ := G.neighbour_outside_given_list F.nodup [] (x := a) (by
      have d := degreeOut a
      change 0 < G.degreeIn R a
      omega)
    exact ⟨b,hb,e⟩
  let y (a : Fin n) := if ha : a ∈ T then Classical.choose (pick a ha) else a
  have ySpec {a} (aT : a ∈ T) : y a ∈ R ∧ G.Adj a (y a) := by
    simpa only [y, dite_eq_left aT] using Classical.choose_spec (pick a aT)
  let N (a : Fin n) := R.filter (fun b => decide (G.Adj (y a) b))
  let B (a : Fin n) := y a :: N a
  have nMem (a b : Fin n) : b ∈ N a ↔ b ∈ R ∧ G.Adj (y a) b := by simp [N]
  have bMem (a b : Fin n) : b ∈ B a ↔ b = y a ∨ b ∈ R ∧ G.Adj (y a) b := by simp [B,nMem]
  have sub {a} (aT : a ∈ T) : B a ⊆ R := by
    intro b hb
    rcases (bMem _ _).mp hb with rfl | h
    · exact (ySpec aT).1
    · exact h.1
  have ndB (a : Fin n) : (B a).Nodup :=
    List.nodup_cons.mpr ⟨fun h => G.loopless _ ((nMem _ _).mp h).2,F.nodup.filter _⟩
  have apart (a) (aT : a ∈ T) (b) (bT : b ∈ T) (diff : a ≠ b) (w) (wa : w ∈ B a) : w ∉ B b := by
    intro wb
    have v := List.all_eq_true.mp all _ (admittedHigh aT)
    have q := List.all_eq_true.mp (Bool.and_eq_true_iff.mp v).2 _ (admittedHigh bT)
    have conf (d : Nat) (lo : 1 ≤ d) (hi : d ≤ 4) : ¬ G.HasPathIn d a b R := by
      intro path
      have mem : d ∈ ([1,2,3,4] : List Nat) := by simp; omega
      exact s.block (by omega) path (List.all_eq_true.mp q _ mem)
    exact close_neighbourhoods_conflict (rT aT) (rT bT) (ySpec aT).1 (ySpec bT).1 (sub aT wa)
      diff (ySpec aT).2 (ySpec bT).2 ((bMem _ _).mp wa |>.imp_right And.right)
      ((bMem _ _).mp wb |>.imp_right And.right) conf
  have band {a b : Fin n} {d : Nat} (small : d < 7) (bR : b ∈ R) (path : G.HasPathIn d a b R) :
      (P b).length ≤ atDistanceCap rules (P a) d := by
    apply profileCap_ge
    apply List.mem_filter.mpr
    refine ⟨s.admitted b bR,?_⟩
    cases e : rules.blocked (P a) (P b) d
    · rfl
    · exact (s.block small path e).elim
  have ball_bounds (a) (aT : a ∈ T) :
      7 ≤ (B a).length ∧ regionLoss rules (P a) ≤ ((B a).map deficit).sum := by
    have v := List.all_eq_true.mp all _ (admittedHigh aT)
    have caps : atDistanceCap rules (P a) 1 ≤ 2 ∧ atDistanceCap rules (P a) 2 ≤ 2 :=
      of_decide_eq_true (Bool.and_eq_true_iff.mp v).1
    let c1 := atDistanceCap rules (P a) 1
    let c2 := atDistanceCap rules (P a) 2
    change c1 ≤ 2 ∧ c2 ≤ 2 at caps
    have yh := ySpec aT
    have ay := band (by decide) yh.1 (pathIn_one yh.2 (rT aT) yh.1)
    change (P (y a)).length ≤ c1 at ay
    have dy := degreeOut (y a)
    have nLen : (N a).length = G.degreeIn R (y a) := by simp [N,Graph.degreeIn,List.countP_eq_length_filter]
    have big : 7 ≤ (B a).length := by simp only [B,List.length_cons,nLen]; omega
    let L := (N a).filter (fun b => decide (b ≠ a))
    have ndL : L.Nodup := (F.nodup.filter _).filter _
    have Bsub : y a :: L ⊆ B a := by
      intro b hb
      rcases List.mem_cons.mp hb with rfl | hb
      · exact List.mem_cons_self ..
      · exact List.mem_cons_of_mem _ (List.mem_filter.mp hb).1
    have nd : (y a :: L).Nodup :=
      List.nodup_cons.mpr ⟨fun h => G.loopless _ ((nMem _ _).mp (List.mem_filter.mp h).1).2,ndL⟩
    have sizeL : (N a).length ≤ L.length+1 := by
      have ndN : (N a).Nodup := F.nodup.filter _
      have le := ndN.length_le_of_subset (show N a ⊆ L ++ [a] from fun b hb => by
        by_cases e : b = a
        · exact List.mem_append_right _ (List.mem_singleton.mpr e)
        · exact List.mem_append_left _ (List.mem_filter.mpr ⟨hb,decide_eq_true e⟩))
      simpa only [List.length_append,List.length_cons,List.length_nil,Nat.zero_add] using le
    have each (b) (bL : b ∈ L) : 2-c2 ≤ deficit b := by
      obtain ⟨bR,yb⟩ := (nMem _ _).mp (List.mem_filter.mp bL).1
      have ab : a ≠ b := (of_decide_eq_true (List.mem_filter.mp bL).2).symm
      have le := band (by decide) bR (G.pathIn_two ab yh.2 yb (rT aT) yh.1 bR)
      change (P b).length ≤ c2 at le
      dsimp only [deficit]
      omega
    have loss := sum_at_least each
    have tot := sum_map_of_nodup_subset deficit nd Bsub
    have enough : 7-c1 ≤ L.length := by omega
    have mul : (7-c1)*(2-c2) ≤ (2-c2)*L.length := by
      rw [Nat.mul_comm (7-c1)]
      exact Nat.mul_le_mul_left _ enough
    have base : 2-c1 ≤ deficit (y a) := by dsimp only [deficit]; omega
    refine ⟨big,?_⟩
    change (2-c1)+(7-c1)*(2-c2) ≤ ((B a).map deficit).sum
    change deficit (y a)+(L.map deficit).sum ≤ ((B a).map deficit).sum at tot
    omega
  have ndT : T.Nodup := F.nodup.filter _
  have rBound : R.length ≤ 25 := by
    have e := F.size
    change 8+R.length=n at e
    omega
  have balls := sum_disjoint_bubbles ndT B (fun _ => 1) (fun a _ => ndB a) (fun _ h => sub h) apart
  simp only [List.map_const',List.sum_replicate_nat,Nat.mul_one] at balls
  have num := sum_at_least (fun a h => (ball_bounds a h).1)
  have three : T.length ≤ 3 := by omega
  have totalLoss := sum_disjoint_bubbles ndT B deficit (fun a _ => ndB a) (fun _ h => sub h) apart
  have checkLoss := sum_le_pointwise T (fun a => regionLoss rules (P a))
    (fun a => ((B a).map deficit).sum) (fun a ha => (ball_bounds a ha).2)
  have balanced (L : List (Fin n)) :
      (L.map (fun a => (P a).length)).sum+(L.map deficit).sum =
        2*L.length+((L.filter (fun a => decide (3 ≤ (P a).length))).map (fun a => (P a).length-2)).sum := by
    induction L with
    | nil => simp
    | cons a L ih =>
      by_cases h : 3 ≤ (P a).length <;> simp [deficit,h] at ih ⊢ <;> omega
  have marked := balanced R
  have cutEq : (R.map (fun v => (P v).length)).sum = F.cut G := by
    unfold AttachmentFrame.cut
    congr 1
    exact List.map_congr_left (fun v _ => externalProfile_length f v)
  rw [cutEq] at marked
  have sumDifference (L : List (Fin n)) (h : L ⊆ T) :
      ((L.map (fun a => regionExcess rules (P a))).sum : Int) =
      ((L.map (fun a => (P a).length-2)).sum : Int) -
        ((L.map (fun a => regionLoss rules (P a))).sum : Int) := by
    induction L with
    | nil => simp
    | cons a L ih =>
      have high := ((inT a).mp (h (List.mem_cons_self ..))).2
      have e := ih (fun b hb => h (List.mem_cons_of_mem _ hb))
      simp only [List.map_cons,List.sum_cons,regionExcess,Int.natCast_add] at e ⊢
      omega
  have score := sumDifference T (fun _ h => h)
  have boundExtra (L : List (Fin n)) (h : L ⊆ T) :
      (L.map (fun a => regionExcess rules (P a))).sum ≤ (maxExtra rules : Int)*L.length := by
    induction L with
    | nil => simp
    | cons a L ih =>
      have ha := (inT a).mp (h (List.mem_cons_self ..))
      have one : regionExcess rules (P a) ≤ (maxExtra rules : Int) := maxExtra_ge (s.admitted a ha.1) ha.2
      have rest := ih (fun b hb => h (List.mem_cons_of_mem _ hb))
      simp only [List.map_cons,List.sum_cons,List.length_cons,Int.natCast_succ,Int.mul_add,Int.mul_one]
      omega
  obtain ⟨left,right,parts⟩ := List.append_of_mem uT
  have restSub : left ++ right ⊆ T := by
    intro u hu
    rw [parts]
    exact (List.mem_append.mp hu).elim (List.mem_append_left _) (fun h => List.mem_append_right _ (List.mem_cons_of_mem _ h))
  have restLen : (left ++ right).length ≤ 2 := by simp [parts] at three ⊢; omega
  have l := boundExtra (left ++ right) restSub
  have extra := Int.mul_le_mul_of_nonneg_left (show (↑(left ++ right).length : Int) ≤ 2 by omega) (by omega : 0 ≤ (maxExtra rules : Int))
  rw [Int.mul_comm _ 2] at extra
  have sumRest : (T.map (fun a => regionExcess rules (P a))).sum =
      regionExcess rules (P x) + ((left ++ right).map (fun a => regionExcess rules (P a))).sum := by
    rw [parts]
    simp [Int.add_left_comm]
  change F.cut G + (R.map deficit).sum = 2*R.length + (T.map (fun a => (P a).length-2)).sum at marked
  change (F.cut G : Int) ≤ 2*(R.length : Int) + regionExcess rules (P x) + 2*(maxExtra rules : Int)
  omega


private def highIncidentCheck (edges : Nat) (rules : ProfileRules) (P : Profile) : Bool :=
  (List.range 11).all (fun i =>
    let n := 23+i
    decide ((edges : Int) + 2*(n-8 : Nat) + regionExcess rules P + 2*(maxExtra rules : Int) <
      (incidentNeed n : Int)))

private theorem highIncidentCheck_sound {n edges : Nat} {rules : ProfileRules} {P : Profile}
    (lo : 23 ≤ n) (hi : n ≤ 33) (check : highIncidentCheck edges rules P = true) :
    (edges : Int) + 2*(n-8 : Nat) + regionExcess rules P + 2*(maxExtra rules : Int) <
      (incidentNeed n : Int) := by
  have h := List.all_eq_true.mp check (n-23) (List.mem_range.mpr (by omega))
  have eq : 23+(n-23)=n := by omega
  simpa only [eq,decide_eq_true_eq] using h

private def trimProfiles (edges : Nat) (rules : ProfileRules) (charge : Bool) : ProfileRules :=
  rules.restrict fun P =>
    !(incidentCheck edges (profileCap rules.allowed) (profileDeficit rules P) ||
      (charge && highProfile P && highIncidentCheck edges rules P))

private theorem trimProfiles_sound {G : Graph n} {f : Fin 8 → Fin n} {F : AttachmentFrame f}
    {rules : ProfileRules} (s : ProfileSound (G := G) F rules)
    (lo : 23 ≤ n) (hi : n ≤ 33) (degree : ∀ x, 8 ≤ G.degreeIn (List.finRange n) x)
    (need : incidentNeed n ≤ G.edgeCountIn (labelList f) + F.cut G)
    (edges : Nat) (coreCap : G.edgeCountIn (labelList f) ≤ edges)
    (charge : Bool) (verified : charge = true → highRegionCheck rules = true) :
    ProfileSound (G := G) F (trimProfiles edges rules charge) := by
  apply s.restrict
  intro x hx
  let P := externalProfile (G := G) f x
  have extSize : n - 8 = F.out.length := by have := F.size; omega
  have safe (bad :
      (incidentCheck edges (profileCap rules.allowed) (profileDeficit rules P) ||
        charge && highProfile P && highIncidentCheck edges rules P) = true) : False := by
    rcases Bool.or_eq_true_iff.mp bad with low | high
    · have bound := low_profile_deficit s degree hx
      have goal := incidentCheck_sound lo hi low
      rw [extSize] at goal
      change F.cut G + profileDeficit rules P ≤ _ at bound
      omega
    · obtain ⟨flag,num⟩ := Bool.and_eq_true_iff.mp high
      obtain ⟨mode,high⟩ := Bool.and_eq_true_iff.mp flag
      have h := high_region_number_and_loss s hi degree (verified mode) hx (of_decide_eq_true high)
      have test := highIncidentCheck_sound lo hi num
      change (F.cut G : Int) ≤ 2*(F.out.length : Int) + regionExcess rules P + 2*(maxExtra rules : Int) at h
      rw [extSize] at test
      omega
  change (!(incidentCheck edges (profileCap rules.allowed) (profileDeficit rules P) ||
    charge && highProfile P && highIncidentCheck edges rules P)) = true
  cases h : (incidentCheck edges (profileCap rules.allowed) (profileDeficit rules P) ||
    charge && highProfile P && highIncidentCheck edges rules P)
  · rfl
  · exact (safe h).elim

private inductive TriangleLocalProof where
  | count
  | separated (labels : List (Fin 8))
  | deficit (labels : List (Fin 8))
  | missing (label : Fin 8)

private def localTriangleCheck (edges : Nat) (rules : ProfileRules) : TriangleLocalProof → Bool
  | .count => incidentCheck edges (profileCap rules.allowed) 0
  | .separated labels => separatesList rules labels && decide (25 < (labels.map (fun i => 9-capAt rules i)).sum)
  | .deficit labels => separatesList rules labels &&
      incidentCheck edges (profileCap rules.allowed) (labels.map (minDeficitAt rules)).sum
  | .missing i => rules.allowed.all (fun P => !P.contains i)

private theorem localTriangleCheck_sound {G : Graph n} {f : Fin 8 → Fin n} (F : AttachmentFrame f)
    (lo : 23 ≤ n) (hi : n ≤ 33) (degree : ∀ x, 8 ≤ G.degreeIn (List.finRange n) x)
    (need : incidentNeed n ≤ G.edgeCountIn (labelList f) + F.cut G)
    (edges : Nat) (coreCap : G.edgeCountIn (labelList f) ≤ edges)
    {rules : ProfileRules} (s : ProfileSound (G := G) F rules) (P : TriangleLocalProof)
    (test : localTriangleCheck edges rules P = true) : False := by
  cases P with
  | count => exact no_small_cut s lo hi need edges coreCap test
  | separated labels =>
    obtain ⟨p,m⟩ := Bool.and_eq_true_iff.mp test
    obtain ⟨nd,sep⟩ := separatesList_sound p
    exact no_neighbourhood_size_case F hi degree s labels nd sep (of_decide_eq_true m)
  | deficit labels =>
    obtain ⟨p,m⟩ := Bool.and_eq_true_iff.mp test
    obtain ⟨nd,sep⟩ := separatesList_sound p
    exact no_deficit_case F lo hi degree need edges coreCap s labels nd sep m
  | missing i => exact no_missing_label s degree _ test

private inductive TriangleProof where
  | close (local_ : TriangleLocalProof)
  | trim (charge : Bool) (next : TriangleProof)
  | split (P Q : Profile) (left right : TriangleProof)

private def triangleProofCheck (ban : Profile → Profile → Bool) (edges : Nat) :
    ProfileRules → TriangleProof → Bool
  | r, .close p => localTriangleCheck edges r p
  | r, .trim h p => (!h || highRegionCheck r) && triangleProofCheck ban edges (trimProfiles edges r h) p
  | r, .split P Q a b => decide (P ≠ Q) && ban P Q &&
      triangleProofCheck ban edges (r.restrict fun p => decide (p ≠ P)) a &&
      triangleProofCheck ban edges (r.restrict fun p => decide (p ≠ Q)) b

private theorem triangleProofCheck_sound {G : Graph n} {f : Fin 8 → Fin n} (F : AttachmentFrame f)
    (lo : 23 ≤ n) (hi : n ≤ 33) (degree : ∀ x, 8 ≤ G.degreeIn (List.finRange n) x)
    (need : incidentNeed n ≤ G.edgeCountIn (labelList f) + F.cut G)
    (edges : Nat) (coreCap : G.edgeCountIn (labelList f) ≤ edges)
    (ban : Profile → Profile → Bool)
    (banSound : ∀ x ∈ F.out, ∀ y ∈ F.out, x ≠ y →
      ban (externalProfile (G := G) f x) (externalProfile (G := G) f y) = true → False)
    (proof : TriangleProof) {rules : ProfileRules} (s : ProfileSound (G := G) F rules)
    (test : triangleProofCheck ban edges rules proof = true) : False := by
  induction proof generalizing rules with
  | close p => exact localTriangleCheck_sound F lo hi degree need edges coreCap s p test
  | trim h next ih =>
    obtain ⟨a,b⟩ := Bool.and_eq_true_iff.mp test
    have verified (t : h = true) : highRegionCheck rules = true := by
      simpa only [t,Bool.not_true,Bool.false_or] using a
    exact ih (trimProfiles_sound s lo hi degree need edges coreCap h verified) b
  | split P Q a b ia ib =>
    obtain ⟨p,r⟩ := Bool.and_eq_true_iff.mp test
    obtain ⟨q,l⟩ := Bool.and_eq_true_iff.mp p
    obtain ⟨diff,bad⟩ := Bool.and_eq_true_iff.mp q
    by_cases existsP : ∃ x ∈ F.out, externalProfile (G := G) f x = P
    · obtain ⟨x,hx,eq⟩ := existsP
      apply ib (s.restrict _ ?_) r
      intro y hy
      apply decide_eq_true
      intro e
      have ne : x ≠ y := fun same => of_decide_eq_true diff (eq.symm.trans (same ▸ e))
      exact banSound x hx y hy ne (eq.symm ▸ e.symm ▸ bad)
    · apply ia (s.restrict _ ?_) l
      intro x hx
      have no : externalProfile (G := G) f x ≠ P := fun eq => existsP ⟨x,hx,eq⟩
      exact decide_eq_true no


private def bitWord : (m : Nat) → (Fin m → Bool) → Nat
  | 0, _ => 0
  | m+1, p => 2*bitWord m (p ∘ Fin.succ) + if p 0 then 1 else 0

private theorem bitWord_lt {m : Nat} (p : Fin m → Bool) : bitWord m p < 2^m := by
  induction m with
  | zero => exact Nat.zero_lt_one
  | succ m ih =>
    rw [Nat.pow_succ]
    have h := ih (p ∘ Fin.succ)
    simp only [bitWord]
    split <;> omega

private theorem bitWord_bit {m : Nat} (p : Fin m → Bool) (i : Fin m) :
    (bitWord m p).testBit i.val = p i := by
  induction m with
  | zero => exact i.elim0
  | succ m ih =>
    induction i using Fin.cases with
    | zero =>
      change (bitWord (m+1) p).testBit 0 = p 0
      cases h : p 0 <;> simp only [bitWord,Nat.testBit_zero,h,ite_true,Bool.false_eq_true,ite_false]
      · exact decide_eq_false (by omega)
      · exact decide_eq_true (by omega)
    | succ i =>
      change (bitWord (m+1) p).testBit (i.val+1) = _
      rw [← Nat.testBit_div_two]
      have h : bitWord (m+1) p / 2 = bitWord m (p ∘ Fin.succ) := by
        cases e : p 0 <;> simp only [bitWord,e,ite_true,Bool.false_eq_true,ite_false] <;> omega
      rw [h]
      exact ih _ _

private def pairBit {m : Nat} (i j : Fin m) : Nat :=
  let k := max i.val j.val
  k*(k-1)/2 + min i.val j.val

private def maskPairs (m : Nat) : List (Fin m × Fin m) :=
  (List.finRange m).flatMap (fun j => ((List.finRange m).take j.val).map (fun i => (i,j)))

private theorem pairBit_known5 :
    ∀ i j : Fin 5, i.val < j.val → (maskPairs 5)[pairBit i j]? = some (i,j) := by decide

private def packedGraph (mask : Nat) (i j : Fin m) : Bool :=
  decide (i ≠ j) && mask.testBit (pairBit i j)

private theorem packedGraph_flip (mask : Nat) (i j : Fin m) :
    packedGraph mask j i = packedGraph mask i j := by
  simp only [packedGraph,pairBit,Nat.max_comm j.val i.val,Nat.min_comm j.val i.val]
  by_cases eq : i = j
  · simp [eq]
  · simp [eq,Ne.symm eq]

private def graphWord (m : Nat) (edge : Fin m → Fin m → Bool) : Nat :=
  bitWord (maskPairs m).length (fun i => edge (inList (maskPairs m) i).1 (inList (maskPairs m) i).2)

private theorem graphWord_correct {m : Nat} (edge : Fin m → Fin m → Bool)
    (symm : ∀ i j, edge j i = edge i j) (none : ∀ i, edge i i = false)
    (slots : ∀ i j : Fin m, i.val < j.val → (maskPairs m)[pairBit i j]? = some (i,j))
    (i j : Fin m) : packedGraph (graphWord m edge) i j = edge i j := by
  have ordered (u v : Fin m) (lt : u.val < v.val) : packedGraph (graphWord m edge) u v = edge u v := by
    obtain ⟨idx,atIdx⟩ := List.getElem?_eq_some_iff.mp (slots u v lt)
    have loc : inList (maskPairs m) ⟨pairBit u v,idx⟩ = (u,v) := atIdx
    unfold packedGraph graphWord
    have ne : u ≠ v := fun e => (Nat.ne_of_lt lt) (congrArg Fin.val e)
    rw [decide_eq_true ne,Bool.true_and]
    rw [show pairBit u v = (⟨pairBit u v,idx⟩ : Fin (maskPairs m).length).val from rfl,bitWord_bit,loc]
  rcases Nat.lt_trichotomy i.val j.val with lt | eq | gt
  · exact ordered i j lt
  · have same : i = j := Fin.ext eq
    subst j
    simp [packedGraph,none]
  · rw [← packedGraph_flip,ordered j i gt,symm]

private structure TriangleKernel where
  rows : List Nat
  inner : Nat
  longest : Nat
  deriving DecidableEq

private def triangleRow (K : TriangleKernel) (i : Fin 3) := K.rows[i.val]?.getD 0

private def triangleKernelEdge (K : TriangleKernel) (i j : Fin 8) : Bool :=
  Fin.addCases (m := 3) (n := 5) (motive := fun _ => Bool)
    (fun a => Fin.addCases (m := 3) (n := 5) (motive := fun _ => Bool)
      (fun b => decide (a ≠ b)) (fun b => (triangleRow K a).testBit b.val) j)
    (fun a => Fin.addCases (m := 3) (n := 5) (motive := fun _ => Bool)
      (fun b => (triangleRow K b).testBit a.val) (packedGraph K.inner a) j) i

private def contactWord (K : TriangleKernel) (j : Fin 5) : Nat :=
  (if (triangleRow K 0).testBit j.val then 1 else 0) |||
    ((if (triangleRow K 1).testBit j.val then 1 else 0) <<< 1) |||
    ((if (triangleRow K 2).testBit j.val then 1 else 0) <<< 2) |||
    (((K.inner >>> (j.val*(j.val-1)/2)) % 2^j.val) <<< 3)

private def fastTriangleMask (K : TriangleKernel) : Nat :=
  7 ||| (contactWord K 0 <<< 3) ||| (contactWord K 1 <<< 6) |||
    (contactWord K 2 <<< 10) ||| (contactWord K 3 <<< 15) ||| (contactWord K 4 <<< 21)

private theorem boolWord_bit (b : Bool) (k : Nat) :
    (if b then 1 else 0 : Nat).testBit k = (decide (k = 0) && b) := by
  cases b
  · simp
  · cases k <;> simp [Nat.testBit_succ]

private theorem triangleBit_mod2 (v i : Nat) :
    (v % 2).testBit i = (decide (i < 1) && v.testBit i) := by
  simpa only [Nat.pow_one] using Nat.testBit_mod_two_pow v 1 i
private theorem triangleBit_mod4 (v i : Nat) :
    (v % 4).testBit i = (decide (i < 2) && v.testBit i) := by
  exact Nat.testBit_mod_two_pow v 2 i
private theorem triangleBit_mod8 (v i : Nat) :
    (v % 8).testBit i = (decide (i < 3) && v.testBit i) := by
  exact Nat.testBit_mod_two_pow v 3 i
private theorem triangleBit_mod16 (v i : Nat) :
    (v % 16).testBit i = (decide (i < 4) && v.testBit i) := by
  exact Nat.testBit_mod_two_pow v 4 i

set_option maxHeartbeats 4000000 in
set_option linter.unusedSimpArgs false in
private theorem fastTriangleMask_correct (K : TriangleKernel) (i j : Fin 8) :
    packedGraph (fastTriangleMask K) i j = triangleKernelEdge K i j := by
  have p : ∀ i : Fin 3, i=0 ∨ i=1 ∨ i=2 := by decide
  have q : ∀ i : Fin 5, i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 := by decide
  have e3 : (3 : Fin 5).val = 3 := by decide
  have e4 : (4 : Fin 5).val = 4 := by decide
  have e38 : (3 : Fin 8).val = 3 := by decide
  have e48 : (4 : Fin 8).val = 4 := by decide
  have e58 : (5 : Fin 8).val = 5 := by decide
  have e68 : (6 : Fin 8).val = 6 := by decide
  have e78 : (7 : Fin 8).val = 7 := by decide
  change Fin (3+5) at i j
  induction i using Fin.addCases <;> induction j using Fin.addCases <;>
    simp only [triangleKernelEdge,Fin.addCases_left,Fin.addCases_right]
  all_goals rename_i i j
  all_goals
    first
    | (rcases p i with rfl | rfl | rfl)
    | (rcases q i with rfl | rfl | rfl | rfl | rfl)
  all_goals
    first
    | (rcases p j with rfl | rfl | rfl)
    | (rcases q j with rfl | rfl | rfl | rfl | rfl)
  all_goals
    simp (config := { decide := true }) [packedGraph,pairBit,fastTriangleMask,contactWord,
      Nat.testBit_or,Nat.testBit_shiftLeft,Nat.testBit_shiftRight,Nat.testBit_mod_two_pow,
      boolWord_bit,e3,e4,e38,e48,e58,e68,e78,-Nat.testBit_zero,Nat.mod_one,
      triangleBit_mod2,triangleBit_mod4,triangleBit_mod8,triangleBit_mod16]

private def triangleKernelMask := fastTriangleMask

private theorem triangleKernelMask_correct (K : TriangleKernel) (i j : Fin 8) :
    packedGraph (triangleKernelMask K) i j = triangleKernelEdge K i j :=
  fastTriangleMask_correct K i j

private def triangleKernelWeight (K : TriangleKernel) : Nat :=
  (edgePairs 8).countP (fun e => triangleKernelEdge K e.1 e.2)

private theorem contactWord_lt (K : TriangleKernel) (j : Fin 5) :
    contactWord K j < 2^(j.val+3) := by
  have cap : 8 ≤ 2^(j.val+3) :=
    show (2 : Nat)^3 ≤ 2^(j.val+3) from
      Nat.pow_le_pow_right (by decide : 0 < (2 : Nat)) (Nat.le_add_left 3 j.val)
  unfold contactWord
  apply Nat.or_lt_two_pow
  · apply Nat.or_lt_two_pow
    · apply Nat.or_lt_two_pow
      · split <;> omega
      · split <;> omega
    · split <;> omega
  · rw [Nat.shiftLeft_eq,Nat.pow_add]
    exact Nat.mul_lt_mul_of_pos_right (Nat.mod_lt _ (Nat.two_pow_pos _)) (Nat.two_pow_pos 3)

private theorem fastTriangleMask_lt (K : TriangleKernel) : fastTriangleMask K < 2^28 := by
  have sh (i : Fin 5) (r : Nat) (hi : 2^(i.val+3)*2^r ≤ 2^28) :
      contactWord K i <<< r < 2^28 := by
    rw [Nat.shiftLeft_eq]
    exact Nat.lt_of_lt_of_le
      (Nat.mul_lt_mul_of_pos_right (contactWord_lt K i) (Nat.two_pow_pos r)) hi
  exact Nat.or_lt_two_pow (Nat.or_lt_two_pow (Nat.or_lt_two_pow
    (Nat.or_lt_two_pow (Nat.or_lt_two_pow (by decide) (sh 0 3 (by decide)))
      (sh 1 6 (by decide))) (sh 2 10 (by decide)))
      (sh 3 15 (by decide))) (sh 4 21 (by decide))

private theorem edgePairBits8 :
    ((edgePairs 8).map (fun p => pairBit p.1 p.2)).Perm (List.range 28) := by decide

private def fastTriangleWeight (mask : Nat) : Nat := (List.range 28).countP mask.testBit

private theorem fastTriangleWeight_correct (K : TriangleKernel) :
    fastTriangleWeight (triangleKernelMask K) = triangleKernelWeight K := by
  unfold fastTriangleWeight triangleKernelWeight
  rw [← edgePairBits8.countP_eq,List.countP_map]
  apply List.countP_congr
  intro e he
  have ne : e.1 ≠ e.2 := fun eq => Nat.ne_of_lt (edgePairs_lt_of_mem he) (congrArg Fin.val eq)
  have hit := triangleKernelMask_correct K e.1 e.2
  simpa only [Function.comp_apply,packedGraph,decide_eq_true ne,Bool.true_and] using Iff.of_eq (congrArg (· = true) hit)

private def triangleCentreMask (largest : Nat) : Nat :=
  let p := largest + 1
  ((List.range largest).map (fun k => 2^(k*(k+1)/2+k))).sum +
    ((List.range' p (5-p)).map (fun k => 2^(k*(k-1)/2+1))).sum

private def triangleKernelAdmissible (longest : Nat) (base : List Nat) : Bool :=
  let linked (p : Nat) := 0 < base.countP (fun m => m.testBit p)
  decide (linked 0 && linked longest) &&
    decide (2 ≤ base.countP (fun m => m.testBit 0 || m.testBit longest)) &&
    (List.range (longest+1)).all (fun p => decide (base.countP (fun m => m.testBit p) ≤ 2))

private def triangleOuterRows (b : Nat) : Nat → List (List Nat)
  | 0 => [[]]
  | k+1 => (List.range b).flatMap (fun a => (triangleOuterRows b k).map (a :: ·))

private def triangleInnerWords : Nat → List Nat
  | 2 => [149,151,157,159,181,183,189,191,213,215,221,223,245,247,253,255,405,407,413,415,437,439,445,447,469,471,477,479,501,503,509,511,661,663,669,671,693,695,701,703,725,727,733,735,757,759,765,767,917,919,925,927,949,951,957,959,981,983,989,991,1013,1015,1021,1023]
  | 3 => [165,167,173,175,181,183,189,191,229,231,237,239,245,247,253,255,421,423,429,431,437,439,445,447,485,487,493,495,501,503,509,511,677,679,685,687,693,695,701,703,741,743,749,751,757,759,765,767,933,935,941,943,949,951,957,959,997,999,1005,1007,1013,1015,1021,1023]
  | 4 => [549,551,557,559,565,567,573,575,613,615,621,623,629,631,637,639,677,679,685,687,693,695,701,703,741,743,749,751,757,759,765,767,805,807,813,815,821,823,829,831,869,871,877,879,885,887,893,895,933,935,941,943,949,951,957,959,997,999,1005,1007,1013,1015,1021,1023]
  | _ => []

private theorem triangleInnerWords_mem : ∀ d : Fin 3, ∀ u : Fin 1024,
    containsMask (triangleCentreMask (d.val+2)) u.val = true →
    u.val ∈ triangleInnerWords (d.val+2) := by decide +kernel

private def triangleCensus (longest : Nat) (head : Nat) : List TriangleKernel :=
  let b := 2^(longest+1)
  let inner := triangleInnerWords longest
  (sortedMasks b 2 head).flatMap fun tail =>
    if triangleKernelAdmissible longest (head :: tail) then
      (triangleOuterRows (2^(4-longest)) 3).flatMap fun extra =>
        inner.map fun bits => ⟨(head :: tail).zipWith (fun x y => x + b*y) extra, bits, longest⟩
    else []

private theorem triangleOuterRows_mem {xs : List Nat} (cap : ∀ x ∈ xs, x < b) :
    xs ∈ triangleOuterRows b xs.length := by
  induction xs with
  | nil => simp [triangleOuterRows]
  | cons x xs ih =>
    apply List.mem_flatMap.mpr
    refine ⟨x,List.mem_range.mpr (cap x (List.mem_cons_self ..)),List.mem_map.mpr ⟨xs,?_,rfl⟩⟩
    exact ih (fun a ha => cap a (List.mem_cons_of_mem _ ha))


private theorem triangleCentre_test : ∀ k : Fin 3, ∀ v : Fin 1024,
    (∀ i : Fin 4, i.val < k.val+2 →
      packedGraph v.val (i.castAdd 1) i.succ = true) →
    (∀ i : Fin 5, k.val+2 < i.val → packedGraph v.val 1 i = true) →
    containsMask (triangleCentreMask (k.val+2)) v.val = true := by decide +kernel

private structure TriangleEmbedding (G : Graph n) (c : Fin 3 → Fin n) (o : Fin 5 → Fin n)
    (largest : Nat) where
  code : TriangleKernel
  mode : code.longest = largest
  head : Nat
  headBound : head < 2^(largest+1)
  present : code ∈ triangleCensus largest head
  label : Fin 8 → Fin n
  injective : Function.Injective label
  iso : ∀ i j, triangleKernelEdge code i j = true ↔ G.Adj (label i) (label j)
  rank : Fin 3 → Fin 3
  rankInj : Function.Injective rank
  rankSurj : ∀ i, ∃ j, rank j = i
  labelsClique : ∀ i : Fin 3, label (i.castAdd 5) = c (rank i)
  labelsExterior : ∀ i : Fin 5, label (i.natAdd 3) = o i

private theorem exists_triangle_embedding {G : Graph n} {c : Fin 3 → Fin n} (A : AttachmentFrame c)
    (clique : ∀ i j, i ≠ j → G.Adj (c i) (c j)) (noFour : ¬ G.ContainsClique 4)
    (o : Fin 5 → Fin n) (oInj : Function.Injective o) (oOut : ∀ i, o i ∈ A.out)
    (largest : Nat) (lo : 2 ≤ largest) (hi : largest ≤ 4)
    (steps : ∀ i : Fin 4, i.val < largest → G.Adj (o (i.castAdd 1)) (o i.succ))
    (centre : ∀ i : Fin 5, largest < i.val → G.Adj (o 1) (o i))
    {a b : Fin 3} (ab : a ≠ b) (first : G.Adj (o 0) (c a))
    (last : G.Adj (o ⟨largest,by omega⟩) (c b)) :
    Nonempty (TriangleEmbedding G c o largest) := by
  classical
  let p := largest+1
  let flag (i : Fin 3) (j : Fin 5) := decide (G.Adj (o j) (c i))
  let base (i : Fin 3) := bitWord p (fun j => flag i (j.castLE (by omega)))
  let extra (i : Fin 3) := bitWord (4-largest) (fun j => flag i ⟨p+j.val,by have := j.isLt; omega⟩)
  let le (i j : Fin 3) := decide (base i ≤ base j)
  let sorted := (List.finRange 3).mergeSort le
  have perm := List.mergeSort_perm (List.finRange 3) le
  have len : sorted.length = 3 := perm.length_eq.trans List.length_finRange
  have nd : sorted.Nodup := perm.nodup_iff.mpr (List.nodup_finRange 3)
  let rank (i : Fin 3) := inList sorted (i.cast len.symm)
  have ri : Function.Injective rank := fun _ _ e =>
    Fin.ext (congrArg (fun j : Fin sorted.length => j.val) (inList_injective sorted nd e))
  have rs (i : Fin 3) : ∃ j, rank j = i := by
    obtain ⟨j,hj,e⟩ := List.getElem_of_mem (perm.mem_iff.mpr (List.mem_finRange i))
    exact ⟨⟨j,len ▸ hj⟩,e⟩
  let f (i : Fin 8) := Fin.addCases (m := 3) (n := 5) (motive := fun _ => Fin n) (c ∘ rank) o i
  have fi : Function.Injective f := by
    intro i j he
    change Fin (3+5) at i j
    induction i using Fin.addCases <;> induction j using Fin.addCases <;>
      simp only [f,Fin.addCases_left,Fin.addCases_right,Function.comp_apply] at he
    · exact congrArg _ (ri (A.injective he))
    · exact ((A.fresh _ (oOut _) _) he.symm).elim
    · exact ((A.fresh _ (oOut _) _) he).elim
    · exact congrArg _ (oInj he)
  let baseRows := sorted.map base
  let extraRows := sorted.map extra
  let rows := baseRows.zipWith (fun x y => x + 2^p*y) extraRows
  let outEdge (i j : Fin 5) := decide (G.Adj (o i) (o j))
  let bits := graphWord 5 outEdge
  let K : TriangleKernel := ⟨rows,bits,largest⟩
  have oEdge (i j : Fin 5) : packedGraph bits i j = true ↔ G.Adj (o i) (o j) := by
    have sym (i j : Fin 5) : outEdge j i = outEdge i j := by
      apply Bool.eq_iff_iff.mpr
      change (decide (G.Adj (o j) (o i)) = true) ↔ decide (G.Adj (o i) (o j)) = true
      simp only [decide_eq_true_eq]
      exact ⟨G.symmetric,G.symmetric⟩
    have none (i : Fin 5) : outEdge i i = false := by
      change decide (G.Adj (o i) (o i)) = false
      exact decide_eq_false (G.loopless _)
    have eq := graphWord_correct outEdge sym none pairBit_known5 i j
    rw [show bits = graphWord 5 outEdge by rfl,eq]
    change (decide (G.Adj (o i) (o j)) = true) ↔ _
    simp only [decide_eq_true_eq]
  have bitsBound : bits < 1024 := bitWord_lt _
  have force : containsMask (triangleCentreMask largest) bits = true := by
    have e := triangleCentre_test ⟨largest-2,by omega⟩ ⟨bits,bitsBound⟩
    change (∀ i : Fin 4, i.val < largest-2+2 →
        packedGraph bits (i.castAdd 1) i.succ = true) →
      (∀ i : Fin 5, largest-2+2 < i.val → packedGraph bits 1 i = true) → _ at e
    rw [show largest-2+2=largest by omega] at e
    exact e (fun i h => (oEdge _ _).mpr (steps i h)) (fun i h => (oEdge _ _).mpr (centre i h))
  have bit (i : Fin 3) (j : Fin 5) : (base i + 2^p*extra i).testBit j.val = flag i j := by
    rw [Nat.add_comm,Nat.testBit_two_pow_mul_add _ (bitWord_lt _)]
    by_cases lt : j.val < p
    · rw [ite_eq_left lt]
      let k : Fin p := ⟨j.val,lt⟩
      exact (bitWord_bit _ k).trans (congrArg (flag i) (Fin.ext rfl))
    · rw [ite_eq_right lt]
      let k : Fin (4-largest) := ⟨j.val-p,by have := j.isLt; omega⟩
      exact (bitWord_bit _ k).trans (congrArg (flag i) (Fin.ext (by
        change p + (j.val-p) = j.val
        omega)))
  have baseBit (i : Fin 3) (j : Nat) (lt : j < p) :
      (base i).testBit j = flag i (⟨j,by omega⟩ : Fin 5) := bitWord_bit _ ⟨j,lt⟩
  have countRows (pred : Nat → Bool) :
      baseRows.countP pred = (List.finRange 3).countP (pred ∘ base) :=
    by rw [show baseRows = sorted.map base by rfl,List.countP_map]; exact perm.countP_eq _
  have baseCap (j : Nat) (lt : j < p) : baseRows.countP (fun m => m.testBit j) ≤ 2 := by
    rw [countRows]
    have h := A.triangle_contact_le_two clique noFour (oOut ⟨j,by omega⟩)
    unfold Graph.degreeIn labelList at h
    rw [List.countP_map] at h
    have eq : ((fun m => m.testBit j) ∘ base) = (fun i => flag i ⟨j,by omega⟩) := by
      funext i
      exact baseBit i j lt
    rw [eq]
    exact h
  have ha : (base a).testBit 0 = true := (baseBit _ _ (by omega)).trans (decide_eq_true first)
  have hb : (base b).testBit largest = true :=
    (baseBit _ _ (by omega)).trans (decide_eq_true last)
  have positive (q : Nat → Bool) (i : Fin 3) (h : q (base i) = true) : 0 < baseRows.countP q := by
    rw [countRows]
    exact Nat.pos_of_ne_zero (fun z => List.countP_eq_zero.mp z i (List.mem_finRange i) h)
  let endMark (v : Nat) := v.testBit 0 || v.testBit largest
  have two : 2 ≤ baseRows.countP endMark := by
    rw [countRows,List.countP_eq_length_filter]
    have aa : a ∈ (List.finRange 3).filter (endMark ∘ base) :=
      List.mem_filter.mpr ⟨List.mem_finRange a,Bool.or_eq_true_iff.mpr (Or.inl ha)⟩
    have bb : b ∈ (List.finRange 3).filter (endMark ∘ base) :=
      List.mem_filter.mpr ⟨List.mem_finRange b,Bool.or_eq_true_iff.mpr (Or.inr hb)⟩
    exact (show ([a,b] : List (Fin 3)).Nodup by simp [ab]).length_le_of_subset (by
      intro z hz
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
      exact hz.elim (· ▸ aa) (· ▸ bb))
  have admitKernel : triangleKernelAdmissible largest baseRows = true := by
    have one := positive (fun m => m.testBit 0) a ha
    have two' := positive (fun m => m.testBit largest) b hb
    have extra : (List.range (largest+1)).all
        (fun j => decide (baseRows.countP (fun m => m.testBit j) ≤ 2)) = true := by
      apply List.all_eq_true.mpr
      exact fun j hj => decide_eq_true (baseCap j (List.mem_range.mp hj))
    change 2 ≤ baseRows.countP (fun m => m.testBit 0 || m.testBit largest) at two
    simp only [triangleKernelAdmissible,decide_eq_true one,decide_eq_true two',
      decide_eq_true two,extra,Bool.and_self,decide_true]
  have baselen : baseRows.length = 3 := by simp [baseRows,len]
  have extralen : extraRows.length = 3 := by simp [extraRows,len]
  have row (i : Fin 3) : triangleRow K i = base (rank i) + 2^p*extra (rank i) := by
    unfold triangleRow K
    have h : i.val < rows.length := by simp [rows,baselen,extralen]
    rw [List.getElem?_eq_getElem h]
    simp only [Option.getD_some,rows,List.getElem_zipWith,baseRows,extraRows,List.getElem_map]
    rfl
  have iso (i j : Fin 8) : triangleKernelEdge K i j = true ↔ G.Adj (f i) (f j) := by
    change Fin (3+5) at i j
    induction i using Fin.addCases <;> induction j using Fin.addCases <;>
      simp only [f,triangleKernelEdge,Fin.addCases_left,Fin.addCases_right,Function.comp_apply]
    · exact ⟨fun e => clique _ _ (fun eq => of_decide_eq_true e (ri eq)),
        fun edge => decide_eq_true (fun eq => adj_ne edge (congrArg (c ∘ rank) eq))⟩
    · rw [row,bit]
      exact ⟨fun e => G.symmetric (of_decide_eq_true e),fun e => decide_eq_true (G.symmetric e)⟩
    · rw [row,bit]
      exact ⟨of_decide_eq_true,decide_eq_true⟩
    · exact oEdge _ _
  have sortedRows : baseRows.Pairwise (· ≤ ·) := by
    apply List.pairwise_map.mpr
    have h := List.pairwise_mergeSort (le := le)
      (by intro x y z a b; simp only [le,decide_eq_true_eq] at a b ⊢; omega)
      (by intro x y; rcases Nat.le_total (base x) (base y) with h | h <;> simp [le,h])
      (List.finRange 3)
    exact h.imp (fun h => of_decide_eq_true h)
  obtain ⟨head,tail,eq⟩ : ∃ head tail, baseRows = head :: tail := by
    cases h : baseRows with
    | nil => simp [h] at baselen
    | cons a b => exact ⟨a,b,rfl⟩
  have bounded (v : Nat) (hv : v ∈ baseRows) : v < 2^p := by
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp hv
    exact bitWord_lt _
  have headBound : head < 2^p := bounded head (by simp [eq])
  have tailLength : tail.length = 2 := by simp [eq] at baselen; omega
  rw [eq] at sortedRows
  have tailOK := mem_sortedMasks tail head (2^p) (List.pairwise_cons.mp sortedRows).2
    (fun v hv => ⟨(List.pairwise_cons.mp sortedRows).1 v hv,bounded v (by simp [eq,hv])⟩)
  rw [tailLength] at tailOK
  have extraOK := triangleOuterRows_mem (xs := extraRows) (b := 2^(4-largest)) (fun v hv => by
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp hv
    exact bitWord_lt _)
  rw [extralen] at extraOK
  refine ⟨⟨K,rfl,head,headBound,?_,f,fi,iso,rank,ri,rs,fun _ => Fin.addCases_left ..,
    fun _ => Fin.addCases_right ..⟩⟩
  apply List.mem_flatMap.mpr
  refine ⟨tail,tailOK,?_⟩
  rw [← eq,ite_eq_left admitKernel]
  apply List.mem_flatMap.mpr
  have bitsMem := triangleInnerWords_mem ⟨largest-2,by omega⟩ ⟨bits,bitsBound⟩
  change containsMask (triangleCentreMask (largest-2+2)) bits = true →
    bits ∈ triangleInnerWords (largest-2+2) at bitsMem
  rw [show largest-2+2=largest by omega] at bitsMem
  refine ⟨extraRows,extraOK,List.mem_map.mpr ⟨bits,bitsMem force,rfl⟩⟩


private structure TriangleCoarseCertificate where
  mask : Nat
  budget : Nat
  routes : List Nat
  proof : TriangleLocalProof

private structure TriangleRefinedCertificate where
  mask : Nat
  plain : Option Nat
  routes : List Nat
  proof : TriangleProof

private def coarse4 : List TriangleCoarseCertificate := [
  ⟨34099855, 28, [0, 2893773870039302144, 3400181610739068394, 3400181640804957694, 361729632736263674], .separated [1, 3, 5, 6]⟩,
  ⟨34099863, 28, [0, 2893773870039302144, 3400179411648104942, 2821466886443359742, 1085120291442193656], .separated [0, 3, 5, 6]⟩,
  ⟨34099991, 28, [0, 2893773870039302144, 3400179411648104942, 1085120326036356606, 2821446957792951544], .separated [0, 3, 5, 6]⟩,
  ⟨34132503, 28, [0, 7543189630599323688, 8052400300690763246, 522241014157278718, 517433502339756216], .separated [0, 3, 5, 6, 7]⟩,
  ⟨34165271, 28, [0, 7541778957109035080, 8052398101667367406, 5744162584143781112, 447909491558119544], .separated [0, 3, 5, 6, 7]⟩,
  ⟨34230807, 28, [0, 7541780056603885664, 8052400300622997998, 7466862008239062264, 441105817458503800], .separated [0, 3, 5, 6, 7]⟩,
  ⟨36196887, 28, [0, 7973846344970838056, 9200818480548146670, 4541774326281272830, 3316772515545149560], .separated [0, 3, 5, 6, 7]⟩,
  ⟨38294039, 28, [0, 7613555076170252424, 9200816281524750830, 8615277989140815096, 3965009969179850936], .separated [0, 3, 5, 6, 7]⟩,
  ⟨42488343, 28, [0, 7613556175665103008, 9200818480480381422, 6892582962956795128, 2235509069940584632], .separated [0, 3, 5, 6, 7]⟩,
  ⟨34101839, 28, [0, 3327808284139765760, 3400180536998362574, 2821467985954995678, 1085120291458906614], .separated [1, 3, 5, 6]⟩,
  ⟨34101863, 28, [0, 2966112939053940928, 3400181615033969150, 3400181640804957694, 434068701750884670], .separated [0, 3, 5, 6]⟩,
  ⟨34102031, 28, [0, 3327808284139765760, 3400181636509990382, 3400181640804957694, 2821469085466623486], .separated [1, 3, 5, 6]⟩,
  ⟨34102055, 28, [0, 2966112939053940928, 3400177216985360894, 3400177242756349438, 3400181640804957694], .separated [0, 3, 5, 6]⟩,
  ⟨34134543, 28, [0, 7975531896317200384, 8052399226949991886, 5744163683655350750, 519971483644721662], .separated [1, 3, 5, 6, 7]⟩,
  ⟨34134567, 28, [5224175569897259008, 8052382571065567722, 8052400330756587006, 3404685515310235134, 517455664675158462], .separated [0, 3, 5, 6, 7]⟩,
  ⟨34167311, 28, [5224175569897259008, 8052382571065633004, 8052400330756587006, 7475939576305679870, 522240979512195574], .separated [0, 3, 5, 6, 7]⟩,
  ⟨34167335, 28, [0, 7613837650658590952, 8052400304985598462, 8052400330756521208, 450183420119218558], .separated [0, 3, 5, 6, 7]⟩,
  ⟨34232847, 28, [5224175569897259008, 8052382571065567722, 8052400330756587006, 7475939576305679870, 522240979512195574], .separated [0, 3, 5, 6, 7]⟩,
  ⟨34232871, 28, [0, 7613836551146963144, 8052395906936990206, 8052395932707912952, 447931619231791486], .separated [0, 3, 5, 6, 7]⟩,
  ⟨36198927, 28, [0, 7975531896317200384, 9200817406807375310, 8615279088652384734, 3965295842205235710], .separated [1, 3, 5, 6, 7]⟩,
  ⟨36198951, 28, [4649966616333778944, 9200800750922951146, 9200818510613970430, 4553103695167618558, 3316794677880551806], .separated [0, 3, 5, 6, 7]⟩,
  ⟨38296079, 28, [4649966616333778944, 9200800750923016428, 9200818510613970430, 9198566709726543358, 4541774291636189686], .separated [0, 3, 5, 6, 7]⟩,
  ⟨38296103, 28, [0, 7613837650658590952, 9200818484842981886, 9200818510613904632, 4541492851304430014], .separated [0, 3, 5, 6, 7]⟩,
  ⟨42490383, 28, [4649966616333778944, 9200800750922951146, 9200818510613970430, 9198566709726543358, 4541774291636189686], .separated [0, 3, 5, 6, 7]⟩,
  ⟨42490407, 28, [0, 7613836551146963144, 9200814086794373630, 9200814112565296376, 3965032096853522878], .separated [0, 3, 5, 6, 7]⟩,
  ⟨168317471, 11, [3110791077083267264, 3400147353154404544, 3400172826926513662, 506407770698022140, 3400159478503177468], .deficit [0, 5, 6]⟩,
  ⟨168317495, 11, [2966112939053940928, 3400147353154404544, 3400172818336442878, 3400181640737258744, 3327842571790186814], .deficit [0, 5, 6]⟩,
  ⟨168319503, 11, [3327808284139765760, 3400147353154404544, 3400171740368469454, 506406671253895646, 3400163876534876662], .deficit [0, 3, 6]⟩,
  ⟨168319527, 11, [2966112939053940928, 3400147353154404544, 3400168420355467774, 3400177242756283640, 3327842571790186814], .deficit [0, 3, 6]⟩,
  ⟨168325663, 14, [3400147353154404544, 3400147353154404544, 3400172844107431422, 3400181640737324542, 3400163876551785724], .deficit [5]⟩,
  ⟨168325687, 14, [3400147353154404544, 3400147353154404544, 3400172844107299326, 3400181640737324542, 3327842571790318910], .deficit [5]⟩,
  ⟨168327695, 14, [3400147353154404544, 3400147353154404544, 3400171744663436766, 3400180541293329886, 3400163876551653886], .deficit [3]⟩,
  ⟨168327719, 14, [3400147353154404544, 3400147353154404544, 3400168446126324222, 3400177242756349438, 3327842571790318910], .deficit [3]⟩
]

private def coarse5 : List TriangleCoarseCertificate := [
  ⟨34750999, 10, [2882444501152956416, 7756834805903362510, 5167138862490885368, 367623118891020464, 4794929549435003000], .deficit [0, 6, 7]⟩,
  ⟨34751119, 28, [2882444501152956416, 7759380177000000938, 8052399213996276190, 5745853634067543292, 5015610647362697722], .deficit [1, 3, 6, 7]⟩,
  ⟨34753039, 28, [7962504880835297280, 7764153457020427722, 8052117739087330460, 521678064170152446, 4877203814668238064], .separated [1, 3, 6, 7]⟩,
  ⟨34816527, 10, [2882444501152956416, 8045353254179827086, 5167421454227732894, 439399237985810544, 4724002257668504038], .deficit [1, 6, 7]⟩,
  ⟨34816551, 10, [2882444501152956416, 8044503331685124590, 8049018231909448952, 5169111404673284280, 4944687715169958270], .deficit [0, 3, 7]⟩,
  ⟨34751159, 28, [2954502095190884480, 7759659457180715518, 8052400313575669246, 5746416584020981246, 5736195386519584254], .separated [0, 3, 6, 7]⟩,
  ⟨34751191, 28, [2882444501152956416, 7759098702023207406, 8052400313575669246, 5746416584054537468, 5736195386519584254], .deficit [0, 3, 6, 7]⟩,
  ⟨34751263, 26, [3098617283266773120, 7759652868164156926, 5746416566805986556, 3394464317775281662, 4877208384259751164], .deficit [0, 3, 6, 7]⟩,
  ⟨34751287, 26, [2954502095190884480, 7759650660550822398, 8052400313507970296, 8052400330756454910, 5746416584054537726], .deficit [0, 3, 6, 7]⟩,
  ⟨34751383, 25, [2882444501152956416, 7759096502932310510, 8052400313575669246, 8052400330756587006, 5746416584054537726], .deficit [0, 3, 6, 7]⟩,
  ⟨34753079, 28, [7602216910637236352, 8052383811704572382, 8052400330756587006, 8052400330756587006, 5097898235565702526], .separated [0, 3, 6, 7]⟩,
  ⟨34753111, 28, [2954502095190884480, 8047329082478275070, 8052398131733257722, 8052400330756587006, 5097889438935743866], .deficit [0, 3, 6, 7]⟩,
  ⟨34753175, 19, [2954502095190884480, 8047325783875750366, 7475374427328978430, 7908285108018968062, 8052400322166582520], .deficit [0, 3, 6]⟩,
  ⟨34753303, 28, [2954502095190884480, 8047318086757485054, 8052400330756521208, 3404685515310103038, 4877212782308293880], .deficit [0, 3, 6, 7]⟩,
  ⟨34754071, 28, [7890447286797336704, 8052383828885490142, 8051835181779885308, 3404685515310235134, 4877221578938252540], .separated [0, 3, 6, 7]⟩,
  ⟨34755103, 19, [7746332098713124992, 7761901643247115742, 8052400313508036094, 5159752361693674748, 5159730199391894780], .deficit [0, 6, 7]⟩,
  ⟨34755127, 19, [7602216910637236352, 7761901634657044958, 8052400313508036094, 8052400330756521208, 5087694767655614846], .deficit [0, 6, 7]⟩,
  ⟨34755223, 28, [7530159316599308288, 7763599277925960142, 8052398114552405502, 7475939576305679870, 5736213081482786040], .separated [3, 4, 5, 6]⟩,
  ⟨34755351, 26, [7530159316599308288, 7763591580807694830, 8052400313508036094, 8042196862846631422, 7475935178257005816], .deficit [0, 3, 6, 7]⟩,
  ⟨34757143, 25, [7602216910637236352, 8051820861751134686, 8052398131733323262, 8052400330756587006, 5097898235565702526], .deficit [0, 3, 6, 7]⟩,
  ⟨34759319, 28, [7746332098713124992, 8051829666970966494, 7475374427328978430, 7475939541677440248, 8042196828218259704], .separated [0, 3, 4, 6]⟩,
  ⟨34759447, 28, [7746332098713124992, 8052384919806138878, 8052400330688953854, 8052400330756587006, 7764161157966527736], .separated [0, 3, 4, 6]⟩,
  ⟨34761239, 28, [7746332098713124992, 8051820870341073374, 5169390680626929150, 8052382566503415294, 7692103563928599672], .separated [0, 3, 4, 6]⟩,
  ⟨34816591, 12, [2882444501152956416, 8045362050809720206, 7475657001817341342, 5097898200920619382, 5737321247490570726], .deficit [1, 3]⟩,
  ⟨34816615, 28, [2882444501152956416, 8046770526274316782, 8052400330756587006, 5746416584054537726, 5088802937941653886], .separated [0, 3, 6, 7]⟩,
  ⟨34816783, 28, [2882444501152956416, 8047614951208775086, 8052400330756454910, 8051274430845484538, 4881716656813505022], .separated [1, 3, 6, 7]⟩,
  ⟨34816791, 28, [2882444501152956416, 8047326879160044014, 8052400330756587006, 8052400330756587006, 4881725453443530238], .separated [0, 3, 6, 7]⟩,
  ⟨34816807, 19, [2882444501152956416, 8044512128315017710, 8051270032796941822, 7475939576305614072, 5746416549358598654], .deficit [0, 3, 7]⟩,
  ⟨34817551, 19, [3314790065388945408, 8047605080838110606, 5169673255115159966, 3332610157002358134, 4733097589937371630], .deficit [1, 3, 6]⟩,
  ⟨34817575, 28, [7746332098713124992, 8052384919873772030, 8051270032796876282, 5169674354626919870, 5025822877206804990], .separated [0, 3, 6, 7]⟩,
  ⟨34820623, 28, [7962504880835297280, 8052390430320098766, 8052399231244959198, 5168829929692461566, 5025822877257793014], .separated [1, 3, 6, 7]⟩,
  ⟨34820631, 28, [7602216910637236352, 8051821961330395646, 8052398131733323262, 5168829929692593662, 5097880471278974334], .separated [0, 3, 6, 7]⟩,
  ⟨34820647, 28, [2954502095190884480, 8046755136867518974, 8051270032796876024, 8052400330756454910, 4953783047489813886], .separated [0, 3, 6, 7]⟩,
  ⟨35013151, 19, [3386847659426873472, 8045631460617747966, 5167704028648570108, 3395590183058144766, 4877208384259751164], .deficit [0, 4, 5]⟩,
  ⟨35013175, 28, [3386847659426873472, 8045631460617615870, 8050148529801460984, 8052400330756454910, 5097898235565702526], .separated [0, 5, 6, 7]⟩,
  ⟨35013271, 28, [3242732471350984832, 8045081696820374014, 8051837380803149310, 7908285142680698366, 5746416575464533240], .separated [0, 3, 5, 7]⟩,
  ⟨35013399, 28, [3242732471350984832, 8047320302961666558, 5746416583986838776, 3395590217686186494, 4877208384259685624], .separated [0, 3, 6, 7]⟩,
  ⟨35015191, 19, [3242732471350984832, 8047320302961666558, 5169392879650127096, 3260552562981042686, 4805155179680427128], .deficit [0, 3, 4]⟩,
  ⟨35017239, 28, [8034562474873225344, 8050135335122893310, 8052400330688953854, 8052400330756587006, 5097893837517028472], .separated [0, 4, 5, 6]⟩,
  ⟨35021335, 28, [8034562474873225344, 8049572385169455614, 5167141078695132670, 8052382566503415294, 7692103563928599672], .separated [0, 4, 5, 6]⟩,
  ⟨35078671, 20, [3314790065388945408, 8045354379462311342, 5167422553739360702, 3323532589020216702, 4733097589937371630], .deficit [1, 4, 5]⟩,
  ⟨35078695, 28, [3098617283266773120, 8044509941641902590, 8049022629958057208, 8052400330756454910, 4953783047489813886], .separated [0, 5, 6, 7]⟩,
  ⟨35275295, 19, [3098617283266773120, 7757414261955231230, 5744164765918559742, 513145716533361916, 7461214469637274876], .deficit [0, 3, 5]⟩,
  ⟨35275319, 28, [2954502095190884480, 7757414253365160446, 8050148512620609022, 5746416584054471928, 7394786684643703166], .separated [0, 3, 5, 7]⟩,
  ⟨35275415, 28, [2882444501152956416, 7756849100093491694, 8051837363622231550, 5169955829603630590, 8043304998470874360], .separated [0, 3, 5, 7]⟩,
  ⟨35275543, 28, [2882444501152956416, 7759100900980918766, 5746416566805986814, 3395590217686318590, 7471435701800336632], .separated [0, 3, 5, 6]⟩,
  ⟨35277335, 28, [2954502095190884480, 8047331281503619582, 8051837380803149310, 3404685515310235134, 7399378107762408568], .separated [0, 3, 5, 6, 7]⟩,
  ⟨35279383, 28, [7530159316599308288, 7763604775486196206, 8052400313508036094, 7466862008306695416, 7394804379606904952], .separated [0, 3, 5, 6, 7]⟩,
  ⟨35283479, 28, [8034562474873225344, 8049585579847956990, 5743601833146039806, 5746398854429474040, 7979199107148869752], .separated [0, 3, 4, 5]⟩,
  ⟨35340815, 19, [2882444501152956416, 8045362050809720206, 5743883308190399934, 513145716533230078, 7462340369531402742], .deficit [1, 3, 5]⟩,
  ⟨35340839, 28, [2882444501152956416, 8044514327338281454, 8049022629958123006, 5746416584054471928, 7394786684643703166], .separated [0, 3, 5, 7]⟩,
  ⟨35537431, 28, [3242732471350984832, 8045081696752740862, 5743601833146039806, 3395590217686318590, 7975838862213315704], .separated [0, 3, 4, 5]⟩,
  ⟨36848159, 28, [9199969622941150376, 9205319069403438558, 8628861630668340476, 9195101187567319538, 6884600371698466044], .separated [0, 3, 5, 6, 7]⟩,
  ⟨36848183, 28, [9200532572894456234, 8917091983120657918, 9205322385119247870, 9205322385102338550, 5664137757853350270], .separated [0, 1, 3, 5, 6, 7]⟩,
  ⟨36848279, 28, [7964768776971919400, 9200814082431905262, 9205322367938330110, 9061207197043359230, 6889117406220317178], .separated [0, 3, 5, 6, 7]⟩,
  ⟨36848407, 28, [7964768776971919400, 8912583706271804910, 9205322367938329852, 9195101187584294398, 6894821569233419516], .separated [0, 3, 5, 6, 7]⟩,
  ⟨36850199, 28, [9199951927944259756, 9205319086584356318, 9205322385119247612, 9061207197043227134, 7975830065583422584], .separated [0, 3, 5, 6, 7]⟩,
  ⟨36852247, 28, [7965613201902067816, 9205317957004815854, 9205322367938330110, 9195118917209292286, 7970117106473169016], .separated [0, 3, 5, 6, 7]⟩,
  ⟨36913679, 19, [3314798862120028160, 9200535906059808142, 8628579056179870110, 7393097800134211696, 6309269910912104942], .deficit [3, 4, 5]⟩,
  ⟨36913703, 28, [7964773174986450984, 9200818480548146670, 9205322385119247870, 9204759435165677820, 5665263657696754046], .separated [0, 3, 5, 6, 7]⟩,
  ⟨37372439, 28, [7964768776971919400, 9200818480548146670, 9205322367938330110, 9196227087495331326, 7965617630016499832], .separated [0, 3, 5, 6, 7]⟩,
  ⟨38945311, 28, [9199969622941083820, 9205319069403438558, 8628861630668340476, 9195101187550540282, 6884600371698466044], .separated [0, 3, 5, 6, 7]⟩,
  ⟨38945335, 28, [7604760082659672296, 9200814086794373630, 9205322367938330110, 9205322385085625592, 6889117440882113022], .separated [0, 3, 5, 6, 7]⟩,
  ⟨38945431, 19, [2954510891837554824, 9200247834011077070, 8628296464510721534, 7331824353567995128, 9195101178994157816], .deficit [0, 3, 6]⟩,
  ⟨38945559, 28, [2954510891837554824, 9200248933522704878, 9205322367938264312, 9195101187584162302, 6318360814782446840], .separated [3, 4, 5, 7]⟩,
  ⟨38947351, 19, [2954510891837554824, 9200247838306044382, 8628296481691573496, 7908267378393838078, 6318365204241116408], .deficit [0, 3, 6]⟩,
  ⟨38949399, 28, [7604477508171333768, 9204751708516354510, 9205320168915066366, 8618658162758319352, 8618636035084581112], .separated [3, 4, 5, 6, 7]⟩,
  ⟨39010831, 28, [7892715580999346336, 9200818480548146670, 9205322385119247870, 9204196485208013306, 7899181013781805558], .separated [0, 3, 5, 6, 7]⟩,
  ⟨39010855, 28, [7604478607682961576, 9200818480548014574, 9205322385119247870, 9205040910142471352, 7899189810360842750], .separated [0, 3, 5, 6, 7]⟩,
  ⟨39207447, 28, [3242746765625524392, 9200255552070461950, 9204759435165744376, 7899189810428475902, 6318360806192508152], .separated [0, 3, 4, 5, 7]⟩,
  ⟨39469591, 28, [2954510891837554824, 9200253331571313134, 9204759417984892414, 8619766333044358392, 8614136558627911928], .separated [0, 3, 5, 6, 7]⟩,
  ⟨41042455, 28, [8047047603206596780, 9205319069403438558, 8628861630668340476, 9050985999508208122, 6884600371698466044], .separated [0, 3, 5, 6, 7]⟩,
  ⟨43139615, 28, [7749431623065592032, 7759661664794050046, 9203070566983269886, 2251623822970846460, 7753939925803465980], .separated [0, 3, 5, 6, 7]⟩,
  ⟨43139639, 28, [7604751286013001952, 7759661656203979262, 9205322367870696958, 9205322385119182072, 9195101187584162302], .separated [0, 3, 5, 6, 7]⟩,
  ⟨43139735, 28, [7604469811036291232, 7759661651909011950, 9205322367938330110, 9061207197043359230, 9195101152922498296], .separated [0, 3, 5, 6, 7]⟩,
  ⟨43139863, 28, [7604469811036291232, 7759661651909011950, 9205322367870696958, 9205322385119247870, 7764161157966527736], .separated [0, 3, 5, 6, 7]⟩,
  ⟨43141655, 28, [7604751286029779176, 9205317961232017918, 9205322385119247870, 9205322385119247870, 7764161157966527736], .separated [0, 3, 5, 6, 7]⟩,
  ⟨43143703, 28, [7604751286013001952, 7764165526414289390, 9205322367870696958, 6899338638417132792, 9195118882547364088], .separated [0, 3, 5, 6, 7]⟩,
  ⟨43147799, 28, [7753933302842573040, 9205317969821956606, 9205322385051614718, 9205322385119182072, 7753939925769711864], .separated [0, 3, 4, 5, 6, 7]⟩,
  ⟨43205135, 28, [7748600392915134624, 9200818480548146670, 9205322385119247870, 9204759435165677820, 7755065825697593846], .separated [0, 3, 5, 6, 7]⟩,
  ⟨43205159, 28, [2954510891837554824, 9199685983565105646, 9204192087159536888, 8628017205737994424, 8619766333044292094], .separated [3, 4, 5, 7]⟩,
  ⟨43663895, 28, [7604478607666184352, 7759666049957620206, 9205322367870696958, 4557607569672830200, 9196227052833403128], .separated [0, 3, 5, 6, 7]⟩,
  ⟨45236759, 28, [8047329078183242218, 8917091987415629294, 9205322385119247870, 9061207197043293690, 8042170301929944570], .separated [0, 1, 3, 5, 6, 7]⟩,
  ⟨47333911, 28, [7604760082659672296, 9200814086794373630, 9205322367938330110, 9061207197043293432, 9195092390954269182], .separated [0, 3, 5, 6, 7]⟩,
  ⟨168968735, 19, [3386864152640266400, 9198566692477992446, 6897086820281220348, 1088480536394526960, 6029004504083201276], .deficit [0, 3, 5]⟩,
  ⟨168968759, 28, [3386864152640266400, 9198566683887921662, 9203070566983204088, 6899338638366666992, 6898212703877855742], .separated [0, 3, 5, 7]⟩,
  ⟨168968855, 28, [3242746765541114016, 9198003729639516654, 9204759417984892414, 6899338603755402488, 6898212695254294776], .separated [0, 3, 5, 7]⟩,
  ⟨168968983, 28, [3242746765541114016, 9200255530526943726, 6899338621168581880, 3394464317775149566, 6030130438622346488], .separated [0, 3, 5, 6]⟩,
  ⟨168970775, 28, [3242746765625524392, 9200255552070461950, 9204759435165744376, 3404667751023374846, 6030134828081016056], .separated [0, 3, 4, 5, 7]⟩,
  ⟨169034255, 19, [3314805459090710528, 9198285204684008878, 6896805362552928702, 1087917586474645744, 6318365173891070438], .deficit [1, 3, 5]⟩,
  ⟨169034279, 28, [3098629378431557792, 9197440779749550574, 9201944684320718072, 6898494213486852280, 6899338603721259518], .separated [0, 3, 5, 7]⟩,
  ⟨169230871, 28, [3242746765541114016, 9198003751115401726, 6896523887508634872, 3395590183058012670, 6030130430032407800], .separated [0, 3, 4, 5]⟩,
  ⟨169493015, 19, [3242746765541114016, 9198003729639516654, 6896523870327782910, 1089606470984203512, 9199692576041005304], .deficit [0, 3, 5]⟩,
  ⟨173163031, 28, [3242746765625524392, 9200255552070461950, 9204759435165744376, 8043304998470808062, 6318360806192508152], .separated [0, 3, 4, 5, 7]⟩
]

private def coarse6 : List TriangleCoarseCertificate := [
  ⟨143673871, 12, [6245174017935990090, 9205033196377987228, 9060925704852174270, 9056703322504459770, 4255775787715188976], .deficit [3, 4]⟩,
  ⟨143671967, 11, [5737686168591121854, 8052395915527060990, 9205322333259756784, 4260281895855322364, 1948668374770515454], .deficit [0, 4, 5]⟩,
  ⟨143673943, 18, [5595822772812589502, 9205314688468049370, 9205322333276467710, 9061207188453420284, 4255786954378508794], .deficit [0, 3, 7]⟩,
  ⟨143674903, 28, [6177620294108269022, 9204751738582244568, 9205322385119247870, 9205322385119247870, 4255795751008599292], .separated [0, 3, 4, 6]⟩,
  ⟨143675935, 19, [6314979798200606174, 9203066168934661372, 4260299608332959230, 1953189978833157372, 6893691099747712252], .deficit [0, 4, 7]⟩,
  ⟨143676047, 28, [6893422960909675946, 9205314671287065054, 9205322367938264570, 4260299625513876990, 6893708864000818682], .separated [0, 1, 3, 7]⟩,
  ⟨143680143, 28, [6898208340457553406, 9205314671287197150, 9205322350491073788, 4260299621185353198, 1953163452645702138], .separated [0, 3, 6, 7]⟩,
  ⟨143680279, 28, [6895382576714848766, 9205316870310460894, 8628861630668340734, 9128760907986103678, 4260273099258920184], .separated [0, 1, 4, 7]⟩,
  ⟨143684119, 28, [6174805534676425182, 9058947682323881438, 9205322385119247870, 4260299625513876990, 6898194974252924152], .separated [0, 1, 3, 4]⟩,
  ⟨143737375, 28, [9196587571006913982, 9203070584231820540, 9205322385119115774, 9205322385102338550, 6890243306165107964], .separated [0, 2, 5, 7]⟩,
  ⟨143737391, 13, [9196587566711881130, 9203065086671584734, 9061207197043293690, 9196227052782615030, 6885728436006608378], .deficit [1, 4, 5]⟩,
  ⟨143737399, 25, [8043658910982310334, 9203070567050903038, 9205322385085625592, 9061207197026449910, 6890243306165108222], .deficit [0, 5, 7]⟩,
  ⟨143737423, 28, [8043673200877546890, 9205039810630909342, 9205040910142537150, 9061207162398276086, 6890243301853297888], .separated [1, 3, 5, 7]⟩,
  ⟨143737431, 28, [7899554714332244398, 9205321268426702302, 9205322350457517308, 9061207188436643318, 6890243340793216506], .deficit [0, 2, 3, 7]⟩,
  ⟨143737487, 28, [8043674300456807850, 9205320186095984126, 9205322385119182330, 9196227087495331326, 6894823768258698746], .separated [0, 3, 5, 7]⟩,
  ⟨143737495, 12, [5593568768539298222, 9060642030885740030, 9204759400504014072, 9205322376529177086, 6899338603755402488], .deficit [0, 3, 5]⟩,
  ⟨143737615, 28, [8043673200877546890, 9205038711119273406, 4269377193512663550, 9060081297064689150, 9196218290865437948], .deficit [0, 1, 3, 7]⟩,
  ⟨143737623, 15, [5593559971909405102, 9204759417984826616, 9205322385119115774, 9205322385119247870, 9196227087495265528], .deficit [0, 3, 7]⟩,
  ⟨143738383, 28, [9198838268155313546, 9132975619521109020, 9205040910142471610, 9205304620849298934, 9200809709689044458], .separated [1, 2, 3, 7]⟩,
  ⟨143738391, 28, [6749578273633159678, 9204756136630852824, 9204759435165810174, 9205322385119247870, 9205304620832454138], .separated [0, 3, 4, 7]⟩,
  ⟨143741455, 18, [9197149408563752330, 9133257094497819740, 4269095718536019386, 9204196485140445694, 6894816999641906416], .deficit [1, 3, 7]⟩,
  ⟨143745551, 28, [9201090363181415834, 9202788009743482270, 9205040910142537150, 9061189432790055422, 6890234509518372080], .separated [1, 2, 4, 5, 7]⟩,
  ⟨143745559, 20, [6750985913662249406, 9058390247179230718, 9204741670912572664, 9205313588489222654, 6899320874163961080], .deficit [0, 4, 7]⟩,
  ⟨143803023, 28, [7971612308370271530, 9205317969889721854, 9205322367938330110, 4269377193479238908, 4259147199347751418], .separated [1, 3, 5, 7]⟩,
  ⟨143803159, 12, [7899543718611454382, 9204755019868651006, 4269377176331812088, 9204196485208078846, 4269368396882836728], .deficit [0, 3, 7]⟩,
  ⟨143811095, 28, [8480507806401763742, 8626039165995425246, 9204759435165810174, 4269359429259558136, 4259147164686020856], .separated [0, 1, 3, 4]⟩,
  ⟨143933983, 19, [6314138671805349310, 8626605431664671996, 8619766298416250366, 9191714381664353532, 1958880775675575548], .deficit [0, 4, 7]⟩,
  ⟨143934095, 28, [9196596354819468714, 9205322385119247870, 9205322385119182330, 9124169493457403004, 1958878576652114426], .separated [0, 1, 3, 5, 7]⟩,
  ⟨143934103, 28, [9052476768627272110, 9060644247089921534, 9204759435165810174, 9205313553861115128, 1963393438187053304], .separated [0, 3, 5, 7]⟩,
  ⟨143934231, 15, [9052467971997378990, 9204755037049568766, 9205322350491074046, 9205322385119247870, 4269368396882836728], .deficit [0, 3, 7]⟩,
  ⟨143942167, 20, [6174527358234606014, 8481927293635345918, 8628280916461731326, 9191714381731921144, 4269368396849148152], .deficit [0, 1, 4]⟩,
  ⟨143999503, 28, [9196587558121942442, 9130731515217181756, 9205040910142471610, 9196227052867157502, 6894823763963731434], .separated [1, 2, 5, 7]⟩,
  ⟨144196127, 20, [7467209160774630846, 7473687758169701886, 8619766315863506172, 1949785443372953840, 4254652086844390652], .deficit [0, 5, 7]⟩,
  ⟨144196151, 25, [7467206953161296318, 7473687758169701886, 8628861613487357176, 9196227087444799728, 4255776887243667934], .deficit [0, 3, 4, 5]⟩,
  ⟨144196239, 28, [7971612308370271530, 8052400313575669246, 9205322367938330110, 9196227087461774588, 4255778021383404026], .separated [1, 3, 5, 7]⟩,
  ⟨144196375, 26, [7899552515241347502, 8051837363554598398, 9196227070314347768, 9200818510613838334, 9196227087495265528], .deficit [0, 3, 5, 7]⟩,
  ⟨144198167, 28, [7901804320423741886, 9060644247089921534, 9204759435165810174, 9205295858864291064, 4255795751008401656], .separated [0, 3, 5, 7]⟩,
  ⟨144200215, 28, [9052756044580719086, 9205322367870696958, 9205322367938330110, 6890261070418214136, 9200800746327044344], .separated [0, 3, 5, 7]⟩,
  ⟨144204311, 20, [8480519901566548414, 8481931691683954174, 8628280951089839352, 4183711596037075056, 4268233563943006456], .deficit [0, 4, 7]⟩,
  ⟨144261647, 28, [8043673200877546890, 9202789109255110078, 9205040910142537150, 9052111899419310590, 9191723178345037040], .separated [1, 3, 5, 7]⟩,
  ⟨144261655, 26, [7899552515241347502, 9058392429021576702, 9195664137541827832, 9200818510613838334, 9196227087495265528], .deficit [0, 3, 5, 7]⟩,
  ⟨144458263, 25, [8476016014176364974, 8481931691683954174, 8619203383090986494, 9191714381731921144, 4264872219462136024], .deficit [0, 1, 3, 5]⟩,
  ⟨147866159, 11, [5163183660997533150, 7473687775418252798, 8484746442575476976, 4548512237420607994, 2238015819583585790], .deficit [1, 3, 4]⟩,
  ⟨147866215, 13, [5451993453458729454, 8052393733684715006, 9205322385102338550, 4116166707812924922, 2238014754699999710], .deficit [0, 5, 6]⟩,
  ⟨147866383, 28, [5669573610468797742, 8052400330756454910, 9205322385119182330, 9061207197043293690, 4548503475418954238], .separated [0, 1, 3, 5]⟩,
  ⟨147866391, 25, [5593850243583642094, 8051837380803149310, 8917092008959081720, 9133264791013554558, 4548503475419086334], .deficit [0, 3, 5]⟩,
  ⟨147867151, 19, [5093096388575354126, 7980060162230188318, 9205023145872588214, 9133238225886378342, 4544017326243707374], .deficit [1, 3, 6]⟩,
  ⟨147867175, 28, [6034630997411748318, 9204189888136273402, 9205322385119247870, 9133264791081187710, 4544007263336135134], .separated [0, 1, 3, 4, 6]⟩,
  ⟨147870223, 28, [6250803792420003150, 9205321285607487966, 8917092008959147518, 8917092008959147260, 9200800746343889398], .separated [1, 3, 4, 6]⟩,
  ⟨147874319, 20, [5095348466488171806, 8554269661254647070, 8628562391438326206, 4111653997737703648, 2242519694071953910], .deficit [1, 4, 6]⟩,
  ⟨147874343, 20, [4877768309478103518, 8337246956637904382, 8627735730757238008, 8989131838752061560, 4548503440723147262], .deficit [0, 3, 4]⟩,
  ⟨147997199, 11, [8045353254179827086, 9202788009743482270, 4124980530460063932, 8907996676690147830, 9191714377420242406], .deficit [0, 2, 3]⟩,
  ⟨148128271, 19, [6243774338634087726, 8554270760766142782, 8619484823439539646, 9119656787693926782, 2247111147523799526], .deficit [0, 1, 5]⟩,
  ⟨148390415, 20, [7396843702320885006, 7401348706403614014, 8619484858067581374, 1805670255330621680, 4544008358603651558], .deficit [1, 3, 5]⟩,
  ⟨148390439, 25, [7179258047750572526, 7184331499347115518, 8627735730757238008, 8980054305381316728, 4544007263336135134], .deficit [0, 5, 6, 7]⟩,
  ⟨160449167, 28, [5669855111216364910, 8052400330756454910, 9205322385102470646, 9205322385119247870, 4547384173114546686], .separated [1, 3, 5, 6]⟩,
  ⟨160449175, 28, [5020208659498093054, 7331824388229791230, 9204759417968115190, 9205313588489354750, 4547386328919764216], .deficit [0, 2, 5]⟩,
  ⟨160451095, 28, [5025824139656645086, 7908285142680698366, 9205322385085691390, 9205322385119247870, 4548529993083972856], .separated [0, 2, 4, 6]⟩,
  ⟨160453143, 28, [6175368501810780638, 9203070584164187646, 8917092008959147518, 9205322385119247870, 9204178720954973432], .separated [0, 1, 3, 4]⟩,
  ⟨160457239, 20, [5022446447448119774, 8482494641637391870, 8628843866415103224, 9205313588489222654, 9204178720954973432], .deficit [0, 4, 6]⟩,
  ⟨160514575, 28, [9197432013117980158, 9203070584231820540, 8917092008959147518, 9205322385119247870, 9196224849548926188], .separated [0, 4, 5, 7]⟩,
  ⟨160580119, 28, [8620966852028393982, 8626609829713280510, 9132701823946964350, 6899338638417198590, 4547386328919764216], .deficit [0, 1, 5]⟩,
  ⟨160711191, 13, [6170867925840394750, 8482494641637326072, 8619766298416118270, 9056694525840555518, 4557606461571263704], .deficit [0, 4, 7]⟩,
  ⟨160973335, 15, [7323942804268345854, 7329572587274731006, 8619766333044358392, 9200818510613838334, 9195100079482662104], .deficit [0, 3, 5]⟩,
  ⟨177226271, 19, [5164317241308872190, 7475939559057128700, 3972051500417154558, 2238024650774019324, 6605469656582716668], .deficit [0, 2, 5]⟩,
  ⟨177226383, 28, [5667884760604257578, 8052400313507903998, 9205322367938264570, 4548512272048979454, 6893697868347661818], .separated [0, 1, 3, 5]⟩,
  ⟨177234455, 28, [5025829645806819838, 8484746442524818942, 8628861630668340734, 9200800780988906744, 8915957277756289272], .separated [0, 2, 4, 5, 6]⟩,
  ⟨177291791, 28, [8045926101344234922, 9205322385119247870, 9205322385119182330, 9196227087427566078, 6894823733613747440], .separated [0, 1, 3, 5, 7]⟩,
  ⟨177291799, 15, [5595824967475333550, 9061204980839177726, 4557607569672895998, 9205322385119247870, 6899338603755402488], .deficit [0, 3, 5]⟩,
  ⟨177357335, 28, [7901808714177382830, 9205322367870696958, 9205322367938330110, 2251623822970780920, 8915957277756289272], .separated [0, 3, 5, 7]⟩,
  ⟨177750551, 25, [7325347959726475694, 7331824370981240318, 8619766315863506430, 2238024650841586936, 8912587000280314072], .deficit [0, 2, 5, 7]⟩,
  ⟨181420559, 19, [5093102959876369678, 7403880882755991902, 3972051517598072318, 2165967056803592574, 6894825932636944886], .deficit [1, 3, 6]⟩,
  ⟨194003479, 13, [5021325762711603710, 7331824388162092280, 3972051517597940222, 6750719575768399358, 9204195351068343512], .deficit [0, 3, 6]⟩,
  ⟨210780703, 20, [5167687518254259678, 7475935161008520702, 3972069230042152188, 1948668340091810032, 1954289317928762620], .deficit [0, 4, 6]⟩,
  ⟨210780727, 20, [5167687509664188894, 7475932961985256958, 8628861613487357176, 4548530001623445744, 1954298114558523902], .deficit [0, 4, 6]⟩,
  ⟨210780815, 28, [5674354561902112106, 8052395915527060990, 9205322367938330110, 4548530001640420604, 1954289352556739066], .separated [0, 1, 3, 5, 6]⟩,
  ⟨210780823, 28, [5025269964857215438, 7331253724511935966, 9205322367938330110, 4548529967012181240, 1954298105934962936], .separated [3, 4, 5, 6]⟩,
  ⟨210780951, 20, [5601723022189857262, 8052395915459427838, 4548529984492993784, 6899338638417066494, 4548521205044018424], .deficit [0, 3, 6]⟩,
  ⟨210782743, 28, [5025261172522289630, 7907714496076127710, 9205322385119247870, 9205304620832519678, 4548521196454079736], .separated [0, 3, 4, 6]⟩,
  ⟨210788887, 28, [5023009380224801246, 8484175778806963678, 8628861630668340734, 4548512237420739832, 1954289317895008504], .separated [0, 1, 3, 4]⟩,
  ⟨210846223, 28, [9205312484682759630, 9132975619521109278, 4557607569672763902, 9060063532862373366, 6890234505223404768], .separated [1, 3, 4, 6]⟩,
  ⟨210846231, 28, [5601723026552457726, 9060640948555029982, 8628861630668340734, 9199692610686156278, 6890243306131485944], .separated [0, 2, 3, 6]⟩,
  ⟨211042839, 28, [6176497700256709118, 8484746442524818942, 8628861630668340734, 9191740942614985976, 1963393438187053304], .separated [0, 1, 4, 5, 6]⟩,
  ⟨211304983, 20, [7331259209119500782, 7331824370981240318, 8619784045488438520, 1877736645964918896, 8908014397708361976], .deficit [0, 3, 5]⟩,
  ⟨227557911, 20, [5023572338769218014, 7331824388162158078, 3972069247223004408, 6899338638417066494, 4548529993083972856], .deficit [0, 4, 6]⟩,
  ⟨244335127, 20, [5025266665787558382, 7331822171957976574, 3972069230042152446, 2238024650841586936, 6611108227595170040], .deficit [0, 2, 6]⟩,
  ⟨143674039, 28, [6893139291136952830, 9205317987070639614, 9205322385119247870, 9205322385085691390, 4260299625513876990], .separated [0, 1, 3, 7]⟩,
  ⟨143674167, 28, [6893130494507059710, 9205317987002940664, 9205322367938198014, 9205322385119247870, 4260299625513876990], .separated [0, 3, 4, 7]⟩,
  ⟨143674263, 28, [5595820573721692606, 9204755037117201918, 9205322350457517566, 9205322376529309182, 4260299625513876990], .deficit [0, 3, 7]⟩,
  ⟨143676087, 28, [6890887490249525758, 9205317969889721854, 9205322367938330110, 4260299625513876990, 6893708864000884222], .separated [0, 1, 3, 7]⟩,
  ⟨143676119, 28, [6893141485932882414, 9205317969889721854, 9205322367938330110, 4260299625513876990, 6893708864000884222], .separated [0, 1, 3, 5]⟩,
  ⟨143676215, 28, [6890878693619632638, 9205317969822022904, 9205322367938198014, 9205322385051614718, 9205322385119247870], .separated [0, 3, 4, 7]⟩,
  ⟨143676311, 27, [6746772297878669806, 9205317969889721854, 9205322367938330110, 9205322385119247870, 9205322385119247870], .deficit [0, 1, 3]⟩,
  ⟨143678103, 24, [6749023003549436382, 9061199500459859422, 9205322385119247870, 9205322385119247870, 9205322385119247870], .deficit [0, 3, 4, 7]⟩,
  ⟨143678231, 24, [6749015306431171070, 9205316887491312856, 9205322367938198014, 9205322385119247870, 9205322385119247870], .deficit [0, 3, 4, 7]⟩,
  ⟨143680183, 28, [6897643174232168958, 9205317987070639614, 9205322385119247870, 9205322385085691390, 4260299625513876990], .separated [0, 1, 3, 4, 7]⟩,
  ⟨143680215, 28, [6898208340457553406, 9205317987070639614, 9205322350491073788, 4260299616923938302, 1953189978900790782], .separated [0, 3, 5, 6]⟩,
  ⟨143682103, 28, [6321172523639740894, 9205315787979742718, 9205322385119247870, 9205322385085691390, 4260299625513876990], .separated [0, 1, 3, 4]⟩,
  ⟨143743511, 24, [6749015306431171070, 9061203898508401880, 9204759435165678078, 9205322385119247870, 9205322385119247870], .deficit [0, 3, 4, 7]⟩,
  ⟨143772183, 28, [9198837164348639678, 9060640948555029724, 9204759435165678078, 9205322385119247870, 9205322385119247870], .separated [0, 2, 3, 7]⟩,
  ⟨143774231, 18, [9196866834075322862, 9061203898508467420, 4268814243559225854, 9204196485208210942, 6899320874130470140], .deficit [0, 3, 7]⟩,
  ⟨143803063, 28, [8043667707612203454, 9205317969889721854, 9205322367938330110, 4269377193479239166, 4259155995977842174], .separated [0, 3, 5, 7]⟩,
  ⟨143803095, 28, [7899554714332244398, 9205317969889721854, 9205322367938330110, 4269377193512795388, 4259155995977842174], .separated [0, 3, 5, 7]⟩,
  ⟨143804983, 28, [9199113141697481182, 9205315787979742718, 9205322385119247870, 9205322385119247870, 4269377193512795646], .separated [0, 1, 3, 7]⟩,
  ⟨143805079, 25, [7901803220912114078, 9204751738582310366, 9204759435165810174, 9205322350457517566, 4269377184922791160], .deficit [3, 5, 6, 7]⟩,
  ⟨143807031, 18, [8620400586359146974, 9203063969911397886, 9205322367938330110, 4269377193512729848, 9204196485208078846], .deficit [0, 1, 7]⟩,
  ⟨143807127, 25, [9052754945069091278, 9205314671354830302, 9205322367938330110, 4269377193512795646, 9204196450546414840], .deficit [3, 4, 5, 7]⟩,
  ⟨143809047, 24, [9054997953621592542, 9205314688468114910, 9205322385119247870, 9205322385119247870, 9205322385119247870], .deficit [0, 3, 4, 7]⟩,
  ⟨143870487, 27, [7901795523793848766, 9204757236142546430, 9204759435165810174, 9205322385119247870, 9205322385119247870], .deficit [0, 3, 4]⟩,
  ⟨143872535, 28, [9052747247950825966, 9205320168915066366, 4269377193512795646, 9204196485208210942, 9205304620832519678], .deficit [0, 3, 7]⟩,
  ⟨144003607, 28, [9196864639344945662, 9205322385119247870, 9205322385119247870, 9205322385119247870, 6899338638383576312], .separated [0, 1, 3, 7]⟩,
  ⟨144032279, 28, [9196587558121875886, 9058392446202494204, 9204759435165678078, 9205322385119247870, 6899338638417198590], .separated [0, 2, 5, 7]⟩,
  ⟨144065079, 24, [8620122409917327806, 8626605431664672254, 9205322385119247870, 9205322385119247870, 9205322385119247870], .deficit [0, 1, 5, 7]⟩,
  ⟨144067095, 28, [9054719777179773374, 9204755037049568766, 9204759435165810174, 9205304620866076158, 4264864513787620600], .deficit [0, 3, 4, 7]⟩,
  ⟨144069143, 28, [8620403884894038526, 9203066186115579390, 9205322385119247870, 9205322385119247870, 9205322385119182072], .separated [0, 1, 5, 7]⟩,
  ⟨144130583, 27, [9052467971997378990, 9202507634278383102, 9204759435165810174, 9205322385119247870, 9205322385119247870], .deficit [0, 2, 7]⟩,
  ⟨144196311, 28, [7899554714332244398, 8052400313575669246, 9205322367938330110, 9196227087495331068, 4255778021383601662], .separated [0, 3, 5, 7]⟩,
  ⟨144327319, 12, [7323090661278812558, 9204759417984892414, 9204759417984892414, 9205322385119247870, 4260281861227083000], .deficit [0, 1, 3]⟩,
  ⟨147866535, 28, [5449735055499430382, 8051274430845550078, 9205322385119182072, 9205322385119115774, 4548512272048979454], .deficit [0, 3, 5]⟩,
  ⟨147870295, 28, [6893145888276457982, 9205315788047375870, 9205322385119115774, 8917092008959147518, 9200818510613838334], .separated [0, 3, 4, 5]⟩,
  ⟨147870359, 28, [6749023003617069534, 9061200599971487230, 9205322385119247870, 9205322385119247870, 9205322350457517566], .separated [0, 2, 3, 7]⟩,
  ⟨147870375, 28, [5451986860681824766, 9204196485208210942, 9205322385119247870, 9205322385119247870, 9205313588489354750], .separated [0, 3, 4, 5]⟩,
  ⟨147870503, 18, [4875525006719289822, 7763037457613577726, 9204196485208210942, 9205322350423375096, 9205322367938198014], .deficit [0, 1, 3]⟩,
  ⟨147871255, 28, [6178746194086939102, 9205315788047375612, 9205322385119247870, 9205322385119247870, 9200800746327242238], .separated [0, 2, 3, 4, 6]⟩,
  ⟨147898927, 28, [9198557913096650238, 9203070584231820798, 9205322385119247612, 9205322385119247870, 6890243306165108222], .separated [0, 2, 3, 4, 7]⟩,
  ⟨147898935, 13, [9196869037461187070, 9203063987159948798, 9133264791081187710, 9196227052765967870, 6885729535518177758], .deficit [0, 4, 5]⟩,
  ⟨147898959, 20, [5667320710069742862, 9132982216592981278, 9205040875497454006, 9205322380824280558, 6899338603772115446], .deficit [1, 3, 5]⟩,
  ⟨147899175, 28, [8043951377384843758, 9204192087159602686, 9204196485208210942, 9133264756385512830, 9196227035618474494], .separated [0, 1, 3, 5, 7]⟩,
  ⟨147902999, 28, [9199118639325350398, 9061200599971486972, 9204759435165678078, 9205322385051614718, 9200800746327110142], .separated [0, 2, 3, 7]⟩,
  ⟨147903015, 28, [9199116440300005886, 8915959511976173050, 9204196485208078846, 9205304620798443006, 9200809696803027454], .separated [0, 1, 3, 7]⟩,
  ⟨147997215, 28, [9198557913096650238, 9203070584231820798, 8917092008959147260, 9196227052867025406, 9191714381731986942], .separated [0, 2, 3, 4]⟩,
  ⟨147997231, 28, [9198557913096650238, 9203070584231820798, 9205322385119115774, 9205322385119115774, 9196227052867157502], .separated [0, 1, 3, 4, 7]⟩,
  ⟨147997239, 28, [8043940386026654206, 9203070584231820798, 9205322385119182072, 8917092008959015422, 9196227052867157502], .separated [0, 5, 6, 7]⟩,
  ⟨147997263, 28, [8045362050809720206, 9205039810630909342, 9205040910142537150, 8917091974314064374, 9196227048555412966], .separated [1, 2, 3, 5, 7]⟩,
  ⟨147997271, 28, [7902092388244990446, 9205322385119247870, 9205322385119247870, 8917092008959147518, 9196218290865438206], .separated [0, 2, 3, 5, 7]⟩,
  ⟨147997335, 28, [7899833990285691374, 9204757236142546430, 9204759435165810174, 8917091974297417214, 9196227044243662334], .separated [0, 3, 5, 7]⟩,
  ⟨147997351, 28, [5449735055499430382, 9204196485208210942, 9205322385119247870, 9205322385119247870, 9196227087495331326], .deficit [0, 1, 3, 7]⟩,
  ⟨147997479, 18, [5449735055499430382, 8915961710999502334, 9204196485208145144, 9205322385119115774, 9205322350423440894], .deficit [0, 3, 5]⟩,
  ⟨147998231, 28, [9205306982827411966, 9205320186095984126, 9205322385119247870, 9205322385119247870, 9200800746327242238], .separated [0, 2, 3, 4, 6, 7]⟩,
  ⟨147999255, 28, [7902076998838192638, 9204757236142546430, 9204759435165810174, 9205304620832519678, 9200809705394138622], .separated [0, 2, 3, 7]⟩,
  ⟨147999271, 28, [6604900118414592510, 8917087610910473464, 9204196485208078846, 9205322385119247870, 9205304620798443006], .separated [0, 3, 4, 7]⟩,
  ⟨148001303, 28, [9054999053200853502, 9205320186095984126, 9205322385119247870, 8917092008959147518, 9205304620832519678], .separated [0, 2, 3, 7]⟩,
  ⟨148001319, 28, [5451978064051931646, 8915961710999436536, 9204196485208078846, 8917092008959147518, 9205322385119247870], .separated [0, 3, 6, 7]⟩,
  ⟨148128551, 28, [8908647457930979838, 8915966109048110590, 9204196485208210942, 9205322385119182072, 9205322367938198014], .separated [0, 1, 3, 5, 7]⟩,
  ⟨148161063, 28, [9196869037461187070, 8913714308160617978, 9204196485208078846, 9196227052867157502, 6894824850589350366], .separated [0, 1, 3, 7]⟩,
  ⟨148259351, 28, [9052753849385298430, 9202507634278383102, 9204759435165810174, 9196227052867157502, 9200809705394138622], .separated [0, 2, 3, 7]⟩,
  ⟨148259367, 28, [8908638661301086718, 8913714308160617720, 9204196485208078846, 8917092008959147518, 9205322385119247870], .separated [0, 3, 4, 7]⟩,
  ⟨148521495, 28, [7899833990285691374, 9202507634278383102, 9204759435165810174, 8907996711335230974, 9191723178328323582], .separated [0, 3, 5, 7]⟩,
  ⟨160449311, 12, [5738521814004661758, 8052400330688953596, 3683821089578348784, 6894834763844287998, 4548512272048979196], .deficit [0, 5]⟩,
  ⟨160449335, 24, [5738521814004529662, 8052400330688888056, 9205322385068716272, 9205322385051482622, 4548512272048979454], .deficit [1, 5, 6]⟩,
  ⟨160547351, 28, [9197432013117980158, 9203070584231820540, 9205322385119247870, 9205322385119247870, 9196227052867157244], .separated [0, 2, 4, 5, 7]⟩,
  ⟨164643407, 28, [5093393257253829966, 7403881982267751806, 9205040910142537150, 9205313588489354750, 4548512233125706222], .separated [1, 2, 3, 5, 6]⟩,
  ⟨164643623, 28, [4877217163708594686, 7187709200145579518, 9205322385119247870, 9205322385119247870, 4548512272048979454], .separated [0, 1, 3, 5, 6]⟩,
  ⟨164647463, 28, [4881708943049087454, 7764169954596486654, 9205322385119247870, 9205322385119247870, 9205322385119247870], .separated [0, 1, 3, 4, 6]⟩,
  ⟨164676111, 12, [5667593414187416910, 9131012990193760638, 3539424443740223664, 9128752119946149246, 9196227052867025406], .deficit [1, 4]⟩,
  ⟨164676135, 28, [9198557913096650238, 9203070584231820798, 9061207197043359230, 9205322385119247870, 9196225953355529694], .separated [0, 1, 2, 3, 4]⟩,
  ⟨164774415, 28, [9198557913096650238, 9203070584231820798, 9061207197043359230, 9205322385119247870, 9196227048572190190], .separated [0, 1, 2, 3, 4]⟩,
  ⟨164774439, 24, [5451417320642181630, 8914840208071654648, 8989149603005233272, 8917092008959015422, 9196227052867157502], .deficit [1, 4, 5]⟩,
  ⟨164905511, 25, [6027883035783461374, 8338379453620747512, 8628861630668208638, 8917092008959147518, 9205321285607620062], .deficit [1, 4, 5]⟩,
  ⟨177226423, 28, [5740223833846163966, 8052400313575669246, 9205322367938330110, 4548512272048979454, 6893708864000884222], .separated [0, 1, 3, 5]⟩,
  ⟨177226455, 28, [5595827166566230446, 8052400313575669246, 9205322367938330110, 4548512272048979454, 6893708864000884222], .separated [0, 1, 3, 5]⟩,
  ⟨177226551, 28, [5740223833846163966, 8052400313507970296, 9205322367938198014, 9205322385051614718, 9205322385119247870], .separated [0, 3, 4, 5]⟩,
  ⟨177226647, 27, [5595824967475333550, 8052400313575669246, 9205322367938330110, 9205322385119247870, 9205322385119247870], .deficit [0, 1, 3]⟩,
  ⟨177228439, 28, [5019645692363737598, 7908282943657434622, 9205322385119247870, 9205322385119247870, 9205322385119182072], .separated [0, 2, 3, 5]⟩,
  ⟨177228567, 28, [5596106446814644734, 9205322385119247870, 9205322385119247870, 9205322385119247870, 8917083212329188600], .separated [0, 2, 3, 5]⟩,
  ⟨177230487, 28, [6749028496814705134, 9061204980839177726, 9205322367938330110, 4548530001673977342, 6893708829339088120], .deficit [0, 3, 5, 6]⟩,
  ⟨181420839, 24, [4875528300959214062, 7187704802096971262, 9205322385119247870, 9205322385119247870, 9205322385119247870], .deficit [0, 1, 3, 5]⟩,
  ⟨181453351, 28, [8046207576320879086, 9205322385119247870, 9205322385119115774, 9196227087495331326, 6894824867770268126], .separated [0, 1, 3, 5, 7]⟩,
  ⟨181551655, 28, [5451989055410121198, 8917087610910539262, 9205322385119247870, 9205322385119247870, 9205322385119247870], .separated [0, 1, 3, 5]⟩,
  ⟨198197799, 25, [4877208367078701566, 7187709200145513720, 8628861630668208638, 8917092008959147518, 9205321285607620062], .deficit [1, 5, 6]⟩,
  ⟨214975023, 28, [5167687535502810590, 7475939576305679870, 8628861630668340734, 4548530001673779706, 2242528490718756350], .separated [0, 1, 2, 4, 6]⟩,
  ⟨214975055, 28, [5097609033939668238, 7403599407779413278, 9205322385119247870, 4548529967028894198, 2242528486406879718], .separated [1, 2, 3, 6]⟩,
  ⟨214975271, 28, [4880591826883037646, 7186576703162670590, 9205322385119247870, 9205322385119182072, 4548529966978038270], .separated [0, 1, 3, 6]⟩,
  ⟨214979095, 28, [6178183226952583646, 9061200599971487230, 9205322385119247870, 8917092008959147518, 9205304620832519678], .separated [0, 2, 3, 6]⟩,
  ⟨214979111, 28, [4880583034548111838, 7763037457613577726, 9205322385119247870, 9205322385119247870, 9205322385119247870], .separated [0, 1, 3, 6]⟩,
  ⟨215007759, 28, [5674067614603410702, 9132982216592981278, 8628861630668340734, 9200818510613970430, 6890243306148198902], .separated [1, 2, 3, 4, 6]⟩,
  ⟨215007783, 28, [9205309173259828734, 8915959511976238590, 9205322385119247870, 9133264791081319806, 6890243306097342974], .separated [0, 1, 3, 4, 6, 7]⟩,
  ⟨215106063, 28, [9205312484682759630, 9205321285607620062, 4557607569672763902, 8917074244689198582, 9205295819924438502], .separated [0, 1, 3, 6]⟩,
  ⟨215106071, 28, [9060628827617167870, 9205320186095984126, 9205322385119247870, 8917092008959147518, 9205304620832519678], .separated [0, 2, 3, 6, 7]⟩,
  ⟨215106087, 28, [5457044888510646782, 8915961710999502334, 9205322385119247870, 9205322385119247870, 9205304620798443006], .separated [0, 1, 3, 6, 7]⟩,
  ⟨215237159, 28, [6032386910288738814, 8340631254508240382, 8628861630668340734, 9205322385119182072, 6899338638417066494], .separated [0, 1, 4, 5, 6]⟩,
  ⟨231752207, 20, [5095629937169915214, 7403881982267751806, 3972069247222938110, 6899338638417198590, 4548529997378877934], .deficit [0, 1, 6]⟩,
  ⟨231752231, 20, [4879457142161660382, 7187709200145579518, 8628861630668274936, 9205322385119115774, 4548530001673977342], .deficit [0, 4, 6]⟩,
  ⟨248529447, 28, [4880586328788036078, 7187704802096971262, 8628861630668340734, 4548530001673911544, 6899338638417066494], .separated [0, 1, 3, 6]⟩,
  ⟨143674095, 28, [6898208340457553406, 9205317987070639614, 9205322385119247870, 9205322385119247870, 4260299625513876990], .separated [0, 1, 3, 4, 5, 6]⟩,
  ⟨143674287, 28, [6898208340457553406, 9205317969889589758, 9205322385119247870, 9205322385119247870, 4260299625513876990], .separated [0, 1, 3, 4, 5, 6]⟩,
  ⟨143675055, 28, [6898208340457553406, 9205316887558879710, 9205322385119247870, 9205322385119247870, 4260299625513876990], .separated [0, 1, 3, 4, 6, 7]⟩,
  ⟨143675279, 28, [6898208336162586094, 9205315788047243774, 9205322385119247870, 9205322385119247870, 4260299625513876990], .separated [0, 1, 3, 6, 7]⟩,
  ⟨143678063, 28, [6898207240945860058, 9205317987070639614, 9205322385119247870, 9205322385119247870, 9200818510613970430], .separated [0, 1, 3, 4, 6, 7]⟩,
  ⟨143678255, 28, [6898198444248333786, 9205317969889589758, 9205322385119247870, 9205322385119247870, 9205322385119247870], .separated [0, 1, 3, 4, 6, 7]⟩,
  ⟨143678287, 28, [6898207236650892746, 9205317987070639614, 9205322385119247870, 9205322385119247870, 9205322385119247870], .separated [1, 3, 4, 6, 7]⟩,
  ⟨143682159, 28, [6898207240945860058, 9205317987070639614, 9205322385119247870, 9205322385119247870, 4260299625513876990], .separated [0, 1, 3, 4, 6, 7]⟩,
  ⟨143682351, 28, [6898198444248333786, 9205317969889721854, 9205322385119247870, 9205322385119247870, 4260299625513876990], .separated [0, 1, 3, 4, 6, 7]⟩,
  ⟨143682383, 28, [6898207240945860058, 9205317987070639614, 9205322385119247870, 9205322385119247870, 4260299625513876990], .separated [0, 1, 3, 4, 6, 7]⟩,
  ⟨143686191, 28, [6321735490774162906, 9205316870378094046, 9205322385119247870, 9205322385119247870, 9205322385119247870], .separated [0, 1, 3, 4, 6]⟩,
  ⟨143686223, 28, [6826147447884668250, 9205314688535748062, 9205322385119247870, 9205322385119247870, 9205322350490941950], .separated [0, 1, 3, 4, 6]⟩,
  ⟨143686415, 28, [6898198444248333786, 9205315770866458110, 9205322385119247870, 9205322385119247870, 9205322385119247870], .separated [0, 1, 3, 4, 6, 7]⟩,
  ⟨143805039, 28, [9204190987647909338, 9205317987070639614, 9205322385119247870, 9205322385119247870, 4269377193512795646], .separated [0, 1, 3, 4, 6, 7]⟩,
  ⟨143805215, 28, [9204183290462076414, 9205317987070639614, 9205322385119247870, 9205322385119247870, 4269377193512795388], .separated [0, 1, 3, 4, 6, 7]⟩,
  ⟨143805231, 28, [9204182190950383066, 9205317987070639614, 9205322385119247870, 9205322385119247870, 4269377193512795646], .separated [0, 1, 3, 4, 6, 7]⟩,
  ⟨143805263, 28, [9199687108847664586, 9205317987070639614, 9205322385119247870, 9205322385119247870, 4269377193512795646], .separated [1, 2, 3, 4, 7]⟩,
  ⟨143809071, 28, [9204179991927119322, 9205316887559011806, 9205322385119247870, 9205322385119247870, 9205322385119247870], .separated [0, 1, 3, 4, 6, 7]⟩,
  ⟨143809103, 28, [9204188784329678282, 9205314688535748062, 9205322385119247870, 9205322385119247870, 9205322350474296822], .separated [1, 3, 4, 6, 7]⟩,
  ⟨143809295, 28, [9204182186655415754, 9205317987070639614, 9205322385119247870, 9205322385119247870, 9205322385119247870], .separated [1, 3, 4, 6, 7]⟩,
  ⟨143813167, 28, [9204179991927119322, 9205316887559011806, 9205322385119247870, 9205322385119247870, 4269359429259558394], .separated [0, 1, 3, 4, 6, 7]⟩,
  ⟨143813199, 28, [9204188788624645594, 9205314688535748062, 9205322385119247870, 9205322385119247870, 4269377158884556282], .separated [0, 1, 3, 4, 6, 7]⟩,
  ⟨143813391, 28, [9204182190950383066, 9205317987070639614, 9205322385119247870, 9205322385119247870, 4269377193512795646], .separated [0, 1, 3, 4, 6, 7]⟩,
  ⟨143817231, 28, [9204179991927119322, 9205314688535748062, 9205322385119247870, 9205322385119247870, 9205304620866076158], .separated [0, 1, 3, 4, 6, 7]⟩,
  ⟨143936111, 28, [9204196485208210942, 9205322385119247870, 9205322385119247870, 9205322385119247870, 9205322385119247870], .separated [0, 1, 2, 3, 4, 5, 7]⟩,
  ⟨143936303, 28, [9204183290462076414, 9205322385119247870, 9205322385119247870, 9205322385119247870, 9205322385119247870], .separated [0, 1, 3, 4, 6, 7]⟩,
  ⟨143936335, 28, [9199692610702933502, 9205322385119247870, 9205322385119247870, 9205322385119247870, 4269377193512795646], .separated [0, 1, 2, 3, 4, 5, 7]⟩,
  ⟨143940143, 28, [6321738789309119998, 9205322385119247870, 9205322385119247870, 9205322385119247870, 9200818510613970430], .separated [0, 1, 3, 4, 6]⟩,
  ⟨143940175, 28, [9204196485208210942, 9205322385119247870, 9205322385119247870, 9205322385119247870, 9205322385102338550], .separated [0, 1, 2, 3, 4, 5, 7]⟩,
  ⟨143940367, 28, [9204183290462076414, 9205322385119247870, 9205322385119247870, 9205322385119247870, 9205322385119247870], .separated [0, 1, 3, 4, 6, 7]⟩,
  ⟨143944239, 28, [6321738789309119998, 9205322385119247870, 9205322385119247870, 9205322385119247870, 9205322385119182330], .separated [0, 1, 3, 4, 6]⟩,
  ⟨143944271, 28, [9204196485208210942, 9205322385119247870, 9205322385119247870, 9205322385119247870, 4269377193512598010], .separated [0, 1, 2, 3, 4, 5, 7]⟩,
  ⟨143944463, 28, [9204183290462076414, 9205322385119247870, 9205322385119247870, 9205322385119247870, 4269377193512795646], .separated [0, 1, 3, 4, 6, 7]⟩,
  ⟨143948303, 28, [6321738789309119998, 9205322385119247870, 9205322385119247870, 9205322385119247870, 9205322385119115774], .separated [0, 1, 3, 4, 6]⟩,
  ⟨144067119, 28, [9204183290462076414, 9205322385119247870, 9205322385119247870, 9205322385119247870, 9205322385119247870], .separated [0, 1, 3, 4, 6, 7]⟩,
  ⟨144067151, 28, [9199692610702933502, 9205322385119247870, 9205322385119247870, 9205322385119247870, 4269377193512795646], .separated [0, 1, 2, 3, 4, 5, 7]⟩,
  ⟨144067343, 28, [9199679415956798974, 9205322385119247870, 9205322385119247870, 9205322385119247870, 4269377193512795388], .separated [0, 1, 2, 4, 7]⟩,
  ⟨144071183, 28, [9204183290462076414, 9205322385119247870, 9205322385119247870, 9205322385119247870, 9205322385119247870], .separated [0, 1, 3, 4, 6, 7]⟩,
  ⟨144075279, 28, [9204183290462076414, 9205322385119247870, 9205322385119247870, 9205322385119247870, 4269377193512795646], .separated [0, 1, 3, 4, 6, 7]⟩,
  ⟨144198255, 28, [9204196485208145402, 9205322385119247870, 9205322385119247870, 9205322385119247870, 4255795751008599550], .separated [0, 1, 3, 4, 5, 6, 7]⟩,
  ⟨144198447, 28, [9204196485208145402, 9205322385119247870, 9205322385119247870, 9205322385119247870, 9196244817120329214], .separated [0, 1, 3, 4, 5, 6, 7]⟩,
  ⟨144198479, 28, [9199692606407900650, 9205322385119247870, 9205322385119247870, 9205322385119247870, 9196244817120329214], .separated [1, 2, 3, 4, 5, 7]⟩,
  ⟨144202287, 28, [9204196485208145402, 9205322385119247870, 9205322385119247870, 9205322385119247870, 9200818510613970430], .separated [0, 1, 3, 4, 5, 6, 7]⟩,
  ⟨144202319, 28, [9204196480913178090, 9205322385119247870, 9205322385119247870, 9205322385119247870, 9200818475968887286], .separated [1, 2, 3, 4, 5, 7]⟩,
  ⟨144202511, 28, [9204196480913178090, 9205322367938330110, 9205322385119247870, 9205322385119247870, 9205322385119247870], .separated [0, 1, 3, 5, 6, 7]⟩,
  ⟨144206383, 28, [9204196485208210942, 9205322385119247870, 9205322385119247870, 9205322385119247870, 4269359463887732218], .separated [0, 1, 2, 3, 4, 5, 7]⟩,
  ⟨144206415, 28, [9204196485208210942, 9205322385119247870, 9205322385119247870, 9205322385119247870, 4269377193512598010], .separated [0, 1, 2, 3, 4, 5, 7]⟩,
  ⟨144206607, 28, [9204196485208210942, 9205322385119247870, 9205322385119247870, 9205322385119247870, 9205322385119247870], .separated [0, 1, 2, 3, 4, 5, 7]⟩,
  ⟨144210447, 28, [9204196485208210942, 9205322385119247870, 9205322385119247870, 9205322385119247870, 9205304655494117886], .separated [0, 1, 2, 3, 4, 5, 7]⟩,
  ⟨144329263, 28, [9204196485208145402, 9205322385119247870, 9205322385119247870, 9205322385119247870, 4269359463887732218], .separated [0, 1, 3, 4, 5, 6, 7]⟩,
  ⟨144329295, 28, [9199690407384636906, 9205322385119247870, 9205322385119247870, 9205322385119247870, 4269377158867844598], .separated [1, 2, 3, 4, 7]⟩,
  ⟨144329487, 28, [9199692606407900650, 9205322385119247870, 9205322385119247870, 9205322385119247870, 9205322385119247612], .separated [1, 2, 3, 4, 5, 7]⟩,
  ⟨144333327, 28, [9204196480913178090, 9205322385119247870, 9205322385119247870, 9205322385119247870, 9205322350474296822], .separated [1, 2, 3, 4, 5, 7]⟩,
  ⟨144337423, 28, [9204196485208210942, 9205322385119247870, 9205322385119247870, 9205322385119247870, 4269359463887732218], .separated [0, 1, 2, 3, 4, 5, 7]⟩,
  ⟨144460335, 28, [9204196485208210942, 9205322385119247870, 9205322385119247870, 9205322385119247870, 9200816311590641146], .separated [0, 1, 2, 3, 4, 5, 7]⟩,
  ⟨144460367, 28, [9199692610702933502, 9205322385119247870, 9205322385119247870, 9205322385119247870, 4269377193512598010], .separated [0, 1, 2, 3, 4, 5, 7]⟩,
  ⟨144460559, 28, [9199692610702933502, 9205322385119247870, 9205322385119247870, 9205322385119247870, 9205322385119247612], .separated [0, 1, 2, 3, 4, 5, 7]⟩,
  ⟨144464399, 28, [9204196485208210942, 9205322385119247870, 9205322385119247870, 9205322385119247870, 9200818510597061110], .separated [0, 1, 2, 3, 4, 5, 7]⟩,
  ⟨144591375, 28, [9199692610702933502, 9205322385119247870, 9205322385119247870, 9205322385119247870, 4264873319007517948], .separated [0, 1, 2, 3, 4, 5, 7]⟩,
  ⟨148032015, 28, [9205312484682759630, 9205321285607620062, 9205322385119247870, 9205322385119247870, 9205304620849298934], .separated [0, 1, 2, 3, 6, 7]⟩,
  ⟨160451183, 28, [6899337538905570782, 9205322385119247870, 9205322385119247870, 9205322385119247870, 4548530001673977342], .separated [0, 1, 2, 3, 4, 6, 7]⟩,
  ⟨160451375, 28, [6899325443671064062, 9205322385119247870, 9205322385119247870, 9205322385119247870, 4548530001673977342], .separated [0, 1, 2, 4, 6, 7]⟩,
  ⟨160451407, 28, [6899338638417198590, 9205322385119247870, 9205322367938330110, 9205322385119247870, 4548530001673977342], .separated [0, 1, 2, 3, 5, 6]⟩,
  ⟨160455215, 28, [6322861390685199834, 9205322385119247870, 9205322385119247870, 9205322385119247870, 9205322385119247870], .separated [0, 1, 3, 4, 6]⟩,
  ⟨160455247, 28, [6827279944867642718, 9205322385119247870, 9205322385119247870, 9205322385119247870, 9205322350490941950], .separated [0, 1, 2, 3, 4, 6]⟩,
  ⟨160455439, 28, [6899325443671064062, 9205322385119247870, 9205322385119247870, 9205322385119247870, 9205322385119247870], .separated [0, 1, 2, 4, 6, 7]⟩,
  ⟨160459311, 28, [6322861390685199834, 9205322385119247870, 9205322385119247870, 9205322385119247870, 9205304620866076158], .separated [0, 1, 3, 4, 6]⟩,
  ⟨160459343, 28, [6827279944867642718, 9205322385119247870, 9205322385119247870, 9205322385119247870, 9205322350490941950], .separated [0, 1, 2, 3, 4, 6]⟩,
  ⟨160459535, 28, [6899325443671064062, 9205322385119247870, 9205322385119247870, 9205322385119247870, 9205322385119247870], .separated [0, 1, 2, 4, 6, 7]⟩,
  ⟨160463375, 28, [6250803796647271770, 9205322385119247870, 9205322385119247870, 9205322385119247870, 9205304620865944062], .separated [0, 1, 3, 4, 6]⟩,
  ⟨160582191, 28, [9205309190373113342, 9205322385119247870, 9205322385119247870, 9205322385119247870, 9205304620866076158], .separated [0, 1, 2, 4, 6, 7]⟩,
  ⟨160582223, 28, [9205322385119247870, 9205322385119247870, 9205322385119247870, 9205322385119247870, 4557607535044722174], .count⟩,
  ⟨160582415, 28, [9205309190373113342, 9205322385119247870, 9205322367938330110, 9205322385119247870, 4557607569672895740], .separated [0, 1, 3, 4, 6, 7]⟩,
  ⟨160586255, 28, [9205309190373113342, 9205322385119247870, 9205322385119247870, 9205322385119247870, 9205304620866076158], .separated [0, 1, 2, 4, 6, 7]⟩,
  ⟨160590351, 28, [9205309190373113342, 9205322385119247870, 9205322385119247870, 9205322385119247870, 9205304620866076158], .separated [0, 1, 2, 4, 6, 7]⟩,
  ⟨160713263, 28, [6322864689220156926, 9205322385119247870, 9205322385119247870, 9205322385119247870, 9205320186095984126], .separated [0, 1, 2, 4, 6, 7]⟩,
  ⟨160713295, 28, [9205322385119247870, 9205322385119247870, 9205322385119247870, 9205322385119247870, 4557607569672763902], .count⟩,
  ⟨160713487, 28, [9205309190373113342, 9205322385119247870, 9205322385119247870, 9205322385119247870, 4557607569672895740], .separated [0, 1, 2, 4, 6, 7]⟩,
  ⟨160717327, 28, [6322864689220156926, 9205322385119247870, 9205322385119247870, 9205322385119247870, 9205322385119115774], .separated [0, 1, 2, 4, 6, 7]⟩,
  ⟨160721423, 28, [6322864689220156926, 9205322385119247870, 9205322385119247870, 9205322385119247870, 9205322385119115774], .separated [0, 1, 2, 4, 6, 7]⟩,
  ⟨160844303, 28, [9205309190373113342, 9205322385119247870, 9205322385119247870, 9205322385119247870, 4557607569672895740], .separated [0, 1, 2, 4, 6, 7]⟩,
  ⟨160975407, 28, [9205322385119247870, 9205322385119247870, 9205322385119247870, 9205322385119182330, 9196224888472067582], .count⟩,
  ⟨160975439, 28, [9205322385119247870, 9205322385119247870, 9205322385119247870, 9205322385119247870, 9196244817120197118], .count⟩,
  ⟨160975631, 28, [9205322385119247870, 9205322385119247870, 9205322385119247870, 9205322385119247870, 9196244817120328956], .count⟩,
  ⟨160979471, 28, [9205322385119247870, 9205322385119247870, 9205322385119247870, 9205322385119247870, 9205304655494117886], .count⟩,
  ⟨160983567, 28, [9205322385119247870, 9205322385119247870, 9205322385119247870, 9205322385119247870, 9205304655494117886], .count⟩,
  ⟨161106447, 28, [9205322385119247870, 9205322385119247870, 9205322385119247870, 9205322385119247870, 9205304655494249724], .count⟩,
  ⟨161237519, 28, [9205322385119247870, 9205322385119247870, 9205322385119247870, 9200818510613970430, 9205320186095851772], .count⟩,
  ⟨177228399, 28, [6899338638417198590, 9205322385119247870, 9205322385119247870, 9205322385119247870, 9200818510613970430], .separated [0, 1, 2, 3, 4, 5, 6]⟩,
  ⟨177228591, 28, [6899338638417198590, 9205322385119247870, 9205322385119247870, 9205322385119247870, 9205322385119247870], .separated [0, 1, 2, 3, 4, 5, 6]⟩,
  ⟨177228623, 28, [6894833660105326030, 9205322385119247870, 9205322385119247870, 9205322385119247870, 9205322385119247870], .separated [0, 1, 2, 3, 6, 7]⟩,
  ⟨177232431, 28, [6322869087336398334, 9205322385119247870, 9205322385119247870, 9205322385119247870, 9200818510613970430], .separated [0, 1, 2, 3, 4, 6]⟩,
  ⟨177232463, 28, [6827279940572675406, 9205322385119247870, 9205322385119247870, 9205322385119247870, 9200818475968887286], .separated [1, 2, 3, 4, 5, 6]⟩,
  ⟨177232655, 28, [6899337534610603470, 9205322385119115774, 9205322385119247870, 9205322385119247870, 9205322385119247870], .separated [1, 3, 4, 5, 6]⟩,
  ⟨177236527, 28, [6322869087336398334, 9205322385119247870, 9205322385119247870, 9205322385119247870, 9205322385119182330], .separated [0, 1, 2, 3, 4, 6]⟩,
  ⟨177236559, 28, [6827279944867642718, 9205322385119247870, 9205322385119247870, 9205322385119247870, 9205322350490941950], .separated [0, 1, 2, 3, 4, 6]⟩,
  ⟨177236751, 28, [6899337538905570782, 9205322385119247870, 9205322385119247870, 9205322385119247870, 8917092008959147518], .separated [0, 1, 2, 3, 4, 6, 7]⟩,
  ⟨177240591, 28, [6250810393786842462, 9205322385119247870, 9205322385119247870, 9205322385119247870, 9205322350490941950], .separated [0, 1, 2, 3, 4, 6]⟩,
  ⟨177359407, 28, [9205322385119247870, 9205322385119247870, 9205322385119247870, 9205322385119247870, 9205322385119182330], .count⟩,
  ⟨177359439, 28, [9200818506319003118, 9205322385119247870, 9205322385119247870, 9205322385119247870, 9205322350474296822], .separated [0, 1, 2, 3, 5, 6, 7]⟩,
  ⟨177359631, 28, [9200818506319003118, 9205322385119247870, 9205322385119247870, 9205322385119247870, 8917092008959147260], .separated [0, 1, 2, 3, 5, 6, 7]⟩,
  ⟨177363471, 28, [9205322380824280558, 9205322385119247870, 9205322385119247870, 9205322385119247870, 9205322350474296822], .separated [0, 1, 2, 3, 5, 6, 7]⟩,
  ⟨177367567, 28, [9205322385119247870, 9205322385119247870, 9205322385119247870, 9205322385119247870, 8917091974330908154], .count⟩,
  ⟨177490479, 28, [6322869087336398334, 9205322385119247870, 9205322385119247870, 9205322385119247870, 9200816311590641146], .separated [0, 1, 2, 3, 4, 6]⟩,
  ⟨177490511, 28, [9200818510613970430, 9205322385119247870, 9205322385119247870, 9205322385119247870, 9205322385102338550], .separated [0, 1, 2, 3, 4, 5, 7]⟩,
  ⟨177490703, 28, [9200818510613970430, 9205322385119247870, 9205322385119247870, 9205322385119247870, 8917092008959147260], .separated [0, 1, 2, 3, 4, 5, 7]⟩,
  ⟨177494543, 28, [6322869087336398334, 9205322385119247870, 9205322385119247870, 9205322385119247870, 9200818510597061110], .separated [0, 1, 2, 3, 4, 6]⟩,
  ⟨177498639, 28, [6322869087336398334, 9205322385119247870, 9205322385119247870, 9200818510613970430, 8917092008958949882], .separated [0, 1, 2, 3, 4, 6]⟩,
  ⟨177621519, 28, [9200818510613970430, 9205322385119247870, 9205322385119247870, 9205322385119247870, 8917092008959147260], .separated [0, 1, 2, 3, 4, 5, 7]⟩,
  ⟨177752623, 28, [9205322385119247870, 9205322385119247870, 9205322385119247870, 9205322385119247870, 9200816311590641146], .count⟩,
  ⟨177752655, 28, [9200818506319003118, 9205322385119247870, 9205322385119247870, 9205322385119247870, 9200818475968887286], .separated [0, 1, 2, 3, 5, 6, 7]⟩,
  ⟨177752847, 28, [9200818506319003118, 9205322385119247870, 9205322385119247870, 9205322385119247870, 9205322385119247612], .separated [0, 1, 2, 3, 5, 6, 7]⟩,
  ⟨177756687, 28, [9205322380824280558, 9205322385119247870, 9205322385119247870, 9205322385119247870, 9200818475968887286], .separated [0, 1, 2, 3, 5, 6, 7]⟩,
  ⟨177760783, 28, [9205322385119247870, 9205322385119247870, 9205322385119247870, 9200818510613970430, 8917092008958949882], .count⟩,
  ⟨177883663, 28, [9200818506319003118, 9205322385119247870, 9205322385119247870, 9205322385119247870, 9205322350474231024], .separated [0, 1, 2, 3, 5, 6, 7]⟩,
  ⟨178014735, 28, [9200818510613970430, 9205322385119247870, 9205322385119247870, 9200818510613970430, 8912585935413631216], .separated [0, 1, 2, 3, 4, 5, 7]⟩,
  ⟨194005551, 28, [6322869087336398334, 9205322385119247870, 9205322385119247870, 9205322385119247870, 9205320186095984126], .separated [0, 1, 2, 3, 4, 6]⟩,
  ⟨194005583, 28, [6827279944867642718, 9205322385119247870, 9205322385119247870, 9205322385119247870, 9205322350490941950], .separated [0, 1, 2, 3, 4, 6]⟩,
  ⟨194005775, 28, [6899338638417198590, 9205322385119247870, 9205322385119247870, 9205322385119247870, 9205322385119247612], .separated [0, 1, 2, 3, 4, 5, 6]⟩,
  ⟨194009615, 28, [6250810393786842462, 9205322385119247870, 9205322385119247870, 9205322385119247870, 9205322350490941950], .separated [0, 1, 2, 3, 4, 6]⟩,
  ⟨194013711, 28, [6250810393786842462, 9205322385119247870, 9205322385119247870, 9205322385119247870, 9205322350490941950], .separated [0, 1, 2, 3, 4, 6]⟩,
  ⟨194136591, 28, [9205322385119247870, 9205322385119247870, 9205322385119247870, 9205322385119247870, 9205322350491073788], .count⟩,
  ⟨194267663, 28, [6322869087336398334, 9205322385119247870, 9205322385119247870, 9200818510613970430, 9205320186095851772], .separated [0, 1, 2, 3, 4, 6]⟩,
  ⟨194529807, 28, [9205322385119247870, 9205322385119247870, 9205322385119247870, 9200818510613970430, 9205320186095851772], .count⟩,
  ⟨210782831, 28, [6899333140856896986, 9205317987070639614, 9205322385119247870, 9205322385119247870, 4548530001673977342], .separated [0, 1, 3, 4, 6, 7]⟩,
  ⟨210783023, 28, [6899324344159370714, 9205317987070639614, 9205322385119247870, 9205322385119247870, 4548530001673977342], .separated [0, 1, 3, 4, 6, 7]⟩,
  ⟨210783055, 28, [6899333136561929674, 9205317987070639614, 9205322385119247870, 9205322385119247870, 4548530001673977342], .separated [1, 2, 3, 4, 6, 7]⟩,
  ⟨210786863, 28, [6322861390685199834, 9205316887559011806, 9205322385119247870, 9205322385119247870, 9205322385119247870], .separated [0, 1, 3, 4, 6]⟩,
  ⟨210786895, 28, [6827273343500737866, 9205314688535748062, 9205322385119247870, 9205322385119247870, 9205322350474296822], .separated [1, 2, 3, 4, 6, 7]⟩,
  ⟨210787087, 28, [6899324339864403402, 9205317987070639614, 9205322385119247870, 9205322385119247870, 9205322385119247870], .separated [1, 2, 4, 6, 7]⟩,
  ⟨210790959, 28, [6322861390685199834, 9205316887559011806, 9205322385119247870, 9205322385119247870, 4548512237420740090], .separated [0, 1, 3, 4, 6]⟩,
  ⟨210790991, 28, [6827273347795705178, 9205314688535748062, 9205322385119247870, 9205322385119247870, 4548529967045737978], .separated [1, 2, 3, 4, 6, 7]⟩,
  ⟨210791183, 28, [6899324344159370714, 9205317987070639614, 9205322385119247870, 9205322385119247870, 4548530001673977342], .separated [0, 1, 3, 4, 6, 7]⟩,
  ⟨210795023, 28, [6250803796647271770, 9205314688535748062, 9205322385119247870, 9205322385119247870, 9205304620866076158], .separated [0, 1, 3, 4, 6]⟩,
  ⟨210913839, 28, [9205305891838156250, 9205316887559011806, 9205322385119247870, 9205322385119247870, 4557589805419658746], .separated [0, 1, 3, 4, 6, 7]⟩,
  ⟨210913871, 28, [9205314684240715210, 9205314688535748062, 9205322385119247870, 9205322385119247870, 4557607535027879410], .separated [1, 2, 3, 4, 6, 7]⟩,
  ⟨210914063, 28, [9205308086566452682, 9205317987070639614, 9205322367938330110, 9205322385119247870, 4557607569672895740], .separated [1, 3, 4, 6, 7]⟩,
  ⟨210921999, 28, [9205305891838156250, 9205314688535748062, 9205322385119247870, 9205322385119247870, 4557589805419658746], .separated [0, 1, 3, 4, 6, 7]⟩,
  ⟨211044911, 28, [6322864689220156926, 9205322385119247870, 9205322385119247870, 9205322385119247870, 9205322385119182330], .separated [0, 1, 2, 4, 6, 7]⟩,
  ⟨211044943, 28, [9205322385119247870, 9205322385119247870, 9205322385119247870, 9205322385119247870, 4557607569656053234], .count⟩,
  ⟨211045135, 28, [9205309190373113342, 9205322385119247870, 9205322385119247870, 9205322385119247870, 4557607569672895740], .separated [0, 1, 2, 4, 6, 7]⟩,
  ⟨211048975, 28, [6322864689220156926, 9205322385119247870, 9205322385119247870, 9205322385119247870, 9205322385102470646], .separated [0, 1, 2, 4, 6, 7]⟩,
  ⟨211053071, 28, [6322864689220156926, 9205322385119247870, 9205322385119247870, 9205322385119247870, 9205322385119182330], .separated [0, 1, 2, 4, 6, 7]⟩,
  ⟨211175951, 28, [9205309190373113342, 9205322385119247870, 9205322385119247870, 9205322385119247870, 4557607569672895740], .separated [0, 1, 2, 4, 6, 7]⟩,
  ⟨211307055, 28, [9205322385119247870, 9205322385119247870, 9205322385119247870, 9205322385119247870, 9196244782492089850], .count⟩,
  ⟨211307087, 28, [9205322380824280558, 9205322385119247870, 9205322385119247870, 9205322385119247870, 9196244782475312626], .separated [0, 1, 2, 3, 5, 6, 7]⟩,
  ⟨211307279, 28, [9205322380824280558, 9205322385119247870, 9205322385119247870, 9205322385119247870, 9196244817120328956], .separated [0, 1, 2, 3, 5, 6, 7]⟩,
  ⟨211311119, 28, [9205322380824280558, 9205322385119247870, 9205322385119247870, 9205322385119247870, 9205322350474296822], .separated [0, 1, 2, 3, 5, 6, 7]⟩,
  ⟨211315215, 28, [9205322385119247870, 9205322385119247870, 9205322385119247870, 9205322385119247870, 9205322385119182330], .count⟩,
  ⟨211438095, 28, [9205322380824280558, 9205322385119247870, 9205322385119247870, 9205322385119247870, 9205322350474231024], .separated [0, 1, 2, 3, 5, 6, 7]⟩,
  ⟨211569167, 28, [9205322385119247870, 9205322385119247870, 9205322385119247870, 9200818510613970430, 9205322385102404848], .count⟩,
  ⟨227559983, 28, [6322861390685199834, 9205322385119247870, 9205322385119247870, 9205322385119247870, 4548530001673977342], .separated [0, 1, 3, 4, 6]⟩,
  ⟨227560015, 28, [6827279944867642718, 9205322385119247870, 9205322385119247870, 9205322385119247870, 4548530001673977342], .separated [0, 1, 2, 3, 4, 6]⟩,
  ⟨227560207, 28, [6899325443671064062, 9205322385119247870, 9205322385119247870, 9205322385119247870, 4548530001673977084], .separated [0, 1, 2, 4, 6, 7]⟩,
  ⟨227564047, 28, [6250803796647271770, 9205322385119247870, 9205322385119247870, 9205322385119247870, 9205322385119247870], .separated [0, 1, 3, 4, 6]⟩,
  ⟨227568143, 28, [6250803796647271770, 9205322385119247870, 9205322385119247870, 9205322385119247870, 9205322385119247870], .separated [0, 1, 3, 4, 6]⟩,
  ⟨227691023, 28, [9205309190373113342, 9205322385119247870, 9205322385119247870, 9205322385119247870, 4557607569672895740], .separated [0, 1, 2, 4, 6, 7]⟩,
  ⟨227822095, 28, [6322864689220156926, 9205322385119247870, 9205322385119247870, 9205322385119247870, 4557607569672895740], .separated [0, 1, 2, 4, 6, 7]⟩,
  ⟨228084239, 28, [9205322385119247870, 9205322385119247870, 9205322385119247870, 9205322385119247870, 9196244817120328956], .count⟩,
  ⟨244337199, 28, [6322869087336398334, 9205322385119247870, 9205322385119247870, 9205322385119247870, 9205322385119182330], .separated [0, 1, 2, 3, 4, 6]⟩,
  ⟨244337231, 28, [6827279940572675406, 9205322385119247870, 9205322385119247870, 9205322385119247870, 9205322350474296822], .separated [1, 2, 3, 4, 5, 6]⟩,
  ⟨244337423, 28, [6899337534610603470, 9205322385119247870, 9205322385119247870, 9205322385119247870, 9205322385119247612], .separated [1, 2, 3, 4, 5, 6]⟩,
  ⟨244341263, 28, [6250810389491875150, 9205322385119247870, 9205322385119247870, 9205322385119247870, 9205322350474296822], .separated [1, 2, 3, 4, 6]⟩,
  ⟨244345359, 28, [6250810393786842462, 9205322385119247870, 9205322385119247870, 9205322385119247870, 9205322385119182330], .separated [0, 1, 2, 3, 4, 6]⟩,
  ⟨244468239, 28, [9205322380824280558, 9205322385119247870, 9205322385119247870, 9205322385119247870, 9205322350474231024], .separated [0, 1, 2, 3, 5, 6, 7]⟩,
  ⟨244599311, 28, [6322869087336398334, 9205322385119247870, 9205322385119247870, 9200818510613970430, 9205322385102404848], .separated [0, 1, 2, 3, 4, 6]⟩,
  ⟨261114383, 28, [6250810393786842462, 9205322385119247870, 9205322385119247870, 9205322385119247870, 9205322385119247612], .separated [0, 1, 2, 3, 4, 6]⟩,
  ⟨148134503, 28, [9199129634978507262, 9205322385119247870, 9205322385119115774, 9205322385119247870, 9200818510613838334], .separated [0, 1, 3, 5, 7]⟩,
  ⟨181426791, 28, [6893145888276457982, 9205322385119247870, 9205322385119115774, 9205322385119247870, 9200818510613838334], .separated [0, 1, 3, 5]⟩,
  ⟨181682807, 28, [9199129634978507262, 9205322385119247870, 9205322385119115774, 9196227087495331326, 6894824867770268126], .separated [0, 1, 3, 5, 7]⟩,
  ⟨181686887, 28, [9199129634978507262, 9205322385119247870, 9205322385119115774, 9205322385119247870, 9200809713983945214], .separated [0, 1, 3, 5, 7]⟩
]

private def refined4 : List TriangleRefinedCertificate := [
  ⟨34099735, some 7, [0, 2893773870039302144, 3400170615018211822, 506405571674692856, 434046539415482424], (.trim true (.close (.separated [0, 3, 4, 5])))⟩,
  ⟨168317463, some 5, [2893773870039302144, 3400147353154404544, 3400170615018211822, 506405571674692856, 3327820409454784568], (.trim true (.close (.separated [0, 3, 4, 5])))⟩,
  ⟨34107927, some 7, [0, 3400147353154404544, 3400170645084035582, 506405571674758654, 3327824807537081400], (.trim true (.close (.separated [0, 3, 4, 5])))⟩,
  ⟨168325655, some 5, [3400147353154404544, 3400147353154404544, 3400170645084035582, 3400179441714060798, 3327824807537081400], (.trim true (.close (.separated [0, 3, 4, 5])))⟩,
  ⟨34099767, some 7, [0, 2966112939053940928, 3400172818336442878, 3400181640737258744, 434068701750884670], (.trim true (.close (.missing 5)))⟩,
  ⟨34107959, some 7, [0, 3400147353154404544, 3400172844107299326, 3400181640737324542, 3327842571790318910], (.trim true (.close (.missing 5)))⟩,
  ⟨34101799, some 7, [0, 2966112939053940928, 3400168420355467774, 3400177242756283640, 434068701750884670], (.trim true (.close (.missing 3)))⟩,
  ⟨34109991, some 7, [0, 3400147353154404544, 3400168446126324222, 3400177242756349438, 3327842571790318910], (.trim true (.close (.missing 3)))⟩,
  ⟨34101815, some 7, [0, 2966112939053940928, 3400172818404076030, 3400181640804891896, 434068701750884670], (.trim true (.close (.missing 3)))⟩,
  ⟨168319543, some 5, [2966112939053940928, 3400147353154404544, 3400172818404076030, 3400181640804891896, 3327842571790186814], (.trim true (.close (.missing 3)))⟩,
  ⟨34099743, some 7, [0, 3110791077083267264, 3400172826926513662, 506407770698022140, 506385608463875324], (.trim true (.close (.missing 5)))⟩,
  ⟨34107935, some 7, [0, 3400147353154404544, 3400172844107431422, 506407770698022398, 3400163876551785724], (.trim true (.close (.missing 5)))⟩,
  ⟨34101775, some 7, [0, 3327808284139765760, 3400171740368469454, 506406671253895646, 506390006495574518], (.trim true (.close (.missing 3)))⟩,
  ⟨34109967, some 7, [0, 3400147353154404544, 3400171744663436766, 506406671254027742, 3400163876551653886], (.trim true (.close (.missing 3)))⟩,
  ⟨34101807, some 7, [0, 3400147353154404544, 3400172844175064574, 3400181640804957694, 506407770765655550], (.trim true (.close (.missing 3)))⟩,
  ⟨168319535, some 5, [3400147353154404544, 3400147353154404544, 3400172844175064574, 3400181640804957694, 3400181640804957694], (.trim true (.close (.missing 3)))⟩,
  ⟨34109999, some 7, [0, 3400147353154404544, 3400172844175064574, 3400181640804957694, 3400181640804957694], (.trim true (.close (.missing 3)))⟩
]

private def refined5 : List TriangleRefinedCertificate := [
  ⟨34759223, some 6, [7746332098713124992, 8050132019407083998, 8050148529801526782, 5169955829603564792, 7980324972465355134], (.trim true (.trim true (.close (.missing 0))))⟩,
  ⟨34763287, some 6, [7746332098713124992, 8049569069453646302, 8052398131665690110, 5169955829603630590, 7970121504555465848], (.trim true (.trim true (.close (.missing 0))))⟩,
  ⟨34824743, some 6, [8034562474873225344, 8049007236256225790, 8049018231909514750, 5169955829603564792, 7836209784389466494], (.trim true (.trim true (.close (.missing 0))))⟩,
  ⟨34816567, some 6, [2954502095190884480, 8045629235891128830, 8050148529869094136, 5169955829603432696, 5088802903313480062], (.trim true (.trim true (.close (.missing 0))))⟩,
  ⟨34824759, some 6, [8034562474873225344, 8050133136167262718, 8050148529869159934, 5169955829603564792, 7980324972465355134], (.trim true (.trim true (.close (.missing 0))))⟩,
  ⟨34759199, some 6, [7746332098713124992, 8050132019407216094, 5167704028648570366, 5169938065350458620, 7753939925803465980], (.trim true (.trim true (.close (.missing 0))))⟩,
  ⟨34824719, some 6, [8034562474873225344, 8049857158750928286, 5167421454227864990, 5169938065350326782, 7610950637621705206], (.trim true (.trim true (.close (.missing 1))))⟩,
  ⟨34816559, some 6, [3386847659426873472, 8045635858733989374, 8050148529869159934, 5169955829603432954, 5016745309275651582], (.trim true (.trim true (.close (.missing 0))))⟩,
  ⟨34824751, some 6, [8034562474873225344, 8050139733239266814, 8050148529869159934, 5169955829603630590, 7908267378427526654], (.trim true (.trim true (.close (.missing 0))))⟩
]

private def refined6 : List TriangleRefinedCertificate := [
  ⟨143671831, none, [5017098117946870158, 7329001923556809944, 3611200545586983024, 1732486752690528368, 1948658435377127640], (.trim true (.split [2, 3, 6] [1, 4, 7] (.split [0, 4] [1, 4, 7] (.split [0, 5] [1, 4, 7] (.split [0, 6] [1, 4, 7] (.split [3, 6] [1, 4, 7] (.split [2, 5] [1, 4, 7] (.split [2, 3] [1, 4, 7] (.trim true (.trim true (.split [2, 4] [3, 7] (.trim true (.close (.missing 2))) (.trim true (.close (.missing 3)))))) (.trim true (.split [2, 4] [3, 7] (.split [2, 3] [1, 6] (.trim true (.close (.missing 2))) (.trim true (.close (.missing 6)))) (.split [2, 3] [1, 6] (.trim true (.close (.missing 3))) (.trim true (.close (.missing 6))))))) (.trim true (.split [1, 6] [3, 7] (.trim true (.close (.missing 6))) (.split [2, 3] [1, 6] (.trim true (.close (.missing 3))) (.trim true (.close (.missing 6))))))) (.trim true (.split [2, 4] [3, 7] (.split [2, 5] [1, 6] (.split [2, 3] [1, 6] (.trim true (.close (.missing 2))) (.split [1, 5] [3, 6] (.trim true (.close (.missing 0))) (.trim true (.close (.missing 6))))) (.split [1, 5] [3, 6] (.split [2, 5] [4, 7] (.trim true (.close (.missing 0))) (.trim true (.close (.missing 4)))) (.trim true (.close (.missing 6))))) (.split [2, 4] [3, 6] (.split [1, 6] [4, 7] (.split [3, 6] [4, 7] (.trim true (.close (.missing 6))) (.trim true (.close (.missing 4)))) (.trim true (.close (.missing 4)))) (.split [2, 3] [1, 6] (.trim true (.close (.missing 3))) (.trim true (.close (.missing 6)))))))) (.trim true (.split [2, 4] [3, 7] (.split [2, 5] [1, 6] (.split [2, 3] [1, 6] (.trim true (.close (.missing 2))) (.split [1, 5] [3, 6] (.trim true (.close (.missing 0))) (.trim true (.close (.missing 6))))) (.split [1, 5] [3, 6] (.split [2, 5] [4, 7] (.trim true (.close (.missing 0))) (.trim true (.close (.missing 4)))) (.trim true (.close (.missing 6))))) (.split [2, 4] [3, 6] (.split [1, 6] [4, 7] (.split [3, 6] [4, 7] (.trim true (.close (.missing 6))) (.trim true (.close (.missing 4)))) (.trim true (.close (.missing 4)))) (.split [2, 3] [1, 6] (.trim true (.close (.missing 3))) (.trim true (.close (.missing 6)))))))) (.trim true (.split [0, 5] [3, 7] (.trim true (.split [2, 4] [3, 7] (.split [2, 5] [1, 6] (.split [2, 3] [1, 6] (.trim true (.close (.missing 2))) (.split [1, 5] [3, 6] (.trim true (.close (.missing 0))) (.trim true (.close (.missing 6))))) (.split [1, 5] [3, 6] (.split [2, 5] [4, 7] (.trim true (.close (.missing 0))) (.trim true (.close (.missing 4)))) (.trim true (.close (.missing 6))))) (.split [2, 4] [3, 6] (.split [1, 6] [4, 7] (.split [3, 6] [4, 7] (.trim true (.close (.missing 6))) (.trim true (.close (.missing 4)))) (.trim true (.close (.missing 4)))) (.split [2, 3] [1, 6] (.trim true (.close (.missing 3))) (.trim true (.close (.missing 6))))))) (.split [0, 5] [3, 6] (.trim true (.split [2, 4] [3, 6] (.split [1, 6] [4, 7] (.split [3, 6] [4, 7] (.trim true (.close (.missing 6))) (.trim true (.close (.missing 4)))) (.trim true (.close (.missing 4)))) (.split [2, 3] [1, 6] (.trim true (.close (.missing 3))) (.trim true (.close (.missing 6)))))) (.split [2, 3] [0, 5] (.trim true (.close (.missing 3))) (.trim true (.split [2, 3] [1, 6] (.trim true (.close (.missing 3))) (.trim true (.close (.missing 6)))))))))) (.trim true (.split [0, 5] [3, 7] (.trim true (.split [2, 4] [3, 7] (.split [2, 5] [1, 6] (.split [2, 3] [1, 6] (.trim true (.close (.missing 2))) (.split [1, 5] [3, 6] (.trim true (.close (.missing 0))) (.trim true (.close (.missing 6))))) (.split [1, 5] [3, 6] (.split [2, 5] [4, 7] (.trim true (.close (.missing 0))) (.trim true (.close (.missing 4)))) (.trim true (.close (.missing 6))))) (.split [2, 4] [3, 6] (.split [1, 6] [4, 7] (.split [3, 6] [4, 7] (.trim true (.close (.missing 6))) (.trim true (.close (.missing 4)))) (.trim true (.close (.missing 4)))) (.split [2, 3] [1, 6] (.trim true (.close (.missing 3))) (.trim true (.close (.missing 6))))))) (.split [0, 5] [3, 6] (.trim true (.split [2, 4] [3, 6] (.split [1, 6] [4, 7] (.split [3, 6] [4, 7] (.trim true (.close (.missing 6))) (.trim true (.close (.missing 4)))) (.trim true (.close (.missing 4)))) (.split [2, 3] [1, 6] (.trim true (.close (.missing 3))) (.trim true (.close (.missing 6)))))) (.split [2, 3] [0, 5] (.trim true (.close (.missing 3))) (.trim true (.split [2, 3] [1, 6] (.trim true (.close (.missing 3))) (.trim true (.close (.missing 6)))))))))) (.split [0, 4] [2, 3, 6] (.split [2, 3, 6] [4, 7] (.trim true (.split [0, 5] [3, 7] (.trim true (.split [2, 4] [3, 7] (.split [2, 5] [1, 6] (.split [2, 3] [1, 6] (.trim true (.close (.missing 2))) (.split [1, 5] [3, 6] (.trim true (.close (.missing 0))) (.trim true (.close (.missing 6))))) (.split [1, 5] [3, 6] (.split [2, 5] [4, 7] (.trim true (.close (.missing 0))) (.trim true (.close (.missing 4)))) (.trim true (.close (.missing 6))))) (.split [2, 4] [3, 6] (.split [1, 6] [4, 7] (.split [3, 6] [4, 7] (.trim true (.close (.missing 6))) (.trim true (.close (.missing 4)))) (.trim true (.close (.missing 4)))) (.split [2, 3] [1, 6] (.trim true (.close (.missing 3))) (.trim true (.close (.missing 6))))))) (.split [0, 5] [3, 6] (.trim true (.split [2, 4] [3, 6] (.split [1, 6] [4, 7] (.split [3, 6] [4, 7] (.trim true (.close (.missing 6))) (.trim true (.close (.missing 4)))) (.trim true (.close (.missing 4)))) (.split [2, 3] [1, 6] (.trim true (.close (.missing 3))) (.trim true (.close (.missing 6)))))) (.split [2, 3] [0, 5] (.trim true (.close (.missing 3))) (.trim true (.split [2, 3] [1, 6] (.trim true (.close (.missing 3))) (.trim true (.close (.missing 6))))))))) (.split [2, 4] [2, 3, 6] (.split [0, 5] [2, 3, 6] (.split [0, 6] [2, 3, 6] (.split [1, 4] [2, 3, 6] (.split [1, 5] [2, 3, 6] (.split [2, 5] [1, 6] (.split [2, 3, 6] [5, 7] (.trim true (.close (.missing 4))) (.split [2, 3] [1, 6] (.split [1, 6] [2, 3, 6] (.split [2, 6] [1, 7] (.split [3, 5] [4, 6] (.split [2, 3, 6] [1, 7] (.trim true (.close (.missing 2))) (.trim true (.trim true (.close (.missing 1))))) (.close (.deficit [0, 4, 6]))) (.trim true (.trim true (.close (.missing 1))))) (.trim true (.close (.missing 4)))) (.split [2, 3] [1, 7] (.split [2, 6] [1, 7] (.split [3, 5] [4, 6] (.split [2, 3, 6] [1, 7] (.trim true (.close (.missing 2))) (.trim true (.trim true (.close (.missing 1))))) (.close (.deficit [0, 4, 6]))) (.trim true (.trim true (.close (.missing 1))))) (.trim true (.trim true (.close (.missing 1))))))) (.split [4, 6] [5, 7] (.close (.deficit [0, 4, 6])) (.split [2, 3] [1, 7] (.split [2, 5] [4, 6] (.split [2, 6] [1, 7] (.split [3, 5] [4, 6] (.split [2, 3, 6] [1, 7] (.trim true (.close (.missing 2))) (.trim true (.trim true (.close (.missing 1))))) (.close (.deficit [0, 4, 6]))) (.trim true (.trim true (.close (.missing 1))))) (.close (.deficit [0, 4, 6]))) (.trim true (.trim true (.close (.missing 1))))))) (.trim true (.close (.missing 4)))) (.trim true (.close (.missing 4)))) (.trim true (.close (.missing 4)))) (.trim true (.close (.missing 4)))) (.trim true (.split [2, 4] [3, 7] (.trim true (.close (.missing 4))) (.split [2, 3] [0, 5] (.split [2, 4] [3, 6] (.trim true (.close (.missing 4))) (.trim true (.close (.missing 3)))) (.trim true (.split [2, 4] [1, 5] (.trim true (.close (.missing 4))) (.split [2, 3] [1, 6] (.split [2, 4] [3, 6] (.trim true (.close (.missing 4))) (.trim true (.close (.missing 3)))) (.split [2, 4] [1, 7] (.trim true (.close (.missing 4))) (.trim true (.close (.missing 1)))))))))))) (.trim true (.split [0, 5] [3, 7] (.trim true (.split [2, 4] [3, 7] (.split [2, 5] [1, 6] (.split [2, 3] [1, 6] (.trim true (.close (.missing 2))) (.split [1, 5] [3, 6] (.trim true (.close (.missing 0))) (.trim true (.close (.missing 6))))) (.split [1, 5] [3, 6] (.split [2, 5] [4, 7] (.trim true (.close (.missing 0))) (.trim true (.close (.missing 4)))) (.trim true (.close (.missing 6))))) (.split [2, 4] [3, 6] (.split [1, 6] [4, 7] (.split [3, 6] [4, 7] (.trim true (.close (.missing 6))) (.trim true (.close (.missing 4)))) (.trim true (.close (.missing 4)))) (.split [2, 3] [1, 6] (.trim true (.close (.missing 3))) (.trim true (.close (.missing 6))))))) (.split [0, 5] [3, 6] (.trim true (.split [2, 4] [3, 6] (.split [1, 6] [4, 7] (.split [3, 6] [4, 7] (.trim true (.close (.missing 6))) (.trim true (.close (.missing 4)))) (.trim true (.close (.missing 4)))) (.split [2, 3] [1, 6] (.trim true (.close (.missing 3))) (.trim true (.close (.missing 6)))))) (.split [2, 3] [0, 5] (.trim true (.close (.missing 3))) (.trim true (.split [2, 3] [1, 6] (.trim true (.close (.missing 3))) (.trim true (.close (.missing 6))))))))))))⟩,
  ⟨143680023, none, [5021602005337053598, 8481923977919536606, 8628280916461665528, 4183711587447136368, 1953163417983971576], (.trim true (.trim true (.close (.separated [0, 4, 6, 7]))))⟩,
  ⟨143933975, none, [6170023470844422574, 8481927293635280120, 8619203348462680574, 9047599193588399352, 1958879667540254936], (.trim true (.trim true (.close (.missing 4))))⟩,
  ⟨160449047, none, [5017942564352903646, 7329572587274665208, 3611200545586983024, 6750710779138374142, 4547385229408136408], (.trim true (.split [1, 4] [0, 5] (.split [0, 5] [1, 4, 7] (.split [1, 5] [2, 6] (.split [2, 5] [1, 4, 7] (.split [2, 6] [1, 4, 7] (.split [2, 3, 6] [1, 4, 7] (.split [3, 5] [1, 4, 7] (.split [3, 6] [1, 4, 7] (.split [2, 3] [1, 7] (.trim true (.trim true (.close (.missing 2)))) (.split [2, 3] [1, 4, 7] (.trim true (.trim true (.close (.missing 1)))) (.trim true (.close (.missing 1))))) (.trim true (.close (.missing 5)))) (.trim true (.close (.missing 5)))) (.split [2, 3, 6] [4, 7] (.trim true (.close (.missing 5))) (.split [2, 3, 6] [5, 7] (.trim true (.close (.missing 4))) (.split [2, 3] [1, 7] (.split [3, 5] [4, 6] (.split [2, 3, 6] [1, 7] (.trim true (.close (.missing 2))) (.trim true (.trim true (.close (.missing 1))))) (.close (.deficit [0, 4, 6]))) (.trim true (.trim true (.close (.missing 1)))))))) (.split [2, 6] [4, 7] (.split [2, 3, 6] [4, 7] (.trim true (.close (.missing 5))) (.split [2, 3, 6] [5, 7] (.trim true (.close (.missing 4))) (.split [2, 3] [1, 7] (.split [3, 5] [4, 6] (.split [2, 3, 6] [1, 7] (.trim true (.close (.missing 2))) (.trim true (.trim true (.close (.missing 1))))) (.close (.deficit [0, 4, 6]))) (.trim true (.trim true (.close (.missing 1))))))) (.split [2, 6] [5, 7] (.split [2, 3, 6] [5, 7] (.trim true (.close (.missing 4))) (.split [2, 3] [1, 7] (.split [3, 5] [4, 6] (.split [2, 3, 6] [1, 7] (.trim true (.close (.missing 2))) (.trim true (.trim true (.close (.missing 1))))) (.close (.deficit [0, 4, 6]))) (.trim true (.trim true (.close (.missing 1)))))) (.split [2, 3] [1, 7] (.split [2, 6] [1, 7] (.split [3, 5] [4, 6] (.split [2, 3, 6] [1, 7] (.trim true (.close (.missing 2))) (.trim true (.trim true (.close (.missing 1))))) (.close (.deficit [0, 4, 6]))) (.trim true (.trim true (.close (.missing 1))))) (.trim true (.trim true (.close (.missing 1)))))))) (.split [2, 5] [4, 7] (.split [2, 6] [4, 7] (.split [2, 3, 6] [4, 7] (.trim true (.close (.missing 5))) (.split [2, 3, 6] [5, 7] (.trim true (.close (.missing 4))) (.split [2, 3] [1, 7] (.split [3, 5] [4, 6] (.split [2, 3, 6] [1, 7] (.trim true (.close (.missing 2))) (.trim true (.trim true (.close (.missing 1))))) (.close (.deficit [0, 4, 6]))) (.trim true (.trim true (.close (.missing 1))))))) (.split [2, 6] [5, 7] (.split [2, 3, 6] [5, 7] (.trim true (.close (.missing 4))) (.split [2, 3] [1, 7] (.split [3, 5] [4, 6] (.split [2, 3, 6] [1, 7] (.trim true (.close (.missing 2))) (.trim true (.trim true (.close (.missing 1))))) (.close (.deficit [0, 4, 6]))) (.trim true (.trim true (.close (.missing 1)))))) (.split [2, 3] [1, 7] (.split [2, 6] [1, 7] (.split [3, 5] [4, 6] (.split [2, 3, 6] [1, 7] (.trim true (.close (.missing 2))) (.trim true (.trim true (.close (.missing 1))))) (.close (.deficit [0, 4, 6]))) (.trim true (.trim true (.close (.missing 1))))) (.trim true (.trim true (.close (.missing 1))))))) (.split [2, 5] [1, 7] (.split [2, 6] [5, 7] (.split [2, 3, 6] [5, 7] (.trim true (.close (.missing 4))) (.split [2, 3] [1, 7] (.split [3, 5] [4, 6] (.split [2, 3, 6] [1, 7] (.trim true (.close (.missing 2))) (.trim true (.trim true (.close (.missing 1))))) (.close (.deficit [0, 4, 6]))) (.trim true (.trim true (.close (.missing 1)))))) (.split [2, 3] [1, 7] (.split [2, 6] [1, 7] (.split [3, 5] [4, 6] (.split [2, 3, 6] [1, 7] (.trim true (.close (.missing 2))) (.trim true (.trim true (.close (.missing 1))))) (.close (.deficit [0, 4, 6]))) (.trim true (.trim true (.close (.missing 1))))) (.trim true (.trim true (.close (.missing 1)))))) (.trim true (.trim true (.close (.missing 1))))))) (.split [1, 5] [2, 3, 6] (.split [2, 5] [1, 4, 7] (.split [2, 3, 6] [1, 4, 7] (.split [3, 5] [1, 4, 7] (.split [3, 6] [1, 4, 7] (.split [2, 3] [1, 7] (.trim true (.trim true (.close (.missing 2)))) (.split [2, 3] [1, 4, 7] (.trim true (.trim true (.close (.missing 1)))) (.trim true (.close (.missing 1))))) (.trim true (.close (.missing 5)))) (.trim true (.close (.missing 5)))) (.split [2, 3, 6] [4, 7] (.trim true (.close (.missing 5))) (.split [2, 3, 6] [5, 7] (.trim true (.close (.missing 4))) (.split [2, 3] [1, 7] (.split [3, 5] [4, 6] (.split [2, 3, 6] [1, 7] (.trim true (.close (.missing 2))) (.trim true (.trim true (.close (.missing 1))))) (.close (.deficit [0, 4, 6]))) (.trim true (.trim true (.close (.missing 1)))))))) (.split [2, 5] [4, 7] (.split [2, 3, 6] [4, 7] (.trim true (.close (.missing 5))) (.split [2, 3, 6] [5, 7] (.trim true (.close (.missing 4))) (.split [2, 3] [1, 7] (.split [3, 5] [4, 6] (.split [2, 3, 6] [1, 7] (.trim true (.close (.missing 2))) (.trim true (.trim true (.close (.missing 1))))) (.close (.deficit [0, 4, 6]))) (.trim true (.trim true (.close (.missing 1))))))) (.split [2, 5] [4, 6] (.split [2, 3, 6] [5, 7] (.trim true (.close (.missing 4))) (.split [2, 3] [1, 7] (.split [3, 5] [4, 6] (.split [2, 3, 6] [1, 7] (.trim true (.close (.missing 2))) (.trim true (.trim true (.close (.missing 1))))) (.close (.deficit [0, 4, 6]))) (.trim true (.trim true (.close (.missing 1)))))) (.close (.deficit [0, 4, 6]))))) (.split [2, 5] [4, 6] (.split [1, 5] [3, 6] (.split [3, 5] [1, 4, 7] (.split [3, 6] [1, 4, 7] (.split [2, 3] [1, 7] (.trim true (.trim true (.close (.missing 2)))) (.split [2, 3] [1, 4, 7] (.trim true (.trim true (.close (.missing 1)))) (.trim true (.close (.missing 1))))) (.trim true (.close (.missing 5)))) (.trim true (.close (.missing 5)))) (.split [2, 3] [1, 5] (.trim true (.trim true (.close (.missing 2)))) (.split [3, 5] [4, 6] (.split [2, 3] [1, 7] (.trim true (.trim true (.close (.missing 2)))) (.split [2, 3] [1, 4, 7] (.trim true (.trim true (.close (.missing 1)))) (.trim true (.close (.missing 1))))) (.close (.deficit [0, 4, 6]))))) (.split [2, 5] [1, 4, 7] (.split [1, 5] [3, 6] (.split [3, 6] [1, 4, 7] (.close (.deficit [0, 4, 6])) (.trim true (.close (.missing 5)))) (.close (.deficit [0, 4, 6]))) (.trim true (.close (.missing 5))))))) (.split [0, 5] [4, 7] (.split [1, 5] [2, 6] (.split [2, 5] [4, 7] (.split [2, 6] [4, 7] (.split [2, 3, 6] [4, 7] (.trim true (.close (.missing 5))) (.split [2, 3, 6] [5, 7] (.trim true (.close (.missing 4))) (.split [2, 3] [1, 7] (.split [3, 5] [4, 6] (.split [2, 3, 6] [1, 7] (.trim true (.close (.missing 2))) (.trim true (.trim true (.close (.missing 1))))) (.close (.deficit [0, 4, 6]))) (.trim true (.trim true (.close (.missing 1))))))) (.split [2, 6] [5, 7] (.split [2, 3, 6] [5, 7] (.trim true (.close (.missing 4))) (.split [2, 3] [1, 7] (.split [3, 5] [4, 6] (.split [2, 3, 6] [1, 7] (.trim true (.close (.missing 2))) (.trim true (.trim true (.close (.missing 1))))) (.close (.deficit [0, 4, 6]))) (.trim true (.trim true (.close (.missing 1)))))) (.split [2, 3] [1, 7] (.split [2, 6] [1, 7] (.split [3, 5] [4, 6] (.split [2, 3, 6] [1, 7] (.trim true (.close (.missing 2))) (.trim true (.trim true (.close (.missing 1))))) (.close (.deficit [0, 4, 6]))) (.trim true (.trim true (.close (.missing 1))))) (.trim true (.trim true (.close (.missing 1))))))) (.split [2, 5] [1, 7] (.split [2, 6] [5, 7] (.split [2, 3, 6] [5, 7] (.trim true (.close (.missing 4))) (.split [2, 3] [1, 7] (.split [3, 5] [4, 6] (.split [2, 3, 6] [1, 7] (.trim true (.close (.missing 2))) (.trim true (.trim true (.close (.missing 1))))) (.close (.deficit [0, 4, 6]))) (.trim true (.trim true (.close (.missing 1)))))) (.split [2, 3] [1, 7] (.split [2, 6] [1, 7] (.split [3, 5] [4, 6] (.split [2, 3, 6] [1, 7] (.trim true (.close (.missing 2))) (.trim true (.trim true (.close (.missing 1))))) (.close (.deficit [0, 4, 6]))) (.trim true (.trim true (.close (.missing 1))))) (.trim true (.trim true (.close (.missing 1)))))) (.trim true (.trim true (.close (.missing 1)))))) (.split [1, 5] [2, 3, 6] (.split [2, 5] [4, 7] (.split [2, 3, 6] [4, 7] (.trim true (.close (.missing 5))) (.split [2, 3, 6] [5, 7] (.trim true (.close (.missing 4))) (.split [2, 3] [1, 7] (.split [3, 5] [4, 6] (.split [2, 3, 6] [1, 7] (.trim true (.close (.missing 2))) (.trim true (.trim true (.close (.missing 1))))) (.close (.deficit [0, 4, 6]))) (.trim true (.trim true (.close (.missing 1))))))) (.split [2, 5] [4, 6] (.split [2, 3, 6] [5, 7] (.trim true (.close (.missing 4))) (.split [2, 3] [1, 7] (.split [3, 5] [4, 6] (.split [2, 3, 6] [1, 7] (.trim true (.close (.missing 2))) (.trim true (.trim true (.close (.missing 1))))) (.close (.deficit [0, 4, 6]))) (.trim true (.trim true (.close (.missing 1)))))) (.close (.deficit [0, 4, 6])))) (.trim true (.close (.missing 5))))) (.split [0, 5] [4, 6] (.split [1, 5] [4, 6] (.split [2, 5] [1, 7] (.split [2, 6] [5, 7] (.split [2, 3, 6] [5, 7] (.trim true (.close (.missing 4))) (.split [2, 3] [1, 7] (.split [3, 5] [4, 6] (.split [2, 3, 6] [1, 7] (.trim true (.close (.missing 2))) (.trim true (.trim true (.close (.missing 1))))) (.close (.deficit [0, 4, 6]))) (.trim true (.trim true (.close (.missing 1)))))) (.split [2, 3] [1, 7] (.split [2, 6] [1, 7] (.split [3, 5] [4, 6] (.split [2, 3, 6] [1, 7] (.trim true (.close (.missing 2))) (.trim true (.trim true (.close (.missing 1))))) (.close (.deficit [0, 4, 6]))) (.trim true (.trim true (.close (.missing 1))))) (.trim true (.trim true (.close (.missing 1)))))) (.trim true (.trim true (.close (.missing 1))))) (.close (.deficit [0, 4, 6]))) (.close (.deficit [0, 4, 6]))))) (.split [1, 4] [2, 5] (.split [1, 5] [2, 6] (.split [2, 5] [1, 4, 7] (.split [2, 6] [1, 4, 7] (.split [2, 3, 6] [1, 4, 7] (.split [3, 5] [1, 4, 7] (.split [3, 6] [1, 4, 7] (.split [2, 3] [1, 7] (.trim true (.trim true (.close (.missing 2)))) (.split [2, 3] [1, 4, 7] (.trim true (.trim true (.close (.missing 1)))) (.trim true (.close (.missing 1))))) (.trim true (.close (.missing 5)))) (.trim true (.close (.missing 5)))) (.split [2, 3, 6] [4, 7] (.trim true (.close (.missing 5))) (.split [2, 3, 6] [5, 7] (.trim true (.close (.missing 4))) (.split [2, 3] [1, 7] (.split [3, 5] [4, 6] (.split [2, 3, 6] [1, 7] (.trim true (.close (.missing 2))) (.trim true (.trim true (.close (.missing 1))))) (.close (.deficit [0, 4, 6]))) (.trim true (.trim true (.close (.missing 1)))))))) (.split [2, 6] [4, 7] (.split [2, 3, 6] [4, 7] (.trim true (.close (.missing 5))) (.split [2, 3, 6] [5, 7] (.trim true (.close (.missing 4))) (.split [2, 3] [1, 7] (.split [3, 5] [4, 6] (.split [2, 3, 6] [1, 7] (.trim true (.close (.missing 2))) (.trim true (.trim true (.close (.missing 1))))) (.close (.deficit [0, 4, 6]))) (.trim true (.trim true (.close (.missing 1))))))) (.split [2, 6] [5, 7] (.split [2, 3, 6] [5, 7] (.trim true (.close (.missing 4))) (.split [2, 3] [1, 7] (.split [3, 5] [4, 6] (.split [2, 3, 6] [1, 7] (.trim true (.close (.missing 2))) (.trim true (.trim true (.close (.missing 1))))) (.close (.deficit [0, 4, 6]))) (.trim true (.trim true (.close (.missing 1)))))) (.split [2, 3] [1, 7] (.split [2, 6] [1, 7] (.split [3, 5] [4, 6] (.split [2, 3, 6] [1, 7] (.trim true (.close (.missing 2))) (.trim true (.trim true (.close (.missing 1))))) (.close (.deficit [0, 4, 6]))) (.trim true (.trim true (.close (.missing 1))))) (.trim true (.trim true (.close (.missing 1)))))))) (.split [2, 5] [4, 7] (.split [2, 6] [4, 7] (.split [2, 3, 6] [4, 7] (.trim true (.close (.missing 5))) (.split [2, 3, 6] [5, 7] (.trim true (.close (.missing 4))) (.split [2, 3] [1, 7] (.split [3, 5] [4, 6] (.split [2, 3, 6] [1, 7] (.trim true (.close (.missing 2))) (.trim true (.trim true (.close (.missing 1))))) (.close (.deficit [0, 4, 6]))) (.trim true (.trim true (.close (.missing 1))))))) (.split [2, 6] [5, 7] (.split [2, 3, 6] [5, 7] (.trim true (.close (.missing 4))) (.split [2, 3] [1, 7] (.split [3, 5] [4, 6] (.split [2, 3, 6] [1, 7] (.trim true (.close (.missing 2))) (.trim true (.trim true (.close (.missing 1))))) (.close (.deficit [0, 4, 6]))) (.trim true (.trim true (.close (.missing 1)))))) (.split [2, 3] [1, 7] (.split [2, 6] [1, 7] (.split [3, 5] [4, 6] (.split [2, 3, 6] [1, 7] (.trim true (.close (.missing 2))) (.trim true (.trim true (.close (.missing 1))))) (.close (.deficit [0, 4, 6]))) (.trim true (.trim true (.close (.missing 1))))) (.trim true (.trim true (.close (.missing 1))))))) (.split [2, 5] [1, 7] (.split [2, 6] [5, 7] (.split [2, 3, 6] [5, 7] (.trim true (.close (.missing 4))) (.split [2, 3] [1, 7] (.split [3, 5] [4, 6] (.split [2, 3, 6] [1, 7] (.trim true (.close (.missing 2))) (.trim true (.trim true (.close (.missing 1))))) (.close (.deficit [0, 4, 6]))) (.trim true (.trim true (.close (.missing 1)))))) (.split [2, 3] [1, 7] (.split [2, 6] [1, 7] (.split [3, 5] [4, 6] (.split [2, 3, 6] [1, 7] (.trim true (.close (.missing 2))) (.trim true (.trim true (.close (.missing 1))))) (.close (.deficit [0, 4, 6]))) (.trim true (.trim true (.close (.missing 1))))) (.trim true (.trim true (.close (.missing 1)))))) (.trim true (.trim true (.close (.missing 1))))))) (.split [1, 5] [2, 3, 6] (.split [2, 5] [1, 4, 7] (.split [2, 3, 6] [1, 4, 7] (.split [3, 5] [1, 4, 7] (.split [3, 6] [1, 4, 7] (.split [2, 3] [1, 7] (.trim true (.trim true (.close (.missing 2)))) (.split [2, 3] [1, 4, 7] (.trim true (.trim true (.close (.missing 1)))) (.trim true (.close (.missing 1))))) (.trim true (.close (.missing 5)))) (.trim true (.close (.missing 5)))) (.split [2, 3, 6] [4, 7] (.trim true (.close (.missing 5))) (.split [2, 3, 6] [5, 7] (.trim true (.close (.missing 4))) (.split [2, 3] [1, 7] (.split [3, 5] [4, 6] (.split [2, 3, 6] [1, 7] (.trim true (.close (.missing 2))) (.trim true (.trim true (.close (.missing 1))))) (.close (.deficit [0, 4, 6]))) (.trim true (.trim true (.close (.missing 1)))))))) (.split [2, 5] [4, 7] (.split [2, 3, 6] [4, 7] (.trim true (.close (.missing 5))) (.split [2, 3, 6] [5, 7] (.trim true (.close (.missing 4))) (.split [2, 3] [1, 7] (.split [3, 5] [4, 6] (.split [2, 3, 6] [1, 7] (.trim true (.close (.missing 2))) (.trim true (.trim true (.close (.missing 1))))) (.close (.deficit [0, 4, 6]))) (.trim true (.trim true (.close (.missing 1))))))) (.split [2, 5] [4, 6] (.split [2, 3, 6] [5, 7] (.trim true (.close (.missing 4))) (.split [2, 3] [1, 7] (.split [3, 5] [4, 6] (.split [2, 3, 6] [1, 7] (.trim true (.close (.missing 2))) (.trim true (.trim true (.close (.missing 1))))) (.close (.deficit [0, 4, 6]))) (.trim true (.trim true (.close (.missing 1)))))) (.close (.deficit [0, 4, 6]))))) (.split [2, 5] [4, 6] (.split [1, 5] [3, 6] (.split [3, 5] [1, 4, 7] (.split [3, 6] [1, 4, 7] (.split [2, 3] [1, 7] (.trim true (.trim true (.close (.missing 2)))) (.split [2, 3] [1, 4, 7] (.trim true (.trim true (.close (.missing 1)))) (.trim true (.close (.missing 1))))) (.trim true (.close (.missing 5)))) (.trim true (.close (.missing 5)))) (.split [2, 3] [1, 5] (.trim true (.trim true (.close (.missing 2)))) (.split [3, 5] [4, 6] (.split [2, 3] [1, 7] (.trim true (.trim true (.close (.missing 2)))) (.split [2, 3] [1, 4, 7] (.trim true (.trim true (.close (.missing 1)))) (.trim true (.close (.missing 1))))) (.close (.deficit [0, 4, 6]))))) (.split [2, 5] [1, 4, 7] (.split [1, 5] [3, 6] (.split [3, 6] [1, 4, 7] (.close (.deficit [0, 4, 6])) (.trim true (.close (.missing 5)))) (.close (.deficit [0, 4, 6]))) (.trim true (.close (.missing 5))))))) (.split [1, 5] [2, 6] (.split [1, 4] [2, 6] (.split [2, 6] [1, 4, 7] (.split [2, 3, 6] [1, 4, 7] (.split [3, 5] [1, 4, 7] (.split [3, 6] [1, 4, 7] (.split [2, 3] [1, 7] (.trim true (.trim true (.close (.missing 2)))) (.split [2, 3] [1, 4, 7] (.trim true (.trim true (.close (.missing 1)))) (.trim true (.close (.missing 1))))) (.trim true (.close (.missing 5)))) (.trim true (.close (.missing 5)))) (.split [2, 3, 6] [4, 7] (.trim true (.close (.missing 5))) (.split [2, 3, 6] [5, 7] (.trim true (.close (.missing 4))) (.split [2, 3] [1, 7] (.split [3, 5] [4, 6] (.split [2, 3, 6] [1, 7] (.trim true (.close (.missing 2))) (.trim true (.trim true (.close (.missing 1))))) (.close (.deficit [0, 4, 6]))) (.trim true (.trim true (.close (.missing 1)))))))) (.split [2, 6] [4, 7] (.split [2, 3, 6] [4, 7] (.trim true (.close (.missing 5))) (.split [2, 3, 6] [5, 7] (.trim true (.close (.missing 4))) (.split [2, 3] [1, 7] (.split [3, 5] [4, 6] (.split [2, 3, 6] [1, 7] (.trim true (.close (.missing 2))) (.trim true (.trim true (.close (.missing 1))))) (.close (.deficit [0, 4, 6]))) (.trim true (.trim true (.close (.missing 1))))))) (.split [2, 6] [5, 7] (.split [2, 3, 6] [5, 7] (.trim true (.close (.missing 4))) (.split [2, 3] [1, 7] (.split [3, 5] [4, 6] (.split [2, 3, 6] [1, 7] (.trim true (.close (.missing 2))) (.trim true (.trim true (.close (.missing 1))))) (.close (.deficit [0, 4, 6]))) (.trim true (.trim true (.close (.missing 1)))))) (.split [2, 3] [1, 7] (.split [2, 6] [1, 7] (.split [3, 5] [4, 6] (.split [2, 3, 6] [1, 7] (.trim true (.close (.missing 2))) (.trim true (.trim true (.close (.missing 1))))) (.close (.deficit [0, 4, 6]))) (.trim true (.trim true (.close (.missing 1))))) (.trim true (.trim true (.close (.missing 1)))))))) (.split [1, 4] [2, 3, 6] (.split [2, 3, 6] [1, 4, 7] (.split [3, 5] [1, 4, 7] (.split [3, 6] [1, 4, 7] (.split [2, 3] [1, 7] (.trim true (.trim true (.close (.missing 2)))) (.split [2, 3] [1, 4, 7] (.trim true (.trim true (.close (.missing 1)))) (.trim true (.close (.missing 1))))) (.trim true (.close (.missing 5)))) (.trim true (.close (.missing 5)))) (.split [2, 3, 6] [4, 7] (.trim true (.close (.missing 5))) (.split [2, 3, 6] [5, 7] (.trim true (.close (.missing 4))) (.split [2, 3] [1, 7] (.split [3, 5] [4, 6] (.split [2, 3, 6] [1, 7] (.trim true (.close (.missing 2))) (.trim true (.trim true (.close (.missing 1))))) (.close (.deficit [0, 4, 6]))) (.trim true (.trim true (.close (.missing 1)))))))) (.split [1, 4] [3, 5] (.split [3, 5] [1, 4, 7] (.split [3, 6] [1, 4, 7] (.split [2, 3] [1, 7] (.trim true (.trim true (.close (.missing 2)))) (.split [2, 3] [1, 4, 7] (.trim true (.trim true (.close (.missing 1)))) (.trim true (.close (.missing 1))))) (.trim true (.close (.missing 5)))) (.trim true (.close (.missing 5)))) (.split [1, 4] [3, 6] (.split [3, 6] [1, 4, 7] (.split [2, 3] [1, 7] (.trim true (.trim true (.close (.missing 2)))) (.split [2, 3] [1, 4, 7] (.trim true (.trim true (.close (.missing 1)))) (.trim true (.close (.missing 1))))) (.trim true (.close (.missing 5)))) (.split [2, 3] [1, 4] (.trim true (.trim true (.close (.missing 2)))) (.split [2, 3] [1, 7] (.trim true (.trim true (.close (.missing 2)))) (.split [2, 3] [1, 4, 7] (.trim true (.trim true (.close (.missing 1)))) (.trim true (.close (.missing 1)))))))))) (.split [1, 5] [2, 3, 6] (.split [1, 4] [2, 3, 6] (.split [2, 3, 6] [1, 4, 7] (.split [3, 5] [1, 4, 7] (.split [3, 6] [1, 4, 7] (.split [2, 3] [1, 7] (.trim true (.trim true (.close (.missing 2)))) (.split [2, 3] [1, 4, 7] (.trim true (.trim true (.close (.missing 1)))) (.trim true (.close (.missing 1))))) (.trim true (.close (.missing 5)))) (.trim true (.close (.missing 5)))) (.split [2, 3, 6] [4, 7] (.trim true (.close (.missing 5))) (.split [2, 3, 6] [5, 7] (.trim true (.close (.missing 4))) (.split [2, 3] [1, 7] (.split [3, 5] [4, 6] (.split [2, 3, 6] [1, 7] (.trim true (.close (.missing 2))) (.trim true (.trim true (.close (.missing 1))))) (.close (.deficit [0, 4, 6]))) (.trim true (.trim true (.close (.missing 1)))))))) (.split [1, 4] [3, 5] (.split [3, 5] [1, 4, 7] (.split [3, 6] [1, 4, 7] (.split [2, 3] [1, 7] (.trim true (.trim true (.close (.missing 2)))) (.split [2, 3] [1, 4, 7] (.trim true (.trim true (.close (.missing 1)))) (.trim true (.close (.missing 1))))) (.trim true (.close (.missing 5)))) (.trim true (.close (.missing 5)))) (.split [1, 4] [3, 6] (.split [3, 6] [1, 4, 7] (.split [2, 3] [1, 7] (.trim true (.trim true (.close (.missing 2)))) (.split [2, 3] [1, 4, 7] (.trim true (.trim true (.close (.missing 1)))) (.trim true (.close (.missing 1))))) (.trim true (.close (.missing 5)))) (.split [2, 3] [1, 4] (.trim true (.trim true (.close (.missing 2)))) (.split [2, 3] [1, 7] (.trim true (.trim true (.close (.missing 2)))) (.split [2, 3] [1, 4, 7] (.trim true (.trim true (.close (.missing 1)))) (.trim true (.close (.missing 1))))))))) (.split [1, 5] [3, 6] (.split [1, 4] [3, 5] (.split [3, 5] [1, 4, 7] (.split [3, 6] [1, 4, 7] (.split [2, 3] [1, 7] (.trim true (.trim true (.close (.missing 2)))) (.split [2, 3] [1, 4, 7] (.trim true (.trim true (.close (.missing 1)))) (.trim true (.close (.missing 1))))) (.trim true (.close (.missing 5)))) (.trim true (.close (.missing 5)))) (.split [1, 4] [3, 6] (.split [3, 6] [1, 4, 7] (.split [2, 3] [1, 7] (.trim true (.trim true (.close (.missing 2)))) (.split [2, 3] [1, 4, 7] (.trim true (.trim true (.close (.missing 1)))) (.trim true (.close (.missing 1))))) (.trim true (.close (.missing 5)))) (.split [2, 3] [1, 4] (.trim true (.trim true (.close (.missing 2)))) (.split [2, 3] [1, 7] (.trim true (.trim true (.close (.missing 2)))) (.split [2, 3] [1, 4, 7] (.trim true (.trim true (.close (.missing 1)))) (.trim true (.close (.missing 1)))))))) (.split [2, 3] [1, 5] (.trim true (.trim true (.close (.missing 2)))) (.split [1, 4] [3, 5] (.split [3, 5] [4, 6] (.split [2, 3] [1, 7] (.trim true (.trim true (.close (.missing 2)))) (.split [2, 3] [1, 4, 7] (.trim true (.trim true (.close (.missing 1)))) (.trim true (.close (.missing 1))))) (.close (.deficit [0, 4, 6]))) (.split [2, 3] [1, 4] (.trim true (.trim true (.close (.missing 2)))) (.split [2, 3] [1, 7] (.trim true (.trim true (.close (.missing 2)))) (.split [2, 3] [1, 4, 7] (.trim true (.trim true (.close (.missing 1)))) (.trim true (.close (.missing 1))))))))))))))⟩,
  ⟨144196119, none, [7323090661278812558, 7329009620140375550, 8619203365910002936, 1877727849335025776, 4254650978709070040], (.trim true (.trim true (.close (.missing 0))))⟩,
  ⟨177226263, none, [5019355416394533294, 7331822171957910776, 3972051500417022462, 2093909462698065144, 6605468557037334744], (.trim true (.trim true (.close (.missing 6))))⟩,
  ⟨177488407, none, [6172279669780457902, 8484746442524753144, 8619766333044292094, 9047608024846466296, 6606594491576545496], (.trim true (.trim true (.close (.missing 4))))⟩,
  ⟨210780695, none, [5023009367339895246, 7331253724444302814, 3972069230042086648, 1876610746053881968, 1954289309305069816], (.trim true (.trim true (.close (.separated [0, 3, 4, 6]))))⟩,
  ⟨143671863, none, [5161213310317726110, 7473681161097764088, 8556804019398963312, 4116166673066651888, 1948658444000688606], (.trim true (.trim true (.split [0, 5] [3, 6] (.trim true (.trim true (.close (.missing 0)))) (.trim true (.close (.missing 6))))))⟩,
  ⟨143680055, none, [5165717193412942238, 8626603215460490750, 8628861630668274936, 9205304620815544560, 4260273064630680062], (.trim true (.trim true (.close (.missing 0))))⟩,
  ⟨143934007, none, [6314138663215278526, 8626605431664606456, 8628861630668208638, 9196227052799458552, 6894824867770268126], (.trim true (.trim true (.close (.missing 1))))⟩,
  ⟨160449079, none, [5162057761018730974, 7473687775350553848, 8556804036579881072, 9205322385051482622, 4548511137909177822], (.trim true (.trim true (.close (.missing 1))))⟩,
  ⟨177226295, none, [5163754282765363710, 7475939559057063160, 8628861613487290878, 4548512271981280504, 6893698967859231198], (.trim true (.trim true (.close (.missing 1))))⟩,
  ⟨177488439, none, [6316676337128024574, 8628861630600641784, 8628861630668208638, 9196227087427632376, 6894824867770268126], (.trim true (.trim true (.close (.missing 1))))⟩,
  ⟨143672087, none, [5593559971909405102, 8051831865994296536, 3683821089578348784, 6821651261305252222, 4260273099258920184], (.trim true (.split [0, 6] [1, 4, 7] (.split [3, 6] [1, 4, 7] (.split [3, 5] [1, 4, 7] (.split [1, 6] [1, 4, 7] (.split [1, 5] [1, 4, 7] (.split [2, 5] [1, 7] (.close (.deficit [1, 5])) (.split [2, 5] [1, 4, 7] (.close (.deficit [1, 5])) (.trim true (.close (.missing 1))))) (.trim true (.close (.missing 1)))) (.trim true (.split [2, 5] [1, 6] (.trim true (.close (.missing 0))) (.trim true (.close (.missing 1)))))) (.trim true (.split [2, 5] [1, 6] (.trim true (.close (.missing 0))) (.trim true (.close (.missing 1)))))) (.trim true (.split [2, 5] [1, 6] (.trim true (.close (.missing 0))) (.trim true (.close (.missing 1)))))) (.trim true (.split [2, 5] [1, 6] (.trim true (.close (.missing 0))) (.trim true (.close (.missing 1)))))))⟩,
  ⟨160449303, none, [5594406617338702334, 8052400330688888056, 3683821089578348784, 6894834763844155902, 4548512272048913656], (.trim true (.split [1, 4] [2, 5] (.split [2, 5] [1, 7] (.split [3, 5] [1, 7] (.split [2, 6] [1, 7] (.split [3, 6] [1, 7] (.split [2, 3] [1, 7] (.trim true (.trim true (.close (.missing 1)))) (.split [2, 3] [1, 4, 7] (.trim true (.trim true (.close (.missing 1)))) (.trim true (.close (.missing 1))))) (.split [3, 6] [1, 4, 7] (.split [2, 3] [1, 4, 7] (.trim true (.trim true (.close (.missing 1)))) (.trim true (.close (.missing 1)))) (.trim true (.close (.missing 1))))) (.split [2, 6] [1, 4, 7] (.split [3, 6] [1, 4, 7] (.split [2, 3] [1, 4, 7] (.trim true (.trim true (.close (.missing 1)))) (.trim true (.close (.missing 1)))) (.trim true (.close (.missing 1)))) (.trim true (.close (.missing 1))))) (.split [3, 5] [1, 4, 7] (.split [2, 6] [1, 4, 7] (.split [3, 6] [1, 4, 7] (.split [2, 3] [1, 4, 7] (.trim true (.trim true (.close (.missing 1)))) (.trim true (.close (.missing 1)))) (.trim true (.close (.missing 1)))) (.trim true (.close (.missing 1)))) (.trim true (.close (.missing 1))))) (.split [2, 5] [1, 4, 7] (.split [3, 5] [1, 4, 7] (.split [2, 6] [1, 4, 7] (.split [3, 6] [1, 4, 7] (.split [2, 3] [1, 4, 7] (.trim true (.trim true (.close (.missing 1)))) (.trim true (.close (.missing 1)))) (.trim true (.close (.missing 1)))) (.trim true (.close (.missing 1)))) (.trim true (.close (.missing 1)))) (.trim true (.close (.missing 1))))) (.split [1, 4] [3, 5] (.split [3, 5] [1, 7] (.split [2, 6] [1, 7] (.split [3, 6] [1, 7] (.split [2, 3] [1, 7] (.trim true (.trim true (.close (.missing 1)))) (.split [2, 3] [1, 4, 7] (.trim true (.trim true (.close (.missing 1)))) (.trim true (.close (.missing 1))))) (.split [3, 6] [1, 4, 7] (.split [2, 3] [1, 4, 7] (.trim true (.trim true (.close (.missing 1)))) (.trim true (.close (.missing 1)))) (.trim true (.close (.missing 1))))) (.split [2, 6] [1, 4, 7] (.split [3, 6] [1, 4, 7] (.split [2, 3] [1, 4, 7] (.trim true (.trim true (.close (.missing 1)))) (.trim true (.close (.missing 1)))) (.trim true (.close (.missing 1)))) (.trim true (.close (.missing 1))))) (.split [3, 5] [1, 4, 7] (.split [2, 6] [1, 4, 7] (.split [3, 6] [1, 4, 7] (.split [2, 3] [1, 4, 7] (.trim true (.trim true (.close (.missing 1)))) (.trim true (.close (.missing 1)))) (.trim true (.close (.missing 1)))) (.trim true (.close (.missing 1)))) (.trim true (.close (.missing 1))))) (.split [1, 4] [2, 6] (.split [2, 6] [1, 7] (.split [3, 6] [1, 7] (.split [2, 3] [1, 7] (.trim true (.trim true (.close (.missing 1)))) (.split [2, 3] [1, 4, 7] (.trim true (.trim true (.close (.missing 1)))) (.trim true (.close (.missing 1))))) (.split [3, 6] [1, 4, 7] (.split [2, 3] [1, 4, 7] (.trim true (.trim true (.close (.missing 1)))) (.trim true (.close (.missing 1)))) (.trim true (.close (.missing 1))))) (.split [2, 6] [1, 4, 7] (.split [3, 6] [1, 4, 7] (.split [2, 3] [1, 4, 7] (.trim true (.trim true (.close (.missing 1)))) (.trim true (.close (.missing 1)))) (.trim true (.close (.missing 1)))) (.trim true (.close (.missing 1))))) (.split [1, 4] [3, 6] (.split [3, 6] [1, 7] (.split [2, 3] [1, 7] (.trim true (.trim true (.close (.missing 1)))) (.split [2, 3] [1, 4, 7] (.trim true (.trim true (.close (.missing 1)))) (.trim true (.close (.missing 1))))) (.split [3, 6] [1, 4, 7] (.split [2, 3] [1, 4, 7] (.trim true (.trim true (.close (.missing 1)))) (.trim true (.close (.missing 1)))) (.trim true (.close (.missing 1))))) (.split [2, 3] [1, 4] (.trim true (.trim true (.close (.missing 1)))) (.split [2, 3] [1, 7] (.trim true (.trim true (.close (.missing 1)))) (.split [2, 3] [1, 4, 7] (.trim true (.trim true (.close (.missing 1)))) (.trim true (.close (.missing 1)))))))))))⟩,
  ⟨177226519, none, [5595824967475333550, 8052400313507970296, 4548512254867929598, 6894834763844287998, 8917083212329188600], (.trim true (.trim true (.close (.missing 1))))⟩,
  ⟨143672119, none, [5737675164280261054, 8052395915459362040, 9205322367887798512, 9205322385051482622, 4260281895888879102], (.trim true (.trim true (.close (.missing 1))))⟩,
  ⟨143675927, none, [6170301647286241742, 9058947682323815640, 4259736658379389438, 1953189978833091832, 6893691099713958136], (.trim true (.trim true (.close (.separated [0, 3, 4, 7]))))⟩,
  ⟨143938071, none, [6314420138191989246, 9203066186115513592, 9205322385119115774, 9205322385051548920, 6894834763878166776], (.trim true (.trim true (.close (.missing 1))))⟩,
  ⟨177230359, none, [6172558945733904878, 9061204980771478776, 4548529984492927486, 2242546254904229112, 6893708829338956024], (.trim true (.trim true (.close (.missing 6))))⟩,
  ⟨177492503, none, [6316676337128024574, 9205322385051548920, 9205322385119115774, 9205322385051548920, 6894834763878166776], (.trim true (.trim true (.close (.missing 1))))⟩,
  ⟨210784791, none, [6175931421702556110, 9061199483211308510, 4548529984493059582, 1953189978900724984, 6899320874130272504], (.trim true (.trim true (.close (.missing 6))))⟩,
  ⟨143675959, none, [6314416839657097694, 9203063969911332088, 9205322367938198014, 4260299625446178040, 6893708864000752126], (.trim true (.trim true (.close (.missing 7))))⟩,
  ⟨143938103, none, [6314420138191989246, 9203066186115513592, 9205322385119115774, 9205322385051548920, 6894834763911789054], (.trim true (.trim true (.close (.missing 1))))⟩,
  ⟨177230391, none, [6316676337128024574, 9205322367870631160, 9205322367938198014, 4548530001606278392, 6893708864000752126], (.trim true (.trim true (.close (.missing 1))))⟩,
  ⟨177492535, none, [6316676337128024574, 9205322385051548920, 9205322385119115774, 9205322385051548920, 6894834763911789054], (.trim true (.trim true (.close (.missing 4))))⟩,
  ⟨143676183, none, [6746763501248776686, 9205316870310395096, 4260299608332827134, 6898212738438528510, 9205304655494184184], (.trim true (.trim true (.close (.missing 1))))⟩,
  ⟨177230615, none, [6749028496814705134, 9205322367870631160, 4548529984492927486, 6899338638349565438, 9205322385119182072], (.trim true (.trim true (.close (.missing 1))))⟩,
  ⟨143802903, none, [7323081864648919438, 8626039165995425246, 4196756632340446328, 1953172214597087472, 4254643281590804728], (.trim true (.trim true (.split [0, 5] [3, 7] (.trim true (.close (.missing 0))) (.trim true (.close (.missing 7))))))⟩,
  ⟨144065047, none, [8476007217546471854, 8626042481711234558, 9204759435165810174, 9196227052867157502, 4264864513787620600], (.trim true (.trim true (.close (.missing 0))))⟩,
  ⟨144327191, none, [7323090661278812558, 8626046862578925054, 9204759417984892414, 4260281895888813304, 4254652086810636536], (.trim true (.trim true (.close (.missing 0))))⟩,
  ⟨210911767, none, [8481915168404605390, 9205314671287197150, 4557607552491912440, 1953172214597087472, 4557581000166138104], (.trim true (.trim true (.close (.missing 6))))⟩,
  ⟨143802935, none, [7467197057019775390, 8626603215460490750, 9205322367938264312, 4269377193462264048, 4259155961349536254], (.trim true (.trim true (.close (.missing 0))))⟩,
  ⟨143806999, none, [8476285393988291022, 9203062870399770078, 4269377176331877886, 1953189978900724984, 9204178720921284856], (.trim true (.trim true (.close (.missing 7))))⟩,
  ⟨143671959, none, [5017106914576763278, 7331253724511935966, 9204759383306319088, 4188215461969191032, 1948668331518648568], (.trim true (.trim true (.split [0, 5] [3, 7] (.trim true (.close (.missing 0))) (.trim true (.close (.missing 3))))))⟩,
  ⟨143680151, none, [5023862602854373790, 9060636550506421726, 9204759400537570552, 4188215461969191032, 1953189944272419064], (.trim true (.trim true (.close (.missing 3))))⟩,
  ⟨144196247, none, [7323090661278812558, 7331261421095435774, 9204759417984892414, 9196227052833535224, 4255777978131734776], (.trim true (.trim true (.close (.missing 0))))⟩,
  ⟨177226391, none, [5019364213024426414, 7331822172025609726, 9205322367938330110, 4548512272048979454, 6893708829339088120], (.trim true (.trim true (.close (.missing 0))))⟩,
  ⟨143671991, none, [5737683960910154174, 8052395915527060990, 9205322367887930608, 4260281895855190526, 1948668374770515454], (.trim true (.trim true (.close (.missing 0))))⟩,
  ⟨143672215, none, [5593568768539298222, 8051832965573623294, 9205322333259756784, 9205322376529177086, 4260281895888879102], (.trim true (.trim true (.close (.missing 0))))⟩,
  ⟨143676055, none, [6746771198367041998, 9061199483278941662, 9205322367938330110, 4260299625513876990, 6893708829339088120], (.trim true (.trim true (.close (.missing 3))))⟩,
  ⟨143803031, none, [7323090661278812558, 9204751721401392606, 9204759417984892414, 4269377158850999544, 4259155952725975288], (.trim true (.trim true (.close (.missing 3))))⟩,
  ⟨143673879, none, [5019349923129264542, 7907714496076061912, 9204741653698032126, 9061180627536733432, 4255786945788569848], (.trim true (.trim true (.close (.separated [0, 3, 6, 7]))))⟩,
  ⟨143682071, none, [5023853806224480670, 9060636550438788574, 9204741670912638462, 9205295815612622072, 4260290828883785976], (.trim true (.trim true (.close (.missing 4))))⟩,
  ⟨143936023, none, [6172275276026816958, 9060639848973614328, 9204741670912506366, 9061180636160228600, 4264864513787488504], (.trim true (.trim true (.close (.missing 4))))⟩,
  ⟨177228311, none, [5019636895733844478, 7908282943657368824, 9205322385119115774, 9061207197043293432, 8912579337823779064], (.trim true (.trim true (.close (.missing 2))))⟩,
  ⟨177490455, none, [6172561149119769086, 9061207197043293432, 9205322385119115774, 9061207197043293432, 8912579337823779064], (.trim true (.trim true (.close (.missing 2))))⟩,
  ⟨143673911, none, [6316668640544524766, 9205315787979676920, 9205322367938198014, 9061207197009736952, 4255795751008467454], (.trim true (.trim true (.close (.missing 4))))⟩,
  ⟨143936055, none, [6316671939079416318, 9205317987002940664, 9205322385119115774, 9205322385119182072, 9200818510613838334], (.trim true (.trim true (.close (.missing 1))))⟩,
  ⟨177228343, none, [6316676337195657726, 9205322385119182072, 9205322385119115774, 9205322385119182072, 9200818510613838334], (.trim true (.trim true (.close (.missing 1))))⟩,
  ⟨177490487, none, [6316676337195657726, 9205322385119182072, 9205322385119115774, 9205322385119182072, 9200818510613838334], (.trim true (.trim true (.close (.missing 3))))⟩,
  ⟨143674135, none, [5595811777091799486, 9204753937537875160, 9205304603651469822, 9205322376529309182, 4260290828883918072], (.trim true (.trim true (.close (.missing 4))))⟩,
  ⟨143677975, none, [6172553452468636126, 9061199500392160472, 9204759417984760318, 9205322385119182072, 9200818510613838334], (.trim true (.trim true (.close (.missing 4))))⟩,
  ⟨143940119, none, [6316671939079416318, 9205317987002940664, 9205322385119115774, 9205322385119182072, 9200818510613838334], (.trim true (.trim true (.close (.missing 1))))⟩,
  ⟨177232407, none, [6172558950096505342, 9061204998020029688, 9205322385119115774, 9205322385119182072, 9200818510613838334], (.trim true (.trim true (.close (.missing 2))))⟩,
  ⟨177494551, none, [6316676337195657726, 9205322385119182072, 9205322385119115774, 9205322385119182072, 9200818510613838334], (.trim true (.trim true (.close (.missing 3))))⟩,
  ⟨143678007, none, [6316668640544524766, 9205315787979676920, 9205322367938198014, 9205322385119182072, 9200818510613838334], (.trim true (.trim true (.close (.missing 4))))⟩,
  ⟨143940151, none, [6316671939079416318, 9205317987002940664, 9205322385119115774, 9205322385119182072, 9200818510613838334], (.trim true (.trim true (.close (.missing 4))))⟩,
  ⟨177232439, none, [6316676337195657726, 9205322385119182072, 9205322385119115774, 9205322385119182072, 9200818510613838334], (.trim true (.trim true (.close (.missing 3))))⟩,
  ⟨177494583, none, [6316676337195657726, 9205322385119182072, 9205322385119115774, 9205322385119182072, 9200818510613838334], (.trim true (.trim true (.close (.missing 3))))⟩,
  ⟨143804951, none, [7901794424282220958, 9204751738514677214, 9204759435165810174, 9205304620832519678, 4264864513787620600], (.trim true (.trim true (.close (.missing 4))))⟩,
  ⟨143674007, none, [5019358719759157662, 7907714496143760862, 9204759400504079870, 9205295815612622072, 4260299616923740408], (.trim true (.trim true (.close (.missing 3))))⟩,
  ⟨143737367, none, [5593559971909405102, 9058389130486619352, 3611200562784678008, 9055568617390303734, 6890243306131485944], (.trim true (.split [0, 4] [2, 3, 6] (.split [2, 3, 6] [4, 7] (.trim true (.split [2, 4] [1, 5] (.trim true (.close (.missing 2))) (.trim true (.close (.missing 0))))) (.split [2, 4] [2, 3, 6] (.split [2, 3, 6] [5, 7] (.trim true (.close (.missing 2))) (.split [2, 5] [2, 3, 6] (.split [2, 3] [1, 4] (.split [1, 4] [2, 3, 6] (.split [1, 5] [2, 3, 6] (.close (.deficit [2, 5])) (.trim true (.close (.missing 2)))) (.trim true (.close (.missing 2)))) (.split [2, 3] [1, 5] (.split [1, 5] [2, 3, 6] (.close (.deficit [2, 5])) (.trim true (.close (.missing 2)))) (.close (.deficit [2, 5])))) (.trim true (.close (.missing 2))))) (.trim true (.split [2, 4] [1, 5] (.trim true (.close (.missing 2))) (.trim true (.close (.missing 0))))))) (.trim true (.split [2, 4] [1, 5] (.trim true (.close (.missing 2))) (.trim true (.close (.missing 0)))))))⟩,
  ⟨143999511, none, [9052467971997378990, 9058392446202428664, 9195664102913587710, 9056694525908188670, 6899338638383576312], (.trim true (.trim true (.close (.missing 2))))⟩,
  ⟨160514583, none, [5594408816364046846, 9058955396155866360, 3611200562784678008, 9056694525908056574, 9196227052867091704], (.trim true (.split [2, 3] [1, 4] (.split [1, 4] [2, 6] (.split [1, 5] [2, 6] (.split [2, 6] [4, 7] (.split [2, 3, 6] [4, 7] (.trim true (.close (.missing 2))) (.split [2, 3, 6] [5, 7] (.trim true (.close (.missing 2))) (.split [3, 5] [4, 6] (.close (.deficit [0, 3, 5])) (.close (.deficit [0, 4, 6]))))) (.split [2, 6] [5, 7] (.split [2, 3, 6] [5, 7] (.trim true (.close (.missing 2))) (.split [3, 5] [4, 6] (.close (.deficit [0, 3, 5])) (.close (.deficit [0, 4, 6])))) (.split [2, 6] [1, 7] (.split [3, 5] [4, 6] (.close (.deficit [0, 3, 5])) (.close (.deficit [0, 4, 6]))) (.trim true (.trim true (.close (.missing 1))))))) (.split [1, 5] [2, 3, 6] (.split [2, 3, 6] [4, 7] (.trim true (.close (.missing 2))) (.split [2, 3, 6] [5, 7] (.trim true (.close (.missing 2))) (.split [3, 5] [4, 6] (.close (.deficit [0, 3, 5])) (.close (.deficit [0, 4, 6]))))) (.trim true (.close (.missing 2))))) (.split [1, 4] [2, 3, 6] (.split [1, 5] [2, 3, 6] (.split [2, 3, 6] [4, 7] (.trim true (.close (.missing 2))) (.split [2, 3, 6] [5, 7] (.trim true (.close (.missing 2))) (.split [3, 5] [4, 6] (.close (.deficit [0, 3, 5])) (.close (.deficit [0, 4, 6]))))) (.trim true (.close (.missing 2)))) (.trim true (.close (.missing 2))))) (.split [2, 3] [1, 5] (.split [1, 5] [2, 6] (.split [2, 6] [4, 7] (.split [2, 3, 6] [4, 7] (.trim true (.close (.missing 2))) (.split [2, 3, 6] [5, 7] (.trim true (.close (.missing 2))) (.split [3, 5] [4, 6] (.close (.deficit [0, 3, 5])) (.close (.deficit [0, 4, 6]))))) (.split [2, 6] [5, 7] (.split [2, 3, 6] [5, 7] (.trim true (.close (.missing 2))) (.split [3, 5] [4, 6] (.close (.deficit [0, 3, 5])) (.close (.deficit [0, 4, 6])))) (.split [2, 6] [1, 7] (.split [3, 5] [4, 6] (.close (.deficit [0, 3, 5])) (.close (.deficit [0, 4, 6]))) (.trim true (.trim true (.close (.missing 1))))))) (.split [1, 5] [2, 3, 6] (.split [2, 3, 6] [4, 7] (.trim true (.close (.missing 2))) (.split [2, 3, 6] [5, 7] (.trim true (.close (.missing 2))) (.split [3, 5] [4, 6] (.close (.deficit [0, 3, 5])) (.close (.deficit [0, 4, 6]))))) (.trim true (.close (.missing 2))))) (.split [2, 3] [4, 7] (.split [2, 6] [4, 7] (.split [2, 3, 6] [4, 7] (.trim true (.close (.missing 2))) (.split [2, 3, 6] [5, 7] (.trim true (.close (.missing 2))) (.split [3, 5] [4, 6] (.close (.deficit [0, 3, 5])) (.close (.deficit [0, 4, 6]))))) (.split [2, 6] [5, 7] (.split [2, 3, 6] [5, 7] (.trim true (.close (.missing 2))) (.split [3, 5] [4, 6] (.close (.deficit [0, 3, 5])) (.close (.deficit [0, 4, 6])))) (.split [2, 6] [1, 7] (.split [3, 5] [4, 6] (.close (.deficit [0, 3, 5])) (.close (.deficit [0, 4, 6]))) (.trim true (.trim true (.close (.missing 1))))))) (.split [2, 3] [5, 7] (.split [2, 6] [5, 7] (.split [2, 3, 6] [5, 7] (.trim true (.close (.missing 2))) (.split [3, 5] [4, 6] (.close (.deficit [0, 3, 5])) (.close (.deficit [0, 4, 6])))) (.split [2, 6] [1, 7] (.split [3, 5] [4, 6] (.close (.deficit [0, 3, 5])) (.close (.deficit [0, 4, 6]))) (.trim true (.trim true (.close (.missing 1)))))) (.split [2, 3] [1, 7] (.split [2, 6] [1, 7] (.split [3, 5] [4, 6] (.close (.deficit [0, 3, 5])) (.close (.deficit [0, 4, 6]))) (.trim true (.trim true (.close (.missing 1))))) (.trim true (.trim true (.close (.missing 1))))))))))⟩,
  ⟨143741463, none, [6746763501248776686, 9061203881327484120, 4259736675560307198, 9204196485208210942, 6899320874130404600], (.trim true (.trim true (.close (.missing 3))))⟩,
  ⟨143868439, none, [7899543718611454382, 9202505418074201598, 4196756649521364088, 9204196485208078846, 9196227052833601022], (.trim true (.trim true (.close (.missing 0))))⟩,
  ⟨143739415, none, [5595811777091799486, 9060640948554964184, 9204741670878949886, 9061198391823527422, 9196244817120263416], (.trim true (.trim true (.close (.missing 2))))⟩,
  ⟨144001559, none, [9054719777179773374, 9060644247089855736, 9204741670912506366, 9061198400413466110, 9205322385119182072], (.trim true (.trim true (.close (.missing 2))))⟩,
  ⟨147866151, none, [4873264404907002318, 7184324902275177720, 8411562948626511984, 4044109079045501048, 2238014702823274974], (.trim true (.trim true (.split [0, 5] [3, 6] (.trim true (.trim true (.close (.missing 0)))) (.split [0, 5] [3, 7] (.trim true (.trim true (.close (.missing 0)))) (.trim true (.close (.missing 3)))))))⟩,
  ⟨148128295, none, [6026194160148130302, 8337253553709710584, 8627735730757171710, 8907996676706991352, 6894824850589350366], (.trim true (.trim true (.close (.missing 1))))⟩,
  ⟨164643367, none, [4874953267656382942, 7185457399258086648, 8412688848537548912, 8917092008959015422, 4548511137909177822], (.trim true (.trim true (.close (.missing 1))))⟩,
  ⟨181420583, none, [4875519504329320942, 7187704802096905464, 8628861630668208638, 4260281895888813304, 6894824867770268126], (.trim true (.trim true (.close (.missing 1))))⟩,
  ⟨181682727, none, [6028445961035557374, 8340631254508174584, 8628861630668208638, 8907996711335165176, 6894824867770268126], (.trim true (.trim true (.close (.missing 1))))⟩,
  ⟨214975015, none, [4878331229365717454, 7186576703162670590, 8628861630668274936, 4332357219559962744, 2242528490650991102], (.trim true (.trim true (.close (.missing 0))))⟩,
  ⟨147866407, none, [4873273201536895438, 7186576703162670590, 9204196485208145144, 8989149568309426296, 4548512220172122622], (.trim true (.trim true (.close (.missing 0))))⟩,
  ⟨147870247, none, [4875516210089396702, 7763037457613511928, 9204196485208078846, 8917074244638276856, 9200809696803027454], (.trim true (.trim true (.close (.missing 3))))⟩,
  ⟨148132391, none, [6028445961035557374, 8915966109048044792, 9204196485208078846, 8917074244705910008, 9200809696803027454], (.trim true (.trim true (.close (.missing 1))))⟩,
  ⟨181424679, none, [4875519508624288254, 7764165556547812600, 9205322385119115774, 8917092008959081720, 9200809713983945214], (.trim true (.trim true (.close (.missing 1))))⟩,
  ⟨181686823, none, [6028445961035557374, 8917092008959081720, 9205322385119115774, 8917092008959081720, 9200809713983945214], (.trim true (.trim true (.close (.missing 3))))⟩,
  ⟨147997223, none, [5449726258869537262, 8913709910112009464, 8988023703094196344, 8917092008959015422, 9196227052799524350], (.trim true (.trim true (.close (.missing 1))))⟩,
  ⟨147866167, none, [5161494785362069982, 7473681178346315000, 8556804036613437552, 4116166673083429112, 2238014720071825886], (.trim true (.trim true (.split [3, 6] [4, 7] (.trim true (.close (.missing 6))) (.trim true (.close (.missing 4))))))⟩,
  ⟨148128311, none, [6314424536308230654, 8626609829780847864, 8628861630668208638, 9196227052867091704, 6894824867770268126], (.trim true (.trim true (.close (.missing 1))))⟩,
  ⟨181420599, none, [5163754282832996862, 7475939576305614072, 8628861630668208638, 4548512272048913656, 6894824867770268126], (.trim true (.trim true (.close (.missing 1))))⟩,
  ⟨181682743, none, [6316676337195657726, 8628861630668274936, 8628861630668208638, 9196227087495265528, 6894824867770268126], (.trim true (.trim true (.close (.missing 4))))⟩,
  ⟨147870231, none, [6172553452536269278, 9061200599971421432, 9204759435165678078, 8917092008891448568, 9200800746327110142], (.trim true (.trim true (.close (.missing 3))))⟩,
  ⟨148132375, none, [6316676337195657726, 9205322385119182072, 9205322385119115774, 9205322385119182072, 9200818510613838334], (.trim true (.trim true (.close (.missing 1))))⟩,
  ⟨181424663, none, [6172558950096505342, 9061204998020029688, 9205322385119115774, 9205322385119182072, 9200818510613838334], (.trim true (.trim true (.close (.missing 2))))⟩,
  ⟨181686807, none, [6316676337195657726, 9205322385119182072, 9205322385119115774, 9205322385119182072, 9200818510613838334], (.trim true (.trim true (.close (.missing 3))))⟩,
  ⟨147870263, none, [6316668640612157918, 9205315788047310072, 9205322385119115774, 8917092008891448568, 9200818510613838334], (.trim true (.trim true (.close (.missing 3))))⟩,
  ⟨148132407, none, [6316676337195657726, 9205322385119182072, 9205322385119115774, 9205322385119182072, 9200818510613838334], (.trim true (.trim true (.close (.missing 3))))⟩,
  ⟨181424695, none, [6316676337195657726, 9205322385119182072, 9205322385119115774, 9205322385119182072, 9200818510613838334], (.trim true (.trim true (.close (.missing 3))))⟩,
  ⟨181686839, none, [6316676337195657726, 9205322385119182072, 9205322385119115774, 9205322385119182072, 9200818510613838334], (.trim true (.trim true (.close (.missing 3))))⟩,
  ⟨147997207, none, [7899825193655798254, 9202505435255119358, 8844471464967715960, 8907996676673368574, 9191714373108491774], (.trim true (.trim true (.close (.missing 0))))⟩,
  ⟨147872295, none, [6028438264452057566, 8917085411887209720, 9204196485208078846, 9205322385119182072, 9200818510613838334], (.trim true (.trim true (.close (.missing 3))))⟩,
  ⟨148134439, none, [6316676337195657726, 9205322385119182072, 9205322385119115774, 9205322385119182072, 9200818510613838334], (.trim true (.trim true (.close (.missing 3))))⟩,
  ⟨181426727, none, [6028441562986949118, 8917087610910473464, 9205322385119115774, 9205322385119182072, 9200818510613838334], (.trim true (.trim true (.close (.missing 3))))⟩,
  ⟨181688871, none, [6316676337195657726, 9205322385119182072, 9205322385119115774, 9205322385119182072, 9200818510613838334], (.trim true (.trim true (.close (.missing 3))))⟩,
  ⟨147872311, none, [6316668640612157918, 9205315788047310072, 9205322385119115774, 9205322385119182072, 9200818510613838334], (.trim true (.trim true (.close (.missing 3))))⟩,
  ⟨148134455, none, [6316676337195657726, 9205322385119182072, 9205322385119115774, 9205322385119182072, 9200818510613838334], (.trim true (.trim true (.close (.missing 3))))⟩,
  ⟨181426743, none, [6316676337195657726, 9205322385119182072, 9205322385119115774, 9205322385119182072, 9200818510613838334], (.trim true (.trim true (.close (.missing 3))))⟩,
  ⟨181688887, none, [6316676337195657726, 9205322385119182072, 9205322385119115774, 9205322385119182072, 9200818510613838334], (.trim true (.trim true (.close (.separated [0, 3, 4, 5, 6, 7]))))⟩,
  ⟨143671839, none, [5161213318907796894, 7473683360121093372, 3683821089578348784, 1948659543394283760, 1948659543512448252], (.trim true (.trim true (.close (.missing 0))))⟩,
  ⟨143680031, none, [5165717193413074334, 8626605414483754494, 8628843866415168764, 4255769190075003120, 1953163418017725692], (.trim true (.trim true (.close (.missing 0))))⟩,
  ⟨160449055, none, [5162057761018863070, 7473687775350619388, 3683821089578348784, 6894825967214394878, 4547386337509768444], (.trim true (.trim true (.close (.missing 0))))⟩,
  ⟨143672095, none, [5737677371893595582, 8052395915459427580, 3683821089578348784, 6893708863933251070, 4260273099258985724], (.trim true (.trim true (.close (.missing 0))))⟩,
  ⟨143802911, none, [7467197065609846174, 8626605414483754494, 4269377176331877628, 1953172214597087472, 4254643290214497532], (.trim true (.trim true (.close (.missing 0))))⟩,
  ⟨143671951, none, [5665628561668222250, 8052392616924404190, 9205322333259756784, 4188224297522426988, 1948657379117160954], (.trim true (.trim true (.close (.missing 0))))⟩,
  ⟨143671983, none, [5737686164296089002, 8052394815947667934, 9205322367887930608, 4188224301817394558, 1948657379117293050], (.trim true (.trim true (.close (.missing 0))))⟩,
  ⟨143672207, none, [5665628561668222250, 8052393716436031998, 9205322333259756784, 9205322380824280558, 4260273099258853886], (.trim true (.trim true (.close (.missing 0))))⟩,
  ⟨143672239, none, [5737686164296089002, 8052395915459295742, 9205322367887930608, 9205322385119247870, 4260281895888879102], (.trim true (.trim true (.close (.missing 0))))⟩,
  ⟨143672223, none, [5737686168591121854, 8052395915527060990, 9205322333259756784, 9205322385119247870, 4260281895888879102], (.trim true (.trim true (.close (.missing 0))))⟩,
  ⟨143737359, none, [8043664404247653770, 9130723818633681948, 4124980530459998650, 9050985964795689462, 6885728431694863584], (.trim true (.trim true (.close (.missing 2))))⟩,
  ⟨143868431, none, [8043664404247653770, 9202788009743482270, 4124980530460064190, 9195101152939211254, 9191714377420242406], (.trim true (.trim true (.close (.missing 1))))⟩,
  ⟨147866127, none, [5090844561917070606, 7401347606891854110, 3539424443740223664, 1733612656997726304, 2238015815271709158], (.trim true (.trim true (.close (.missing 1))))⟩,
  ⟨164643343, none, [5091126062664637774, 7401630181380192638, 3539424443740223664, 6822768373244099966, 4548512233125706222], (.trim true (.trim true (.close (.missing 1))))⟩,
  ⟨214974991, none, [5095348436422348046, 7403599407779413278, 3972069247222938110, 1805679051960514800, 2242519689776986598], (.trim true (.trim true (.close (.missing 1))))⟩,
  ⟨164643375, none, [5163183660997533150, 7473687775418252798, 8484746442575476976, 9205322385119247870, 4548512237420805630], (.trim true (.trim true (.close (.missing 0))))⟩,
  ⟨143672023, none, [5593570967630195118, 8052395915527060990, 9205322333259822324, 4260281887298940156, 1948668374770515454], (.trim true (.trim true (.close (.missing 0))))⟩,
  ⟨143672055, none, [5737686160001051070, 8052395915527060990, 9205322367887996148, 4260281895888879102, 1948668374770515454], (.trim true (.trim true (.close (.missing 0))))⟩,
  ⟨147866191, none, [5090853358546963726, 7403599407779413278, 9205040875497454006, 4116157872242981088, 2238024611901602278], (.trim true (.trim true (.close (.missing 1))))⟩,
  ⟨143770135, none, [8043663304735951278, 9058389147667602652, 4196756649521232250, 9204196485208210942, 6890243306131551484], (.trim true (.trim true (.close (.missing 2))))⟩,
  ⟨147898919, none, [8043942580754950638, 8913707711088745978, 8988023703094261884, 9124169458728039806, 6885729518269626846], (.trim true (.trim true (.close (.missing 0))))⟩,
  ⟨148029991, none, [8043942580754950638, 8913709910112009722, 8988023703094261884, 9205322385119247870, 9196227052799524350], (.trim true (.trim true (.close (.missing 0))))⟩,
  ⟨148029975, none, [8043944779780295150, 9202505435255119358, 8844471464967716218, 9196227052833601022, 9191714373108491774], (.trim true (.trim true (.close (.missing 0))))⟩,
  ⟨147898895, none, [5667311913439849742, 9130730415705422110, 3539424443740223664, 9128752115651181934, 6890243306148198902], (.trim true (.trim true (.close (.missing 1))))⟩,
  ⟨148029967, none, [8045353254179827086, 9202788009743482270, 4124980530460063932, 9205322385119247870, 9196227052850380278], (.trim true (.trim true (.close (.missing 1))))⟩
]

private def triangleCoarse (d : Nat) : List TriangleCoarseCertificate :=
  if d = 2 then coarse4 else if d = 3 then coarse5 else coarse6

private def triangleRefined (d : Nat) : List TriangleRefinedCertificate :=
  if d = 2 then refined4 else if d = 3 then refined5 else refined6

private def triangleWeight (mask : Nat) : Nat :=
  (edgePairs 8).countP (fun p => packedGraph mask p.1 p.2)

private def pureTriangleCentre (d mask : Nat) : Bool :=
  (List.finRange 8).all fun j =>
    decide (j.val ≤ d+3) || (List.finRange 8).all fun i =>
      decide (d+3 < i.val ∨ i = 4) || !packedGraph mask j i

private def refinedMode (d mask : Nat) : Option Nat :=
  if d = 2 then
    if packedGraph mask (6 : Fin 8) 7 then some 5 else some 7
  else if d = 3 then some 6 else none

private def coversCoarse (host weight : Nat) (C : TriangleCoarseCertificate) : Bool :=
  containsMask C.mask host && decide (C.budget = 28 ∨ weight ≤ C.budget)

private def fourCliqueWords : List Nat := [
  63, 455, 7175, 229383, 14680071, 729, 11289, 360473,
  23068697, 19649, 622785, 39846081, 1149953, 73403393, 140607489, 874,
  13354, 426026, 27263018, 21826, 688450, 44040514, 1217538, 77599746,
  144867330, 26184, 819784, 52429384, 1352712, 85992456, 153387016, 1623104,
  102777920, 170426432, 204506112, 948, 14388, 458804, 29360180, 22916,
  721284, 46137732, 1251332, 79697924, 146997252, 27280, 852624, 54526608,
  1386512, 88090640, 155516944, 1656960, 104876160, 172556416, 206637056, 29472,
  918304, 58721056, 1454112, 92287008, 159776800, 1724672, 109072640, 176816384,
  210898944, 1860096, 117465600, 185336320, 219422720, 236470272
]

private def fourCliqueWordTest (mask : Nat) : Bool :=
  fourCliqueWords.any (containsMask · mask)

private theorem fourCliqueWords_checked :
    fourCliqueWords.all (fun word => fourCliqueTest (packedGraph word (m := 8))) = true := by
  decide +kernel

private theorem fourCliqueWordTest_sound {G : Graph n} {mask : Nat} (f : Fin 8 → Fin n)
    (inj : Function.Injective f) (keep : ∀ i j, packedGraph mask i j = true → G.Adj (f i) (f j))
    (yes : fourCliqueWordTest mask = true) : G.ContainsClique 4 := by
  obtain ⟨word,mem,inc⟩ := List.any_eq_true.mp yes
  have sub (i j : Fin 8) (e : packedGraph word i j = true) : G.Adj (f i) (f j) := by
    obtain ⟨ne,hit⟩ := Bool.and_eq_true_iff.mp e
    exact keep i j (Bool.and_eq_true_iff.mpr ⟨ne,containsMask_bit inc _ hit⟩)
  exact fourCliqueTest_sound f inj _ sub (List.all_eq_true.mp fourCliqueWords_checked word mem)

private def certificateCoverage (K : TriangleKernel) : Bool :=
  let d := K.longest
  let host := triangleKernelMask K
  let w := triangleKernelWeight K
  fourCliqueWordTest host ||
    (triangleCoarse d).any (coversCoarse host w) ||
    triangleEarTest (by decide) (triangleKernelEdge K) d ||
    (pureTriangleCentre d host &&
      (triangleRefined d).any (fun C => decide (C.mask = host ∧ C.plain = refinedMode d host)))

private theorem kernelEdge_mono (rows : List Nat) (d : Nat) {l u : Nat}
    (le : containsMask l u = true) (i j : Fin 8)
    (yes : triangleKernelEdge ⟨rows,l,d⟩ i j = true) :
    triangleKernelEdge ⟨rows,u,d⟩ i j = true := by
  change Fin (3+5) at i j
  induction i using Fin.addCases <;> induction j using Fin.addCases <;>
    simp only [triangleKernelEdge,Fin.addCases_left,Fin.addCases_right] at yes ⊢
  all_goals try exact yes
  rename_i i j
  obtain ⟨ne,b⟩ := Bool.and_eq_true_iff.mp yes
  exact Bool.and_eq_true_iff.mpr ⟨ne,containsMask_bit le (pairBit i j) b⟩

private theorem kernelWeight_mono (rows : List Nat) (d : Nat) {l u : Nat}
    (le : containsMask l u = true) :
    triangleKernelWeight ⟨rows,l,d⟩ ≤ triangleKernelWeight ⟨rows,u,d⟩ := by
  unfold triangleKernelWeight
  induction edgePairs 8 with
  | nil => simp
  | cons p tail ih =>
    cases x : triangleKernelEdge ⟨rows,l,d⟩ p.1 p.2
    · simp only [List.countP_cons,x,Bool.false_eq_true,ite_false]
      omega
    · rw [List.countP_cons,List.countP_cons,x,kernelEdge_mono rows d le _ _ x]
      simp only [ite_true]
      omega

private theorem containsMask_iff_bits {a b : Nat} :
    containsMask a b = true ↔ ∀ i, a.testBit i = true → b.testBit i = true := by
  refine ⟨containsMask_bit,?_⟩
  intro h
  apply beq_iff_eq.mpr
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_and]
  cases x : a.testBit i
  · rfl
  · simp [h i x]

private theorem containsMask_trans {a b c : Nat} (ab : containsMask a b = true)
    (bc : containsMask b c = true) : containsMask a c = true :=
  containsMask_iff_bits.mpr fun i h => containsMask_bit bc i (containsMask_bit ab i h)

private theorem triangleMask_mono (rows : List Nat) (d : Nat) {l u : Nat}
    (le : containsMask l u = true) :
    containsMask (triangleKernelMask ⟨rows,l,d⟩) (triangleKernelMask ⟨rows,u,d⟩) = true := by
  apply containsMask_iff_bits.mpr
  intro k set
  have cap (v) : triangleKernelMask ⟨rows,v,d⟩ < 2^28 := fastTriangleMask_lt _
  have small : k < 28 := by
    by_cases h : k < 28
    · exact h
    · have zero : (triangleKernelMask ⟨rows,l,d⟩).testBit k = false :=
        Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (cap l)
          (Nat.pow_le_pow_right (by decide) (show 28 ≤ k by omega)))
      rw [zero] at set
      contradiction
  have slots : ∀ a : Fin 28, ∃ i j : Fin 8, i ≠ j ∧ pairBit i j = a.val := by decide
  obtain ⟨i,j,ne,rfl⟩ := slots ⟨k,small⟩
  have h : packedGraph (triangleKernelMask ⟨rows,l,d⟩) i j = true :=
    Bool.and_eq_true_iff.mpr ⟨decide_eq_true ne,set⟩
  rw [triangleKernelMask_correct] at h
  have e := kernelEdge_mono rows d le _ _ h
  rw [← triangleKernelMask_correct] at e
  exact (Bool.and_eq_true_iff.mp e).2

private theorem searchPath_mono {m : Nat} {small large : Fin m → Fin m → Bool}
    {low high : Fin m → Bool}
    (es : ∀ i j, small i j = true → large i j = true)
    (ts : ∀ i, low i = true → high i = true) (length : Nat) (x : Fin m) (used : List (Fin m))
    (yes : searchPath small low length x used = true) : searchPath large high length x used = true := by
  induction length generalizing x used with
  | zero =>
    obtain ⟨fresh,hit⟩ := Bool.and_eq_true_iff.mp yes
    exact Bool.and_eq_true_iff.mpr ⟨fresh,ts _ hit⟩
  | succ length ih =>
    obtain ⟨fresh,next⟩ := Bool.and_eq_true_iff.mp yes
    obtain ⟨y,mem,step⟩ := List.any_eq_true.mp next
    obtain ⟨xy,rest⟩ := Bool.and_eq_true_iff.mp step
    exact Bool.and_eq_true_iff.mpr ⟨fresh,List.any_eq_true.mpr ⟨y,mem,
      Bool.and_eq_true_iff.mpr ⟨es _ _ xy, ih _ _ rest⟩⟩⟩

private theorem triangleEarTest_mono {m : Nat} (wide : 3 ≤ m)
    {small large : Fin m → Fin m → Bool} (es : ∀ i j, small i j = true → large i j = true)
    (largest : Nat) (yes : triangleEarTest wide small largest = true) :
    triangleEarTest wide large largest = true := by
  obtain ⟨a,am,hit⟩ := List.any_eq_true.mp yes
  obtain ⟨b,bm,tail⟩ := List.any_eq_true.mp hit
  obtain ⟨ab,tail⟩ := Bool.and_eq_true_iff.mp tail
  obtain ⟨d,dm,tail⟩ := List.any_eq_true.mp tail
  obtain ⟨dl,tail⟩ := Bool.and_eq_true_iff.mp tail
  obtain ⟨x,xm,w⟩ := List.any_eq_true.mp tail
  obtain ⟨ax,px⟩ := Bool.and_eq_true_iff.mp w
  exact List.any_eq_true.mpr ⟨a,am,List.any_eq_true.mpr ⟨b,bm,
    Bool.and_eq_true_iff.mpr ⟨ab,List.any_eq_true.mpr ⟨d,dm,
      Bool.and_eq_true_iff.mpr ⟨dl,List.any_eq_true.mpr ⟨x,xm,
        Bool.and_eq_true_iff.mpr ⟨es _ _ ax,searchPath_mono es (fun y => es y _) _ _ _ px⟩⟩⟩⟩⟩⟩⟩

private def triangleCoverBox (d : Nat) (rows : List Nat) (cliques : List Nat)
    (coarse : List TriangleCoarseCertificate) (l u : Nat) : Bool :=
  let low : TriangleKernel := ⟨rows,l,d⟩
  let host := triangleKernelMask low
  let weight := fastTriangleWeight (triangleKernelMask ⟨rows,u,d⟩)
  cliques.any (fun m => containsMask m host) ||
    coarse.any (coversCoarse host weight) ||
    (decide (d < 4) && triangleEarTest (by decide) (triangleKernelEdge low) d)

private theorem triangleCoverBox_sound (d : Nat) (rows : List Nat)
    {cliques : List Nat} {coarse : List TriangleCoarseCertificate}
    (hc : ∀ m ∈ cliques, m ∈ fourCliqueWords) (hs : ∀ C ∈ coarse, C ∈ triangleCoarse d)
    {l v u : Nat}
    (below : containsMask l v = true) (above : containsMask v u = true)
    (checked : triangleCoverBox d rows cliques coarse l u = true) :
    certificateCoverage ⟨rows,v,d⟩ = true := by
  have inc := triangleMask_mono rows d below
  have wt := kernelWeight_mono rows d above
  unfold triangleCoverBox at checked
  rw [fastTriangleWeight_correct] at checked
  unfold certificateCoverage
  rcases Bool.or_eq_true_iff.mp checked with small | ear
  · apply Bool.or_eq_true_iff.mpr
    left
    apply Bool.or_eq_true_iff.mpr
    left
    rcases Bool.or_eq_true_iff.mp small with clique | coarse
    · apply Bool.or_eq_true_iff.mpr
      left
      obtain ⟨word,mem,he⟩ := List.any_eq_true.mp clique
      exact List.any_eq_true.mpr ⟨word,hc _ mem,containsMask_trans he inc⟩
    · apply Bool.or_eq_true_iff.mpr
      right
      obtain ⟨C,mem,hit⟩ := List.any_eq_true.mp coarse
      obtain ⟨cm,cb⟩ := Bool.and_eq_true_iff.mp hit
      refine List.any_eq_true.mpr ⟨C,hs _ mem,Bool.and_eq_true_iff.mpr ⟨containsMask_trans cm inc,?_⟩⟩
      exact decide_eq_true ((of_decide_eq_true cb).imp_right (Nat.le_trans wt))
  · exact Bool.or_eq_true_iff.mpr (.inl (Bool.or_eq_true_iff.mpr (.inr
      (triangleEarTest_mono _ (kernelEdge_mono rows d below) _ (Bool.and_eq_true_iff.mp ear).2))))

private theorem containsMask_antisymm {a b : Nat} (ab : containsMask a b = true)
    (ba : containsMask b a = true) : a = b :=
  (eq_of_beq ab).symm.trans ((Nat.and_comm a b).trans (eq_of_beq ba))

private theorem containsMask_addBit {l v i : Nat} (h : containsMask l v = true)
    (set : v.testBit i = true) : containsMask (l ||| 2^i) v = true := by
  apply containsMask_iff_bits.mpr
  intro j t
  rw [Nat.testBit_or,Nat.testBit_two_pow] at t
  rcases Bool.or_eq_true_iff.mp t with h1 | h2
  · exact containsMask_bit h j h1
  · exact (of_decide_eq_true h2).symm ▸ set

private theorem containsMask_removeBit {v u i : Nat} (h : containsMask v u = true)
    (clear : v.testBit i = false) : containsMask v (u ^^^ 2^i) = true := by
  apply containsMask_iff_bits.mpr
  intro j t
  have ne : i ≠ j := fun e => by rw [← e,clear] at t; contradiction
  rw [Nat.testBit_xor,Nat.testBit_two_pow,decide_eq_false ne,containsMask_bit h j t]
  rfl

/-- Check all interior edge choices between two masks with the same contact
rows. An exclusion that applies to the entire range closes it before splitting. -/
private def verifyTriangleBoxes (d : Nat) (rows : List Nat) (cliques : List Nat)
    (coarse : List TriangleCoarseCertificate) : List Nat → Nat → Nat → Bool
  | [], l, u => decide (l = u) && certificateCoverage ⟨rows,l,d⟩
  | i :: bits, l, u =>
    triangleCoverBox d rows cliques coarse l u ||
      (verifyTriangleBoxes d rows cliques coarse bits l (u ^^^ 2^i) &&
        verifyTriangleBoxes d rows cliques coarse bits (l ||| 2^i) u)

private theorem verifyTriangleBoxes_sound (d : Nat) (rows : List Nat)
    {cliques : List Nat} {coarse : List TriangleCoarseCertificate}
    (hc : ∀ m ∈ cliques, m ∈ fourCliqueWords) (hs : ∀ C ∈ coarse, C ∈ triangleCoarse d)
    (bits : List Nat) {l v u : Nat}
    (below : containsMask l v = true) (above : containsMask v u = true)
    (checked : verifyTriangleBoxes d rows cliques coarse bits l u = true) :
    certificateCoverage ⟨rows,v,d⟩ = true := by
  induction bits generalizing l u with
  | nil =>
    obtain ⟨eq,done⟩ := Bool.and_eq_true_iff.mp checked
    have eql : l = v := containsMask_antisymm below ((of_decide_eq_true eq).symm ▸ above)
    simpa only [eql] using done
  | cons b tail ih =>
    rcases Bool.or_eq_true_iff.mp checked with now | next
    · exact triangleCoverBox_sound d rows hc hs below above now
    · obtain ⟨left,right⟩ := Bool.and_eq_true_iff.mp next
      cases set : v.testBit b
      · exact ih below (containsMask_removeBit above set) left
      · exact ih (containsMask_addBit below set) above right

private def verifyTriangleRows (d : Nat) (rows : List Nat) (last : Nat) : Bool :=
  let upper := triangleKernelMask ⟨rows,1023,d⟩
  let cliques := fourCliqueWords.filter (fun m => containsMask m upper)
  let coarse := (triangleCoarse d).filter (fun C => containsMask C.mask upper)
  let first := triangleCentreMask d
  let bits := (List.range 10).filter (fun i => !(first.testBit i))
  verifyTriangleBoxes d rows cliques coarse bits first last

private theorem triangleInner_in_bounds : ∀ d : Fin 3,
    (triangleInnerWords (d.val+2)).all (fun v =>
      containsMask (triangleCentreMask (d.val+2)) v && containsMask v 1023) = true := by
  decide +kernel

private def verifyCensusBoxes (d h : Nat) : Bool :=
  let b := 2^(d+1)
  (sortedMasks b 2 h).all fun tail =>
    !triangleKernelAdmissible d (h :: tail) ||
    (triangleOuterRows (2^(4-d)) 3).all fun extra =>
      verifyTriangleRows d ((h :: tail).zipWith (fun x y => x + b*y) extra) 1023

private theorem verifyCensusBoxes_sound (d h : Nat) (lo : 2 ≤ d) (hi : d ≤ 4)
    (check : verifyCensusBoxes d h = true) : (triangleCensus d h).all certificateCoverage = true := by
  apply List.all_eq_true.mpr
  intro K membership
  obtain ⟨rs,rowMem,has⟩ := List.mem_flatMap.mp membership
  split at has
  next admitRows =>
    obtain ⟨es,em,items⟩ := List.mem_flatMap.mp has
    obtain ⟨v,hv,rfl⟩ := List.mem_map.mp items
    have h := List.all_eq_true.mp check rs rowMem
    rw [admitRows] at h
    have verified := List.all_eq_true.mp h es em
    let j : Fin 3 := ⟨d-2,by omega⟩
    have eq : j.val + 2 = d := by dsimp [j]; omega
    have ranges := triangleInner_in_bounds j
    rw [eq] at ranges
    obtain ⟨below,above⟩ := Bool.and_eq_true_iff.mp (List.all_eq_true.mp ranges v hv)
    exact verifyTriangleBoxes_sound d _ (fun _ w => (List.mem_filter.mp w).1)
      (fun _ w => (List.mem_filter.mp w).1) _ below above verified
  next => simp at has

private def coarseCertificateCheck (d : Nat) (C : TriangleCoarseCertificate) : Bool :=
  let edge : Fin 8 → Fin 8 → Bool := packedGraph C.mask
  routeCheck edge C.routes && localTriangleCheck C.budget (triangleRules edge d none C.routes) C.proof

private def refinedCertificateCheck (d : Nat) (C : TriangleRefinedCertificate) : Bool :=
  let edge : Fin 8 → Fin 8 → Bool := packedGraph C.mask
  routeCheck edge C.routes && triangleProofCheck (incompatibleTriangleProfiles edge d) (triangleWeight C.mask)
    (triangleRules edge d C.plain C.routes) C.proof


private structure TriangleCertificateAudit : Prop where
  coarse : ∀ d : Fin 3, (triangleCoarse (d.val+2)).all (coarseCertificateCheck (d.val+2)) = true
  refined : ∀ d : Fin 3, (triangleRefined (d.val+2)).all (refinedCertificateCheck (d.val+2)) = true
  census : ∀ d : Fin 3, ∀ h : Fin (2^(d.val+3)),
    (triangleCensus (d.val+2) h.val).all certificateCoverage = true

private theorem TriangleEmbedding.noLargerRelabel {G : Graph n} {c : Fin 3 → Fin n} {o : Fin 5 → Fin n}
    {d : Nat} (E : TriangleEmbedding G c o d)
    (absent : NoLargerTriangleEar G c d) : NoLargerTriangleEar G (E.label ∘ firstThree 8 (by decide)) d := by
  intro x y a b l low high diff xa yb P fresh
  have eq (i : Fin 3) : (E.label ∘ firstThree 8 (by decide)) i = c (E.rank i) :=
    E.labelsClique i
  rw [eq] at xa yb
  exact absent low high (fun e => diff (E.rankInj e)) xa yb P (by
    intro i j
    obtain ⟨q,e⟩ := E.rankSurj j
    simpa only [eq,e] using fresh i q)

private theorem AttachmentFrame.noLarger_of_missing {G : Graph n} {c : Fin 3 → Fin n}
    (A : AttachmentFrame c) {d : Nat} (absent : ∀ k, d < k → k ≤ 4 → ¬ A.HasEarPath G k) :
    NoLargerTriangleEar G c d := by
  intro x y i j k h hi ne xa yb P fresh
  exact absent k h hi ⟨x,y,i,j,ne,xa,yb,P,fun t => (A.mem_out_iff _).mpr (by
    intro h
    obtain ⟨b,_,e⟩ := List.mem_map.mp h
    exact fresh t b e.symm)⟩

private theorem TriangleEmbedding.core_edgeCount {G : Graph n} {c : Fin 3 → Fin n} {o : Fin 5 → Fin n}
    {d : Nat} (E : TriangleEmbedding G c o d) :
    G.edgeCountIn (labelList E.label) = triangleKernelWeight E.code := by
  classical
  unfold labelList triangleKernelWeight
  rw [← G.edgeCountIn_induced E.label (List.finRange 8),(G.induced E.label).edgeCountIn_finRange]
  apply List.countP_congr
  intro e _
  change (decide (G.Adj (E.label e.1) (E.label e.2)) = true) ↔ triangleKernelEdge E.code e.1 e.2 = true
  rw [decide_eq_true_eq]
  exact (E.iso e.1 e.2).symm

private theorem TriangleEmbedding.residual {G : Graph n} {c : Fin 3 → Fin n} {o : Fin 5 → Fin n}
    {d : Nat} (E : TriangleEmbedding G c o d)
    (audit : TriangleCertificateAudit) (dLo : 2 ≤ d) (dHi : d ≤ 4)
    (lo : 23 ≤ n) (hi : n ≤ 33) (avoid : ¬G.ContainsC9) (noFour : ¬G.ContainsClique 4)
    (absent : NoLargerTriangleEar G c d) (dense : densityBound n < G.edgeCount)
    (degree : ∀ x, 8 ≤ G.degreeIn (List.finRange n) x)
    (minimal : ∀ (m : Nat) (p : Fin m → Fin n), 16 ≤ m → m < n →
      Function.Injective p → (G.induced p).edgeCount ≤ densityBound m) :
    pureTriangleCentre d (triangleKernelMask E.code) = true ∧
      ∃ C ∈ triangleRefined d, C.mask = triangleKernelMask E.code ∧
        C.plain = refinedMode d (triangleKernelMask E.code) := by
  let rank : Fin 3 := ⟨d-2,by omega⟩
  have idx : rank.val+2 = d := by dsimp [rank]; omega
  have h3 : rank.val+3 = d+1 := by omega
  have bounds : E.head < 2^(rank.val+3) := by rw [h3]; exact E.headBound
  have all := audit.census rank ⟨E.head,bounds⟩
  have normalize : (triangleCensus d E.head).all certificateCoverage = true := by
    rw [idx] at all
    exact all
  have host := List.all_eq_true.mp normalize E.code E.present
  unfold certificateCoverage at host
  rw [E.mode] at host
  obtain ⟨F⟩ := exists_attachmentFrame E.label E.injective
  have noEar : NoLargerTriangleEar G (E.label ∘ firstThree 8 (by decide)) d :=
    E.noLargerRelabel absent
  rcases Bool.or_eq_true_iff.mp host with bad | yes
  · rcases Bool.or_eq_true_iff.mp bad with bad | ear
    · rcases Bool.or_eq_true_iff.mp bad with cl | found
      · have keep (i j : Fin 8) (e : packedGraph (triangleKernelMask E.code) i j = true) :
            G.Adj (E.label i) (E.label j) := (E.iso i j).mp ((triangleKernelMask_correct _ i j) ▸ e)
        exact (noFour (fourCliqueWordTest_sound _ E.injective keep cl)).elim
      · obtain ⟨C,mem,checked⟩ := List.any_eq_true.mp found
        obtain ⟨mask,test⟩ := Bool.and_eq_true_iff.mp checked
        have eBound : G.edgeCountIn (labelList E.label) ≤ C.budget := by
          rw [E.core_edgeCount]
          rcases of_decide_eq_true test with eq | bound
          · rw [eq]
            exact Nat.le_trans List.countP_le_length (by decide)
          · exact bound
        have embed (i j : Fin 8) (h : packedGraph C.mask i j = true) :
            G.Adj (E.label i) (E.label j) := by
          obtain ⟨ne,edge⟩ := Bool.and_eq_true_iff.mp h
          have sup : packedGraph (triangleKernelMask E.code) i j = true :=
            Bool.and_eq_true_iff.mpr ⟨ne,containsMask_bit mask (pairBit i j) edge⟩
          rw [triangleKernelMask_correct] at sup
          exact (E.iso i j).mp sup
        have all := audit.coarse rank
        rw [idx] at all
        obtain ⟨routes,valid⟩ := Bool.and_eq_true_iff.mp (List.all_eq_true.mp all _ mem)
        have sound := triangleRules_sound F _ embed avoid noFour d noEar none C.routes routes (fun _ _ => by rfl)
        exact (localTriangleCheck_sound F lo hi degree (F.eight_incident_lower lo dense minimal)
          C.budget eBound sound C.proof valid).elim
    · exact (triangleEarTest_sound _ _ E.injective _ (fun i j => (E.iso i j).mp) _ noEar ear).elim
  · obtain ⟨pure,has⟩ := Bool.and_eq_true_iff.mp yes
    obtain ⟨C,m,f⟩ := List.any_eq_true.mp has
    exact ⟨pure,C,m,(of_decide_eq_true f).1,(of_decide_eq_true f).2⟩

private theorem TriangleEmbedding.pure_base_contacts {G : Graph n} {c : Fin 3 → Fin n} {o : Fin 5 → Fin n}
    {d : Nat} (E : TriangleEmbedding G c o d)
    (pure : pureTriangleCentre d (triangleKernelMask E.code) = true)
    {j i : Fin 8} (hj : d+3 < j.val) (hi : i.val ≤ d+3) (notCentre : i ≠ 4) :
    ¬ G.Adj (E.label j) (E.label i) := by
  intro e
  have hit := List.all_eq_true.mp pure j (List.mem_finRange _)
  have left : ¬ j.val ≤ d+3 := by omega
  rw [decide_eq_false left,Bool.false_or] at hit
  have h := List.all_eq_true.mp hit i (List.mem_finRange _)
  have base : ¬ (d+3 < i.val ∨ i=4) := fun s => s.elim (by omega) notCentre
  rw [decide_eq_false base,Bool.false_or,triangleKernelMask_correct, (E.iso j i).mpr e] at h
  contradiction

private theorem TriangleEmbedding.refined_contradiction {G : Graph n} {c : Fin 3 → Fin n}
    {o : Fin 5 → Fin n} {d : Nat} (E : TriangleEmbedding G c o d)
    (audit : TriangleCertificateAudit) (dLo : 2 ≤ d) (dHi : d ≤ 4)
    (lo : 23 ≤ n) (hi : n ≤ 33) (avoid : ¬G.ContainsC9) (noFour : ¬G.ContainsClique 4)
    (absent : NoLargerTriangleEar G c d) (dense : densityBound n < G.edgeCount)
    (degree : ∀ x, 8 ≤ G.degreeIn (List.finRange n) x)
    (minimal : ∀ (m : Nat) (p : Fin m → Fin n), 16 ≤ m → m < n →
      Function.Injective p → (G.induced p).edgeCount ≤ densityBound m)
    (plainOK : ∀ x, (∀ i, x ≠ E.label i) →
      ((refinedMode d (triangleKernelMask E.code)).isNone ||
        trianglePlain ((refinedMode d (triangleKernelMask E.code)).getD 7)
          (externalProfile (G := G) E.label x)) = true) : False := by
  obtain ⟨_,C,mem,same,mode⟩ :=
    E.residual audit dLo dHi lo hi avoid noFour absent dense degree minimal
  obtain ⟨F⟩ := exists_attachmentFrame E.label E.injective
  let edge : Fin 8 → Fin 8 → Bool := packedGraph C.mask
  have h (i j : Fin 8) : edge i j = triangleKernelEdge E.code i j := by
    unfold edge
    rw [same,triangleKernelMask_correct]
  have keep (i j : Fin 8) (e : edge i j = true) : G.Adj (E.label i) (E.label j) :=
    (E.iso i j).mp ((h i j) ▸ e)
  have count : G.edgeCountIn (labelList E.label) = triangleWeight C.mask := by
    rw [E.core_edgeCount]
    unfold triangleKernelWeight triangleWeight
    apply List.countP_congr
    intro e _
    rw [← h]
  have noEar : NoLargerTriangleEar G (E.label ∘ firstThree 8 (by decide)) d :=
    E.noLargerRelabel absent
  let i : Fin 3 := ⟨d-2,by omega⟩
  have eq : i.val+2 = d := by dsimp [i]; omega
  have all := audit.refined i
  rw [eq] at all
  obtain ⟨routes,valid⟩ := Bool.and_eq_true_iff.mp (List.all_eq_true.mp all _ mem)
  have allowed := triangleRules_sound F edge keep avoid noFour d noEar C.plain C.routes routes
    (fun x hx => by rw [mode]; exact plainOK x (F.fresh x hx))
  have conflicts (x : Fin n) (hx : x ∈ F.out) (y : Fin n) (hy : y ∈ F.out) (ne : x ≠ y) :=
    incompatibleTriangleProfiles_sound F edge keep avoid noFour d noEar hx hy ne _ _
      (fun i m => (externalProfile_mem E.label x i).mp m)
      (fun i m => (externalProfile_mem E.label y i).mp m)
  exact triangleProofCheck_sound F lo hi degree (F.eight_incident_lower lo dense minimal)
    (triangleWeight C.mask) (Nat.le_of_eq count) _ conflicts C.proof allowed valid

private structure TriangleAugment {G : Graph n} {c : Fin 3 → Fin n} (A : AttachmentFrame c)
    {x y : Fin n} (P : G.SimplePath d x y) where
  extra : Fin (4-d) → Fin n
  injective : Function.Injective extra
  exterior : ∀ i, extra i ∈ A.out
  fresh : ∀ i j, extra i ≠ P.vertex j
  middle : ∀ i, G.Adj (P.vertex 1) (extra i)

private def TriangleAugment.outer {G : Graph n} {c : Fin 3 → Fin n} {A : AttachmentFrame c}
    {x y : Fin n} {P : G.SimplePath d x y} (M : TriangleAugment A P) (hi : d ≤ 4) :
    Fin 5 → Fin n :=
  fun i => Fin.addCases (m := d+1) (n := 4-d) (motive := fun _ => Fin n) P.vertex M.extra
    (i.cast (by omega))

private theorem TriangleAugment.onPath {G : Graph n} {c : Fin 3 → Fin n} {A : AttachmentFrame c}
    {x y : Fin n} {P : G.SimplePath d x y} (M : TriangleAugment A P) (hi : d ≤ 4)
    (i : Fin (d+1)) : M.outer hi ⟨i.val,by have := i.isLt; omega⟩ = P.vertex i := by
  unfold outer
  rw [show (Fin.cast _ (⟨i.val,by have := i.isLt; omega⟩ : Fin 5)) = i.castAdd (4-d)
    from Fin.ext rfl]
  exact Fin.addCases_left ..

private theorem TriangleAugment.onExtra {G : Graph n} {c : Fin 3 → Fin n} {A : AttachmentFrame c}
    {x y : Fin n} {P : G.SimplePath d x y} (M : TriangleAugment A P) (hi : d ≤ 4)
    (i : Fin (4-d)) :
    M.outer hi ⟨d+1+i.val,by have := i.isLt; omega⟩ = M.extra i := by
  unfold outer
  rw [show (Fin.cast _ (⟨d+1+i.val,by have := i.isLt; omega⟩ : Fin 5)) = i.natAdd (d+1)
    from Fin.ext rfl]
  exact Fin.addCases_right ..

private theorem TriangleAugment.ear_embedding {G : Graph n} {c : Fin 3 → Fin n}
    {A : AttachmentFrame c} {x y : Fin n} {P : G.SimplePath d x y} (M : TriangleAugment A P)
    (lo : 2 ≤ d) (hi : d ≤ 4) (out : ∀ i, P.vertex i ∈ A.out)
    (clique : ∀ i j, i ≠ j → G.Adj (c i) (c j)) (noFour : ¬ G.ContainsClique 4)
    {a b : Fin 3} (ab : a ≠ b) (xa : G.Adj x (c a)) (yb : G.Adj y (c b)) :
    Nonempty (TriangleEmbedding G c (M.outer hi) d) := by
  have inj : Function.Injective (M.outer hi) := by
    intro i j e
    have injectAux : Function.Injective (Fin.addCases (motive := fun _ => Fin n) P.vertex M.extra) := by
      intro a b same
      induction a using Fin.addCases <;> induction b using Fin.addCases <;>
        simp only [Fin.addCases_left,Fin.addCases_right] at same
      · exact congrArg _ (P.injective same)
      · exact ((M.fresh _ _) same.symm).elim
      · exact ((M.fresh _ _) same).elim
      · exact congrArg _ (M.injective same)
    exact Fin.ext (congrArg (fun j : Fin ((d+1)+(4-d)) => j.val) (injectAux e))
  have mem (i : Fin 5) : M.outer hi i ∈ A.out := by
    let ii : Fin ((d+1)+(4-d)) := i.cast (by omega)
    change (Fin.addCases P.vertex M.extra ii) ∈ A.out
    induction ii using Fin.addCases
    · simpa only [Fin.addCases_left] using out _
    · simpa only [Fin.addCases_right] using M.exterior _
  have on (i : Fin (d+1)) : M.outer hi (i.castLE (by omega)) = P.vertex i := M.onPath hi i
  have start : M.outer hi 0 = x := (M.onPath hi (⟨0,by omega⟩ : Fin (d+1))).trans P.first
  have finish : M.outer hi ⟨d,by omega⟩ = y := (M.onPath hi (Fin.last d)).trans P.last
  refine exists_triangle_embedding A clique noFour _ inj mem d lo hi ?_ ?_ ab
    (start.symm ▸ xa) (finish.symm ▸ yb)
  · intro i il
    let j : Fin d := ⟨i.val,il⟩
    have eg := P.consecutive j
    rw [← on j.castSucc,← on j.succ] at eg
    exact eg
  · intro i il
    let j : Fin (4-d) := ⟨i.val-(d+1),by have h := i.isLt; change i.val < 5 at h; omega⟩
    have mid : M.outer hi 1 = P.vertex 1 := by
      have e : (1 : Fin (d+1)).val = 1 := by change 1 % (d+1) = 1; exact Nat.mod_eq_of_lt (by omega)
      have eq : (1 : Fin 5) = ⟨(1 : Fin (d+1)).val,by rw [e]; decide⟩ := Fin.ext e.symm
      rw [eq]
      exact M.onPath hi _
    have target : i = ⟨d+1+j.val,by have := j.isLt; omega⟩ := Fin.ext (by
      change i.val = d+1+(i.val-(d+1))
      omega)
    rw [mid,target,M.onExtra hi j]
    exact M.middle j

private def TriangleBasePure {G : Graph n} {c : Fin 3 → Fin n} {x y : Fin n}
    (P : G.SimplePath d x y) (w : Fin n) : Prop :=
  (∀ i : Fin 3, ¬G.Adj w (c i)) ∧
  (∀ i : Fin (d+1), i.val ≠ 1 → ¬G.Adj w (P.vertex i))

private theorem TriangleAugment.extra_pure {G : Graph n} {c : Fin 3 → Fin n}
    {A : AttachmentFrame c} {x y : Fin n} {P : G.SimplePath d x y} (M : TriangleAugment A P)
    (hi : d ≤ 4) (E : TriangleEmbedding G c (M.outer hi) d)
    (pure : pureTriangleCentre d (triangleKernelMask E.code) = true) (w : Fin (4-d)) :
    TriangleBasePure (c := c) P (M.extra w) := by
  let ext : Fin 5 := ⟨d+1+w.val,by have := w.isLt; omega⟩
  let pos : Fin 8 := ext.natAdd 3
  have he : E.label pos = M.extra w := (E.labelsExterior ext).trans (M.onExtra hi w)
  have far : d+3 < pos.val := by dsimp [pos,ext]; omega
  refine ⟨?_,?_⟩
  · intro i e
    obtain ⟨j,eq⟩ := E.rankSurj i
    have lab : E.label (j.castAdd 5) = c i := (E.labelsClique j).trans (congrArg c eq)
    exact E.pure_base_contacts pure far
      (i := j.castAdd 5) (by change j.val ≤ d+3; have := j.isLt; omega)
      (by intro h; have e := congrArg (fun j : Fin 8 => j.val) h; change j.val=4 at e; have := j.isLt; omega)
      (he.symm ▸ lab.symm ▸ e)
  · intro i ne e
    let j : Fin 5 := ⟨i.val,by have := i.isLt; omega⟩
    have lab : E.label (j.natAdd 3) = P.vertex i :=
      (E.labelsExterior j).trans (M.onPath hi i)
    exact E.pure_base_contacts pure far (i := j.natAdd 3) (by change 3+i.val ≤ d+3; have := i.isLt; omega)
      (by intro h; have v := congrArg Fin.val h; change 3+i.val=4 at v; omega)
      (he.symm ▸ lab.symm ▸ e)

private theorem TriangleEmbedding.plain_from_base {G : Graph n} {c : Fin 3 → Fin n}
    {A : AttachmentFrame c} {x y : Fin n} {P : G.SimplePath d x y} {M : TriangleAugment A P}
    (l : 2 ≤ d) (h : d ≤ 4) (E : TriangleEmbedding G c (M.outer h) d)
    {w : Fin n} (pure : G.Adj w (P.vertex 1) → TriangleBasePure (c := c) P w)
    (mode : Nat) (_large : d+3 ≤ mode)
    (noExtras : ∀ i : Fin (4-d), d+4+i.val ≤ mode → ¬ G.Adj w (M.extra i)) :
    trianglePlain mode (externalProfile (G := G) E.label w) = true := by
  classical
  let S := externalProfile (G := G) E.label w
  cases mid : S.contains 4
  · change (!S.contains 4 || _) = true
    rw [mid,Bool.not_false,Bool.true_or]
  · have core : E.label 4 = P.vertex 1 := by
      calc
        E.label 4 = M.outer h 1 := E.labelsExterior 1
        _ = P.vertex 1 := by
          have e : (1 : Fin (d+1)).val = 1 := by change 1 % (d+1) = 1; exact Nat.mod_eq_of_lt (by omega)
          have same : (1 : Fin 5) = ⟨(1 : Fin (d+1)).val,by rw [e]; decide⟩ := Fin.ext e.symm
          rw [same]
          exact M.onPath h (1 : Fin (d+1))
    have contact : G.Adj w (P.vertex 1) := core ▸ (externalProfile_mem E.label w 4).mp (by simpa using mid)
    obtain ⟨out,old⟩ := pure contact
    change (!S.contains 4 || S.all (fun i => i == 4 || decide (mode < i.val))) = true
    rw [mid,Bool.not_true,Bool.false_or]
    apply List.all_eq_true.mpr
    intro i hi
    have edge := (externalProfile_mem E.label w i).mp hi
    change Fin (3+5) at i
    induction i using Fin.addCases with
    | left j =>
      rw [E.labelsClique] at edge
      exact (out _ edge).elim
    | right j =>
      by_cases pos : j.val ≤ d
      · let k : Fin (d+1) := ⟨j.val,by omega⟩
        have lab := (E.labelsExterior j).trans (M.onPath h k)
        by_cases one : j.val = 1
        · have eq : j.natAdd 3 = (4 : Fin 8) := Fin.ext (by change 3+j.val=4; omega)
          simp [eq]
        · exact (old k one (lab ▸ edge)).elim
      · let k : Fin (4-d) := ⟨j.val-(d+1),by have := j.isLt; omega⟩
        have eq : j = ⟨d+1+k.val,by have := k.isLt; omega⟩ := Fin.ext (by
          change j.val = d+1+(j.val-(d+1))
          omega)
        have lab : E.label (j.natAdd 3) = M.extra k := by rw [E.labelsExterior,eq,M.onExtra h k]
        by_cases small : (j.natAdd 3).val ≤ mode
        · exact (noExtras k (by change 3+j.val ≤ mode at small; dsimp [k]; omega) (lab ▸ edge)).elim
        · exact Bool.or_eq_true_iff.mpr (Or.inr (decide_eq_true (by omega)))


private theorem TriangleEmbedding.outsideBase {G : Graph n} {c : Fin 3 → Fin n}
    {A : AttachmentFrame c} {x y : Fin n} {P : G.SimplePath d x y} {M : TriangleAugment A P}
    (h : d ≤ 4) (E : TriangleEmbedding G c (M.outer h) d)
    {w : Fin n} (out : ∀ i, w ≠ E.label i) :
    w ∈ A.out ∧ w ∉ P.vertexList := by
  refine ⟨(A.mem_out_iff _).mpr ?_,?_⟩
  · intro wC
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp wC
    obtain ⟨j,eq⟩ := E.rankSurj i
    exact out (j.castAdd 5) ((E.labelsClique j).trans (congrArg c eq)).symm
  · intro wP
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp wP
    let j : Fin 5 := ⟨i.val,by have := i.isLt; omega⟩
    exact out (j.natAdd 3) ((E.labelsExterior j).trans (M.onPath h i)).symm

private theorem AttachmentFrame.no_triangle_medium_ear {G : Graph n} {c : Fin 3 → Fin n}
    (A : AttachmentFrame c) (audit : TriangleCertificateAudit) (lo : 23 ≤ n) (hi : n ≤ 33)
    (avoid : ¬ G.ContainsC9) (noFour : ¬ G.ContainsClique 4)
    (dense : densityBound n < G.edgeCount) (degree : ∀ v, 8 ≤ G.degreeIn (List.finRange n) v)
    (minimal : ∀ m (p : Fin m → Fin n), 16 ≤ m → m < n → Function.Injective p →
      (G.induced p).edgeCount ≤ densityBound m)
    (clique : ∀ i j, i ≠ j → G.Adj (c i) (c j))
    (d : Nat) (dLo : 2 ≤ d) (dHi : d ≤ 4)
    (absent : ∀ k, d < k → k ≤ 4 → ¬ A.HasEarPath G k) : ¬ A.HasEarPath G d := by
  classical
  rintro ⟨x,y,a,b,ab,xa,yb,P,inside⟩
  have noEar : NoLargerTriangleEar G c d := A.noLarger_of_missing absent
  have build (M : TriangleAugment A P) : Nonempty (TriangleEmbedding G c (M.outer dHi) d) :=
    M.ear_embedding dLo dHi inside clique noFour ab xa yb
  have getPure (M : TriangleAugment A P) (i : Fin (4-d)) :
      TriangleBasePure (c := c) P (M.extra i) := by
    obtain ⟨E⟩ := build M
    exact M.extra_pure dHi E
      (E.residual audit dLo dHi lo hi avoid noFour noEar dense degree minimal).1 i
  have core (M : TriangleAugment A P) (E : TriangleEmbedding G c (M.outer dHi) d)
      (plain : ∀ w, (∀ i, w ≠ E.label i) →
        ((refinedMode d (triangleKernelMask E.code)).isNone ||
          trianglePlain ((refinedMode d (triangleKernelMask E.code)).getD 7)
            (externalProfile (G := G) E.label w)) = true) : False :=
    E.refined_contradiction audit dLo dHi lo hi avoid noFour noEar dense degree minimal plain
  have findNew (less : d ≤ 3) (f : List (Fin n)) (fLen : f.length ≤ 1) :
      ∃ w ∈ A.out, G.Adj (P.vertex 1) w ∧ w ∉ P.vertexList ∧ w ∉ f := by
    obtain ⟨w,hw,e,fresh⟩ := G.neighbour_outside_given_list A.nodup (P.vertexList ++ f)
      (x := P.vertex 1) (by
        have deg := A.triangle_exterior_degree clique noFour degree _ (inside 1)
        have len : P.vertexList.length = d+1 := by simp [Graph.SimplePath.vertexList]
        rw [List.length_append,len]
        omega)
    exact ⟨w,hw,e,fun h => fresh (List.mem_append_left _ h),fun h => fresh (List.mem_append_right _ h)⟩
  have diffP {w : Fin n} (fresh : w ∉ P.vertexList) (i : Fin (d+1)) : w ≠ P.vertex i := fun e =>
    fresh (List.mem_map.mpr ⟨i,List.mem_finRange _,e.symm⟩)
  rcases (show d = 4 ∨ d = 3 ∨ d = 2 by omega) with rfl | rfl | rfl
  · let M : TriangleAugment A P := ⟨Fin.elim0,fun i => i.elim0,fun i => i.elim0,
      fun i => i.elim0,fun i => i.elim0⟩
    obtain ⟨E⟩ := build M
    exact core M E (fun _ _ => by rfl)
  · let single (w : Fin n) (hw : w ∈ A.out) (middle : G.Adj (P.vertex 1) w) (fresh : w ∉ P.vertexList) :
        TriangleAugment A P :=
      ⟨fun _ => w, fun i j _ => Fin.ext (by have a := i.isLt; have b := j.isLt; omega),
        fun _ => hw,fun _ => diffP fresh,fun _ => middle⟩
    obtain ⟨w,hw,e,fresh,_⟩ := findNew (by decide) [] (Nat.zero_le _)
    let M := single w hw e fresh
    obtain ⟨E⟩ := build M
    apply core M E
    intro z out
    have loc := E.outsideBase dHi out
    have purity (mid : G.Adj z (P.vertex 1)) : TriangleBasePure (c := c) P z :=
      getPure (single z loc.1 (G.symmetric mid) loc.2) 0
    change (false || trianglePlain 6 (externalProfile (G := G) E.label z)) = true
    rw [Bool.false_or]
    exact E.plain_from_base dLo dHi purity 6 (by decide) (fun _ h => (by omega : False).elim)
  · let two (w z : Fin n) (hw : w ∈ A.out) (hz : z ∈ A.out)
        (mw : G.Adj (P.vertex 1) w) (mz : G.Adj (P.vertex 1) z)
        (wNew : w ∉ P.vertexList) (zNew : z ∉ P.vertexList) (different : w ≠ z) :
        TriangleAugment A P :=
      { extra := Fin.lastCases z (fun _ => w)
        injective := injective_lastCases z (fun _ _ _ => Subsingleton.elim _ _) (fun _ => different)
        exterior := fun i => by
          induction i using Fin.lastCases with
          | cast i => simpa only [Fin.lastCases_castSucc] using hw
          | last => simpa only [Fin.lastCases_last] using hz
        fresh := fun i j => by
          induction i using Fin.lastCases with
          | cast i => simpa only [Fin.lastCases_castSucc] using diffP wNew j
          | last => simpa only [Fin.lastCases_last] using diffP zNew j
        middle := fun i => by
          induction i using Fin.lastCases with
          | cast i => simpa only [Fin.lastCases_castSucc] using mw
          | last => simpa only [Fin.lastCases_last] using mz }
    have purity (w : Fin n) (hw : w ∈ A.out) (mw : G.Adj (P.vertex 1) w)
        (fresh : w ∉ P.vertexList) : TriangleBasePure (c := c) P w := by
      obtain ⟨z,hz,mz,zNew,ne⟩ := findNew (by decide) [w] (Nat.le_refl 1)
      exact getPure (two w z hw hz mw mz fresh zNew (fun e => ne (List.mem_singleton.mpr e.symm))) 0
    have extras (M : TriangleAugment A P) (E : TriangleEmbedding G c (M.outer dHi) 2) :
        (packedGraph (triangleKernelMask E.code) (6 : Fin 8) 7 = true) ↔ G.Adj (M.extra 0) (M.extra 1) := by
      have eq6 : E.label 6 = M.extra 0 := (E.labelsExterior 3).trans (M.onExtra dHi 0)
      have eq7 : E.label 7 = M.extra 1 := (E.labelsExterior 4).trans (M.onExtra dHi 1)
      rw [triangleKernelMask_correct,(E.iso 6 7),eq6,eq7]
    have stable (M : TriangleAugment A P) : ¬ G.Adj (M.extra 0) (M.extra 1) := by
      intro edge
      obtain ⟨E⟩ := build M
      have yes := (extras M E).mpr edge
      apply core M E
      intro z out
      have loc := E.outsideBase dHi out
      have mode : refinedMode 2 (triangleKernelMask E.code) = some 5 := by simp [refinedMode,yes]
      rw [mode]
      change (false || trianglePlain 5 (externalProfile (G := G) E.label z)) = true
      rw [Bool.false_or]
      exact E.plain_from_base dLo dHi (fun contact => purity z loc.1 (G.symmetric contact) loc.2)
        5 (by decide) (fun i h => (by omega : False).elim)
    obtain ⟨w,hw,mw,wNew,_⟩ := findNew (by decide) [] (Nat.zero_le _)
    obtain ⟨z,hz,mz,zNew,ne⟩ := findNew (by decide) [w] (Nat.le_refl 1)
    let M := two w z hw hz mw mz wNew zNew (fun e => ne (List.mem_singleton.mpr e.symm))
    obtain ⟨E⟩ := build M
    have no : packedGraph (triangleKernelMask E.code) (6 : Fin 8) 7 = false := by
      cases e : packedGraph (triangleKernelMask E.code) (6 : Fin 8) 7
      · rfl
      · exact (stable M ((extras M E).mp e)).elim
    apply core M E
    intro u out
    have loc := E.outsideBase dHi out
    have mode : refinedMode 2 (triangleKernelMask E.code) = some 7 := by simp [refinedMode,no]
    rw [mode]
    change (false || trianglePlain 7 (externalProfile (G := G) E.label u)) = true
    rw [Bool.false_or]
    by_cases middle : G.Adj u (P.vertex 1)
    · apply E.plain_from_base dLo dHi (fun _ => purity u loc.1 (G.symmetric middle) loc.2) 7 (by decide)
      intro i _ bad
      have eq : E.label ((⟨3+i.val,by have := i.isLt; omega⟩ : Fin 5).natAdd 3) = M.extra i :=
        (E.labelsExterior _).trans (M.onExtra dHi i)
      let N := two u (M.extra i) loc.1 (M.exterior i) (G.symmetric middle) (M.middle i)
        loc.2 (fun mem => by obtain ⟨j,_,he⟩ := List.mem_map.mp mem; exact M.fresh i j he.symm)
        (fun e => out _ (e.trans eq.symm))
      exact stable N bad
    · have core : E.label 4 = P.vertex 1 := (E.labelsExterior 1).trans (M.onPath dHi 1)
      have missing : (externalProfile (G := G) E.label u).contains 4 = false := by
        cases e : (externalProfile (G := G) E.label u).contains 4
        · rfl
        · exact (middle (core ▸ (externalProfile_mem E.label u 4).mp (by simpa using e))).elim
      unfold trianglePlain
      rw [missing,Bool.not_false,Bool.true_or]

private theorem isRamseyNumber33_of_triangle_certificate (audit : TriangleCertificateAudit) :
    IsRamseyNumber 33 := by
  apply isRamseyNumber33_of_large_clique_three_cases
  intro n G lo hi restricted dense _ connected _ degree triangle noFour minimal
  obtain ⟨f,inj,clique⟩ := triangle
  obtain ⟨A⟩ := exists_attachmentFrame f inj
  have cut := A.triangle_cut lo dense minimal
  have forbid (d : Nat) (l : 2 ≤ d) (h : d ≤ 6) : ¬ A.HasEarPath G d := by
    by_cases longer : 5 ≤ d
    · exact A.no_triangle_long_ear clique restricted.noCycle longer h
    · have close := A.no_triangle_medium_ear audit lo hi restricted.noCycle noFour dense degree minimal clique
      have e4 : ¬ A.HasEarPath G 4 := close 4 (by decide) (by decide) (fun k hk kh => (by omega : False).elim)
      have e3 : ¬ A.HasEarPath G 3 := close 3 (by decide) (by decide)
        (fun k hk kh => (show k = 4 by omega).symm ▸ e4)
      have e2 : ¬ A.HasEarPath G 2 := close 2 (by decide) (by decide) (by
        intro k hk kh
        rcases (show k = 3 ∨ k = 4 by omega) with rfl | rfl <;> assumption)
      rcases (show d=2 ∨ d=3 ∨ d=4 by omega) with rfl | rfl | rfl <;> assumption
  have short := A.no_triangle_with_only_three_ear hi clique noFour degree cut forbid
  exact A.no_triangle_without_short_ear lo hi connected clique noFour degree cut (by
    intro d l h
    by_cases e : d=1
    · exact e.symm ▸ short
    · exact forbid d (by omega) h)

set_option Elab.async true

private theorem list_all_of_slices {α : Type} (xs : List α) (p : α → Bool)
    (batch : Nat) (batchPos : 0 < batch) {count : Nat}
    (ceiling : xs.length ≤ batch*count)
    (checked : ∀ i : Fin count, ((xs.drop (batch*i.val)).take batch).all p = true) :
    xs.all p = true := by
  apply List.all_eq_true.mpr
  intro C mem
  obtain ⟨i,hi,e⟩ := List.getElem_of_mem mem
  let j := i/batch
  let k := i%batch
  have loc : batch*j+k=i := Nat.div_add_mod i batch
  have jk : j < count := (Nat.div_lt_iff_lt_mul batchPos).mpr
    (Nat.lt_of_lt_of_le hi (by rw [Nat.mul_comm]; exact ceiling))
  have hk : k < batch := Nat.mod_lt _ batchPos
  apply List.all_eq_true.mp (checked ⟨j,jk⟩)
  apply List.mem_of_getElem? (i := k)
  rw [List.getElem?_take,List.getElem?_drop,ite_eq_left hk,loc,List.getElem?_eq_getElem hi,e]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 40000000 in
private theorem coarseChecked2_0 :
    (((triangleCoarse 2).drop 0).take 12).all (coarseCertificateCheck 2) = true := by
  decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 40000000 in
private theorem coarseChecked2_1 :
    (((triangleCoarse 2).drop 12).take 12).all (coarseCertificateCheck 2) = true := by
  decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 40000000 in
private theorem coarseChecked2_2 :
    (((triangleCoarse 2).drop 24).take 12).all (coarseCertificateCheck 2) = true := by
  decide +kernel

set_option maxRecDepth 8192 in
private theorem coarseChecked2 : (triangleCoarse 2).all (coarseCertificateCheck 2) = true := by
  apply list_all_of_slices _ _ 12 (by decide) (count := 3) (by decide)
  simp only [Fin.forall_fin_succ,Fin.forall_fin_zero]
  exact ⟨coarseChecked2_0, coarseChecked2_1, coarseChecked2_2,trivial⟩

set_option maxRecDepth 24000 in
set_option maxHeartbeats 40000000 in
private theorem coarseChecked3_0 :
    (((triangleCoarse 3).drop 0).take 12).all (coarseCertificateCheck 3) = true := by
  decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 40000000 in
private theorem coarseChecked3_1 :
    (((triangleCoarse 3).drop 12).take 12).all (coarseCertificateCheck 3) = true := by
  decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 40000000 in
private theorem coarseChecked3_2 :
    (((triangleCoarse 3).drop 24).take 12).all (coarseCertificateCheck 3) = true := by
  decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 40000000 in
private theorem coarseChecked3_3 :
    (((triangleCoarse 3).drop 36).take 12).all (coarseCertificateCheck 3) = true := by
  decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 40000000 in
private theorem coarseChecked3_4 :
    (((triangleCoarse 3).drop 48).take 12).all (coarseCertificateCheck 3) = true := by
  decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 40000000 in
private theorem coarseChecked3_5 :
    (((triangleCoarse 3).drop 60).take 12).all (coarseCertificateCheck 3) = true := by
  decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 40000000 in
private theorem coarseChecked3_6 :
    (((triangleCoarse 3).drop 72).take 12).all (coarseCertificateCheck 3) = true := by
  decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 40000000 in
private theorem coarseChecked3_7 :
    (((triangleCoarse 3).drop 84).take 12).all (coarseCertificateCheck 3) = true := by
  decide +kernel

set_option maxRecDepth 8192 in
private theorem coarseChecked3 : (triangleCoarse 3).all (coarseCertificateCheck 3) = true := by
  apply list_all_of_slices _ _ 12 (by decide) (count := 8) (by decide)
  simp only [Fin.forall_fin_succ,Fin.forall_fin_zero]
  exact ⟨coarseChecked3_0, coarseChecked3_1, coarseChecked3_2, coarseChecked3_3, coarseChecked3_4, coarseChecked3_5, coarseChecked3_6, coarseChecked3_7,trivial⟩

set_option maxRecDepth 24000 in
set_option maxHeartbeats 40000000 in
private theorem coarseChecked4_0 :
    (((triangleCoarse 4).drop 0).take 12).all (coarseCertificateCheck 4) = true := by
  decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 40000000 in
private theorem coarseChecked4_1 :
    (((triangleCoarse 4).drop 12).take 12).all (coarseCertificateCheck 4) = true := by
  decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 40000000 in
private theorem coarseChecked4_2 :
    (((triangleCoarse 4).drop 24).take 12).all (coarseCertificateCheck 4) = true := by
  decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 40000000 in
private theorem coarseChecked4_3 :
    (((triangleCoarse 4).drop 36).take 12).all (coarseCertificateCheck 4) = true := by
  decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 40000000 in
private theorem coarseChecked4_4 :
    (((triangleCoarse 4).drop 48).take 12).all (coarseCertificateCheck 4) = true := by
  decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 40000000 in
private theorem coarseChecked4_5 :
    (((triangleCoarse 4).drop 60).take 12).all (coarseCertificateCheck 4) = true := by
  decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 40000000 in
private theorem coarseChecked4_6 :
    (((triangleCoarse 4).drop 72).take 12).all (coarseCertificateCheck 4) = true := by
  decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 40000000 in
private theorem coarseChecked4_7 :
    (((triangleCoarse 4).drop 84).take 12).all (coarseCertificateCheck 4) = true := by
  decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 40000000 in
private theorem coarseChecked4_8 :
    (((triangleCoarse 4).drop 96).take 12).all (coarseCertificateCheck 4) = true := by
  decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 40000000 in
private theorem coarseChecked4_9 :
    (((triangleCoarse 4).drop 108).take 12).all (coarseCertificateCheck 4) = true := by
  decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 40000000 in
private theorem coarseChecked4_10 :
    (((triangleCoarse 4).drop 120).take 12).all (coarseCertificateCheck 4) = true := by
  decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 40000000 in
private theorem coarseChecked4_11 :
    (((triangleCoarse 4).drop 132).take 12).all (coarseCertificateCheck 4) = true := by
  decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 40000000 in
private theorem coarseChecked4_12 :
    (((triangleCoarse 4).drop 144).take 12).all (coarseCertificateCheck 4) = true := by
  decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 40000000 in
private theorem coarseChecked4_13 :
    (((triangleCoarse 4).drop 156).take 12).all (coarseCertificateCheck 4) = true := by
  decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 40000000 in
private theorem coarseChecked4_14 :
    (((triangleCoarse 4).drop 168).take 12).all (coarseCertificateCheck 4) = true := by
  decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 40000000 in
private theorem coarseChecked4_15 :
    (((triangleCoarse 4).drop 180).take 12).all (coarseCertificateCheck 4) = true := by
  decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 40000000 in
private theorem coarseChecked4_16 :
    (((triangleCoarse 4).drop 192).take 12).all (coarseCertificateCheck 4) = true := by
  decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 40000000 in
private theorem coarseChecked4_17 :
    (((triangleCoarse 4).drop 204).take 12).all (coarseCertificateCheck 4) = true := by
  decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 40000000 in
private theorem coarseChecked4_18 :
    (((triangleCoarse 4).drop 216).take 12).all (coarseCertificateCheck 4) = true := by
  decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 40000000 in
private theorem coarseChecked4_19 :
    (((triangleCoarse 4).drop 228).take 12).all (coarseCertificateCheck 4) = true := by
  decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 40000000 in
private theorem coarseChecked4_20 :
    (((triangleCoarse 4).drop 240).take 12).all (coarseCertificateCheck 4) = true := by
  decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 40000000 in
private theorem coarseChecked4_21 :
    (((triangleCoarse 4).drop 252).take 12).all (coarseCertificateCheck 4) = true := by
  decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 40000000 in
private theorem coarseChecked4_22 :
    (((triangleCoarse 4).drop 264).take 12).all (coarseCertificateCheck 4) = true := by
  decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 40000000 in
private theorem coarseChecked4_23 :
    (((triangleCoarse 4).drop 276).take 12).all (coarseCertificateCheck 4) = true := by
  decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 40000000 in
private theorem coarseChecked4_24 :
    (((triangleCoarse 4).drop 288).take 12).all (coarseCertificateCheck 4) = true := by
  decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 40000000 in
private theorem coarseChecked4_25 :
    (((triangleCoarse 4).drop 300).take 12).all (coarseCertificateCheck 4) = true := by
  decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 40000000 in
private theorem coarseChecked4_26 :
    (((triangleCoarse 4).drop 312).take 12).all (coarseCertificateCheck 4) = true := by
  decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 40000000 in
private theorem coarseChecked4_27 :
    (((triangleCoarse 4).drop 324).take 12).all (coarseCertificateCheck 4) = true := by
  decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 40000000 in
private theorem coarseChecked4_28 :
    (((triangleCoarse 4).drop 336).take 12).all (coarseCertificateCheck 4) = true := by
  decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 40000000 in
private theorem coarseChecked4_29 :
    (((triangleCoarse 4).drop 348).take 12).all (coarseCertificateCheck 4) = true := by
  decide +kernel

set_option maxRecDepth 8192 in
private theorem coarseChecked4 : (triangleCoarse 4).all (coarseCertificateCheck 4) = true := by
  apply list_all_of_slices _ _ 12 (by decide) (count := 30) (by decide)
  simp only [Fin.forall_fin_succ,Fin.forall_fin_zero]
  exact ⟨coarseChecked4_0, coarseChecked4_1, coarseChecked4_2, coarseChecked4_3, coarseChecked4_4, coarseChecked4_5, coarseChecked4_6, coarseChecked4_7, coarseChecked4_8, coarseChecked4_9, coarseChecked4_10, coarseChecked4_11, coarseChecked4_12, coarseChecked4_13, coarseChecked4_14, coarseChecked4_15, coarseChecked4_16, coarseChecked4_17, coarseChecked4_18, coarseChecked4_19, coarseChecked4_20, coarseChecked4_21, coarseChecked4_22, coarseChecked4_23, coarseChecked4_24, coarseChecked4_25, coarseChecked4_26, coarseChecked4_27, coarseChecked4_28, coarseChecked4_29,trivial⟩

set_option maxRecDepth 24000 in
set_option maxHeartbeats 40000000 in
private theorem refinedChecked2_0 :
    (((triangleRefined 2).drop 0).take 2).all (refinedCertificateCheck 2) = true := by
  decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 40000000 in
private theorem refinedChecked2_1 :
    (((triangleRefined 2).drop 2).take 2).all (refinedCertificateCheck 2) = true := by
  decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 40000000 in
private theorem refinedChecked2_2 :
    (((triangleRefined 2).drop 4).take 2).all (refinedCertificateCheck 2) = true := by
  decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 40000000 in
private theorem refinedChecked2_3 :
    (((triangleRefined 2).drop 6).take 2).all (refinedCertificateCheck 2) = true := by
  decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 40000000 in
private theorem refinedChecked2_4 :
    (((triangleRefined 2).drop 8).take 2).all (refinedCertificateCheck 2) = true := by
  decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 40000000 in
private theorem refinedChecked2_5 :
    (((triangleRefined 2).drop 10).take 2).all (refinedCertificateCheck 2) = true := by
  decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 40000000 in
private theorem refinedChecked2_6 :
    (((triangleRefined 2).drop 12).take 2).all (refinedCertificateCheck 2) = true := by
  decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 40000000 in
private theorem refinedChecked2_7 :
    (((triangleRefined 2).drop 14).take 2).all (refinedCertificateCheck 2) = true := by
  decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 40000000 in
private theorem refinedChecked2_8 :
    (((triangleRefined 2).drop 16).take 2).all (refinedCertificateCheck 2) = true := by
  decide +kernel

set_option maxRecDepth 8192 in
private theorem refinedChecked2 : (triangleRefined 2).all (refinedCertificateCheck 2) = true := by
  apply list_all_of_slices _ _ 2 (by decide) (count := 9) (by decide)
  simp only [Fin.forall_fin_succ,Fin.forall_fin_zero]
  exact ⟨refinedChecked2_0, refinedChecked2_1, refinedChecked2_2, refinedChecked2_3, refinedChecked2_4, refinedChecked2_5, refinedChecked2_6, refinedChecked2_7, refinedChecked2_8,trivial⟩

set_option maxRecDepth 24000 in
set_option maxHeartbeats 40000000 in
private theorem refinedChecked3_0 :
    (((triangleRefined 3).drop 0).take 2).all (refinedCertificateCheck 3) = true := by
  decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 40000000 in
private theorem refinedChecked3_1 :
    (((triangleRefined 3).drop 2).take 2).all (refinedCertificateCheck 3) = true := by
  decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 40000000 in
private theorem refinedChecked3_2 :
    (((triangleRefined 3).drop 4).take 2).all (refinedCertificateCheck 3) = true := by
  decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 40000000 in
private theorem refinedChecked3_3 :
    (((triangleRefined 3).drop 6).take 2).all (refinedCertificateCheck 3) = true := by
  decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 40000000 in
private theorem refinedChecked3_4 :
    (((triangleRefined 3).drop 8).take 2).all (refinedCertificateCheck 3) = true := by
  decide +kernel

set_option maxRecDepth 8192 in
private theorem refinedChecked3 : (triangleRefined 3).all (refinedCertificateCheck 3) = true := by
  apply list_all_of_slices _ _ 2 (by decide) (count := 5) (by decide)
  simp only [Fin.forall_fin_succ,Fin.forall_fin_zero]
  exact ⟨refinedChecked3_0, refinedChecked3_1, refinedChecked3_2, refinedChecked3_3, refinedChecked3_4,trivial⟩

set_option maxRecDepth 24000 in
set_option maxHeartbeats 40000000 in
private theorem refinedChecked4_0 :
    (((triangleRefined 4).drop 0).take 2).all (refinedCertificateCheck 4) = true := by
  decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 40000000 in
private theorem refinedChecked4_1 :
    (((triangleRefined 4).drop 2).take 2).all (refinedCertificateCheck 4) = true := by
  decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 40000000 in
private theorem refinedChecked4_2 :
    (((triangleRefined 4).drop 4).take 2).all (refinedCertificateCheck 4) = true := by
  decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 40000000 in
private theorem refinedChecked4_3 :
    (((triangleRefined 4).drop 6).take 2).all (refinedCertificateCheck 4) = true := by
  decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 40000000 in
private theorem refinedChecked4_4 :
    (((triangleRefined 4).drop 8).take 2).all (refinedCertificateCheck 4) = true := by
  decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 40000000 in
private theorem refinedChecked4_5 :
    (((triangleRefined 4).drop 10).take 2).all (refinedCertificateCheck 4) = true := by
  decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 40000000 in
private theorem refinedChecked4_6 :
    (((triangleRefined 4).drop 12).take 2).all (refinedCertificateCheck 4) = true := by
  decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 40000000 in
private theorem refinedChecked4_7 :
    (((triangleRefined 4).drop 14).take 2).all (refinedCertificateCheck 4) = true := by
  decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 40000000 in
private theorem refinedChecked4_8 :
    (((triangleRefined 4).drop 16).take 2).all (refinedCertificateCheck 4) = true := by
  decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 40000000 in
private theorem refinedChecked4_9 :
    (((triangleRefined 4).drop 18).take 2).all (refinedCertificateCheck 4) = true := by
  decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 40000000 in
private theorem refinedChecked4_10 :
    (((triangleRefined 4).drop 20).take 2).all (refinedCertificateCheck 4) = true := by
  decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 40000000 in
private theorem refinedChecked4_11 :
    (((triangleRefined 4).drop 22).take 2).all (refinedCertificateCheck 4) = true := by
  decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 40000000 in
private theorem refinedChecked4_12 :
    (((triangleRefined 4).drop 24).take 2).all (refinedCertificateCheck 4) = true := by
  decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 40000000 in
private theorem refinedChecked4_13 :
    (((triangleRefined 4).drop 26).take 2).all (refinedCertificateCheck 4) = true := by
  decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 40000000 in
private theorem refinedChecked4_14 :
    (((triangleRefined 4).drop 28).take 2).all (refinedCertificateCheck 4) = true := by
  decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 40000000 in
private theorem refinedChecked4_15 :
    (((triangleRefined 4).drop 30).take 2).all (refinedCertificateCheck 4) = true := by
  decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 40000000 in
private theorem refinedChecked4_16 :
    (((triangleRefined 4).drop 32).take 2).all (refinedCertificateCheck 4) = true := by
  decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 40000000 in
private theorem refinedChecked4_17 :
    (((triangleRefined 4).drop 34).take 2).all (refinedCertificateCheck 4) = true := by
  decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 40000000 in
private theorem refinedChecked4_18 :
    (((triangleRefined 4).drop 36).take 2).all (refinedCertificateCheck 4) = true := by
  decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 40000000 in
private theorem refinedChecked4_19 :
    (((triangleRefined 4).drop 38).take 2).all (refinedCertificateCheck 4) = true := by
  decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 40000000 in
private theorem refinedChecked4_20 :
    (((triangleRefined 4).drop 40).take 2).all (refinedCertificateCheck 4) = true := by
  decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 40000000 in
private theorem refinedChecked4_21 :
    (((triangleRefined 4).drop 42).take 2).all (refinedCertificateCheck 4) = true := by
  decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 40000000 in
private theorem refinedChecked4_22 :
    (((triangleRefined 4).drop 44).take 2).all (refinedCertificateCheck 4) = true := by
  decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 40000000 in
private theorem refinedChecked4_23 :
    (((triangleRefined 4).drop 46).take 2).all (refinedCertificateCheck 4) = true := by
  decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 40000000 in
private theorem refinedChecked4_24 :
    (((triangleRefined 4).drop 48).take 2).all (refinedCertificateCheck 4) = true := by
  decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 40000000 in
private theorem refinedChecked4_25 :
    (((triangleRefined 4).drop 50).take 2).all (refinedCertificateCheck 4) = true := by
  decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 40000000 in
private theorem refinedChecked4_26 :
    (((triangleRefined 4).drop 52).take 2).all (refinedCertificateCheck 4) = true := by
  decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 40000000 in
private theorem refinedChecked4_27 :
    (((triangleRefined 4).drop 54).take 2).all (refinedCertificateCheck 4) = true := by
  decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 40000000 in
private theorem refinedChecked4_28 :
    (((triangleRefined 4).drop 56).take 2).all (refinedCertificateCheck 4) = true := by
  decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 40000000 in
private theorem refinedChecked4_29 :
    (((triangleRefined 4).drop 58).take 2).all (refinedCertificateCheck 4) = true := by
  decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 40000000 in
private theorem refinedChecked4_30 :
    (((triangleRefined 4).drop 60).take 2).all (refinedCertificateCheck 4) = true := by
  decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 40000000 in
private theorem refinedChecked4_31 :
    (((triangleRefined 4).drop 62).take 2).all (refinedCertificateCheck 4) = true := by
  decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 40000000 in
private theorem refinedChecked4_32 :
    (((triangleRefined 4).drop 64).take 2).all (refinedCertificateCheck 4) = true := by
  decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 40000000 in
private theorem refinedChecked4_33 :
    (((triangleRefined 4).drop 66).take 2).all (refinedCertificateCheck 4) = true := by
  decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 40000000 in
private theorem refinedChecked4_34 :
    (((triangleRefined 4).drop 68).take 2).all (refinedCertificateCheck 4) = true := by
  decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 40000000 in
private theorem refinedChecked4_35 :
    (((triangleRefined 4).drop 70).take 2).all (refinedCertificateCheck 4) = true := by
  decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 40000000 in
private theorem refinedChecked4_36 :
    (((triangleRefined 4).drop 72).take 2).all (refinedCertificateCheck 4) = true := by
  decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 40000000 in
private theorem refinedChecked4_37 :
    (((triangleRefined 4).drop 74).take 2).all (refinedCertificateCheck 4) = true := by
  decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 40000000 in
private theorem refinedChecked4_38 :
    (((triangleRefined 4).drop 76).take 2).all (refinedCertificateCheck 4) = true := by
  decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 40000000 in
private theorem refinedChecked4_39 :
    (((triangleRefined 4).drop 78).take 2).all (refinedCertificateCheck 4) = true := by
  decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 40000000 in
private theorem refinedChecked4_40 :
    (((triangleRefined 4).drop 80).take 2).all (refinedCertificateCheck 4) = true := by
  decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 40000000 in
private theorem refinedChecked4_41 :
    (((triangleRefined 4).drop 82).take 2).all (refinedCertificateCheck 4) = true := by
  decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 40000000 in
private theorem refinedChecked4_42 :
    (((triangleRefined 4).drop 84).take 2).all (refinedCertificateCheck 4) = true := by
  decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 40000000 in
private theorem refinedChecked4_43 :
    (((triangleRefined 4).drop 86).take 2).all (refinedCertificateCheck 4) = true := by
  decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 40000000 in
private theorem refinedChecked4_44 :
    (((triangleRefined 4).drop 88).take 2).all (refinedCertificateCheck 4) = true := by
  decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 40000000 in
private theorem refinedChecked4_45 :
    (((triangleRefined 4).drop 90).take 2).all (refinedCertificateCheck 4) = true := by
  decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 40000000 in
private theorem refinedChecked4_46 :
    (((triangleRefined 4).drop 92).take 2).all (refinedCertificateCheck 4) = true := by
  decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 40000000 in
private theorem refinedChecked4_47 :
    (((triangleRefined 4).drop 94).take 2).all (refinedCertificateCheck 4) = true := by
  decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 40000000 in
private theorem refinedChecked4_48 :
    (((triangleRefined 4).drop 96).take 2).all (refinedCertificateCheck 4) = true := by
  decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 40000000 in
private theorem refinedChecked4_49 :
    (((triangleRefined 4).drop 98).take 2).all (refinedCertificateCheck 4) = true := by
  decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 40000000 in
private theorem refinedChecked4_50 :
    (((triangleRefined 4).drop 100).take 2).all (refinedCertificateCheck 4) = true := by
  decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 40000000 in
private theorem refinedChecked4_51 :
    (((triangleRefined 4).drop 102).take 2).all (refinedCertificateCheck 4) = true := by
  decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 40000000 in
private theorem refinedChecked4_52 :
    (((triangleRefined 4).drop 104).take 2).all (refinedCertificateCheck 4) = true := by
  decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 40000000 in
private theorem refinedChecked4_53 :
    (((triangleRefined 4).drop 106).take 2).all (refinedCertificateCheck 4) = true := by
  decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 40000000 in
private theorem refinedChecked4_54 :
    (((triangleRefined 4).drop 108).take 2).all (refinedCertificateCheck 4) = true := by
  decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 40000000 in
private theorem refinedChecked4_55 :
    (((triangleRefined 4).drop 110).take 2).all (refinedCertificateCheck 4) = true := by
  decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 40000000 in
private theorem refinedChecked4_56 :
    (((triangleRefined 4).drop 112).take 2).all (refinedCertificateCheck 4) = true := by
  decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 40000000 in
private theorem refinedChecked4_57 :
    (((triangleRefined 4).drop 114).take 2).all (refinedCertificateCheck 4) = true := by
  decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 40000000 in
private theorem refinedChecked4_58 :
    (((triangleRefined 4).drop 116).take 2).all (refinedCertificateCheck 4) = true := by
  decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 40000000 in
private theorem refinedChecked4_59 :
    (((triangleRefined 4).drop 118).take 2).all (refinedCertificateCheck 4) = true := by
  decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 40000000 in
private theorem refinedChecked4_60 :
    (((triangleRefined 4).drop 120).take 2).all (refinedCertificateCheck 4) = true := by
  decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 40000000 in
private theorem refinedChecked4_61 :
    (((triangleRefined 4).drop 122).take 2).all (refinedCertificateCheck 4) = true := by
  decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 40000000 in
private theorem refinedChecked4_62 :
    (((triangleRefined 4).drop 124).take 2).all (refinedCertificateCheck 4) = true := by
  decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 40000000 in
private theorem refinedChecked4_63 :
    (((triangleRefined 4).drop 126).take 2).all (refinedCertificateCheck 4) = true := by
  decide +kernel

set_option maxRecDepth 8192 in
private theorem refinedChecked4 : (triangleRefined 4).all (refinedCertificateCheck 4) = true := by
  apply list_all_of_slices _ _ 2 (by decide) (count := 64) (by decide)
  simp only [Fin.forall_fin_succ,Fin.forall_fin_zero]
  exact ⟨refinedChecked4_0, refinedChecked4_1, refinedChecked4_2, refinedChecked4_3, refinedChecked4_4, refinedChecked4_5, refinedChecked4_6, refinedChecked4_7, refinedChecked4_8, refinedChecked4_9, refinedChecked4_10, refinedChecked4_11, refinedChecked4_12, refinedChecked4_13, refinedChecked4_14, refinedChecked4_15, refinedChecked4_16, refinedChecked4_17, refinedChecked4_18, refinedChecked4_19, refinedChecked4_20, refinedChecked4_21, refinedChecked4_22, refinedChecked4_23, refinedChecked4_24, refinedChecked4_25, refinedChecked4_26, refinedChecked4_27, refinedChecked4_28, refinedChecked4_29, refinedChecked4_30, refinedChecked4_31, refinedChecked4_32, refinedChecked4_33, refinedChecked4_34, refinedChecked4_35, refinedChecked4_36, refinedChecked4_37, refinedChecked4_38, refinedChecked4_39, refinedChecked4_40, refinedChecked4_41, refinedChecked4_42, refinedChecked4_43, refinedChecked4_44, refinedChecked4_45, refinedChecked4_46, refinedChecked4_47, refinedChecked4_48, refinedChecked4_49, refinedChecked4_50, refinedChecked4_51, refinedChecked4_52, refinedChecked4_53, refinedChecked4_54, refinedChecked4_55, refinedChecked4_56, refinedChecked4_57, refinedChecked4_58, refinedChecked4_59, refinedChecked4_60, refinedChecked4_61, refinedChecked4_62, refinedChecked4_63,trivial⟩

set_option maxRecDepth 24000 in
set_option maxHeartbeats 90000000 in
private theorem censusChecked2_0 : (triangleCensus 2 0).all certificateCoverage = true := by
  exact verifyCensusBoxes_sound 2 0 (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 24000 in
set_option maxHeartbeats 90000000 in
private theorem censusChecked2_1 : (triangleCensus 2 1).all certificateCoverage = true := by
  exact verifyCensusBoxes_sound 2 1 (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 24000 in
set_option maxHeartbeats 90000000 in
private theorem censusChecked2_2 : (triangleCensus 2 2).all certificateCoverage = true := by
  exact verifyCensusBoxes_sound 2 2 (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 24000 in
set_option maxHeartbeats 90000000 in
private theorem censusChecked2_3 : (triangleCensus 2 3).all certificateCoverage = true := by
  exact verifyCensusBoxes_sound 2 3 (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 24000 in
set_option maxHeartbeats 90000000 in
private theorem censusChecked2_4 : (triangleCensus 2 4).all certificateCoverage = true := by
  exact verifyCensusBoxes_sound 2 4 (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 24000 in
set_option maxHeartbeats 90000000 in
private theorem censusChecked2_5 : (triangleCensus 2 5).all certificateCoverage = true := by
  exact verifyCensusBoxes_sound 2 5 (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 24000 in
set_option maxHeartbeats 90000000 in
private theorem censusChecked2_6 : (triangleCensus 2 6).all certificateCoverage = true := by
  exact verifyCensusBoxes_sound 2 6 (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 24000 in
set_option maxHeartbeats 90000000 in
private theorem censusChecked2_7 : (triangleCensus 2 7).all certificateCoverage = true := by
  exact verifyCensusBoxes_sound 2 7 (by decide) (by decide) (by decide +kernel)

private theorem censusChecked2 : ∀ h : Fin 8,
    (triangleCensus 2 h.val).all certificateCoverage = true := by
  simp only [Fin.forall_fin_succ,Fin.forall_fin_zero]
  exact ⟨censusChecked2_0, censusChecked2_1, censusChecked2_2, censusChecked2_3, censusChecked2_4, censusChecked2_5, censusChecked2_6, censusChecked2_7,trivial⟩

set_option maxRecDepth 24000 in
set_option maxHeartbeats 90000000 in
private theorem censusChecked3_0 : (triangleCensus 3 0).all certificateCoverage = true := by
  exact verifyCensusBoxes_sound 3 0 (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 24000 in
set_option maxHeartbeats 90000000 in
private theorem censusChecked3_1 : (triangleCensus 3 1).all certificateCoverage = true := by
  exact verifyCensusBoxes_sound 3 1 (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 24000 in
set_option maxHeartbeats 90000000 in
private theorem censusChecked3_2 : (triangleCensus 3 2).all certificateCoverage = true := by
  exact verifyCensusBoxes_sound 3 2 (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 24000 in
set_option maxHeartbeats 90000000 in
private theorem censusChecked3_3 : (triangleCensus 3 3).all certificateCoverage = true := by
  exact verifyCensusBoxes_sound 3 3 (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 24000 in
set_option maxHeartbeats 90000000 in
private theorem censusChecked3_4 : (triangleCensus 3 4).all certificateCoverage = true := by
  exact verifyCensusBoxes_sound 3 4 (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 24000 in
set_option maxHeartbeats 90000000 in
private theorem censusChecked3_5 : (triangleCensus 3 5).all certificateCoverage = true := by
  exact verifyCensusBoxes_sound 3 5 (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 24000 in
set_option maxHeartbeats 90000000 in
private theorem censusChecked3_6 : (triangleCensus 3 6).all certificateCoverage = true := by
  exact verifyCensusBoxes_sound 3 6 (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 24000 in
set_option maxHeartbeats 90000000 in
private theorem censusChecked3_7 : (triangleCensus 3 7).all certificateCoverage = true := by
  exact verifyCensusBoxes_sound 3 7 (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 24000 in
set_option maxHeartbeats 90000000 in
private theorem censusChecked3_8 : (triangleCensus 3 8).all certificateCoverage = true := by
  exact verifyCensusBoxes_sound 3 8 (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 24000 in
set_option maxHeartbeats 90000000 in
private theorem censusChecked3_9 : (triangleCensus 3 9).all certificateCoverage = true := by
  exact verifyCensusBoxes_sound 3 9 (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 24000 in
set_option maxHeartbeats 90000000 in
private theorem censusChecked3_10 : (triangleCensus 3 10).all certificateCoverage = true := by
  exact verifyCensusBoxes_sound 3 10 (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 24000 in
set_option maxHeartbeats 90000000 in
private theorem censusChecked3_11 : (triangleCensus 3 11).all certificateCoverage = true := by
  exact verifyCensusBoxes_sound 3 11 (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 24000 in
set_option maxHeartbeats 90000000 in
private theorem censusChecked3_12 : (triangleCensus 3 12).all certificateCoverage = true := by
  exact verifyCensusBoxes_sound 3 12 (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 24000 in
set_option maxHeartbeats 90000000 in
private theorem censusChecked3_13 : (triangleCensus 3 13).all certificateCoverage = true := by
  exact verifyCensusBoxes_sound 3 13 (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 24000 in
set_option maxHeartbeats 90000000 in
private theorem censusChecked3_14 : (triangleCensus 3 14).all certificateCoverage = true := by
  exact verifyCensusBoxes_sound 3 14 (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 24000 in
set_option maxHeartbeats 90000000 in
private theorem censusChecked3_15 : (triangleCensus 3 15).all certificateCoverage = true := by
  exact verifyCensusBoxes_sound 3 15 (by decide) (by decide) (by decide +kernel)

private theorem censusChecked3 : ∀ h : Fin 16,
    (triangleCensus 3 h.val).all certificateCoverage = true := by
  simp only [Fin.forall_fin_succ,Fin.forall_fin_zero]
  exact ⟨censusChecked3_0, censusChecked3_1, censusChecked3_2, censusChecked3_3, censusChecked3_4, censusChecked3_5, censusChecked3_6, censusChecked3_7, censusChecked3_8, censusChecked3_9, censusChecked3_10, censusChecked3_11, censusChecked3_12, censusChecked3_13, censusChecked3_14, censusChecked3_15,trivial⟩

set_option maxRecDepth 24000 in
set_option maxHeartbeats 90000000 in
private theorem censusChecked4_0 : (triangleCensus 4 0).all certificateCoverage = true := by
  exact verifyCensusBoxes_sound 4 0 (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 24000 in
set_option maxHeartbeats 90000000 in
private theorem censusChecked4_1 : (triangleCensus 4 1).all certificateCoverage = true := by
  exact verifyCensusBoxes_sound 4 1 (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 24000 in
set_option maxHeartbeats 90000000 in
private theorem censusChecked4_2 : (triangleCensus 4 2).all certificateCoverage = true := by
  exact verifyCensusBoxes_sound 4 2 (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 24000 in
set_option maxHeartbeats 90000000 in
private theorem censusChecked4_3 : (triangleCensus 4 3).all certificateCoverage = true := by
  exact verifyCensusBoxes_sound 4 3 (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 24000 in
set_option maxHeartbeats 90000000 in
private theorem censusChecked4_4 : (triangleCensus 4 4).all certificateCoverage = true := by
  exact verifyCensusBoxes_sound 4 4 (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 24000 in
set_option maxHeartbeats 90000000 in
private theorem censusChecked4_5 : (triangleCensus 4 5).all certificateCoverage = true := by
  exact verifyCensusBoxes_sound 4 5 (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 24000 in
set_option maxHeartbeats 90000000 in
private theorem censusChecked4_6 : (triangleCensus 4 6).all certificateCoverage = true := by
  exact verifyCensusBoxes_sound 4 6 (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 24000 in
set_option maxHeartbeats 90000000 in
private theorem censusChecked4_7 : (triangleCensus 4 7).all certificateCoverage = true := by
  exact verifyCensusBoxes_sound 4 7 (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 24000 in
set_option maxHeartbeats 90000000 in
private theorem censusChecked4_8 : (triangleCensus 4 8).all certificateCoverage = true := by
  exact verifyCensusBoxes_sound 4 8 (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 24000 in
set_option maxHeartbeats 90000000 in
private theorem censusChecked4_9 : (triangleCensus 4 9).all certificateCoverage = true := by
  exact verifyCensusBoxes_sound 4 9 (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 24000 in
set_option maxHeartbeats 90000000 in
private theorem censusChecked4_10 : (triangleCensus 4 10).all certificateCoverage = true := by
  exact verifyCensusBoxes_sound 4 10 (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 24000 in
set_option maxHeartbeats 90000000 in
private theorem censusChecked4_11 : (triangleCensus 4 11).all certificateCoverage = true := by
  exact verifyCensusBoxes_sound 4 11 (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 24000 in
set_option maxHeartbeats 90000000 in
private theorem censusChecked4_12 : (triangleCensus 4 12).all certificateCoverage = true := by
  exact verifyCensusBoxes_sound 4 12 (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 24000 in
set_option maxHeartbeats 90000000 in
private theorem censusChecked4_13 : (triangleCensus 4 13).all certificateCoverage = true := by
  exact verifyCensusBoxes_sound 4 13 (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 24000 in
set_option maxHeartbeats 90000000 in
private theorem censusChecked4_14 : (triangleCensus 4 14).all certificateCoverage = true := by
  exact verifyCensusBoxes_sound 4 14 (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 24000 in
set_option maxHeartbeats 90000000 in
private theorem censusChecked4_15 : (triangleCensus 4 15).all certificateCoverage = true := by
  exact verifyCensusBoxes_sound 4 15 (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 24000 in
set_option maxHeartbeats 90000000 in
private theorem censusChecked4_16 : (triangleCensus 4 16).all certificateCoverage = true := by
  exact verifyCensusBoxes_sound 4 16 (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 24000 in
set_option maxHeartbeats 90000000 in
private theorem censusChecked4_17 : (triangleCensus 4 17).all certificateCoverage = true := by
  exact verifyCensusBoxes_sound 4 17 (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 24000 in
set_option maxHeartbeats 90000000 in
private theorem censusChecked4_18 : (triangleCensus 4 18).all certificateCoverage = true := by
  exact verifyCensusBoxes_sound 4 18 (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 24000 in
set_option maxHeartbeats 90000000 in
private theorem censusChecked4_19 : (triangleCensus 4 19).all certificateCoverage = true := by
  exact verifyCensusBoxes_sound 4 19 (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 24000 in
set_option maxHeartbeats 90000000 in
private theorem censusChecked4_20 : (triangleCensus 4 20).all certificateCoverage = true := by
  exact verifyCensusBoxes_sound 4 20 (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 24000 in
set_option maxHeartbeats 90000000 in
private theorem censusChecked4_21 : (triangleCensus 4 21).all certificateCoverage = true := by
  exact verifyCensusBoxes_sound 4 21 (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 24000 in
set_option maxHeartbeats 90000000 in
private theorem censusChecked4_22 : (triangleCensus 4 22).all certificateCoverage = true := by
  exact verifyCensusBoxes_sound 4 22 (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 24000 in
set_option maxHeartbeats 90000000 in
private theorem censusChecked4_23 : (triangleCensus 4 23).all certificateCoverage = true := by
  exact verifyCensusBoxes_sound 4 23 (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 24000 in
set_option maxHeartbeats 90000000 in
private theorem censusChecked4_24 : (triangleCensus 4 24).all certificateCoverage = true := by
  exact verifyCensusBoxes_sound 4 24 (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 24000 in
set_option maxHeartbeats 90000000 in
private theorem censusChecked4_25 : (triangleCensus 4 25).all certificateCoverage = true := by
  exact verifyCensusBoxes_sound 4 25 (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 24000 in
set_option maxHeartbeats 90000000 in
private theorem censusChecked4_26 : (triangleCensus 4 26).all certificateCoverage = true := by
  exact verifyCensusBoxes_sound 4 26 (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 24000 in
set_option maxHeartbeats 90000000 in
private theorem censusChecked4_27 : (triangleCensus 4 27).all certificateCoverage = true := by
  exact verifyCensusBoxes_sound 4 27 (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 24000 in
set_option maxHeartbeats 90000000 in
private theorem censusChecked4_28 : (triangleCensus 4 28).all certificateCoverage = true := by
  exact verifyCensusBoxes_sound 4 28 (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 24000 in
set_option maxHeartbeats 90000000 in
private theorem censusChecked4_29 : (triangleCensus 4 29).all certificateCoverage = true := by
  exact verifyCensusBoxes_sound 4 29 (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 24000 in
set_option maxHeartbeats 90000000 in
private theorem censusChecked4_30 : (triangleCensus 4 30).all certificateCoverage = true := by
  exact verifyCensusBoxes_sound 4 30 (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 24000 in
set_option maxHeartbeats 90000000 in
private theorem censusChecked4_31 : (triangleCensus 4 31).all certificateCoverage = true := by
  exact verifyCensusBoxes_sound 4 31 (by decide) (by decide) (by decide +kernel)

private theorem censusChecked4 : ∀ h : Fin 32,
    (triangleCensus 4 h.val).all certificateCoverage = true := by
  simp only [Fin.forall_fin_succ,Fin.forall_fin_zero]
  exact ⟨censusChecked4_0, censusChecked4_1, censusChecked4_2, censusChecked4_3, censusChecked4_4, censusChecked4_5, censusChecked4_6, censusChecked4_7, censusChecked4_8, censusChecked4_9, censusChecked4_10, censusChecked4_11, censusChecked4_12, censusChecked4_13, censusChecked4_14, censusChecked4_15, censusChecked4_16, censusChecked4_17, censusChecked4_18, censusChecked4_19, censusChecked4_20, censusChecked4_21, censusChecked4_22, censusChecked4_23, censusChecked4_24, censusChecked4_25, censusChecked4_26, censusChecked4_27, censusChecked4_28, censusChecked4_29, censusChecked4_30, censusChecked4_31,trivial⟩


private theorem triangleCertificateAudit : TriangleCertificateAudit := by
  have od : ∀ d : Fin 3, d = 0 ∨ d = 1 ∨ d = 2 := by decide
  refine ⟨?_,?_,?_⟩
  · intro d; rcases od d with rfl | rfl | rfl
    · exact coarseChecked2
    · exact coarseChecked3
    · exact coarseChecked4
  · intro d; rcases od d with rfl | rfl | rfl
    · exact refinedChecked2
    · exact refinedChecked3
    · exact refinedChecked4
  · intro d; rcases od d with rfl | rfl | rfl
    · exact censusChecked2
    · exact censusChecked3
    · exact censusChecked4

/-- The three-colour Ramsey number of the 9-cycle is 33. -/
theorem ramseyNumber33 : IsRamseyNumber 33 :=
  isRamseyNumber33_of_triangle_certificate triangleCertificateAudit

theorem upperBound33 : HasRamseyProperty 33 := ramseyNumber33.1

#print axioms ramseyNumber33
#print axioms upperBound33

end RamseyC9
