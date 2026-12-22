module
import all RamseyC9.K5Exclusion

namespace RamseyC9

/-- An exterior path of length `d` gives an ear of length `d+2`
when its ends can be attached to distinct clique vertices. -/
def AttachmentFrame.HasEarPath {f : Fin m → Fin n}
    (A : AttachmentFrame f) (G : Graph n) (d : Nat) : Prop :=
  ∃ x y, ∃ i j : Fin m, i ≠ j ∧ G.Adj x (f i) ∧ G.Adj y (f j) ∧ G.HasPathIn d x y A.out

private theorem AttachmentFrame.no_long_four_clique_ear {G : Graph n} {f : Fin 4 → Fin n}
    (A : AttachmentFrame f) (clique : ∀ i j, i ≠ j → G.Adj (f i) (f j))
    (avoid : ¬ G.ContainsC9) {d : Nat} (long : 4 ≤ d) (short : d ≤ 6) :
    ¬ A.HasEarPath G d := by
  rintro ⟨x,y,i,j,diff,xi,yj,P,inside⟩
  obtain ⟨ear,fresh⟩ := G.attach_exterior_path f A.injective diff P
    (fun v k => A.fresh _ (inside v) k) (G.symmetric xi) yj
  exact avoid (G.containsC9_of_clique_ear f A.injective clique diff
    (by omega) (by omega) (by omega) ear fresh)

private theorem AttachmentFrame.contact_le_three {G : Graph n} {f : Fin 4 → Fin n}
    (A : AttachmentFrame f) (clique : ∀ i j, i ≠ j → G.Adj (f i) (f j))
    (noFive : ¬ G.ContainsClique 5) {x : Fin n} (hx : x ∈ A.out) :
    G.degreeIn (labelList f) x ≤ 3 := by
  classical
  obtain ⟨j,missing⟩ : ∃ j, ¬ G.Adj x (f j) := by
    apply Classical.byContradiction
    intro no
    exact noFive (G.contains_clique_of_complete_attachment f A.injective clique x
      (fun j => (A.fresh x hx j).symm)
      (fun j => Classical.byContradiction fun ne => no ⟨j,ne⟩))
  have nd : (labelList f).Nodup := (List.nodup_finRange 4).map _ (fun _ _ h e => h (A.injective e))
  have mem : f j ∈ labelList f := List.mem_map.mpr ⟨j,List.mem_finRange _,rfl⟩
  have cap := degree_count_of_bounded_cover (G := G) (x := x) nd
    (S := (labelList f).erase (f j)) (fun y hy e => by
      have ne : y ≠ f j := fun eq => missing (eq ▸ e)
      exact (List.mem_erase_of_ne ne).mpr hy)
  have len := List.length_erase_of_mem mem
  have full : (labelList f).length = 4 := by simp [labelList]
  rw [full] at len
  omega

private theorem contact_budget_three {α : Type} (xs : List α) (q : α → Nat)
    (cap : ∀ x ∈ xs, q x ≤ 3) :
    (xs.map q).sum + (xs.filter fun x => decide (q x = 0)).length ≤
      xs.length + 2 * (xs.filter fun x => decide (2 ≤ q x)).length := by
  induction xs with
  | nil => simp
  | cons x tail ih =>
    have h := cap x (List.mem_cons_self ..)
    have hh := ih (fun a ha => cap a (List.mem_cons_of_mem _ ha))
    by_cases e : q x = 0 <;> by_cases d : 2 ≤ q x <;>
      simp only [List.map_cons,List.sum_cons,List.filter_cons,List.length_cons,e,d,
        decide_true,decide_false,Bool.false_eq_true,ite_true,ite_false] <;> simp <;> omega

theorem nodup_length_bound_from_neighbours {G : Graph n} {R S : List (Fin n)}
    (ndR : R.Nodup) {x : Fin n} (hx : x ∈ S)
    (inside : ∀ y ∈ R, G.Adj x y → y ∈ S) : 1 + G.degreeIn R x ≤ S.length := by
  classical
  let Y := R.filter fun y => decide (G.Adj x y)
  have nd : (x :: Y).Nodup := List.nodup_cons.mpr ⟨fun hy =>
    G.loopless x (of_decide_eq_true (List.mem_filter.mp hy).2),ndR.filter _⟩
  have h := nd.length_le_of_subset (show x :: Y ⊆ S from fun y hy => by
    rcases List.mem_cons.mp hy with rfl | hy
    · exact hx
    · exact inside y (List.mem_filter.mp hy).1 (of_decide_eq_true (List.mem_filter.mp hy).2))
  have size : Y.length = G.degreeIn R x := by simp [Y,Graph.degreeIn,List.countP_eq_length_filter]
  rw [List.length_cons,size] at h
  omega

theorem disjoint_degree_bound {G : Graph n} (Z : List (Fin n)) (ndZ : Z.Nodup)
    (x y : Fin n) (noBoth : ∀ z ∈ Z, G.Adj x z → G.Adj y z → False) :
    G.degreeIn Z x + G.degreeIn Z y ≤ Z.length := by
  classical
  let X := Z.filter fun z => decide (G.Adj x z)
  let Y := Z.filter fun z => decide (G.Adj y z)
  have nd : (X ++ Y).Nodup := List.nodup_append.mpr ⟨ndZ.filter _,ndZ.filter _,?_⟩
  · have le := nd.length_le_of_subset (show X ++ Y ⊆ Z from by
      intro z hz
      exact (List.mem_append.mp hz).elim
        (fun h => (List.mem_filter.mp h).1) (fun h => (List.mem_filter.mp h).1))
    simpa only [X,Y,List.length_append,Graph.degreeIn,List.countP_eq_length_filter] using le
  · intro z hz w hw same
    subst w
    have a := List.mem_filter.mp hz
    have b := List.mem_filter.mp hw
    exact noBoth z a.1 (of_decide_eq_true a.2) (of_decide_eq_true b.2)

/-- Under the clique cut bound, a four-clique has an ear of length four
or five. -/
theorem AttachmentFrame.four_clique_has_ear {G : Graph n} {f : Fin 4 → Fin n}
    (A : AttachmentFrame f) (hi : n ≤ 33) (avoid : ¬ G.ContainsC9) (noFive : ¬ G.ContainsClique 5)
    (clique : ∀ i j, i ≠ j → G.Adj (f i) (f j))
    (degree : ∀ x, 8 ≤ G.degreeIn (List.finRange n) x) (cut : 23 ≤ A.cut G) :
    A.HasEarPath G 2 ∨ A.HasEarPath G 3 := by
  classical
  apply Classical.byContradiction
  intro absent
  let R := A.out
  let q := G.degreeIn (labelList f)
  let D := R.filter (fun x => decide (2 ≤ q x))
  let Z := R.filter (fun x => decide (q x = 0))
  let L (i : Fin 4) := R.filter (fun x => decide (q x = 1 ∧ G.Adj x (f i)))
  have ndD : D.Nodup := A.nodup.filter _
  have ndZ : Z.Nodup := A.nodup.filter _
  have ndL (i : Fin 4) : (L i).Nodup := A.nodup.filter _
  have dMem (x : Fin n) : x ∈ D ↔ x ∈ R ∧ 2 ≤ q x := by simp [D]
  have zMem (x : Fin n) : x ∈ Z ↔ x ∈ R ∧ q x = 0 := by simp [Z]
  have lMem (i : Fin 4) (x : Fin n) : x ∈ L i ↔ x ∈ R ∧ q x = 1 ∧ G.Adj x (f i) := by simp [L]
  have dSub : D ⊆ R := fun x hx => ((dMem x).mp hx).1
  have zSub : Z ⊆ R := fun x hx => ((zMem x).mp hx).1
  have lSub (i : Fin 4) : L i ⊆ R := fun x hx => ((lMem i x).mp hx).1
  have lAdj {i : Fin 4} {x : Fin n} (hx : x ∈ L i) : G.Adj x (f i) := ((lMem i x).mp hx).2.2
  have lDeg {i : Fin 4} {x : Fin n} (hx : x ∈ L i) : q x = 1 := ((lMem i x).mp hx).2.1
  have dNonzero (x : Fin n) (hx : x ∈ D) : x ∉ Z := by
    intro hz
    have := ((dMem x).mp hx).2
    have := ((zMem x).mp hz).2
    omega
  have noPath {x y : Fin n} {d : Nat} (len : 2 ≤ d ∧ d ≤ 6)
      (path : G.HasPathIn d x y R) {i j : Fin 4} (ij : i ≠ j)
      (xi : G.Adj x (f i)) (yj : G.Adj y (f j)) : False := by
    have ear : A.HasEarPath G d := ⟨x,y,i,j,ij,xi,yj,path⟩
    by_cases b : 4 ≤ d
    · exact A.no_long_four_clique_ear clique avoid b len.2 ear
    · have h : d = 2 ∨ d = 3 := by omega
      rcases h with rfl | rfl
      · exact absent (Or.inl ear)
      · exact absent (Or.inr ear)
  have fromDouble (x : Fin n) (hx : x ∈ D) (z : Fin n) (hz : z ∈ R) (nonzero : 0 < q z)
      (d : Nat) (hlen : 2 ≤ d ∧ d ≤ 6) : ¬ G.HasPathIn d x z R := by
    intro P
    obtain ⟨j,zj⟩ := A.contact_of_positive nonzero
    obtain ⟨i,ij,xi⟩ := A.different_contact_of_double ((dMem x).mp hx).2 j
    exact noPath hlen P ij xi zj
  have outDegree (x : Fin n) (b : Nat) (qCap : q x ≤ b) :
      8-b ≤ G.degreeIn R x := by
    have h := degree x
    rw [A.degree_split] at h
    change 8 ≤ G.degreeIn R x + q x at h
    omega
  have fewD (x : Fin n) (hx : x ∈ R) : G.degreeIn D x ≤ 1 := by
    apply degree_le_one_of_unique ndD
    intro y hy z hz xy xz
    by_cases eq : y = z
    · exact eq
    · have pos : 0 < q z := Nat.lt_of_lt_of_le (by decide) ((dMem z).mp hz).2
      exact (fromDouble y hy z (dSub hz) pos 2 (by decide)
        (G.pathIn_two eq (G.symmetric xy) xz (dSub hy) hx (dSub hz))).elim
  have chosen (x : Fin n) (hx : x ∈ D) :
      ∃ y ∈ R, y ∉ D ∧ G.Adj x y ∧ 7 ≤ G.degreeIn R y := by
    have nD := fewD x (dSub hx)
    have nR := outDegree x 3 (A.contact_le_three clique noFive (dSub hx))
    obtain ⟨y,hy,e,outside⟩ := G.neighbour_outside_given_list A.nodup
      (D.filter (fun y => decide (G.Adj x y))) (x := x) (by
        rw [← List.countP_eq_length_filter]
        change G.degreeIn D x < G.degreeIn R x
        omega)
    have noD : y ∉ D := fun h => outside (List.mem_filter.mpr ⟨h,decide_eq_true e⟩)
    have atMostOne : q y ≤ 1 := by
      by_cases h : 2 ≤ q y
      · exact (noD ((dMem y).mpr ⟨hy,h⟩)).elim
      · omega
    exact ⟨y,hy,noD,e,outDegree y 1 atMostOne⟩
  have manyZ := G.six_empty_neighbours_per_multiple A.nodup ndD dSub zSub dNonzero
    chosen (fun x hx y hy noZ =>
      fromDouble x hx y hy (Nat.pos_of_ne_zero fun z => noZ ((zMem y).mpr ⟨hy,z⟩)) 2 (by decide))
    (fun x hx y hy => fromDouble x hx y (dSub hy)
      (Nat.lt_of_lt_of_le (by decide) ((dMem y).mp hy).2) 4 (by decide))
  have budget := contact_budget_three R q (fun x hx => A.contact_le_three clique noFive hx)
  change A.cut G + Z.length ≤ R.length + 2 * D.length at budget
  have rLimit : R.length ≤ 29 := by
    have size := A.size
    change 4 + R.length = n at size
    omega
  have oneD : D.length ≤ 1 := by omega
  have upperZ : Z.length ≤ 6 + 2 * D.length := by omega
  have labelUnique {x : Fin n} {i j : Fin 4} (xi : x ∈ L i) (xj : x ∈ L j) : i = j := by
    by_cases eq : i = j
    · exact eq
    · have ne : f i ≠ f j := fun same => eq (A.injective same)
      have h := G.degreeIn_le_of_subset (xs := [f i,f j]) (ys := labelList f)
        (by simp [ne]) (by
          intro u hu
          simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
          rcases hu with rfl | rfl <;> exact List.mem_map.mpr ⟨_,List.mem_finRange _,rfl⟩) x
      have ed1 := lAdj xi
      have ed2 := lAdj xj
      have own := lDeg xi
      change G.degreeIn [f i,f j] x ≤ q x at h
      have big : 2 ≤ q x := by simpa [Graph.degreeIn,ed1,ed2] using h
      omega
  have simpleDegree {i : Fin 4} {x : Fin n} (hx : x ∈ L i) : 7 ≤ G.degreeIn R x :=
    outDegree x 1 (Nat.le_of_eq (lDeg hx))
  have groupBig (i : Fin 4) : 5 ≤ (L i).length + D.length := by
    have xmem : f i ∈ labelList f := List.mem_map.mpr ⟨i,List.mem_finRange _,rfl⟩
    have cap : G.degreeIn (labelList f) (f i) ≤ 3 := by
      simpa [labelList] using G.degreeIn_le_pred_length xmem
    have min := outDegree (f i) 3 cap
    have upper := degree_count_of_bounded_cover (G := G) (x := f i) (S := L i ++ D) A.nodup
      (fun y hy adj => by
        by_cases da : 2 ≤ q y
        · exact List.mem_append_right _ ((dMem y).mpr ⟨hy,da⟩)
        · have notZero : q y ≠ 0 := by
            intro eq
            exact List.countP_eq_zero.mp eq (f i) xmem (decide_eq_true (G.symmetric adj))
          exact List.mem_append_left _ ((lMem i y).mpr ⟨hy,by omega,G.symmetric adj⟩))
    change 5 ≤ G.degreeIn A.out (f i) at min
    rw [List.length_append] at upper
    omega
  have hasLabel {x : Fin n} (hx : x ∈ R) (pos : 0 < q x) (notD : x ∉ D) : ∃ i, x ∈ L i := by
    obtain ⟨i,e⟩ := A.contact_of_positive pos
    have bound : ¬2 ≤ q x := fun h => notD ((dMem x).mpr ⟨hx,h⟩)
    exact ⟨i,(lMem i x).mpr ⟨hx,by omega,e⟩⟩
  have crossNeighbour {i j : Fin 4} {x y z : Fin n}
      (xi : x ∈ L i) (yj : y ∈ L j) (xy : G.Adj x y)
      (zr : z ∈ R) (positive : 0 < q z) (yz : G.Adj y z) : z ∈ L i := by
    by_cases eq : z = x
    · rwa [eq]
    · have zNotD : z ∉ D := fun zd => fromDouble z zd x (lSub i xi)
        (by rw [lDeg xi]; decide) 2 (by decide)
        (G.pathIn_two eq (G.symmetric yz) (G.symmetric xy) zr (lSub j yj) (lSub i xi))
      obtain ⟨k,zk⟩ := hasLabel zr positive zNotD
      by_cases ki : k = i
      · rwa [ki] at zk
      · exact (noPath (by decide) (G.pathIn_two (Ne.symm eq) xy yz (lSub i xi) (lSub j yj) zr)
          (Ne.symm ki) (lAdj xi) (lAdj zk)).elim
  let Leaf (x y : Fin n) := ∀ z ∈ R, 0 < q z → G.Adj x z → z = y
  have leafAlternative {i j : Fin 4} {x y : Fin n}
      (xi : x ∈ L i) (yj : y ∈ L j) (ij : i ≠ j) (xy : G.Adj x y) :
      Leaf x y ∨ Leaf y x := by
    by_cases lx : Leaf x y
    · exact Or.inl lx
    · right
      intro z zr zp yz
      by_cases zx : z = x
      · exact zx
      · have other : ∃ t ∈ R, 0 < q t ∧ G.Adj x t ∧ t ≠ y := by
          apply Classical.byContradiction
          intro none
          apply lx
          intro t tr tp xt
          exact Classical.byContradiction fun h => none ⟨t,tr,tp,xt,h⟩
        obtain ⟨t,tr,tp,xt,ty⟩ := other
        have zi := crossNeighbour xi yj xy zr zp yz
        have tj := crossNeighbour yj xi (G.symmetric xy) tr tp xt
        have tz : t ≠ z := fun e => ij (labelUnique zi (e ▸ tj))
        exact (noPath (by decide)
          (G.pathIn_three ty tz (Ne.symm zx) (G.symmetric xt) xy yz tr (lSub i xi) (lSub j yj) zr)
          ij.symm (lAdj tj) (lAdj zi)).elim
  have leafDegreeZ {i : Fin 4} {x y : Fin n} (xi : x ∈ L i) (leaf : Leaf x y) :
      6 ≤ G.degreeIn Z x := by
    have e : G.degreeIn R x ≤ G.degreeIn (y :: Z) x := by
      let N := R.filter fun z => decide (G.Adj x z)
      have nnd : N.Nodup := A.nodup.filter _
      have cap := G.degreeIn_le_of_subset (xs := N) (ys := y :: Z) nnd (by
        intro z hz
        obtain ⟨hr,adj⟩ := List.mem_filter.mp hz
        by_cases pos : 0 < q z
        · exact List.mem_cons.mpr (Or.inl (leaf z hr pos (of_decide_eq_true adj)))
        · exact List.mem_cons_of_mem _ ((zMem z).mpr ⟨hr,by omega⟩)) x
      have eq : G.degreeIn R x = G.degreeIn N x := degree_eq_filter _ (fun _ _ h => decide_eq_true h)
      rwa [← eq] at cap
    have low := simpleDegree xi
    have split := G.degreeIn_append [y] Z x
    change G.degreeIn (y :: Z) x = G.degreeIn [y] x + G.degreeIn Z x at split
    have single : G.degreeIn [y] x ≤ 1 := List.countP_le_length
    omega
  have groupDisj (i j : Fin 4) (ne : i ≠ j) (z : Fin n) (zi : z ∈ L i) : z ∉ L j :=
    fun zj => ne (labelUnique zi zj)
  have noCross {i j : Fin 4} {x y : Fin n} (xi : x ∈ L i) (yj : y ∈ L j)
      (ij : i ≠ j) : ¬ G.Adj x y := by
    intro xy
    -- Orient the edge from a leaf to its mate.
    have contradiction_of_leaf {i j : Fin 4} {x y : Fin n}
        (xi : x ∈ L i) (yj : y ∈ L j) (ij : i ≠ j) (xy : G.Adj x y) (leaf : Leaf x y) : False := by
      have xR := lSub i xi
      have yR := lSub j yj
      by_cases dEmpty : D = []
      · have dLen : D.length = 0 := by simp [dEmpty]
        have allGroups (k : Fin 4) : 5 ≤ (L k).length := by
          have h := groupBig k
          omega
        have allZ : 6 ≤ Z.length := Nat.le_trans (leafDegreeZ xi leaf)
          (show G.degreeIn Z x ≤ Z.length from List.countP_le_length)
        have touches (z : Fin n) (hz : z ∈ Z) : G.Adj x z := by
          apply Classical.byContradiction
          intro miss
          have h := degree_count_of_bounded_cover (G := G) (x := x) ndZ
            (S := Z.erase z) (fun w hw e => by
              have ne : w ≠ z := fun eq => miss (eq ▸ e)
              exact (List.mem_erase_of_ne ne).mpr hw)
          rw [List.length_erase_of_mem hz] at h
          have low := leafDegreeZ xi leaf
          omega
        have noZ {k : Fin 4} {u : Fin n} (hki : k ≠ i) (uk : u ∈ L k)
            (z : Fin n) (hz : z ∈ Z) : ¬ G.Adj u z := by
          intro e
          have different : x ≠ u := fun eq => hki ((labelUnique xi (eq.symm ▸ uk)).symm)
          exact noPath (by decide) (G.pathIn_two different (touches z hz) (G.symmetric e)
            xR (zSub hz) (lSub k uk)) hki.symm (lAdj xi) (lAdj uk)
        have liveInGroup (u : Fin n) (hu : u ∈ R) (live : 0 < q u) : ∃ k, u ∈ L k :=
          hasLabel hu live (by simp [dEmpty])
        have centreNeighbours {k l : Fin 4} {u v : Fin n}
            (uki : k ≠ i) (uk : u ∈ L k) (vl : v ∈ L l)
            (kl : k ≠ l) (uv : G.Adj u v) :
            l = i ∧ Leaf v u ∧ G.degreeIn R u = G.degreeIn (L i) u := by
          have notLeaf : ¬ Leaf u v := by
            intro uLeaf
            have a := leafDegreeZ uk uLeaf
            have zero : G.degreeIn Z u = 0 := List.countP_eq_zero.mpr
              (fun z hz e => noZ uki uk z hz (of_decide_eq_true e))
            omega
          have vLeaf := (leafAlternative uk vl kl uv).resolve_left notLeaf
          have eq : l = i := by
            apply Classical.byContradiction
            intro ne
            have a := leafDegreeZ vl vLeaf
            have zero : G.degreeIn Z v = 0 := List.countP_eq_zero.mpr
              (fun z hz e => noZ ne vl z hz (of_decide_eq_true e))
            omega
          have all (z : Fin n) (hr : z ∈ R) (e : G.Adj u z) : z ∈ L i := by
            have pos : 0 < q z := Nat.pos_of_ne_zero (fun h => noZ uki uk z ((zMem z).mpr ⟨hr,h⟩) e)
            have belongs := crossNeighbour vl uk (G.symmetric uv) hr pos e
            rwa [eq] at belongs
          have eqL : G.degreeIn R u = G.degreeIn (L i) u := by
            let N := R.filter (fun z => decide (G.Adj u z))
            have e : G.degreeIn R u = G.degreeIn N u := degree_eq_filter _ (fun _ _ h => decide_eq_true h)
            have le := G.degreeIn_le_of_subset (xs := N) (ys := L i) (A.nodup.filter _) (fun z hz =>
              all z (List.mem_filter.mp hz).1 (of_decide_eq_true (List.mem_filter.mp hz).2)) u
            have ge := G.degreeIn_le_of_subset (ndL i) (lSub i) u
            omega
          exact ⟨eq,vLeaf,eqL⟩
        let B (k : Fin 4) := if k = i then L k ++ Z else L k
        have ndB (k : Fin 4) : (B k).Nodup := by
          by_cases e : k = i
          · change (if k = i then L k ++ Z else L k).Nodup
            rw [ite_eq_left e]
            refine List.nodup_append.mpr ⟨ndL _,ndZ,?_⟩
            intro a aL b bZ same
            have A := lDeg aL
            have C := ((zMem b).mp bZ).2
            rw [same] at A
            omega
          · simpa only [B,ite_eq_right e] using ndL k
        have Bsub (k : Fin 4) : B k ⊆ R := by
          intro a ha
          by_cases e : k = i
          · change a ∈ (if k = i then L k ++ Z else L k) at ha
            rw [ite_eq_left e] at ha
            exact (List.mem_append.mp ha).elim (fun h => lSub k h) (fun h => zSub h)
          · exact lSub k (by simpa only [B,ite_eq_right e] using ha)
        have Bsep (k l : Fin 4) (ne : k ≠ l) (z : Fin n) (hk : z ∈ B k) : z ∉ B l := by
          intro hl
          by_cases ki : k = i
          · have li : l ≠ i := fun h => ne (ki.trans h.symm)
            rw [show B k = L k ++ Z by simp [B,ki]] at hk
            rw [show B l = L l by simp [B,li]] at hl
            rcases List.mem_append.mp hk with h | h
            · exact groupDisj k l ne z h hl
            · have := lDeg hl
              have := ((zMem z).mp h).2
              omega
          · rw [show B k = L k by simp [B,ki]] at hk
            by_cases li : l = i
            · rw [show B l = L l ++ Z by simp [B,li]] at hl
              rcases List.mem_append.mp hl with h | h
              · exact groupDisj k l ne z hk h
              · have := lDeg hk
                have := ((zMem z).mp h).2
                omega
            · rw [show B l = L l by simp [B,li]] at hl
              exact groupDisj k l ne z hk hl
        have total := length_disjoint_bubbles (List.nodup_finRange 4) B
          (fun k _ => ndB k) (fun k _ => Bsub k) (fun k _ l _ => Bsep k l)
        have eight : (L i).length ≤ 8 := by
          let rest := (List.finRange 4).erase i
          have perm := List.perm_cons_erase (List.mem_finRange i)
          rw [(perm.map (fun a => (B a).length)).sum_nat,List.map_cons,List.sum_cons] at total
          have lower := sum_at_least (xs := rest) (w := fun k => (B k).length) (cap := 5) (fun k hk => by
            have different : k ≠ i := fun e => (List.nodup_finRange 4).not_mem_erase (e ▸ hk)
            simpa only [B,ite_eq_right different] using allGroups k)
          have len : rest.length = 3 := by simp [rest,List.length_erase_of_mem (List.mem_finRange i)]
          rw [len] at lower
          have bSize : (B i).length = (L i).length + Z.length := by simp [B]
          rw [bSize] at total
          change (L i).length + Z.length + (rest.map fun k => (B k).length).sum ≤ R.length at total
          omega
        have yDegree := (centreNeighbours ij.symm yj xi ij.symm (G.symmetric xy)).2.2
        have onlyCentre {k l : Fin 4} {u v : Fin n}
            (ki : k ≠ i) (uk : u ∈ L k) (vl : v ∈ L l) (kl : k ≠ l) (uv : G.Adj u v) : u = y := by
          by_cases same : u = y
          · exact same
          · have uDegree := (centreNeighbours ki uk vl kl uv).2.2
            have notShared (z : Fin n) (zi : z ∈ L i) (uz : G.Adj u z) (yz : G.Adj y z) : False := by
              have leafZ := (centreNeighbours ki uk zi ki uz).2.1
              exact same (leafZ y yR (by rw [lDeg yj]; decide) (G.symmetric yz)).symm
            have bound := disjoint_degree_bound (L i) (ndL i) u y notShared
            rw [← uDegree,← yDegree] at bound
            have a := simpleDegree uk
            have b := simpleDegree yj
            omega
        have large (k : Fin 4) : 8 ≤ (B k).length := by
          by_cases eq : k = i
          · have : (B k).length = (L k).length + Z.length := by simp [B,eq]
            have := allGroups k
            omega
          · have avail : ([y] : List (Fin n)).length < (L k).length := by
              have := allGroups k
              simp only [List.length_cons,List.length_nil]
              omega
            have pick : ∃ u ∈ L k, u ≠ y := by
              apply Classical.byContradiction
              intro no
              have a := (ndL k).length_le_of_subset (show L k ⊆ [y] from fun u hu =>
                List.mem_singleton.mpr (Classical.byContradiction fun h => no ⟨u,hu,h⟩))
              omega
            obtain ⟨u,uk,uy⟩ := pick
            have stays (z : Fin n) (zr : z ∈ R) (uz : G.Adj u z) : z ∈ L k := by
              have pos := Nat.pos_of_ne_zero (fun h => noZ eq uk z ((zMem z).mpr ⟨zr,h⟩) uz)
              obtain ⟨l,zl⟩ := liveInGroup z zr pos
              by_cases kl : k = l
              · rwa [← kl] at zl
              · exact (uy (onlyCentre eq uk zl kl uz)).elim
            have bound := nodup_length_bound_from_neighbours A.nodup uk stays
            change 1 + G.degreeIn R u ≤ (L k).length at bound
            have minimum := simpleDegree uk
            rw [show B k = L k by simp [B,eq]]
            omega
        have need := sum_at_least (xs := List.finRange 4) (fun k _ => large k)
        simp only [List.length_finRange] at need
        omega
      · obtain ⟨double,hd⟩ := List.exists_mem_of_ne_nil _ dEmpty
        obtain ⟨w,wr,wNotD,dw,wMin⟩ := chosen double hd
        have wZ (z : Fin n) (zr : z ∈ R) (wz : G.Adj w z) (different : z ≠ double) : z ∈ Z := by
          by_cases zero : q z = 0
          · exact (zMem z).mpr ⟨zr,zero⟩
          · exact (fromDouble double hd z zr (Nat.pos_of_ne_zero zero) 2 (by decide)
              (G.pathIn_two different.symm dw wz (dSub hd) wr zr)).elim
        have wSix : 6 ≤ G.degreeIn Z w := by
          have h := degree_eq_filter (G := G) (out := R) (v := w)
            (fun z => decide (z ∈ double :: Z)) (fun z hz wz =>
              decide_eq_true (by
                by_cases eq : z = double
                · exact List.mem_cons.mpr (Or.inl eq)
                · exact List.mem_cons_of_mem _ (wZ z hz wz eq)))
          have le := G.degreeIn_le_of_subset (xs := R.filter (fun z => decide (z ∈ double :: Z)))
            (ys := double :: Z) (A.nodup.filter _)
            (fun z hz => of_decide_eq_true (List.mem_filter.mp hz).2) w
          rw [← h] at le
          have add := G.degreeIn_append [double] Z w
          change G.degreeIn (double :: Z) w = G.degreeIn [double] w + G.degreeIn Z w at add
          have one : G.degreeIn [double] w ≤ 1 := List.countP_le_length
          omega
        have onlyLeaf {k : Fin 4} {u v : Fin n} (uk : u ∈ L k) (ul : Leaf u v) : u = w := by
          by_cases eq : u = w
          · exact eq
          · have diff : double ≠ u := fun e => by
              have a := ((dMem double).mp hd).2
              have b := lDeg uk
              rw [e] at a
              omega
            have notShared (z : Fin n) (hz : z ∈ Z) (wz : G.Adj w z) (uz : G.Adj u z) : False := by
              have dz : double ≠ z := fun e => dNonzero double hd (e.symm ▸ hz)
              have pos : 0 < q u := by rw [lDeg uk]; decide
              exact fromDouble double hd u (lSub k uk) pos 3 (by decide)
                (G.pathIn_three dz diff (Ne.symm eq) dw wz (G.symmetric uz)
                  (dSub hd) wr (zSub hz) (lSub k uk))
            have total := disjoint_degree_bound Z ndZ w u notShared
            have lower := leafDegreeZ uk ul
            omega
        have eq := onlyLeaf xi leaf
        by_cases second : Leaf y x
        · exact (adj_ne xy) (eq.trans (onlyLeaf yj second).symm)
        · have existsOther : ∃ z ∈ R, 0 < q z ∧ G.Adj y z ∧ z ≠ x := by
            apply Classical.byContradiction
            intro none
            apply second
            intro z zr zp yz
            exact Classical.byContradiction fun h => none ⟨z,zr,zp,yz,h⟩
          obtain ⟨z,zr,zp,yz,zx⟩ := existsOther
          have zi := crossNeighbour xi yj xy zr zp yz
          have bad : ¬ Leaf y z := fun l => zx (l x xR (by rw [lDeg xi]; decide) (G.symmetric xy)).symm
          have otherLeaf := (leafAlternative yj zi ij.symm yz).resolve_left bad
          exact zx ((onlyLeaf zi otherLeaf).trans eq.symm)
    rcases leafAlternative xi yj ij xy with xleaf | yleaf
    · exact contradiction_of_leaf xi yj ij xy xleaf
    · exact contradiction_of_leaf yj xi ij.symm (G.symmetric xy) yleaf
  have representative (i : Fin 4) : ∃ x, x ∈ L i := by
    have many := groupBig i
    exact List.exists_mem_of_ne_nil _ (fun e => by simp [e] at many; omega)
  let x (i : Fin 4) := Classical.choose (representative i)
  have xMem (i : Fin 4) : x i ∈ L i := Classical.choose_spec (representative i)
  let B (i : Fin 4) := x i :: R.filter (fun z => decide (G.Adj (x i) z))
  have bMem (i : Fin 4) (z : Fin n) : z ∈ B i ↔ z = x i ∨ z ∈ R ∧ G.Adj (x i) z := by simp [B]
  have ndB (i : Fin 4) : (B i).Nodup := List.nodup_cons.mpr ⟨fun h =>
    G.loopless _ (of_decide_eq_true (List.mem_filter.mp h).2), A.nodup.filter _⟩
  have bSub (i : Fin 4) : B i ⊆ R := fun z h => ((bMem i z).mp h).elim (· ▸ lSub i (xMem i)) And.left
  have bBig (i : Fin 4) : 8 ≤ (B i).length := by
    have h := simpleDegree (xMem i)
    simpa only [B,List.length_cons,← List.countP_eq_length_filter,Graph.degreeIn] using Nat.succ_le_succ h
  have sep (i j : Fin 4) (ij : i ≠ j) (z : Fin n) (zi : z ∈ B i) : z ∉ B j := by
    intro zj
    have ne : x i ≠ x j := fun e => ij (labelUnique (xMem i) (e.symm ▸ xMem j))
    have no := noCross (xMem i) (xMem j) ij
    rcases (bMem i z).mp zi with e | ⟨_,a⟩ <;> rcases (bMem j z).mp zj with g | ⟨r,b⟩
    · exact ne (e.symm.trans g)
    · exact no (G.symmetric (e ▸ b))
    · exact no (g ▸ a)
    · exact noPath (by decide) (G.pathIn_two ne a (G.symmetric b)
        (lSub i (xMem i)) r (lSub j (xMem j))) ij (lAdj (xMem i)) (lAdj (xMem j))
  have total := length_disjoint_bubbles (List.nodup_finRange 4) B
    (fun i _ => ndB i) (fun i _ => bSub i) (fun i _ j _ => sep i j)
  have lower := sum_at_least (xs := List.finRange 4) (fun i _ => bBig i)
  simp only [List.length_finRange] at lower
  omega

#print axioms AttachmentFrame.four_clique_has_ear


/-- A (K_4) in a minimal violation contributes at least 23 crossing edges. -/
theorem AttachmentFrame.four_clique_cut {G : Graph n} {f : Fin 4 → Fin n}
    (A : AttachmentFrame f) (lo : 23 ≤ n) (dense : densityBound n < G.edgeCount)
    (minimal : ∀ (m : Nat) (p : Fin m → Fin n), 16 ≤ m → m < n →
      Function.Injective p → (G.induced p).edgeCount ≤ densityBound m) :
    23 ≤ A.cut G := by
  have size := A.size
  have lower := A.density_cut G dense minimal (by omega) (by decide)
  rw [ite_eq_right (by omega : A.out.length ≠ 16)] at lower
  have cap (x : Fin n) (hx : x ∈ labelList f) : G.degreeIn (labelList f) x ≤ 3 := by
    simpa [labelList] using G.degreeIn_le_pred_length hx
  have rowBudget := sum_bounded cap
  rw [G.degree_sum] at rowBudget
  have len : (labelList f).length = 4 := by simp [labelList]
  rw [len] at rowBudget
  omega

/-- The two remaining finite checks are stated using the same exterior
path semantics as the proof of the ear. -/
structure FourCliqueEarExclusions : Prop where
  lengthFive {n : Nat} (G : Graph n) (c : Fin 4 → Fin n) (F : AttachmentFrame c) :
    23 ≤ n → n ≤ 33 → DensityRestrictions G → ¬ G.ContainsClique 5 → densityBound n < G.edgeCount →
    (∀ x, 8 ≤ G.degreeIn (List.finRange n) x) →
    (∀ m (p : Fin m → Fin n), 16 ≤ m → m < n → Function.Injective p →
      (G.induced p).edgeCount ≤ densityBound m) →
    (∀ i j, i ≠ j → G.Adj (c i) (c j)) → F.HasEarPath G 3 → False
  lengthFour {n : Nat} (G : Graph n) (c : Fin 4 → Fin n) (F : AttachmentFrame c) :
    23 ≤ n → n ≤ 33 → DensityRestrictions G → ¬ G.ContainsClique 5 → densityBound n < G.edgeCount →
    (∀ x, 8 ≤ G.degreeIn (List.finRange n) x) →
    (∀ m (p : Fin m → Fin n), 16 ≤ m → m < n → Function.Injective p →
      (G.induced p).edgeCount ≤ densityBound m) →
    (∀ i j, i ≠ j → G.Adj (c i) (c j)) → ¬ F.HasEarPath G 3 → F.HasEarPath G 2 → False

theorem Graph.no_four_clique_of_ear_exclusions {G : Graph n}
    (cert : FourCliqueEarExclusions) (lo : 23 ≤ n) (hi : n ≤ 33)
    (restricted : DensityRestrictions G) (noFive : ¬ G.ContainsClique 5) (dense : densityBound n < G.edgeCount)
    (degree : ∀ v, 8 ≤ G.degreeIn (List.finRange n) v)
    (minimal : ∀ m (p : Fin m → Fin n), 16 ≤ m → m < n → Function.Injective p →
      (G.induced p).edgeCount ≤ densityBound m) : ¬ G.ContainsClique 4 := by
  rintro ⟨c,inj,clique⟩
  obtain ⟨A⟩ := exists_attachmentFrame c inj
  have cut := A.four_clique_cut lo dense minimal
  have ear := A.four_clique_has_ear hi restricted.noCycle noFive clique degree cut
  by_cases five : A.HasEarPath G 3
  · exact cert.lengthFive G c A lo hi restricted noFive dense degree minimal clique five
  · exact cert.lengthFour G c A lo hi restricted noFive dense degree minimal clique five
      (ear.resolve_right five)

theorem isRamseyNumber33_of_large_triangle_cases_and_four_clique_ears
    (cert : FourCliqueEarExclusions)
    (exclude : ∀ (n : Nat) (G : Graph n),
      23 ≤ n → n ≤ 33 → DensityRestrictions G → densityBound n < G.edgeCount →
      ¬ G.Bipartite → G.IsThreeConnected → G.HasLongCycle →
      (∀ v, 8 ≤ G.degreeIn (List.finRange n) v) → G.ContainsClique 3 → ¬ G.ContainsClique 4 →
      (∀ (m : Nat) (p : Fin m → Fin n), 16 ≤ m → m < n → Function.Injective p →
        (G.induced p).edgeCount ≤ densityBound m) → False) : IsRamseyNumber 33 := by
  apply isRamseyNumber33_of_large_clique_three_or_four_cases
  intro n G lo hi restricted dense nonbipartite connected cycle degree triangle noFive minimal
  exact exclude n G lo hi restricted dense nonbipartite connected cycle degree triangle
    (G.no_four_clique_of_ear_exclusions cert lo hi restricted noFive dense degree minimal) minimal

#print axioms AttachmentFrame.four_clique_cut
#print axioms Graph.no_four_clique_of_ear_exclusions


abbrev Profile := List (Fin 8)

noncomputable def externalProfile {G : Graph n} (f : Fin 8 → Fin n) (x : Fin n) : Profile := by
  classical exact (List.finRange 8).filter (fun i => decide (G.Adj x (f i)))

theorem externalProfile_mem {G : Graph n} (f : Fin 8 → Fin n) (x : Fin n) (i : Fin 8) :
    i ∈ externalProfile (G := G) f x ↔ G.Adj x (f i) := by
  classical simp [externalProfile]

theorem externalProfile_length {G : Graph n} (f : Fin 8 → Fin n) (x : Fin n) :
    (externalProfile (G := G) f x).length = G.degreeIn (labelList f) x := by
  classical
  unfold externalProfile Graph.degreeIn labelList
  rw [List.countP_map,List.countP_eq_length_filter]
  rfl

structure ProfileRules where
  allowed : List Profile
  blocked : Profile → Profile → Nat → Bool

structure ProfileSound {G : Graph n} {f : Fin 8 → Fin n}
    (F : AttachmentFrame f) (rules : ProfileRules) : Prop where
  admitted : ∀ x ∈ F.out, externalProfile (G := G) f x ∈ rules.allowed
  block {x y : Fin n} {d : Nat} : d < 7 → G.HasPathIn d x y F.out →
    rules.blocked (externalProfile (G := G) f x) (externalProfile (G := G) f y) d = true → False
  blockMarked {x y : Fin n} {d : Nat} (first last : Profile) : d < 7 → G.HasPathIn d x y F.out →
    (∀ i ∈ first, G.Adj x (f i)) → (∀ j ∈ last, G.Adj y (f j)) →
      rules.blocked first last d = true → False

def graphRules (edge : Fin 8 → Fin 8 → Bool) : ProfileRules where
  allowed := compatibleSubsets (fun i j => !(searchPath edge (fun k => k == j) 7 i []))
    (List.finRange 8)
  blocked P Q d := markedConnection edge P.contains Q.contains (7-d)

theorem graphRules_sound {G : Graph n} {f : Fin 8 → Fin n} (F : AttachmentFrame f)
    (edge : Fin 8 → Fin 8 → Bool) (keep : ∀ i j, edge i j = true → G.Adj (f i) (f j))
    (avoid : ¬ G.ContainsC9) : ProfileSound (G := G) F (graphRules edge) := by
  classical
  have sound {x y : Fin n} {d : Nat} (first last : Profile) (small : d < 7) (path : G.HasPathIn d x y F.out)
      (ha : ∀ i ∈ first, G.Adj x (f i)) (hb : ∀ j ∈ last, G.Adj y (f j))
      (conflict : (graphRules edge).blocked first last d = true) : False := by
    obtain ⟨P,stay⟩ := path
    have cycle := G.has_cycle_of_marked_connection_and_exterior f F.injective keep P
      (fun i j => F.fresh _ (stay i) j) first.contains last.contains
      (fun i h => ha i (by simpa using h)) (fun j h => hb j (by simpa using h))
      (by omega : 0 < 7-d) conflict
    rw [show d+2+(7-d) = 9 by omega] at cycle
    exact avoid cycle
  refine ⟨?_,?_,sound⟩
  · intro x hx
    apply filter_mem_compatibleSubsets
    intro i _ j _ ei ej
    cases e : searchPath edge (fun k => k == j) 7 i []
    · rfl
    · have yes : (graphRules edge).blocked [i] [j] 0 = true := by
        apply List.any_eq_true.mpr
        refine ⟨i,List.mem_finRange _,Bool.and_eq_true_iff.mpr ⟨by simp,?_⟩⟩
        have eq : (fun k : Fin 8 => ([j] : Profile).contains k) = (fun k => k == j) := by
          funext k
          apply Bool.eq_iff_iff.mpr
          simp
        simpa only [eq] using e
      exact (sound [i] [j] (by decide) ⟨Graph.SimplePath.single G x,fun _ => hx⟩
        (by intro k hk; rw [List.mem_singleton.mp hk]; exact of_decide_eq_true ei)
        (by intro k hk; rw [List.mem_singleton.mp hk]; exact of_decide_eq_true ej) yes).elim
  · exact fun d P h => sound _ _ d P
      (fun i h => (externalProfile_mem f _ i).mp h)
      (fun j h => (externalProfile_mem f _ j).mp h) h

def profileCap (ps : List Profile) : Nat := (ps.map List.length).foldr max 0

theorem profileCap_ge {ps : List Profile} {p : Profile} (mem : p ∈ ps) :
    p.length ≤ profileCap ps := by
  induction ps with
  | nil => simp at mem
  | cons a as ih =>
    simp only [profileCap,List.map_cons,List.foldr_cons]
    rcases List.mem_cons.mp mem with rfl | e
    · exact Nat.le_max_left _ _
    · exact Nat.le_trans (ih e) (Nat.le_max_right _ _)

def separated (rules : ProfileRules) (i j : Fin 8) : Bool :=
  (rules.allowed.all (fun P => !(P.contains i && P.contains j))) &&
    rules.blocked [i] [j] 1 && rules.blocked [i] [j] 2

def capAt (rules : ProfileRules) (i : Fin 8) : Nat :=
  profileCap (rules.allowed.filter (fun p => p.contains i))

theorem exists_label_neighbour {G : Graph n} {f : Fin 8 → Fin n}
    (F : AttachmentFrame f) (degree : ∀ v, 8 ≤ G.degreeIn (List.finRange n) v) (i : Fin 8) :
    ∃ x ∈ F.out, G.Adj x (f i) := by
  have mem : f i ∈ labelList f := List.mem_map.mpr ⟨i,List.mem_finRange _,rfl⟩
  have bound : G.degreeIn (labelList f) (f i) ≤ 7 := by
    simpa [labelList] using G.degreeIn_le_pred_length mem
  have d := degree (f i)
  rw [F.degree_split] at d
  obtain ⟨x,hx,ix,_⟩ := G.neighbour_outside_given_list F.nodup [] (x := f i) (by
    change 0 < G.degreeIn F.out (f i)
    omega)
  exact ⟨x,hx,G.symmetric ix⟩

theorem separation_of_close_neighbourhoods {G : Graph n} {f : Fin 8 → Fin n}
    {F : AttachmentFrame f} {rules : ProfileRules} (sound : ProfileSound (G := G) F rules)
    {i j : Fin 8} (sep : separated rules i j = true)
    {x y : Fin n} (hx : x ∈ F.out) (hy : y ∈ F.out) (xi : G.Adj x (f i)) (yj : G.Adj y (f j))
    (z : Fin n) (hz : z ∈ F.out) (zx : z = x ∨ G.Adj x z) (zy : z = y ∨ G.Adj y z) : False := by
  obtain ⟨p,distTwo⟩ := Bool.and_eq_true_iff.mp sep
  obtain ⟨single,distOne⟩ := Bool.and_eq_true_iff.mp p
  by_cases e : x = y
  · have mem := sound.admitted x hx
    have one : (externalProfile (G := G) f x).contains i = true := by
      simpa using (externalProfile_mem f x i).mpr xi
    have two : (externalProfile (G := G) f x).contains j = true := by
      simpa using (externalProfile_mem f x j).mpr (e.symm ▸ yj)
    have bad := List.all_eq_true.mp single _ mem
    rw [one,two] at bad
    contradiction
  · have starts : ∀ k ∈ [i], G.Adj x (f k) := fun k hk => (List.mem_singleton.mp hk).symm ▸ xi
    have ends : ∀ k ∈ [j], G.Adj y (f k) := fun k hk => (List.mem_singleton.mp hk).symm ▸ yj
    have edgeCloses (xy : G.Adj x y) : False := by
      let P := Graph.SimplePath.one xy
      have inside : G.HasPathIn 1 x y F.out := by
        refine ⟨P,?_⟩
        intro k
        change (if k.val = 0 then x else y) ∈ F.out
        split
        · exact hx
        · exact hy
      exact sound.blockMarked [i] [j] (by decide) inside starts ends distOne
    rcases zx with a | a <;> rcases zy with b | b
    · exact e (a.symm.trans b)
    · exact edgeCloses (G.symmetric (a ▸ b))
    · exact edgeCloses (b ▸ a)
    · exact sound.blockMarked [i] [j] (by decide)
        (G.pathIn_two e a (G.symmetric b) hx hz hy) starts ends distTwo

theorem no_neighbourhood_size_case {G : Graph n} {f : Fin 8 → Fin n}
    (F : AttachmentFrame f) (hi : n ≤ 33) (degree : ∀ v, 8 ≤ G.degreeIn (List.finRange n) v)
    {rules : ProfileRules} (sound : ProfileSound (G := G) F rules)
    (labels : List (Fin 8)) (nd : labels.Nodup)
    (separates : ∀ i ∈ labels, ∀ j ∈ labels, i ≠ j → separated rules i j = true)
    (large : 25 < (labels.map (fun i => 9-capAt rules i)).sum) : False := by
  classical
  let B (i : Fin 8) := F.out.filter (fun z =>
    decide (∃ x ∈ F.out, G.Adj x (f i) ∧ (z = x ∨ G.Adj x z)))
  have big (i : Fin 8) : 9-capAt rules i ≤ (B i).length := by
    obtain ⟨x,hx,xi⟩ := exists_label_neighbour F degree i
    have admitted := sound.admitted x hx
    have mark : (externalProfile (G := G) f x).contains i = true := by
      simpa using (externalProfile_mem f x i).mpr xi
    have cap := profileCap_ge (List.mem_filter.mpr ⟨admitted,mark⟩)
    change (externalProfile (G := G) f x).length ≤ capAt rules i at cap
    rw [externalProfile_length] at cap
    have deg := degree x
    rw [F.degree_split] at deg
    have k := nodup_length_bound_from_neighbours F.nodup (x := x) (S := B i)
      (List.mem_filter.mpr ⟨hx,decide_eq_true ⟨x,hx,xi,Or.inl rfl⟩⟩)
      (fun z hz e => List.mem_filter.mpr ⟨hz,decide_eq_true ⟨x,hx,xi,Or.inr e⟩⟩)
    omega
  have sep (i : Fin 8) (hi : i ∈ labels) (j : Fin 8) (hj : j ∈ labels)
      (ij : i ≠ j) (z : Fin n) (zi : z ∈ B i) : z ∉ B j := by
    intro zj
    have h := List.mem_filter.mp zi
    obtain ⟨x,hx,xi,xz⟩ := of_decide_eq_true h.2
    obtain ⟨y,hy,yj,yz⟩ := of_decide_eq_true (List.mem_filter.mp zj).2
    exact separation_of_close_neighbourhoods sound (separates i hi j hj ij)
      hx hy xi yj z h.1 xz yz
  have total := length_disjoint_bubbles nd B (fun _ _ => F.nodup.filter _)
    (fun _ _ _ h => (List.mem_filter.mp h).1) sep
  have atLeast := sum_le_pointwise labels (fun i => 9-capAt rules i) (fun i => (B i).length)
    (fun i _ => big i)
  have size := F.size
  omega


private def firstFour (m : Nat) (wide : 4 ≤ m) : Fin 4 → Fin m := fun i => i.castLE wide

private def fiveEarTest {m : Nat} (wide : 4 ≤ m) (edge : Fin m → Fin m → Bool) : Bool :=
  let q := firstFour m wide
  let forbidden := (List.finRange 4).map q
  (List.finRange 4).any fun a => (List.finRange 4).any fun b =>
    decide (a ≠ b) && (List.finRange m).any fun x =>
      edge (q a) x && searchPath edge (fun y => edge y (q b)) 3 x forbidden

private def NoFiveEarAt (G : Graph n) (f : Fin 4 → Fin n) : Prop :=
  ∀ {x y : Fin n} {a b : Fin 4}, a ≠ b → G.Adj x (f a) → G.Adj y (f b) →
    ∀ P : G.SimplePath 3 x y, (∀ i j, P.vertex i ≠ f j) → False

private theorem AttachmentFrame.noFiveEarAt {G : Graph n} {clique : Fin 4 → Fin n}
    (A : AttachmentFrame clique) (absent : ¬ A.HasEarPath G 3) : NoFiveEarAt G clique := by
  intro x y a b ab xa yb P exterior
  apply absent
  refine ⟨x,y,a,b,ab,xa,yb,P,?_⟩
  intro i
  have all := A.partition.mem_iff.mp (List.mem_finRange (P.vertex i))
  rcases List.mem_append.mp all with hi | hi
  · exact hi
  · obtain ⟨k,_,e⟩ := List.mem_map.mp hi
    exact (exterior i k e.symm).elim

private theorem fiveEarTest_sound {G : Graph n} {m : Nat} (wide : 4 ≤ m)
    (f : Fin m → Fin n) (inj : Function.Injective f) (edge : Fin m → Fin m → Bool)
    (keep : ∀ i j, edge i j = true → G.Adj (f i) (f j))
    (absent : NoFiveEarAt G (f ∘ firstFour m wide)) (test : fiveEarTest wide edge = true) : False := by
  obtain ⟨a,_,ha⟩ := List.any_eq_true.mp test
  obtain ⟨b,_,hb⟩ := List.any_eq_true.mp ha
  obtain ⟨ne,existsX⟩ := Bool.and_eq_true_iff.mp hb
  obtain ⟨x,_,hx⟩ := List.any_eq_true.mp existsX
  obtain ⟨start,walk⟩ := Bool.and_eq_true_iff.mp hx
  let q := firstFour m wide
  obtain ⟨y,hy,P,cover⟩ := searchPath_sound f inj keep (fun y => edge y (q b)) 3 x
    ((List.finRange 4).map q) walk
  exact absent (of_decide_eq_true ne) (G.symmetric (keep _ _ start)) (keep _ _ hy) P (by
    intro i j eq
    obtain ⟨v,fresh,label⟩ := cover i
    have same := inj (label.symm.trans eq)
    exact fresh (List.mem_map.mpr ⟨j,List.mem_finRange _,same.symm⟩))

private def fiveCliqueTest {m : Nat} (edge : Fin m → Fin m → Bool) : Bool :=
  (compatibleSubsets (fun i j => edge i j && edge j i) (List.finRange m)).any
    (fun candidate => decide (5 ≤ candidate.length))

theorem compatibleSubsets_valid {α : Type} (ok : α → α → Bool) {xs : List α} (nd : xs.Nodup)
    {L : List α} (h : L ∈ compatibleSubsets ok xs) :
    L ⊆ xs ∧ L.Nodup ∧ L.Pairwise (fun a b => ok a b = true) := by
  induction xs generalizing L with
  | nil =>
    have eq : L = [] := by simpa [compatibleSubsets] using h
    subst L
    simp
  | cons x xs ih =>
    have props := List.nodup_cons.mp nd
    change L ∈ compatibleSubsets ok xs ++
      ((compatibleSubsets ok xs).filter (fun t => t.all (ok x))).map (x :: ·) at h
    rcases List.mem_append.mp h with left | right
    · obtain ⟨sub,nod,pair⟩ := ih props.2 left
      exact ⟨fun _ e => List.mem_cons_of_mem _ (sub e),nod,pair⟩
    · obtain ⟨tail,mem,rfl⟩ := List.mem_map.mp right
      obtain ⟨valid,row⟩ := List.mem_filter.mp mem
      obtain ⟨sub,nod,pair⟩ := ih props.2 valid
      exact ⟨fun v hv => (List.mem_cons.mp hv).elim (fun e => e ▸ List.mem_cons_self ..)
        (fun hv => List.mem_cons_of_mem _ (sub hv)),
        List.nodup_cons.mpr ⟨fun e => props.1 (sub e),nod⟩,
        List.pairwise_cons.mpr ⟨List.all_eq_true.mp row,pair⟩⟩

private theorem fiveCliqueTest_sound {G : Graph n} {m : Nat}
    (f : Fin m → Fin n) (inj : Function.Injective f) (edge : Fin m → Fin m → Bool)
    (keep : ∀ i j, edge i j = true → G.Adj (f i) (f j))
    (test : fiveCliqueTest edge = true) : G.ContainsClique 5 := by
  obtain ⟨L,mem,big⟩ := List.any_eq_true.mp test
  obtain ⟨_,nd,pair⟩ := compatibleSubsets_valid _ (List.nodup_finRange m) mem
  let idx (i : Fin 5) := i.castLE (of_decide_eq_true big)
  let embed (i : Fin 5) := f (inList L (idx i))
  refine ⟨embed,?_ ,?_⟩
  · intro i j same
    have eq := inList_injective L nd (inj same)
    exact Fin.ext (congrArg (fun k : Fin L.length => k.val) eq)
  · intro i j ne
    have diff : i.val ≠ j.val := fun h => ne (Fin.ext h)
    by_cases lt : i.val < j.val
    · have exactEdge := List.pairwise_iff_getElem.mp pair
        (i := i.val) (j := j.val) (idx i).isLt (idx j).isLt lt
      exact keep _ _ (Bool.and_eq_true_iff.mp exactEdge).1
    · have exactEdge := List.pairwise_iff_getElem.mp pair
        (i := j.val) (j := i.val) (idx j).isLt (idx i).isLt (by omega)
      exact keep _ _ (Bool.and_eq_true_iff.mp exactEdge).2

def extendedEdges (edge : Fin 8 → Fin 8 → Bool) (d : Nat)
    (P Q : Profile) (i j : Fin (8+d+1)) : Bool :=
  Fin.addCases (m := 8) (n := d+1) (motive := fun _ => Bool)
    (fun a => Fin.addCases (m := 8) (n := d+1) (motive := fun _ => Bool) (edge a)
      (fun b => (decide (b.val = 0) && P.contains a) || (decide (b.val = d) && Q.contains a)) j)
    (fun a => Fin.addCases (m := 8) (n := d+1) (motive := fun _ => Bool)
      (fun b => (decide (a.val = 0) && P.contains b) || (decide (a.val = d) && Q.contains b))
      (fun b => decide (a.val + 1 = b.val ∨ b.val + 1 = a.val)) j) i

def extendLabel {G : Graph n} (f : Fin 8 → Fin n)
    {d : Nat} {x y : Fin n} (P : G.SimplePath d x y) : Fin (8+d+1) → Fin n :=
  Fin.addCases (m := 8) (n := d+1) (motive := fun _ => Fin n) f P.vertex

theorem extendLabel_injective {G : Graph n} {f : Fin 8 → Fin n} (F : AttachmentFrame f)
    {d : Nat} {x y : Fin n} (P : G.SimplePath d x y) (inside : ∀ i, P.vertex i ∈ F.out) :
    Function.Injective (extendLabel f P) := by
  intro i j same
  change Fin (8+(d+1)) at i j
  induction i using Fin.addCases <;> induction j using Fin.addCases <;>
    simp only [extendLabel,Fin.addCases_left,Fin.addCases_right] at same
  · exact congrArg _ (F.injective same)
  · exact (F.fresh _ (inside _) _ same.symm).elim
  · exact (F.fresh _ (inside _) _ same).elim
  · exact congrArg _ (P.injective same)

theorem extendLabel_preserve {G : Graph n} {f : Fin 8 → Fin n}
    {d : Nat} {x y : Fin n} (P : G.SimplePath d x y)
    (edge : Fin 8 → Fin 8 → Bool) (keep : ∀ i j, edge i j = true → G.Adj (f i) (f j))
    (first last : Profile)
    (ax : ∀ i ∈ first, G.Adj x (f i)) (ay : ∀ i ∈ last, G.Adj y (f i)) :
    ∀ i j, extendedEdges edge d first last i j = true → G.Adj (extendLabel f P i) (extendLabel f P j) := by
  have attached (a : Fin 8) (b : Fin (d+1))
      (h : ((decide (b.val = 0) && first.contains a) || (decide (b.val = d) && last.contains a)) = true) :
      G.Adj (P.vertex b) (f a) := by
    rcases Bool.or_eq_true_iff.mp h with he | he
    · obtain ⟨atStart,mark⟩ := Bool.and_eq_true_iff.mp he
      have eq : b = ⟨0,Nat.succ_pos _⟩ := Fin.ext (of_decide_eq_true atStart)
      rw [eq,P.first]
      exact ax a (by simpa using mark)
    · obtain ⟨atEnd,mark⟩ := Bool.and_eq_true_iff.mp he
      have eq : b = Fin.last d := Fin.ext (of_decide_eq_true atEnd)
      rw [eq,P.last]
      exact ay a (by simpa using mark)
  have next (i j : Fin (d+1)) (step : i.val+1=j.val) : G.Adj (P.vertex i) (P.vertex j) := by
    let p : Fin d := ⟨i.val,by have := j.isLt; omega⟩
    have a : p.castSucc = i := Fin.ext rfl
    have b : p.succ = j := Fin.ext step
    exact a ▸ b ▸ P.consecutive p
  intro i j
  change Fin (8+(d+1)) at i j
  induction i using Fin.addCases <;> induction j using Fin.addCases <;>
    simp only [extendLabel,extendedEdges,Fin.addCases_left,Fin.addCases_right]
  · exact keep _ _
  · exact fun h => G.symmetric (attached _ _ h)
  · exact attached _ _
  · intro h
    rcases of_decide_eq_true h with step | step
    · exact next _ _ step
    · exact G.symmetric (next _ _ step)

private def fourEarRules (edge : Fin 8 → Fin 8 → Bool) (plainMiddle : Bool) : ProfileRules where
  allowed := (graphRules edge).allowed.filter fun P =>
    let aug := extendedEdges edge 0 P P
    (!plainMiddle || !P.contains 5 || (P.filter (fun i => decide (i ≠ 7))) == [5]) &&
      !fiveEarTest (by decide) aug && !fiveCliqueTest aug
  blocked P Q d := (graphRules edge).blocked P Q d ||
    fiveEarTest (by omega : 4 ≤ 8+d+1) (extendedEdges edge d P Q)

private theorem fourEarRules_sound {G : Graph n} {f : Fin 8 → Fin n} (F : AttachmentFrame f)
    (edge : Fin 8 → Fin 8 → Bool) (keep : ∀ i j, edge i j = true → G.Adj (f i) (f j))
    (avoid : ¬ G.ContainsC9) (noFive : ¬ G.ContainsClique 5)
    (noEar : NoFiveEarAt G (f ∘ firstFour 8 (by decide)))
    {plain : Bool}
    (middle : plain = true → ∀ x ∈ F.out, G.Adj x (f 5) →
      ∀ i, i ≠ 5 → i ≠ 7 → ¬ G.Adj x (f i)) :
    ProfileSound (G := G) F (fourEarRules edge plain) := by
  classical
  have cycle := graphRules_sound F edge keep avoid
  have coreFromPath {x y : Fin n} {d : Nat} (first last : Profile)
      (path : G.HasPathIn d x y F.out)
      (ax : ∀ i ∈ first, G.Adj x (f i)) (ay : ∀ i ∈ last, G.Adj y (f i))
      (test : fiveEarTest (by omega : 4 ≤ 8+d+1) (extendedEdges edge d first last) = true) : False := by
    obtain ⟨P,inside⟩ := path
    have eq : (extendLabel f P ∘ firstFour (8+d+1) (by omega)) = f ∘ firstFour 8 (by decide) := by
      funext i
      have h : firstFour (8+d+1) (by omega) i = (firstFour 8 (by decide) i).castAdd (d+1) := Fin.ext rfl
      simp only [Function.comp_apply]
      rw [h]
      exact Fin.addCases_left ..
    exact fiveEarTest_sound _ (extendLabel f P) (extendLabel_injective F P inside) _
      (extendLabel_preserve P edge keep first last ax ay) (eq.symm ▸ noEar) test
  have block {x y : Fin n} {d : Nat} (first last : Profile) (small : d < 7)
      (path : G.HasPathIn d x y F.out) (a : ∀ i ∈ first, G.Adj x (f i)) (b : ∀ i ∈ last, G.Adj y (f i))
      (h : (fourEarRules edge plain).blocked first last d = true) : False := by
    rcases Bool.or_eq_true_iff.mp h with bad | bad
    · exact cycle.blockMarked _ _ small path a b bad
    · exact coreFromPath first last path a b bad
  refine ⟨?_,?_ ,block⟩
  · intro x hx
    let P := externalProfile (G := G) f x
    have a := cycle.admitted x hx
    have px (i : Fin 8) (hi : i ∈ P) := (externalProfile_mem f x i).mp hi
    have plainMiddle : (!plain || !P.contains 5 || (P.filter (fun i => decide (i ≠ 7))) == [5]) = true := by
      by_cases e : plain = false
      · simp [e]
      · by_cases at5 : P.contains 5 = true
        · have rule := middle (by cases plain <;> simp_all) x hx (px 5 (by simpa using at5))
          have eq : P.filter (fun i => decide (i ≠ 7)) = [5] := by
            have nd : (P.filter (fun i => decide (i ≠ 7))).Nodup := ((List.nodup_finRange 8).filter _).filter _
            have mem (i : Fin 8) : i ∈ P.filter (fun i => decide (i ≠ 7)) ↔ i ∈ [5] := by
              simp only [List.mem_filter,List.mem_singleton,decide_eq_true_eq]
              constructor
              · rintro ⟨hi,ne⟩
                exact Classical.byContradiction (fun diff => rule i diff ne (px i hi))
              · rintro rfl
                exact ⟨by simpa using at5,by decide⟩
            have h := (List.perm_ext_iff_of_nodup nd (by simp : ([5] : Profile).Nodup)).mpr mem
            have length := h.length_eq
            cases visible : P.filter (fun i => decide (i ≠ 7)) with
            | nil =>
              rw [visible] at length
              contradiction
            | cons head tail =>
              have size : tail = [] := List.length_eq_zero_iff.mp (by
                rw [visible] at length
                simp only [List.length_cons,List.length_nil] at length
                omega)
              have only : head = 5 := by
                have exposes : head ∈ P.filter (fun i => decide (i ≠ 7)) := by rw [visible]; exact List.mem_cons_self
                exact List.mem_singleton.mp ((mem head).mp exposes)
              rw [only,size]
          rw [eq]
          simp
        · cases h : P.contains 5 <;> simp_all
    have pNoEar : fiveEarTest (by decide) (extendedEdges edge 0 P P) = false := by
      cases h : fiveEarTest (by decide) (extendedEdges edge 0 P P)
      · rfl
      · exact (coreFromPath P P ⟨Graph.SimplePath.single G x,fun _ => hx⟩ px px h).elim
    have pNoFive : fiveCliqueTest (extendedEdges edge 0 P P) = false := by
      cases h : fiveCliqueTest (extendedEdges edge 0 P P)
      · rfl
      · let T := Graph.SimplePath.single G x
        exact (noFive (fiveCliqueTest_sound (extendLabel f T) (extendLabel_injective F T (fun _ => hx)) _
          (extendLabel_preserve T _ keep P P px px) h)).elim
    exact List.mem_filter.mpr ⟨a,by
      change ( (!plain || !P.contains 5 || (P.filter (fun i => decide (i ≠ 7))) == [5]) &&
        !fiveEarTest (by decide) (extendedEdges edge 0 P P) &&
        !fiveCliqueTest (extendedEdges edge 0 P P)) = true
      simp only [plainMiddle,pNoEar,pNoFive,Bool.not_false,Bool.and_self]⟩
  · exact fun size path yes => block _ _ size path
      (fun i hi => (externalProfile_mem f _ i).mp hi)
      (fun j hj => (externalProfile_mem f _ j).mp hj) yes


def incidentCheck (edges cap deficit : Nat) : Bool :=
  (List.range 11).all (fun i =>
    let n := i + 23
    decide (edges + cap * (n-8) < incidentNeed n + deficit))

theorem incidentCheck_sound {n edges cap deficit : Nat} (lo : 23 ≤ n) (hi : n ≤ 33)
    (test : incidentCheck edges cap deficit = true) :
    edges + cap * (n-8) < incidentNeed n + deficit := by
  have mem : n-23 ∈ List.range 11 := List.mem_range.mpr (by omega)
  have h := of_decide_eq_true (List.all_eq_true.mp test _ mem)
  simpa only [Nat.sub_add_cancel lo] using h

theorem sum_map_of_nodup_subset {α : Type} [DecidableEq α] {xs ys : List α}
    (f : α → Nat) (nd : xs.Nodup) (sub : xs ⊆ ys) :
    (xs.map f).sum ≤ (ys.map f).sum := by
  induction xs generalizing ys with
  | nil => simp
  | cons a xs ih =>
    have mem : a ∈ ys := sub (List.mem_cons_self ..)
    have sub' : xs ⊆ ys.erase a := by
      intro b hb
      have ne : b ≠ a := fun eq => (List.nodup_cons.mp nd).1 (eq ▸ hb)
      exact (List.mem_erase_of_ne ne).mpr (sub (List.mem_cons_of_mem _ hb))
    have tail := ih (List.nodup_cons.mp nd).2 sub'
    rw [((List.perm_cons_erase mem).map f).sum_nat,List.map_cons,List.sum_cons,List.map_cons,List.sum_cons]
    omega

theorem sum_disjoint_bubbles {α β : Type} [DecidableEq β] {xs : List α} {R : List β}
    (nd : xs.Nodup) (b : α → List β) (score : β → Nat) (ndb : ∀ i ∈ xs, (b i).Nodup)
    (sub : ∀ i ∈ xs, b i ⊆ R)
    (sep : ∀ i ∈ xs, ∀ j ∈ xs, i ≠ j → ∀ z ∈ b i, z ∉ b j) :
    (xs.map (fun a => ((b a).map score).sum)).sum ≤ (R.map score).sum := by
  have unique : (xs.flatMap b).Nodup := by
    induction xs with
    | nil => simp
    | cons x xs ih =>
      rw [List.flatMap_cons]
      obtain ⟨outside,nd'⟩ := List.nodup_cons.mp nd
      refine List.nodup_append.mpr ⟨ndb _ (List.mem_cons_self ..),
        ih nd' (fun i hi => ndb i (List.mem_cons_of_mem _ hi))
          (fun i hi => sub i (List.mem_cons_of_mem _ hi))
          (fun i hi j hj => sep i (List.mem_cons_of_mem _ hi) j (List.mem_cons_of_mem _ hj)),?_⟩
      intro u hu v hv eq
      obtain ⟨j,jmem,wmem⟩ := List.mem_flatMap.mp hv
      have ne : x ≠ j := fun e => outside (e.symm ▸ jmem)
      exact sep x (List.mem_cons_self ..) j (List.mem_cons_of_mem _ jmem) ne u hu (eq.symm ▸ wmem)
  have eq (items : List α) : ((items.flatMap b).map score).sum =
      (items.map (fun a => ((b a).map score).sum)).sum := by
    induction items with
    | nil => rfl
    | cons a items ih => simp [List.flatMap_cons,List.map_append,List.sum_append,ih]
  rw [← eq xs]
  exact sum_map_of_nodup_subset score unique (show xs.flatMap b ⊆ R from fun z hz => by
    obtain ⟨j,hj,hz⟩ := List.mem_flatMap.mp hz
    exact sub j hj hz)

def neighbourCap (rules : ProfileRules) (P : Profile) : Nat :=
  profileCap (rules.allowed.filter (fun Q => !rules.blocked P Q 1))

def profileDeficit (rules : ProfileRules) (P : Profile) : Nat :=
  let cap := profileCap rules.allowed
  cap - P.length + (8 - P.length) * (cap - neighbourCap rules P)

def minDeficitAt (rules : ProfileRules) (i : Fin 8) : Nat :=
  ((rules.allowed.filter (fun P => P.contains i)).map (profileDeficit rules)).foldr min 100

theorem minDeficitAt_le {rules : ProfileRules} {i : Fin 8} {P : Profile}
    (mem : P ∈ rules.allowed) (touch : P.contains i = true) :
    minDeficitAt rules i ≤ profileDeficit rules P := by
  let L := (rules.allowed.filter (fun P => P.contains i)).map (profileDeficit rules)
  have h : profileDeficit rules P ∈ L := List.mem_map.mpr ⟨P,List.mem_filter.mpr ⟨mem,touch⟩,rfl⟩
  have fold_le (xs : List Nat) (y : Nat) (mem : y ∈ xs) : xs.foldr min 100 ≤ y := by
    induction xs with
    | nil => simp at mem
    | cons a xs ih =>
      change min a (xs.foldr min 100) ≤ y
      rcases List.mem_cons.mp mem with rfl | tail
      · exact Nat.min_le_left _ _
      · exact Nat.le_trans (Nat.min_le_right _ _) (ih tail)
  exact fold_le L _ h

theorem no_deficit_case {G : Graph n} {f : Fin 8 → Fin n}
    (F : AttachmentFrame f) (lo : 23 ≤ n) (hi : n ≤ 33)
    (degree : ∀ v, 8 ≤ G.degreeIn (List.finRange n) v)
    (need : incidentNeed n ≤ G.edgeCountIn (labelList f) + F.cut G)
    (edges : Nat) (coreCap : G.edgeCountIn (labelList f) ≤ edges)
    {rules : ProfileRules} (sound : ProfileSound (G := G) F rules)
    (labels : List (Fin 8)) (nd : labels.Nodup)
    (separates : ∀ i ∈ labels, ∀ j ∈ labels, i ≠ j → separated rules i j = true)
    (test : incidentCheck edges (profileCap rules.allowed) (labels.map (minDeficitAt rules)).sum = true) :
    False := by
  classical
  let cap := profileCap rules.allowed
  let R := F.out
  let P (x : Fin n) := externalProfile (G := G) f x
  let score (x : Fin n) := cap - (P x).length
  have rowCap (x : Fin n) (hx : x ∈ R) : (P x).length ≤ cap := profileCap_ge (sound.admitted x hx)
  have contacts (i : Fin 8) := exists_label_neighbour F degree i
  let x (i : Fin 8) := Classical.choose (contacts i)
  have xdata (i : Fin 8) : x i ∈ R ∧ G.Adj (x i) (f i) := Classical.choose_spec (contacts i)
  let N (i : Fin 8) := R.filter (fun z => decide (G.Adj (x i) z))
  let B (i : Fin 8) := x i :: N i
  have lower (i : Fin 8) : minDeficitAt rules i ≤ ((B i).map score).sum := by
    have h := xdata i
    have mark : (P (x i)).contains i = true := by simpa [P] using (externalProfile_mem f _ i).mpr h.2
    have low := minDeficitAt_le (sound.admitted _ h.1) mark
    have row (z : Fin n) (hz : z ∈ N i) : cap-neighbourCap rules (P (x i)) ≤ score z := by
      have b := List.mem_filter.mp hz
      have edge : G.Adj (x i) z := of_decide_eq_true b.2
      let path := Graph.SimplePath.one edge
      have notBlocked : rules.blocked (P (x i)) (P z) 1 = false := by
        cases pick : rules.blocked (P (x i)) (P z) 1
        · rfl
        · exfalso
          refine sound.block (by decide) ⟨path,?_⟩ pick
          intro j
          change (if j.val = 0 then x i else z) ∈ R
          split
          · exact h.1
          · exact b.1
      have pMem : P z ∈ rules.allowed.filter (fun Q => !rules.blocked (P (x i)) Q 1) :=
        List.mem_filter.mpr ⟨sound.admitted z b.1,by simp [notBlocked]⟩
      have capZ := profileCap_ge pMem
      change (P z).length ≤ neighbourCap rules (P (x i)) at capZ
      dsimp [score]
      omega
    have bubble := sum_at_least row
    have deg := degree (x i)
    rw [F.degree_split,← externalProfile_length] at deg
    change 8 ≤ G.degreeIn R (x i) + (P (x i)).length at deg
    have len : (N i).length = G.degreeIn R (x i) := by simp [N,Graph.degreeIn,List.countP_eq_length_filter]
    have grow := Nat.mul_le_mul_left (cap-neighbourCap rules (P (x i)))
      (show 8-(P (x i)).length ≤ (N i).length by omega)
    simp only [B,List.map_cons,List.sum_cons]
    change minDeficitAt rules i ≤ score (x i) + ((N i).map score).sum
    change minDeficitAt rules i ≤ score (x i) + (8-(P (x i)).length)*(cap-neighbourCap rules (P (x i))) at low
    rw [Nat.mul_comm (8-(P (x i)).length)] at low
    omega
  have ndB (i : Fin 8) : (B i).Nodup := List.nodup_cons.mpr
    ⟨fun h => G.loopless _ (of_decide_eq_true (List.mem_filter.mp h).2), F.nodup.filter _⟩
  have be (i : Fin 8) (z : Fin n) : z ∈ B i ↔ z = x i ∨ z ∈ R ∧ G.Adj (x i) z := by
    simp [B,N]
  have sub (i : Fin 8) : B i ⊆ R := fun z h => ((be i z).mp h).elim (· ▸ (xdata i).1) And.left
  have sep (i : Fin 8) (hi : i ∈ labels) (j : Fin 8) (hj : j ∈ labels) (ij : i ≠ j)
      (z : Fin n) (zi : z ∈ B i) : z ∉ B j := by
    intro zj
    have a := xdata i
    have b := xdata j
    exact separation_of_close_neighbourhoods sound (separates i hi j hj ij) a.1 b.1 a.2 b.2 z
      (sub i zi) (((be i z).mp zi).imp_right And.right) (((be j z).mp zj).imp_right And.right)
  have scoreSum := sum_disjoint_bubbles nd B score (fun i _ => ndB i)
    (fun i _ => sub i) sep
  have deficit := sum_le_pointwise labels (minDeficitAt rules) (fun i => ((B i).map score).sum)
    (fun i _ => lower i)
  have cutSum : (R.map (fun x => (P x).length)).sum = F.cut G := by
    unfold AttachmentFrame.cut
    congr 1
    apply List.map_congr_left
    exact fun u _ => externalProfile_length f u
  have total : (R.map score).sum + (R.map (fun x => (P x).length)).sum ≤ cap * R.length := by
    rw [← sum_add_pointwise]
    apply sum_bounded
    intro u hu
    have bound := rowCap u hu
    dsimp [score]
    omega
  rw [cutSum] at total
  have size := F.size
  have len : n-8 = R.length := by change 8 + R.length = n at size; omega
  have expected := incidentCheck_sound lo hi test
  change edges + cap * (n-8) < incidentNeed n + (labels.map (minDeficitAt rules)).sum at expected
  rw [len] at expected
  omega


private def withoutTriples (rules : ProfileRules) : ProfileRules :=
  {rules with allowed := rules.allowed.filter fun p => decide (p.length ≤ 2)}

private def tripleRule (rules : ProfileRules) : Bool :=
  decide (profileCap rules.allowed ≤ 3) &&
    rules.allowed.all (fun p => decide (p.length ≠ 3) ||
      rules.allowed.all (fun q => (q.isEmpty || rules.blocked p q 2) &&
        (decide (q.length < 2) || rules.blocked p q 1) &&
        (decide (q.length ≠ 3) || rules.blocked p q 4)))

private theorem charge_profile_triples {α : Type} (xs : List α) (p : α → Profile)
    (cap : ∀ x ∈ xs, (p x).length ≤ 3) :
    (xs.map (fun x => (p x).length)).sum + 2*(xs.filter (fun x => (p x).isEmpty)).length ≤
      2*xs.length + (xs.filter (fun x => decide ((p x).length = 3))).length := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    have a := cap x (List.mem_cons_self ..)
    have b := ih (fun v hv => cap v (List.mem_cons_of_mem _ hv))
    have localRule : (p x).length + 2*(if (p x).isEmpty then 1 else 0) ≤
        2 + (if (p x).length = 3 then 1 else 0) := by
      cases e : p x with
      | nil => decide
      | cons h tail =>
        by_cases len : tail.length = 2
        · simp only [List.length_cons,List.isEmpty_cons,Bool.false_eq_true,ite_false]
          have eq : tail.length + 1 = 3 := by omega
          rw [ite_eq_left eq]
          omega
        · have small : tail.length ≤ 1 := by
            simp only [e,List.length_cons] at a
            omega
          simp only [List.length_cons,List.isEmpty_cons,Bool.false_eq_true,ite_false]
          have ne : tail.length + 1 ≠ 3 := by omega
          rw [ite_eq_right ne]
          omega
    have filterLen (f : α → Bool) :
        ((x :: xs).filter f).length = (xs.filter f).length + (if f x then 1 else 0) := by
      cases q : f x <;> simp [q]
    rw [filterLen,filterLen,List.map_cons,List.sum_cons,List.length_cons]
    simp only [decide_eq_true_eq]
    omega

private theorem triple_reduction {G : Graph n} {f : Fin 8 → Fin n} (F : AttachmentFrame f)
    (lo : 23 ≤ n) (hi : n ≤ 33) (degree : ∀ v, 8 ≤ G.degreeIn (List.finRange n) v)
    (need : incidentNeed n ≤ G.edgeCountIn (labelList f) + F.cut G)
    (edges : Nat) (coreCap : G.edgeCountIn (labelList f) ≤ edges)
    {rules : ProfileRules} (sound : ProfileSound (G := G) F rules)
    (test : tripleRule rules = true) (budget : incidentCheck edges 2 11 = true) :
    ProfileSound (G := G) F (withoutTriples rules) := by
  classical
  let R := F.out
  let P (x : Fin n) := externalProfile (G := G) f x
  let T := R.filter (fun x => decide ((P x).length = 3))
  let Z := R.filter (fun x => (P x).isEmpty)
  let M := R.filter (fun x => decide (2 ≤ (P x).length))
  have tmem (x : Fin n) : x ∈ T ↔ x ∈ R ∧ (P x).length = 3 := by simp [T]
  have zmem (x : Fin n) : x ∈ Z ↔ x ∈ R ∧ P x = [] := by simp [Z]
  have mmem (x : Fin n) : x ∈ M ↔ x ∈ R ∧ 2 ≤ (P x).length := by simp [M]
  have tSub : T ⊆ R := fun x hx => ((tmem x).mp hx).1
  have cap (x : Fin n) (xr : x ∈ R) : (P x).length ≤ 3 :=
    Nat.le_trans (profileCap_ge (sound.admitted x xr))
      (of_decide_eq_true (Bool.and_eq_true_iff.mp test).1)
  have implies (x : Fin n) (hx : x ∈ T) (y : Fin n) (hy : y ∈ R) :
      ((P y).isEmpty = false → rules.blocked (P x) (P y) 2 = true) ∧
      (2 ≤ (P y).length → rules.blocked (P x) (P y) 1 = true) ∧
      ((P y).length = 3 → rules.blocked (P x) (P y) 4 = true) := by
    have all := (Bool.and_eq_true_iff.mp test).2
    have atx := List.all_eq_true.mp all _ (sound.admitted x (tSub hx))
    rw [decide_eq_false (fun h => h ((tmem x).mp hx).2),Bool.false_or] at atx
    have atxy := List.all_eq_true.mp atx _ (sound.admitted y hy)
    obtain ⟨ab,c⟩ := Bool.and_eq_true_iff.mp atxy
    obtain ⟨a,b⟩ := Bool.and_eq_true_iff.mp ab
    refine ⟨fun yz => ?_, fun ym => ?_, fun yt => ?_⟩
    · rwa [yz,Bool.false_or] at a
    · rwa [decide_eq_false (by omega : ¬ (P y).length < 2),Bool.false_or] at b
    · rwa [decide_eq_false (fun h => h yt),Bool.false_or] at c
  have noTwo (x : Fin n) (hx : x ∈ T) (y : Fin n) (hy : y ∈ R) (yz : y ∉ Z) :
      ¬ G.HasPathIn 2 x y R := by
    intro p
    have flag : (P y).isEmpty = false := by
      cases h : (P y).isEmpty
      · rfl
      · exact (yz (List.mem_filter.mpr ⟨hy,h⟩)).elim
    exact sound.block (by decide) p ((implies x hx y hy).1 flag)
  have noFour (x : Fin n) (hx : x ∈ T) (y : Fin n) (hy : y ∈ T) :
      ¬ G.HasPathIn 4 x y R := fun p =>
    sound.block (by decide) p ((implies x hx y (tSub hy)).2.2 ((tmem y).mp hy).2)
  have noMulti (x : Fin n) (hx : x ∈ T) (y : Fin n) (hy : y ∈ M) : ¬ G.Adj x y := by
    intro e
    let S := Graph.SimplePath.one e
    apply sound.block (d := 1) (x := x) (y := y) (by decide) ⟨S,?_⟩
      ((implies x hx y ((mmem y).mp hy).1).2.1 ((mmem y).mp hy).2)
    intro i
    change (if i.val = 0 then x else y) ∈ R
    split
    · exact tSub hx
    · exact ((mmem y).mp hy).1
  have pick (x : Fin n) (hx : x ∈ T) : ∃ y ∈ R, y ∉ T ∧ G.Adj x y ∧ 7 ≤ G.degreeIn R y := by
    have h := degree x
    rw [F.degree_split,← externalProfile_length] at h
    change 8 ≤ G.degreeIn F.out x + (P x).length at h
    have big := ((tmem x).mp hx).2
    obtain ⟨y,hy,e,_⟩ := G.neighbour_outside_given_list F.nodup [] (x := x) (by
      change 0 < G.degreeIn F.out x
      omega)
    have nm : y ∉ M := fun ym => noMulti x hx y ym e
    have bound : (P y).length ≤ 1 := by
      by_cases enough : 2 ≤ (P y).length
      · exact (nm ((mmem y).mpr ⟨hy,enough⟩)).elim
      · omega
    have deg := degree y
    rw [F.degree_split,← externalProfile_length] at deg
    change 8 ≤ G.degreeIn R y + (P y).length at deg
    exact ⟨y,hy,fun yt => nm ((mmem y).mpr ⟨hy,by have := ((tmem y).mp yt).2; omega⟩),e,by omega⟩
  have voids := G.six_empty_neighbours_per_multiple F.nodup (F.nodup.filter _)
    tSub (show Z ⊆ R from fun x hx => ((zmem x).mp hx).1) (by
      intro x hx hz
      have a := ((tmem x).mp hx).2
      simp [((zmem x).mp hz).2] at a)
    pick noTwo noFour
  change 6 * T.length ≤ Z.length at voids
  have charge := charge_profile_triples R P cap
  have sums : (R.map (fun x => (P x).length)).sum = F.cut G := by
    unfold AttachmentFrame.cut
    congr 1
    apply List.map_congr_left
    exact fun x _ => externalProfile_length f x
  rw [sums] at charge
  change F.cut G + 2*Z.length ≤ 2*R.length + T.length at charge
  have empty : T = [] := by
    have size := F.size
    change 8 + R.length = n at size
    have h := incidentCheck_sound lo hi budget
    exact List.length_eq_zero_iff.mp (by omega)
  refine ⟨?_, sound.block, sound.blockMarked⟩
  intro x hx
  apply List.mem_filter.mpr
  refine ⟨sound.admitted x hx, decide_eq_true ?_⟩
  change (P x).length ≤ 2
  have top := cap x hx
  by_cases e : (P x).length = 3
  · have mem := (tmem x).mpr ⟨hx,e⟩
    simp [empty] at mem
  · omega


private structure FourKernel where
  rows : List Nat
  chords : Nat
  short : Bool
  deriving DecidableEq

private def kernelRow (K : FourKernel) (i : Fin 4) := K.rows[i.val]?.getD 0

private def kernelInner (short : Bool) (chords : Nat) (i j : Fin 4) : Bool :=
  let a := min i.val j.val
  let b := max i.val j.val
  if short then
    decide ((a=0 ∧ b=1) ∨ (a=1 ∧ b=2) ∨ (a=1 ∧ b=3)) ||
      (decide (a=0 ∧ b=2) && chords.testBit 0)
  else
    decide (a+1=b) || (decide (a=0 ∧ b=2) && chords.testBit 0) ||
      (decide (a=0 ∧ b=3) && chords.testBit 1) ||
      (decide (a=1 ∧ b=3) && chords.testBit 2)

private def kernelEdge (K : FourKernel) (i j : Fin 8) : Bool :=
  Fin.addCases (m := 4) (n := 4) (motive := fun _ => Bool)
    (fun a => Fin.addCases (m := 4) (n := 4) (motive := fun _ => Bool)
      (fun b => decide (a ≠ b)) (fun b => (kernelRow K a).testBit b.val) j)
    (fun a => Fin.addCases (m := 4) (n := 4) (motive := fun _ => Bool)
      (fun b => (kernelRow K b).testBit a.val) (kernelInner K.short K.chords a) j) i

private def kernelWeight (K : FourKernel) : Nat :=
  (edgePairs 8).countP (fun e => kernelEdge K e.1 e.2)

private def kernelAdmissible (K : FourKernel) : Bool :=
  let c := if K.short then 2 else 3
  (List.range 4).all (fun i => decide (K.rows.countP (fun row => row.testBit i) ≤ 3)) &&
    decide (0 < K.rows.countP (fun row => row.testBit 0)) &&
    decide (0 < K.rows.countP (fun row => row.testBit c)) &&
    decide (2 ≤ K.rows.countP (fun row => row.testBit 0 || row.testBit c))

private def kernelCensusHead (short : Bool) (head : Nat) : List FourKernel :=
  let bound := if short then 8 else 16
  (sortedMasks bound 3 head).flatMap fun tail =>
    (((List.range (if short then 2 else 8)).map fun chords =>
      {rows := head :: tail,chords,short : FourKernel}).filter kernelAdmissible)

private def bitMask4 (p : Fin 4 → Bool) :=
  (if p 0 then 1 else 0) + (if p 1 then 2 else 0) + (if p 2 then 4 else 0) + (if p 3 then 8 else 0)

private theorem bitMask4_lt (p : Fin 4 → Bool) : bitMask4 p < 16 := by
  unfold bitMask4
  split <;> split <;> split <;> split <;> decide

private theorem bitMask4_lt_of_last_false (p : Fin 4 → Bool) (h : p 3 = false) : bitMask4 p < 8 := by
  unfold bitMask4
  rw [h]
  split <;> split <;> split <;> decide

private theorem bitMask4_bit (p : Fin 4 → Bool) (i : Fin 4) : (bitMask4 p).testBit i.val = p i := by
  have all : ∀ i : Fin 4, i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by decide
  rcases all i with rfl | rfl | rfl | rfl <;>
    cases p0 : p 0 <;> cases p1 : p 1 <;> cases p2 : p 2 <;> cases p3 : p 3 <;>
    simp [bitMask4,p0,p1,p2,p3] <;> decide

private def kernelRule (K : FourKernel) : ProfileRules :=
  if K.short then fourEarRules (kernelEdge K) true else graphRules (kernelEdge K)

def separatesList (rules : ProfileRules) (labels : List (Fin 8)) : Bool :=
  decide labels.Nodup &&
    labels.all (fun i => labels.all (fun j => i == j || separated rules i j))

theorem separatesList_sound {rules : ProfileRules} {labels : List (Fin 8)}
    (yes : separatesList rules labels = true) :
    labels.Nodup ∧ ∀ i ∈ labels, ∀ j ∈ labels, i ≠ j → separated rules i j = true := by
  obtain ⟨nd,all⟩ := Bool.and_eq_true_iff.mp yes
  refine ⟨of_decide_eq_true nd,fun i hi j hj ne => ?_⟩
  have k := List.all_eq_true.mp (List.all_eq_true.mp all i hi) j hj
  rwa [show (i == j) = false by simp [ne],Bool.false_or] at k

private inductive KernelProof where
  | separated (labels : List (Fin 8))
  | deficit (labels : List (Fin 8))
  | triple (labels : List (Fin 8))

private def ruleCheck (rules : ProfileRules) (edges : Nat) (proof : KernelProof) : Bool :=
  match proof with
  | .separated labels => separatesList rules labels &&
      decide (25 < (labels.map (fun i => 9-capAt rules i)).sum)
  | .deficit labels => separatesList rules labels &&
      incidentCheck edges (profileCap rules.allowed) (labels.map (minDeficitAt rules)).sum
  | .triple labels =>
      let reduced := withoutTriples rules
      tripleRule rules && incidentCheck edges 2 11 && separatesList reduced labels &&
        incidentCheck edges (profileCap reduced.allowed) (labels.map (minDeficitAt reduced)).sum

private theorem ruleCheck_sound {G : Graph n} {f : Fin 8 → Fin n} (F : AttachmentFrame f)
    (lo : 23 ≤ n) (hi : n ≤ 33) (degree : ∀ v, 8 ≤ G.degreeIn (List.finRange n) v)
    (need : incidentNeed n ≤ G.edgeCountIn (labelList f) + F.cut G)
    (edges : Nat) (coreCap : G.edgeCountIn (labelList f) ≤ edges)
    {rules : ProfileRules} (sound : ProfileSound (G := G) F rules) (proof : KernelProof)
    (test : ruleCheck rules edges proof = true) : False := by
  cases proof with
  | separated labels =>
    obtain ⟨sep,large⟩ := Bool.and_eq_true_iff.mp test
    obtain ⟨nd,h⟩ := separatesList_sound sep
    exact no_neighbourhood_size_case F hi degree sound labels nd h (of_decide_eq_true large)
  | deficit labels =>
    obtain ⟨sep,small⟩ := Bool.and_eq_true_iff.mp test
    obtain ⟨nd,h⟩ := separatesList_sound sep
    exact no_deficit_case F lo hi degree need edges coreCap sound labels nd h small
  | triple labels =>
    obtain ⟨a,finite⟩ := Bool.and_eq_true_iff.mp test
    obtain ⟨b,sep⟩ := Bool.and_eq_true_iff.mp a
    obtain ⟨triple,charge⟩ := Bool.and_eq_true_iff.mp b
    have reduced := triple_reduction F lo hi degree need edges coreCap sound triple charge
    obtain ⟨nd,h⟩ := separatesList_sound sep
    exact no_deficit_case F lo hi degree need edges coreCap reduced labels nd h finite

/-- Finite proofs for a core can be checked on a subgraph and with an upper
bound on the edge count of its host. -/
private structure KernelCertificate where
  seed : FourKernel
  bound : Nat
  proof : KernelProof

def containsMask (small big : Nat) : Bool := (small &&& big) == small

theorem containsMask_bit {a b : Nat} (yes : containsMask a b = true) (i : Nat)
    (set : a.testBit i = true) : b.testBit i = true := by
  have eq : a &&& b = a := eq_of_beq yes
  have q := congrArg (fun k => k.testBit i) eq
  rwa [Nat.testBit_and,set,Bool.true_and] at q

private def includesCore (sub host : FourKernel) : Bool :=
  containsMask sub.chords host.chords &&
    (List.finRange 4).all (fun i => containsMask (kernelRow sub i) (kernelRow host i))

private theorem includesCore_sound {sub host : FourKernel} (mode : sub.short = host.short)
    (inc : includesCore sub host = true) (i j : Fin 8) (he : kernelEdge sub i j = true) :
    kernelEdge host i j = true := by
  obtain ⟨chord,rows⟩ := Bool.and_eq_true_iff.mp inc
  have row (i r : Fin 4) (h : (kernelRow sub i).testBit r.val = true) :
      (kernelRow host i).testBit r.val = true :=
    containsMask_bit (List.all_eq_true.mp rows i (List.mem_finRange _)) r.val h
  change Fin (4+4) at i j
  induction i using Fin.addCases <;> induction j using Fin.addCases <;>
    simp only [kernelEdge,Fin.addCases_left,Fin.addCases_right] at he ⊢
  · exact he
  · exact row _ _ he
  · exact row _ _ he
  · rw [mode] at he
    unfold kernelInner at he ⊢
    cases hs : host.short <;> simp only [hs, Bool.false_eq_true, ite_true, ite_false,
      Bool.or_eq_true,Bool.and_eq_true] at he ⊢
    · rcases he with ((base | p) | p) | p
      · exact Or.inl (Or.inl (Or.inl base))
      · exact Or.inl (Or.inl (Or.inr ⟨p.1,containsMask_bit chord 0 p.2⟩))
      · exact Or.inl (Or.inr ⟨p.1,containsMask_bit chord 1 p.2⟩)
      · exact Or.inr ⟨p.1,containsMask_bit chord 2 p.2⟩
    · exact he.imp id (fun e => ⟨e.1,containsMask_bit chord 0 e.2⟩)

private def kernelCoverage (host : FourKernel) (C : KernelCertificate) : Bool :=
  decide (host.short = C.seed.short) && decide (C.bound = 28 ∨ kernelWeight host ≤ C.bound) &&
    includesCore C.seed host

private theorem kernel_coverage_sound {host : FourKernel} {C : KernelCertificate}
    (ok : kernelCoverage host C = true) :
    host.short = C.seed.short ∧ kernelWeight host ≤ C.bound ∧
      ∀ i j, kernelEdge C.seed i j = true → kernelEdge host i j = true := by
  obtain ⟨cond,inc⟩ := Bool.and_eq_true_iff.mp ok
  obtain ⟨mode,h⟩ := Bool.and_eq_true_iff.mp cond
  have same : host.short = C.seed.short := of_decide_eq_true mode
  have bound : kernelWeight host ≤ C.bound := by
    rcases of_decide_eq_true h with eq | bound
    · rw [eq]
      exact Nat.le_trans List.countP_le_length (show (edgePairs 8).length ≤ 28 by decide)
    · exact bound
  exact ⟨same,bound,includesCore_sound same.symm inc⟩

/-- Coverage data derived from the archived search. Entries are checked
against their host before any graph argument uses them. -/
private def fiveCertificates : Array KernelCertificate := #[
  ⟨⟨[0, 0, 1, 8], 0, false⟩, 14, .triple [0]⟩,
  ⟨⟨[0, 0, 8, 9], 0, false⟩, 14, .triple [0]⟩,
  ⟨⟨[0, 1, 2, 8], 0, false⟩, 28, .separated [0, 1, 2, 4, 6]⟩,
  ⟨⟨[0, 1, 4, 8], 0, false⟩, 28, .separated [0, 2, 3, 5, 7]⟩,
  ⟨⟨[0, 1, 8, 8], 0, false⟩, 14, .triple [0]⟩,
  ⟨⟨[1, 2, 2, 8], 0, false⟩, 28, .separated [0, 1, 2, 4, 6]⟩,
  ⟨⟨[1, 2, 4, 8], 0, false⟩, 28, .separated [0, 1, 2, 3, 4, 7]⟩,
  ⟨⟨[1, 2, 8, 8], 0, false⟩, 28, .separated [0, 1, 2, 3, 4, 6]⟩,
  ⟨⟨[1, 4, 4, 8], 0, false⟩, 28, .separated [1, 2, 3, 5, 7]⟩,
  ⟨⟨[1, 4, 8, 8], 0, false⟩, 28, .separated [0, 1, 2, 3, 4, 7]⟩,
  ⟨⟨[1, 8, 8, 8], 0, false⟩, 14, .triple [1]⟩,
  ⟨⟨[1, 8, 8, 8], 3, false⟩, 28, .separated [0, 1, 2, 3, 4, 5]⟩,
  ⟨⟨[1, 8, 8, 8], 6, false⟩, 28, .separated [0, 1, 2, 3, 4, 6]⟩,
  ⟨⟨[1, 8, 8, 9], 1, false⟩, 28, .separated [0, 1, 2, 3, 5, 6, 7]⟩,
  ⟨⟨[0, 0, 3, 9], 5, false⟩, 28, .separated [0, 1, 2, 4, 5, 6, 7]⟩,
  ⟨⟨[1, 8, 8, 9], 2, false⟩, 28, .separated [0, 1, 2, 3, 4, 5]⟩,
  ⟨⟨[0, 0, 13, 14], 0, false⟩, 28, .separated [0, 1, 4, 5, 6, 7]⟩,
  ⟨⟨[0, 0, 3, 9], 3, false⟩, 28, .separated [0, 1, 2, 4, 5, 6, 7]⟩,
  ⟨⟨[1, 8, 8, 9], 4, false⟩, 28, .separated [0, 1, 2, 3, 4, 5, 6]⟩,
  ⟨⟨[1, 8, 8, 10], 1, false⟩, 28, .separated [0, 1, 2, 3, 4, 5, 6, 7]⟩,
  ⟨⟨[1, 8, 8, 10], 2, false⟩, 28, .separated [0, 1, 2, 3, 4, 6]⟩,
  ⟨⟨[1, 8, 8, 10], 4, false⟩, 28, .separated [0, 1, 2, 3, 4, 6]⟩,
  ⟨⟨[0, 0, 13, 13], 0, false⟩, 28, .separated [0, 1, 2, 4, 7]⟩,
  ⟨⟨[0, 1, 1, 8], 7, false⟩, 28, .separated [0, 1, 2, 3, 5, 6, 7]⟩,
  ⟨⟨[0, 0, 3, 8], 7, false⟩, 28, .separated [0, 1, 3, 4, 5, 6, 7]⟩,
  ⟨⟨[1, 8, 8, 11], 0, false⟩, 28, .separated [0, 1, 2, 3, 4, 5, 6]⟩,
  ⟨⟨[1, 8, 8, 12], 1, false⟩, 28, .separated [0, 1, 2, 3, 4, 5, 7]⟩,
  ⟨⟨[0, 1, 1, 9], 3, false⟩, 28, .separated [0, 1, 2, 3, 5, 7]⟩,
  ⟨⟨[1, 8, 8, 12], 2, false⟩, 28, .separated [0, 1, 2, 3, 4, 5, 7]⟩,
  ⟨⟨[0, 1, 1, 9], 5, false⟩, 28, .separated [0, 1, 2, 3, 5, 6, 7]⟩,
  ⟨⟨[0, 1, 1, 9], 6, false⟩, 28, .separated [0, 1, 2, 3, 5, 6]⟩,
  ⟨⟨[1, 8, 8, 12], 4, false⟩, 28, .separated [0, 1, 2, 3, 4, 6, 7]⟩,
  ⟨⟨[1, 8, 8, 13], 0, false⟩, 28, .separated [0, 1, 2, 3, 4, 5, 7]⟩,
  ⟨⟨[0, 0, 12, 15], 0, false⟩, 28, .separated [0, 1, 4, 5, 6, 7]⟩,
  ⟨⟨[0, 1, 1, 10], 3, false⟩, 28, .separated [0, 1, 2, 3, 5, 7]⟩,
  ⟨⟨[1, 8, 8, 14], 0, false⟩, 28, .separated [0, 1, 2, 3, 4, 6, 7]⟩,
  ⟨⟨[0, 1, 1, 10], 5, false⟩, 28, .separated [0, 1, 2, 3, 5, 6, 7]⟩,
  ⟨⟨[0, 1, 1, 10], 6, false⟩, 28, .separated [0, 1, 2, 3, 5, 6]⟩,
  ⟨⟨[1, 8, 9, 9], 0, false⟩, 28, .separated [0, 1, 2, 3, 4, 5]⟩,
  ⟨⟨[0, 1, 1, 11], 1, false⟩, 28, .separated [0, 1, 2, 4, 5, 7]⟩,
  ⟨⟨[0, 1, 1, 11], 2, false⟩, 28, .separated [0, 1, 2, 3, 5]⟩,
  ⟨⟨[0, 1, 1, 11], 4, false⟩, 28, .separated [0, 1, 2, 4, 5, 6]⟩,
  ⟨⟨[1, 8, 9, 10], 0, false⟩, 28, .separated [0, 1, 2, 3, 4, 5, 6]⟩,
  ⟨⟨[0, 0, 12, 13], 4, false⟩, 28, .separated [0, 1, 2, 4, 6, 7]⟩,
  ⟨⟨[1, 8, 9, 12], 0, false⟩, 28, .separated [0, 1, 2, 3, 4, 5, 7]⟩,
  ⟨⟨[0, 1, 1, 12], 3, false⟩, 28, .separated [0, 1, 2, 3, 5, 7]⟩,
  ⟨⟨[0, 0, 12, 13], 2, false⟩, 28, .separated [0, 1, 2, 4, 5, 7]⟩,
  ⟨⟨[0, 1, 1, 12], 5, false⟩, 28, .separated [0, 1, 2, 3, 5, 6, 7]⟩,
  ⟨⟨[0, 1, 1, 12], 6, false⟩, 28, .separated [0, 1, 2, 3, 5, 6, 7]⟩,
  ⟨⟨[0, 0, 12, 13], 1, false⟩, 28, .separated [0, 1, 2, 4, 5, 7]⟩,
  ⟨⟨[1, 8, 10, 10], 0, false⟩, 28, .separated [0, 1, 2, 3, 4, 6]⟩,
  ⟨⟨[0, 1, 1, 13], 1, false⟩, 28, .separated [0, 1, 2, 5, 7]⟩,
  ⟨⟨[0, 1, 1, 13], 2, false⟩, 28, .separated [0, 1, 2, 3, 5, 7]⟩,
  ⟨⟨[0, 1, 1, 13], 4, false⟩, 28, .separated [0, 1, 2, 4, 5, 6, 7]⟩,
  ⟨⟨[1, 8, 10, 12], 0, false⟩, 28, .separated [0, 1, 2, 3, 4, 6, 7]⟩,
  ⟨⟨[0, 1, 1, 14], 1, false⟩, 28, .separated [0, 1, 2, 4, 5, 7]⟩,
  ⟨⟨[0, 1, 1, 14], 2, false⟩, 28, .separated [0, 1, 2, 3, 5, 7]⟩,
  ⟨⟨[0, 1, 1, 14], 4, false⟩, 28, .separated [0, 1, 2, 4, 5, 6, 7]⟩,
  ⟨⟨[0, 1, 1, 15], 0, false⟩, 28, .separated [0, 1, 2, 4, 5, 7]⟩,
  ⟨⟨[1, 8, 12, 12], 0, false⟩, 28, .separated [0, 1, 2, 3, 4, 7]⟩,
  ⟨⟨[2, 2, 3, 8], 1, false⟩, 28, .separated [0, 1, 2, 3, 4, 5, 7]⟩,
  ⟨⟨[5, 8, 8, 8], 4, false⟩, 28, .separated [1, 2, 3, 4, 5, 6]⟩,
  ⟨⟨[5, 8, 8, 9], 0, false⟩, 28, .separated [0, 1, 2, 3, 4, 5, 7]⟩,
  ⟨⟨[2, 2, 3, 8], 2, false⟩, 28, .separated [0, 1, 2, 3, 4, 6]⟩,
  ⟨⟨[0, 0, 1, 15], 4, false⟩, 28, .separated [0, 1, 2, 4, 6, 7]⟩,
  ⟨⟨[2, 2, 3, 8], 4, false⟩, 28, .separated [0, 1, 3, 4, 6, 7]⟩,
  ⟨⟨[2, 2, 3, 9], 0, false⟩, 28, .separated [0, 1, 2, 4, 6, 7]⟩,
  ⟨⟨[5, 8, 8, 10], 0, false⟩, 28, .separated [0, 1, 2, 3, 4, 6]⟩,
  ⟨⟨[2, 2, 3, 12], 0, false⟩, 28, .separated [0, 1, 2, 4, 6, 7]⟩,
  ⟨⟨[2, 2, 5, 8], 1, false⟩, 28, .separated [0, 1, 2, 3, 4, 5, 7]⟩,
  ⟨⟨[2, 2, 5, 8], 2, false⟩, 28, .separated [0, 1, 2, 3, 4, 6]⟩,
  ⟨⟨[0, 0, 1, 15], 2, false⟩, 28, .separated [0, 1, 2, 4, 5, 7]⟩,
  ⟨⟨[2, 2, 5, 8], 4, false⟩, 28, .separated [0, 1, 3, 4, 6, 7]⟩,
  ⟨⟨[0, 0, 11, 14], 0, false⟩, 28, .separated [0, 1, 4, 5, 6, 7]⟩,
  ⟨⟨[2, 2, 5, 9], 0, false⟩, 28, .separated [0, 1, 2, 4, 6, 7]⟩,
  ⟨⟨[2, 2, 5, 10], 0, false⟩, 28, .separated [0, 1, 2, 4, 6]⟩,
  ⟨⟨[2, 2, 5, 12], 0, false⟩, 28, .separated [0, 1, 2, 4, 6, 7]⟩,
  ⟨⟨[0, 0, 1, 15], 1, false⟩, 28, .separated [0, 1, 2, 4, 5, 7]⟩,
  ⟨⟨[2, 2, 7, 8], 0, false⟩, 28, .separated [0, 1, 2, 4, 6]⟩,
  ⟨⟨[2, 2, 8, 9], 1, false⟩, 28, .separated [0, 1, 2, 3, 4, 5, 6, 7]⟩,
  ⟨⟨[2, 2, 8, 9], 2, false⟩, 28, .separated [0, 1, 2, 3, 4, 6]⟩,
  ⟨⟨[0, 0, 11, 13], 0, false⟩, 28, .separated [0, 1, 4, 5, 6, 7]⟩,
  ⟨⟨[2, 2, 8, 9], 4, false⟩, 28, .separated [0, 1, 2, 4, 6, 7]⟩,
  ⟨⟨[2, 2, 8, 11], 0, false⟩, 28, .separated [0, 1, 2, 4, 6, 7]⟩,
  ⟨⟨[2, 2, 8, 13], 0, false⟩, 28, .separated [0, 1, 2, 4, 6, 7]⟩,
  ⟨⟨[0, 0, 11, 12], 4, false⟩, 28, .separated [0, 1, 3, 4, 6, 7]⟩,
  ⟨⟨[2, 2, 9, 9], 0, false⟩, 28, .separated [0, 1, 2, 4, 6, 7]⟩,
  ⟨⟨[0, 0, 11, 12], 2, false⟩, 28, .separated [0, 1, 2, 4, 5, 6, 7]⟩,
  ⟨⟨[5, 8, 8, 12], 0, false⟩, 28, .separated [0, 1, 2, 3, 4, 7]⟩,
  ⟨⟨[0, 0, 11, 12], 1, false⟩, 28, .separated [0, 1, 3, 4, 5, 7]⟩,
  ⟨⟨[2, 2, 9, 10], 0, false⟩, 28, .separated [0, 1, 3, 4, 6, 7]⟩,
  ⟨⟨[2, 2, 9, 12], 0, false⟩, 28, .separated [0, 1, 2, 4, 6, 7]⟩,
  ⟨⟨[0, 0, 11, 11], 0, false⟩, 28, .separated [0, 1, 2, 4, 7]⟩,
  ⟨⟨[0, 0, 3, 9], 6, false⟩, 28, .separated [0, 1, 2, 4, 5, 6]⟩,
  ⟨⟨[0, 0, 10, 15], 0, false⟩, 28, .separated [0, 1, 4, 5, 6]⟩,
  ⟨⟨[0, 0, 1, 14], 6, false⟩, 28, .separated [0, 1, 2, 4, 5, 6, 7]⟩,
  ⟨⟨[0, 0, 1, 14], 5, false⟩, 28, .separated [0, 1, 2, 4, 5, 6, 7]⟩,
  ⟨⟨[0, 0, 10, 13], 4, false⟩, 28, .separated [0, 1, 2, 4, 6, 7]⟩,
  ⟨⟨[0, 0, 1, 14], 3, false⟩, 28, .separated [0, 1, 2, 4, 5, 7]⟩,
  ⟨⟨[2, 3, 8, 8], 1, false⟩, 28, .separated [0, 1, 2, 3, 4, 5, 6, 7]⟩,
  ⟨⟨[0, 0, 10, 13], 2, false⟩, 28, .separated [0, 1, 2, 4, 5, 6]⟩,
  ⟨⟨[0, 0, 10, 13], 1, false⟩, 28, .separated [0, 1, 2, 4, 5, 7]⟩,
  ⟨⟨[2, 3, 8, 8], 2, false⟩, 28, .separated [0, 1, 2, 3, 4, 6]⟩,
  ⟨⟨[2, 3, 8, 8], 4, false⟩, 28, .separated [0, 1, 2, 3, 4, 6]⟩,
  ⟨⟨[2, 3, 8, 9], 0, false⟩, 28, .separated [0, 1, 2, 3, 4, 5, 6]⟩,
  ⟨⟨[0, 0, 10, 11], 4, false⟩, 28, .separated [0, 1, 2, 4, 6, 7]⟩,
  ⟨⟨[2, 3, 8, 10], 0, false⟩, 28, .separated [0, 1, 2, 3, 4, 6]⟩,
  ⟨⟨[6, 8, 8, 9], 0, false⟩, 28, .separated [0, 1, 2, 3, 4, 6, 7]⟩,
  ⟨⟨[0, 0, 10, 11], 2, false⟩, 28, .separated [0, 1, 2, 4, 5, 6]⟩,
  ⟨⟨[0, 0, 10, 11], 1, false⟩, 28, .separated [0, 1, 2, 4, 5, 7]⟩,
  ⟨⟨[2, 3, 8, 12], 0, false⟩, 28, .separated [0, 1, 2, 3, 4, 6, 7]⟩,
  ⟨⟨[2, 4, 5, 8], 1, false⟩, 28, .separated [0, 1, 2, 3, 4, 5, 7]⟩,
  ⟨⟨[0, 0, 1, 13], 6, false⟩, 28, .separated [0, 1, 2, 4, 5, 6, 7]⟩,
  ⟨⟨[2, 4, 5, 8], 2, false⟩, 28, .separated [0, 1, 2, 3, 4, 5, 6, 7]⟩,
  ⟨⟨[2, 4, 5, 8], 4, false⟩, 28, .separated [0, 1, 2, 3, 4, 6, 7]⟩,
  ⟨⟨[0, 0, 1, 13], 5, false⟩, 28, .separated [0, 1, 2, 4, 5, 6, 7]⟩,
  ⟨⟨[2, 4, 5, 9], 0, false⟩, 28, .separated [0, 1, 2, 3, 4, 5, 7]⟩,
  ⟨⟨[0, 0, 9, 15], 0, false⟩, 28, .separated [0, 1, 4, 5, 6, 7]⟩,
  ⟨⟨[2, 4, 5, 10], 0, false⟩, 28, .separated [0, 1, 2, 3, 4, 7]⟩,
  ⟨⟨[2, 4, 5, 12], 0, false⟩, 28, .separated [0, 1, 2, 3, 4, 7]⟩,
  ⟨⟨[2, 4, 7, 8], 0, false⟩, 28, .separated [0, 1, 2, 3, 4, 7]⟩,
  ⟨⟨[0, 0, 9, 14], 4, false⟩, 28, .separated [0, 1, 3, 4, 6, 7]⟩,
  ⟨⟨[0, 0, 9, 14], 2, false⟩, 28, .separated [0, 1, 2, 4, 5, 6, 7]⟩,
  ⟨⟨[0, 0, 9, 14], 1, false⟩, 28, .separated [0, 1, 2, 4, 5, 7]⟩,
  ⟨⟨[2, 4, 8, 9], 1, false⟩, 28, .separated [0, 1, 2, 3, 4, 5, 6, 7]⟩,
  ⟨⟨[2, 4, 8, 9], 2, false⟩, 28, .separated [0, 1, 2, 3, 4, 5, 6, 7]⟩,
  ⟨⟨[2, 4, 8, 9], 4, false⟩, 28, .separated [0, 1, 2, 3, 4, 6, 7]⟩,
  ⟨⟨[0, 0, 9, 13], 4, false⟩, 28, .separated [0, 1, 2, 4, 6, 7]⟩,
  ⟨⟨[2, 4, 8, 11], 0, false⟩, 28, .separated [0, 1, 2, 3, 4, 6, 7]⟩,
  ⟨⟨[0, 0, 9, 13], 2, false⟩, 28, .separated [0, 1, 2, 4, 5, 7]⟩,
  ⟨⟨[0, 0, 9, 13], 1, false⟩, 28, .separated [0, 1, 2, 4, 5, 7]⟩,
  ⟨⟨[2, 4, 8, 13], 0, false⟩, 28, .separated [0, 1, 2, 3, 4, 6, 7]⟩,
  ⟨⟨[0, 0, 9, 12], 6, false⟩, 28, .separated [0, 1, 2, 4, 5, 6, 7]⟩,
  ⟨⟨[0, 0, 1, 13], 3, false⟩, 28, .separated [0, 1, 2, 5, 6, 7]⟩,
  ⟨⟨[0, 0, 9, 12], 5, false⟩, 28, .separated [0, 1, 2, 4, 5, 6, 7]⟩,
  ⟨⟨[0, 0, 9, 12], 3, false⟩, 28, .separated [0, 1, 2, 4, 5, 7]⟩,
  ⟨⟨[5, 8, 8, 8], 2, false⟩, 28, .separated [0, 1, 2, 3, 4]⟩,
  ⟨⟨[2, 4, 9, 9], 0, false⟩, 28, .separated [0, 1, 2, 3, 4, 5, 6, 7]⟩,
  ⟨⟨[2, 4, 9, 10], 0, false⟩, 28, .separated [0, 1, 2, 3, 4, 6, 7]⟩,
  ⟨⟨[2, 4, 9, 12], 0, false⟩, 28, .separated [0, 1, 2, 3, 4, 6, 7]⟩,
  ⟨⟨[0, 0, 9, 11], 4, false⟩, 28, .separated [0, 1, 2, 4, 6, 7]⟩,
  ⟨⟨[0, 0, 9, 11], 2, false⟩, 28, .separated [0, 1, 2, 4, 5, 6]⟩,
  ⟨⟨[0, 0, 9, 11], 1, false⟩, 28, .separated [0, 1, 2, 4, 5, 7]⟩,
  ⟨⟨[0, 0, 9, 10], 6, false⟩, 28, .separated [0, 1, 3, 4, 5, 6]⟩,
  ⟨⟨[0, 0, 9, 10], 5, false⟩, 28, .separated [0, 1, 2, 4, 5, 6, 7]⟩,
  ⟨⟨[0, 0, 9, 10], 3, false⟩, 28, .separated [0, 1, 2, 4, 5, 6, 7]⟩,
  ⟨⟨[0, 0, 9, 9], 6, false⟩, 28, .separated [0, 1, 2, 4, 5, 6]⟩,
  ⟨⟨[0, 0, 9, 9], 5, false⟩, 28, .separated [0, 2, 4, 5, 6]⟩,
  ⟨⟨[0, 0, 9, 9], 3, false⟩, 28, .separated [0, 1, 2, 5, 6, 7]⟩,
  ⟨⟨[2, 5, 8, 8], 1, false⟩, 28, .separated [0, 1, 2, 3, 4, 5, 6, 7]⟩,
  ⟨⟨[2, 5, 8, 8], 2, false⟩, 28, .separated [0, 1, 2, 3, 4, 6]⟩,
  ⟨⟨[0, 0, 8, 15], 4, false⟩, 28, .separated [0, 1, 2, 4, 6, 7]⟩,
  ⟨⟨[2, 5, 8, 8], 4, false⟩, 28, .separated [0, 1, 2, 3, 4, 6]⟩,
  ⟨⟨[0, 0, 8, 15], 2, false⟩, 28, .separated [0, 1, 2, 4, 5, 6]⟩,
  ⟨⟨[0, 0, 8, 15], 1, false⟩, 28, .separated [0, 1, 2, 4, 5, 7]⟩,
  ⟨⟨[2, 5, 8, 9], 0, false⟩, 28, .separated [0, 1, 2, 3, 4, 5, 6, 7]⟩,
  ⟨⟨[0, 0, 1, 12], 7, false⟩, 28, .separated [0, 1, 2, 4, 5, 6, 7]⟩,
  ⟨⟨[0, 0, 8, 13], 6, false⟩, 28, .separated [0, 1, 2, 4, 5, 6]⟩,
  ⟨⟨[1, 1, 9, 12], 0, false⟩, 28, .separated [0, 1, 2, 3, 4, 5, 7]⟩,
  ⟨⟨[1, 1, 9, 10], 0, false⟩, 28, .separated [0, 1, 2, 3, 4, 5, 6]⟩,
  ⟨⟨[1, 1, 8, 14], 0, false⟩, 28, .separated [0, 1, 2, 3, 4, 5, 6, 7]⟩,
  ⟨⟨[1, 1, 8, 13], 0, false⟩, 28, .separated [0, 1, 2, 3, 4, 5, 7]⟩,
  ⟨⟨[1, 1, 8, 12], 4, false⟩, 28, .separated [0, 1, 2, 3, 4, 5, 6, 7]⟩,
  ⟨⟨[1, 1, 8, 12], 2, false⟩, 28, .separated [0, 1, 2, 3, 4, 5, 7]⟩,
  ⟨⟨[1, 1, 8, 12], 1, false⟩, 28, .separated [0, 1, 2, 3, 4, 5, 7]⟩,
  ⟨⟨[0, 0, 8, 13], 5, false⟩, 28, .separated [0, 1, 2, 4, 5, 6, 7]⟩,
  ⟨⟨[1, 1, 8, 11], 0, false⟩, 28, .separated [0, 1, 2, 3, 4, 5, 6]⟩,
  ⟨⟨[1, 1, 8, 10], 4, false⟩, 28, .separated [0, 1, 2, 3, 4, 5, 6]⟩,
  ⟨⟨[1, 1, 8, 10], 2, false⟩, 28, .separated [0, 1, 2, 3, 4, 5, 6]⟩,
  ⟨⟨[1, 1, 8, 10], 1, false⟩, 28, .separated [0, 1, 2, 3, 4, 5, 6, 7]⟩,
  ⟨⟨[0, 0, 8, 13], 3, false⟩, 28, .separated [0, 1, 2, 4, 5, 7]⟩,
  ⟨⟨[1, 1, 8, 9], 4, false⟩, 28, .separated [0, 1, 2, 3, 4, 5, 6]⟩,
  ⟨⟨[1, 1, 8, 9], 2, false⟩, 28, .separated [0, 1, 2, 3, 4, 5]⟩,
  ⟨⟨[1, 1, 8, 9], 1, false⟩, 28, .separated [0, 1, 2, 3, 5, 6, 7]⟩,
  ⟨⟨[0, 0, 3, 10], 3, false⟩, 28, .separated [0, 1, 2, 4, 5, 6, 7]⟩,
  ⟨⟨[1, 1, 8, 8], 6, false⟩, 28, .separated [0, 1, 2, 3, 4, 5, 6]⟩,
  ⟨⟨[1, 1, 8, 8], 5, false⟩, 28, .separated [0, 1, 2, 3, 4, 5, 6]⟩,
  ⟨⟨[2, 5, 8, 10], 0, false⟩, 28, .separated [0, 1, 2, 3, 4, 6]⟩,
  ⟨⟨[1, 1, 8, 8], 3, false⟩, 28, .separated [0, 1, 2, 3, 5, 6, 7]⟩,
  ⟨⟨[0, 0, 8, 11], 6, false⟩, 28, .separated [0, 1, 2, 4, 5, 6]⟩,
  ⟨⟨[0, 0, 8, 11], 5, false⟩, 28, .separated [0, 1, 2, 4, 5, 6, 7]⟩,
  ⟨⟨[0, 0, 8, 11], 3, false⟩, 28, .separated [0, 1, 2, 4, 5, 6, 7]⟩,
  ⟨⟨[0, 0, 8, 9], 7, false⟩, 28, .separated [0, 1, 2, 4, 5, 6]⟩,
  ⟨⟨[0, 0, 3, 10], 5, false⟩, 28, .separated [0, 1, 2, 4, 5, 6, 7]⟩,
  ⟨⟨[0, 0, 3, 10], 6, false⟩, 28, .separated [0, 1, 3, 4, 5, 6]⟩,
  ⟨⟨[5, 8, 8, 8], 1, false⟩, 28, .separated [0, 1, 2, 3, 4, 5]⟩,
  ⟨⟨[1, 8, 8, 8], 5, false⟩, 28, .separated [0, 1, 2, 3, 4, 5, 6]⟩,
  ⟨⟨[2, 5, 8, 12], 0, false⟩, 28, .separated [0, 1, 2, 3, 4, 6, 7]⟩,
  ⟨⟨[2, 6, 8, 9], 0, false⟩, 28, .separated [0, 1, 2, 3, 4, 6, 7]⟩,
  ⟨⟨[7, 8, 8, 8], 0, false⟩, 28, .separated [1, 2, 3, 4, 5, 6]⟩,
  ⟨⟨[2, 7, 8, 8], 0, false⟩, 28, .separated [0, 1, 2, 3, 4, 6]⟩,
  ⟨⟨[0, 0, 1, 11], 6, false⟩, 28, .separated [0, 1, 2, 4, 5, 6]⟩,
  ⟨⟨[2, 8, 8, 9], 1, false⟩, 28, .separated [0, 1, 2, 3, 4, 5, 6, 7]⟩,
  ⟨⟨[2, 8, 8, 9], 2, false⟩, 28, .separated [0, 1, 2, 3, 4, 6]⟩,
  ⟨⟨[0, 1, 8, 8], 7, false⟩, 28, .separated [0, 1, 2, 3, 4, 5, 6]⟩,
  ⟨⟨[0, 0, 1, 11], 5, false⟩, 28, .separated [0, 1, 2, 4, 5, 6, 7]⟩,
  ⟨⟨[2, 8, 8, 9], 4, false⟩, 28, .separated [0, 1, 2, 3, 4, 6]⟩,
  ⟨⟨[2, 8, 8, 11], 0, false⟩, 28, .separated [0, 1, 2, 3, 4, 6]⟩,
  ⟨⟨[0, 1, 8, 9], 3, false⟩, 28, .separated [0, 1, 2, 3, 5, 6, 7]⟩,
  ⟨⟨[2, 8, 8, 13], 0, false⟩, 28, .separated [0, 1, 2, 3, 4, 6]⟩,
  ⟨⟨[0, 1, 8, 9], 5, false⟩, 28, .separated [0, 1, 2, 3, 4, 5, 6]⟩,
  ⟨⟨[0, 1, 8, 9], 6, false⟩, 28, .separated [0, 1, 2, 3, 4, 5, 6]⟩,
  ⟨⟨[2, 8, 9, 9], 0, false⟩, 28, .separated [0, 1, 2, 3, 4, 5, 6]⟩,
  ⟨⟨[2, 8, 9, 10], 0, false⟩, 28, .separated [0, 1, 2, 3, 4, 6]⟩,
  ⟨⟨[0, 0, 7, 14], 0, false⟩, 28, .separated [0, 1, 4, 5, 6, 7]⟩,
  ⟨⟨[0, 1, 8, 10], 3, false⟩, 28, .separated [0, 1, 2, 3, 4, 5, 6, 7]⟩,
  ⟨⟨[2, 8, 9, 12], 0, false⟩, 28, .separated [0, 1, 2, 3, 4, 6, 7]⟩,
  ⟨⟨[0, 1, 8, 10], 5, false⟩, 28, .separated [0, 1, 2, 3, 4, 5, 6, 7]⟩,
  ⟨⟨[0, 1, 8, 10], 6, false⟩, 28, .separated [0, 1, 2, 3, 4, 6]⟩,
  ⟨⟨[0, 1, 8, 11], 1, false⟩, 28, .separated [0, 1, 2, 3, 4, 5, 6, 7]⟩,
  ⟨⟨[0, 1, 8, 11], 2, false⟩, 28, .separated [0, 1, 2, 3, 4, 5, 6]⟩,
  ⟨⟨[0, 1, 8, 11], 4, false⟩, 28, .separated [0, 1, 2, 3, 4, 5, 6]⟩,
  ⟨⟨[0, 0, 1, 11], 3, false⟩, 28, .separated [0, 1, 2, 4, 5, 7]⟩,
  ⟨⟨[0, 1, 8, 12], 3, false⟩, 28, .separated [0, 1, 2, 3, 4, 5, 7]⟩,
  ⟨⟨[0, 0, 7, 13], 0, false⟩, 28, .separated [0, 1, 4, 5, 6, 7]⟩,
  ⟨⟨[0, 1, 8, 12], 5, false⟩, 28, .separated [0, 1, 2, 3, 4, 5, 6, 7]⟩,
  ⟨⟨[0, 1, 8, 12], 6, false⟩, 28, .separated [0, 1, 2, 3, 4, 5, 6, 7]⟩,
  ⟨⟨[0, 1, 8, 13], 1, false⟩, 28, .separated [0, 1, 2, 3, 4, 5, 7]⟩,
  ⟨⟨[0, 1, 8, 13], 2, false⟩, 28, .separated [0, 1, 2, 3, 4, 5, 7]⟩,
  ⟨⟨[0, 1, 8, 13], 4, false⟩, 28, .separated [0, 1, 2, 3, 4, 5, 6, 7]⟩,
  ⟨⟨[0, 0, 7, 12], 4, false⟩, 28, .separated [0, 1, 3, 4, 6, 7]⟩,
  ⟨⟨[0, 1, 8, 14], 1, false⟩, 28, .separated [0, 1, 2, 3, 4, 5, 6, 7]⟩,
  ⟨⟨[0, 1, 8, 14], 2, false⟩, 28, .separated [0, 1, 2, 3, 4, 5, 6, 7]⟩,
  ⟨⟨[0, 1, 8, 14], 4, false⟩, 28, .separated [0, 1, 2, 3, 4, 6, 7]⟩,
  ⟨⟨[0, 0, 7, 12], 2, false⟩, 28, .separated [0, 1, 2, 4, 5, 6, 7]⟩,
  ⟨⟨[0, 1, 8, 15], 0, false⟩, 28, .separated [0, 1, 2, 3, 4, 5, 6, 7]⟩,
  ⟨⟨[0, 0, 7, 12], 1, false⟩, 28, .separated [0, 1, 4, 5, 7]⟩,
  ⟨⟨[0, 1, 9, 9], 1, false⟩, 28, .separated [0, 1, 2, 3, 5, 6, 7]⟩,
  ⟨⟨[0, 1, 9, 9], 2, false⟩, 28, .separated [0, 1, 2, 3, 4, 5]⟩,
  ⟨⟨[0, 1, 9, 9], 4, false⟩, 28, .separated [0, 1, 2, 3, 4, 5, 6]⟩,
  ⟨⟨[0, 1, 9, 10], 1, false⟩, 28, .separated [0, 1, 2, 3, 4, 5, 6, 7]⟩,
  ⟨⟨[0, 1, 9, 10], 2, false⟩, 28, .separated [0, 1, 2, 3, 4, 5, 6]⟩,
  ⟨⟨[0, 1, 9, 10], 4, false⟩, 28, .separated [0, 1, 2, 3, 4, 5, 6]⟩,
  ⟨⟨[0, 1, 9, 11], 0, false⟩, 28, .separated [0, 1, 2, 3, 4, 5, 6]⟩,
  ⟨⟨[0, 0, 7, 11], 0, false⟩, 28, .separated [0, 1, 4, 5, 6, 7]⟩,
  ⟨⟨[0, 1, 9, 12], 1, false⟩, 28, .separated [0, 1, 2, 3, 4, 5, 7]⟩,
  ⟨⟨[0, 1, 9, 12], 2, false⟩, 28, .separated [0, 1, 2, 3, 4, 5, 7]⟩,
  ⟨⟨[0, 1, 9, 12], 4, false⟩, 28, .separated [0, 1, 2, 3, 4, 5, 6, 7]⟩,
  ⟨⟨[1, 1, 1, 14], 0, false⟩, 28, .separated [0, 1, 2, 4, 5, 7]⟩,
  ⟨⟨[1, 1, 1, 12], 4, false⟩, 28, .separated [0, 1, 2, 4, 5, 6, 7]⟩,
  ⟨⟨[1, 1, 1, 12], 2, false⟩, 28, .separated [0, 1, 2, 3, 5, 7]⟩,
  ⟨⟨[0, 1, 9, 13], 0, false⟩, 28, .separated [0, 1, 2, 3, 4, 5, 7]⟩,
  ⟨⟨[1, 1, 1, 12], 1, false⟩, 28, .separated [0, 1, 2, 5, 7]⟩,
  ⟨⟨[1, 1, 1, 10], 4, false⟩, 28, .separated [0, 1, 2, 4, 5, 6]⟩,
  ⟨⟨[1, 1, 1, 10], 2, false⟩, 28, .separated [0, 1, 2, 3, 5]⟩,
  ⟨⟨[1, 1, 1, 10], 1, false⟩, 28, .separated [0, 1, 2, 4, 5, 7]⟩,
  ⟨⟨[0, 0, 7, 10], 4, false⟩, 28, .separated [0, 1, 3, 4, 6, 7]⟩,
  ⟨⟨[1, 1, 1, 8], 6, false⟩, 28, .separated [0, 1, 2, 3, 5, 6]⟩,
  ⟨⟨[0, 1, 9, 14], 0, false⟩, 28, .separated [0, 1, 2, 3, 4, 5, 6, 7]⟩,
  ⟨⟨[1, 1, 1, 8], 5, false⟩, 28, .separated [0, 1, 2, 3, 5, 6, 7]⟩,
  ⟨⟨[0, 0, 7, 10], 2, false⟩, 28, .separated [0, 1, 3, 4, 5, 6]⟩,
  ⟨⟨[1, 1, 1, 8], 3, false⟩, 28, .separated [0, 1, 2, 3, 5, 7]⟩,
  ⟨⟨[0, 0, 7, 10], 1, false⟩, 28, .separated [0, 1, 2, 4, 5, 7]⟩,
  ⟨⟨[3, 8, 8, 8], 1, false⟩, 28, .separated [1, 2, 3, 4, 5, 6, 7]⟩,
  ⟨⟨[0, 0, 1, 10], 7, false⟩, 28, .separated [0, 1, 2, 4, 5, 6, 7]⟩,
  ⟨⟨[0, 9, 9, 12], 0, false⟩, 28, .separated [0, 1, 2, 3, 4, 5, 7]⟩,
  ⟨⟨[0, 9, 9, 10], 0, false⟩, 28, .separated [0, 1, 2, 3, 4, 5, 6]⟩,
  ⟨⟨[0, 9, 9, 9], 0, false⟩, 28, .separated [0, 1, 2, 3, 4, 5]⟩,
  ⟨⟨[0, 8, 12, 13], 0, false⟩, 28, .separated [0, 1, 2, 3, 4, 7]⟩,
  ⟨⟨[0, 8, 11, 12], 0, false⟩, 28, .separated [0, 1, 3, 4, 5, 6, 7]⟩,
  ⟨⟨[3, 8, 8, 8], 2, false⟩, 28, .separated [0, 1, 2, 3, 4, 6]⟩,
  ⟨⟨[0, 8, 10, 13], 0, false⟩, 28, .separated [0, 1, 2, 3, 4, 6]⟩,
  ⟨⟨[0, 8, 10, 11], 0, false⟩, 28, .separated [0, 1, 2, 3, 4, 6]⟩,
  ⟨⟨[0, 8, 9, 14], 0, false⟩, 28, .separated [0, 1, 2, 3, 4, 6, 7]⟩,
  ⟨⟨[0, 8, 9, 13], 0, false⟩, 28, .separated [0, 1, 2, 3, 4, 5, 7]⟩,
  ⟨⟨[0, 8, 9, 12], 4, false⟩, 28, .separated [0, 1, 2, 3, 4, 6, 7]⟩,
  ⟨⟨[0, 8, 9, 12], 2, false⟩, 28, .separated [0, 1, 2, 3, 4, 5, 7]⟩,
  ⟨⟨[0, 8, 9, 12], 1, false⟩, 28, .separated [0, 1, 2, 3, 4, 5, 7]⟩,
  ⟨⟨[3, 8, 8, 8], 4, false⟩, 28, .separated [1, 2, 3, 4, 6]⟩,
  ⟨⟨[0, 8, 9, 11], 0, false⟩, 28, .separated [0, 1, 2, 3, 4, 5, 6]⟩,
  ⟨⟨[0, 8, 9, 10], 4, false⟩, 28, .separated [0, 1, 2, 3, 4, 6]⟩,
  ⟨⟨[0, 8, 9, 10], 2, false⟩, 28, .separated [0, 1, 2, 3, 4, 6]⟩,
  ⟨⟨[0, 0, 7, 9], 4, false⟩, 28, .separated [0, 1, 2, 4, 6, 7]⟩,
  ⟨⟨[0, 8, 9, 10], 1, false⟩, 28, .separated [0, 1, 2, 3, 4, 5, 6, 7]⟩,
  ⟨⟨[3, 8, 8, 9], 0, false⟩, 28, .separated [0, 1, 2, 3, 4, 5, 6]⟩,
  ⟨⟨[0, 8, 9, 9], 4, false⟩, 28, .separated [0, 1, 2, 3, 4, 5, 6]⟩,
  ⟨⟨[0, 8, 9, 9], 2, false⟩, 28, .separated [0, 1, 2, 3, 4, 5]⟩,
  ⟨⟨[0, 8, 9, 9], 1, false⟩, 28, .separated [0, 1, 2, 3, 5, 6, 7]⟩,
  ⟨⟨[0, 0, 7, 9], 2, false⟩, 28, .separated [0, 1, 2, 4, 5, 6, 7]⟩,
  ⟨⟨[0, 8, 8, 15], 0, false⟩, 28, .separated [0, 1, 2, 4, 5, 6]⟩,
  ⟨⟨[0, 8, 8, 13], 4, false⟩, 28, .separated [0, 1, 2, 4, 5, 6]⟩,
  ⟨⟨[0, 8, 8, 13], 2, false⟩, 28, .separated [0, 1, 2, 3, 4]⟩,
  ⟨⟨[0, 8, 8, 13], 1, false⟩, 28, .separated [0, 1, 2, 3, 4, 5]⟩,
  ⟨⟨[0, 0, 7, 9], 1, false⟩, 28, .separated [0, 1, 2, 4, 5, 7]⟩,
  ⟨⟨[0, 8, 8, 11], 4, false⟩, 28, .separated [0, 1, 2, 4, 6]⟩,
  ⟨⟨[0, 8, 8, 11], 2, false⟩, 28, .separated [0, 1, 2, 3, 4, 6]⟩,
  ⟨⟨[0, 8, 8, 11], 1, false⟩, 28, .separated [0, 1, 2, 4, 5, 6, 7]⟩,
  ⟨⟨[3, 8, 8, 10], 0, false⟩, 28, .separated [0, 1, 2, 3, 4, 6]⟩,
  ⟨⟨[0, 8, 8, 9], 6, false⟩, 28, .separated [0, 1, 2, 3, 4, 6]⟩,
  ⟨⟨[0, 8, 8, 9], 5, false⟩, 28, .separated [0, 1, 2, 3, 4, 5, 6]⟩,
  ⟨⟨[0, 0, 7, 8], 6, false⟩, 28, .separated [0, 1, 3, 4, 5, 6]⟩,
  ⟨⟨[0, 8, 8, 9], 3, false⟩, 28, .separated [0, 1, 2, 3, 4, 5]⟩,
  ⟨⟨[0, 0, 7, 8], 5, false⟩, 28, .separated [0, 1, 3, 4, 5, 6, 7]⟩,
  ⟨⟨[0, 0, 7, 8], 3, false⟩, 28, .separated [0, 1, 3, 4, 5, 6, 7]⟩,
  ⟨⟨[0, 0, 3, 11], 1, false⟩, 28, .separated [0, 1, 2, 4, 5, 7]⟩,
  ⟨⟨[0, 7, 8, 12], 0, false⟩, 28, .separated [0, 2, 3, 4, 5, 6, 7]⟩,
  ⟨⟨[0, 7, 8, 10], 0, false⟩, 28, .separated [0, 1, 2, 3, 4, 6]⟩,
  ⟨⟨[0, 7, 8, 9], 0, false⟩, 28, .separated [0, 1, 2, 3, 4, 5, 6, 7]⟩,
  ⟨⟨[0, 7, 8, 8], 4, false⟩, 28, .separated [0, 2, 3, 4, 5, 6]⟩,
  ⟨⟨[0, 7, 8, 8], 2, false⟩, 28, .separated [0, 1, 2, 3, 4, 6]⟩,
  ⟨⟨[0, 7, 8, 8], 1, false⟩, 28, .separated [0, 2, 3, 4, 5, 6, 7]⟩,
  ⟨⟨[3, 8, 8, 12], 0, false⟩, 28, .separated [1, 2, 3, 4, 5, 6, 7]⟩,
  ⟨⟨[0, 6, 9, 12], 0, false⟩, 28, .separated [0, 1, 3, 4, 5, 6, 7]⟩,
  ⟨⟨[0, 6, 9, 10], 0, false⟩, 28, .separated [0, 1, 3, 4, 5, 6, 7]⟩,
  ⟨⟨[0, 6, 9, 9], 0, false⟩, 28, .separated [0, 1, 2, 4, 5, 6, 7]⟩,
  ⟨⟨[0, 6, 8, 13], 0, false⟩, 28, .separated [0, 1, 2, 4, 5, 6, 7]⟩,
  ⟨⟨[0, 6, 8, 11], 0, false⟩, 28, .separated [0, 1, 2, 4, 5, 6, 7]⟩,
  ⟨⟨[0, 6, 8, 9], 4, false⟩, 28, .separated [0, 1, 2, 3, 4, 6, 7]⟩,
  ⟨⟨[0, 6, 8, 9], 2, false⟩, 28, .separated [0, 1, 2, 3, 4, 5, 6, 7]⟩,
  ⟨⟨[0, 6, 8, 9], 1, false⟩, 28, .separated [0, 1, 2, 3, 4, 5, 6, 7]⟩,
  ⟨⟨[4, 4, 5, 8], 1, false⟩, 28, .separated [0, 1, 2, 4, 5, 7]⟩,
  ⟨⟨[0, 6, 7, 8], 0, false⟩, 28, .separated [0, 1, 3, 4, 5, 7]⟩,
  ⟨⟨[0, 5, 9, 12], 0, false⟩, 28, .separated [0, 1, 2, 3, 4, 5, 7]⟩,
  ⟨⟨[0, 5, 9, 10], 0, false⟩, 28, .separated [0, 1, 2, 3, 4, 5, 6, 7]⟩,
  ⟨⟨[0, 5, 9, 9], 0, false⟩, 28, .separated [0, 1, 2, 3, 4, 5, 7]⟩,
  ⟨⟨[0, 5, 8, 14], 0, false⟩, 28, .separated [0, 1, 2, 3, 4, 6, 7]⟩,
  ⟨⟨[0, 5, 8, 13], 0, false⟩, 28, .separated [0, 1, 2, 3, 4, 5, 7]⟩,
  ⟨⟨[0, 5, 8, 12], 4, false⟩, 28, .separated [0, 1, 2, 3, 4, 6, 7]⟩,
  ⟨⟨[0, 5, 8, 12], 2, false⟩, 28, .separated [0, 1, 2, 3, 4, 5, 7]⟩,
  ⟨⟨[0, 5, 8, 12], 1, false⟩, 28, .separated [0, 1, 2, 3, 4, 5, 7]⟩,
  ⟨⟨[4, 4, 5, 8], 2, false⟩, 28, .separated [0, 1, 2, 3, 5, 7]⟩,
  ⟨⟨[0, 5, 8, 11], 0, false⟩, 28, .separated [0, 1, 2, 3, 4, 5, 6, 7]⟩,
  ⟨⟨[0, 5, 8, 10], 4, false⟩, 28, .separated [0, 1, 2, 3, 4, 6]⟩,
  ⟨⟨[0, 5, 8, 10], 2, false⟩, 28, .separated [0, 1, 2, 3, 4, 6]⟩,
  ⟨⟨[0, 5, 8, 10], 1, false⟩, 28, .separated [0, 1, 2, 3, 4, 5, 6, 7]⟩,
  ⟨⟨[4, 4, 5, 8], 4, false⟩, 28, .separated [0, 1, 2, 3, 4, 6, 7]⟩,
  ⟨⟨[0, 5, 8, 9], 4, false⟩, 28, .separated [0, 1, 2, 3, 4, 5, 6, 7]⟩,
  ⟨⟨[0, 5, 8, 9], 2, false⟩, 28, .separated [0, 1, 2, 3, 4, 5, 7]⟩,
  ⟨⟨[0, 5, 8, 9], 1, false⟩, 28, .separated [0, 1, 2, 3, 4, 5, 7]⟩,
  ⟨⟨[4, 4, 5, 9], 0, false⟩, 28, .separated [0, 1, 2, 4, 5, 7]⟩,
  ⟨⟨[0, 0, 5, 15], 0, false⟩, 28, .separated [0, 1, 2, 4, 7]⟩,
  ⟨⟨[0, 5, 8, 8], 6, false⟩, 28, .separated [0, 1, 2, 3, 4, 6]⟩,
  ⟨⟨[0, 5, 8, 8], 5, false⟩, 28, .separated [0, 1, 2, 3, 4, 5, 6]⟩,
  ⟨⟨[4, 4, 5, 10], 0, false⟩, 28, .separated [0, 1, 3, 5, 7]⟩,
  ⟨⟨[0, 5, 8, 8], 3, false⟩, 28, .separated [0, 1, 2, 3, 4, 5]⟩,
  ⟨⟨[4, 4, 7, 8], 0, false⟩, 28, .separated [0, 1, 3, 4, 5, 7]⟩,
  ⟨⟨[0, 0, 5, 14], 4, false⟩, 28, .separated [0, 1, 3, 4, 6, 7]⟩,
  ⟨⟨[4, 4, 8, 9], 1, false⟩, 28, .separated [0, 1, 2, 4, 5, 7]⟩,
  ⟨⟨[0, 0, 5, 14], 2, false⟩, 28, .separated [0, 1, 2, 4, 5, 7]⟩,
  ⟨⟨[0, 0, 5, 14], 1, false⟩, 28, .separated [0, 1, 2, 4, 5, 7]⟩,
  ⟨⟨[0, 4, 12, 13], 0, false⟩, 28, .separated [0, 1, 2, 4, 5, 7]⟩,
  ⟨⟨[0, 4, 11, 12], 0, false⟩, 28, .separated [0, 1, 3, 4, 5, 7]⟩,
  ⟨⟨[0, 4, 10, 13], 0, false⟩, 28, .separated [0, 1, 2, 4, 5, 7]⟩,
  ⟨⟨[0, 4, 10, 11], 0, false⟩, 28, .separated [0, 1, 2, 4, 5, 7]⟩,
  ⟨⟨[0, 4, 9, 14], 0, false⟩, 28, .separated [0, 1, 3, 4, 5, 7]⟩,
  ⟨⟨[0, 4, 9, 13], 0, false⟩, 28, .separated [0, 1, 2, 4, 5, 7]⟩,
  ⟨⟨[0, 4, 9, 12], 4, false⟩, 28, .separated [0, 1, 2, 3, 4, 6, 7]⟩,
  ⟨⟨[0, 4, 9, 12], 2, false⟩, 28, .separated [0, 1, 2, 3, 4, 5, 7]⟩,
  ⟨⟨[0, 4, 9, 12], 1, false⟩, 28, .separated [0, 1, 2, 4, 5, 7]⟩,
  ⟨⟨[4, 4, 8, 9], 2, false⟩, 28, .separated [0, 1, 2, 3, 4, 5, 7]⟩,
  ⟨⟨[0, 4, 9, 11], 0, false⟩, 28, .separated [0, 1, 2, 4, 5, 7]⟩,
  ⟨⟨[0, 4, 9, 10], 4, false⟩, 28, .separated [0, 1, 2, 3, 4, 6, 7]⟩,
  ⟨⟨[0, 4, 9, 10], 2, false⟩, 28, .separated [0, 1, 2, 3, 4, 5, 6, 7]⟩,
  ⟨⟨[0, 4, 9, 10], 1, false⟩, 28, .separated [0, 1, 2, 4, 5, 7]⟩,
  ⟨⟨[4, 4, 8, 9], 4, false⟩, 28, .separated [0, 1, 2, 3, 4, 6, 7]⟩,
  ⟨⟨[0, 4, 9, 9], 4, false⟩, 28, .separated [0, 1, 2, 3, 4, 5, 6, 7]⟩,
  ⟨⟨[0, 4, 9, 9], 2, false⟩, 28, .separated [0, 1, 2, 3, 4, 5, 7]⟩,
  ⟨⟨[0, 4, 9, 9], 1, false⟩, 28, .separated [0, 1, 2, 4, 5, 7]⟩,
  ⟨⟨[4, 4, 8, 11], 0, false⟩, 28, .separated [0, 1, 2, 4, 5, 7]⟩,
  ⟨⟨[0, 4, 8, 15], 0, false⟩, 28, .separated [0, 1, 2, 4, 5, 7]⟩,
  ⟨⟨[0, 4, 8, 13], 4, false⟩, 28, .separated [0, 1, 2, 3, 4, 6, 7]⟩,
  ⟨⟨[0, 4, 8, 13], 2, false⟩, 28, .separated [0, 1, 2, 3, 4, 5, 7]⟩,
  ⟨⟨[0, 4, 8, 13], 1, false⟩, 28, .separated [0, 1, 2, 4, 5, 7]⟩,
  ⟨⟨[0, 0, 5, 13], 4, false⟩, 28, .separated [0, 1, 2, 4, 6, 7]⟩,
  ⟨⟨[0, 4, 8, 11], 4, false⟩, 28, .separated [0, 1, 2, 3, 4, 6, 7]⟩,
  ⟨⟨[0, 4, 8, 11], 2, false⟩, 28, .separated [0, 1, 2, 3, 4, 5, 6, 7]⟩,
  ⟨⟨[0, 4, 8, 11], 1, false⟩, 28, .separated [0, 1, 2, 4, 5, 7]⟩,
  ⟨⟨[4, 4, 8, 13], 0, false⟩, 28, .separated [0, 1, 2, 4, 5, 7]⟩,
  ⟨⟨[0, 4, 8, 9], 6, false⟩, 28, .separated [0, 1, 2, 3, 4, 5, 6, 7]⟩,
  ⟨⟨[0, 4, 8, 9], 5, false⟩, 28, .separated [0, 1, 2, 3, 4, 5, 6, 7]⟩,
  ⟨⟨[0, 0, 5, 13], 2, false⟩, 28, .separated [0, 1, 2, 4, 5, 7]⟩,
  ⟨⟨[0, 4, 8, 9], 3, false⟩, 28, .separated [0, 1, 2, 3, 4, 5, 7]⟩,
  ⟨⟨[0, 0, 5, 13], 1, false⟩, 28, .separated [0, 1, 2, 4, 5, 7]⟩,
  ⟨⟨[4, 4, 9, 9], 0, false⟩, 28, .separated [0, 1, 2, 4, 5, 7]⟩,
  ⟨⟨[0, 0, 5, 12], 6, false⟩, 28, .separated [0, 1, 2, 4, 5, 6, 7]⟩,
  ⟨⟨[0, 0, 5, 12], 5, false⟩, 28, .separated [0, 1, 2, 4, 5, 6, 7]⟩,
  ⟨⟨[0, 2, 3, 8], 3, false⟩, 28, .separated [0, 1, 2, 3, 4, 5, 6, 7]⟩,
  ⟨⟨[0, 0, 5, 12], 3, false⟩, 28, .separated [0, 1, 2, 4, 5, 7]⟩,
  ⟨⟨[0, 2, 3, 8], 5, false⟩, 28, .separated [0, 1, 2, 3, 4, 5, 6, 7]⟩,
  ⟨⟨[0, 2, 3, 8], 6, false⟩, 28, .separated [0, 1, 2, 3, 4, 6]⟩,
  ⟨⟨[0, 0, 3, 11], 2, false⟩, 28, .separated [0, 1, 2, 4, 5, 6]⟩,
  ⟨⟨[4, 4, 9, 10], 0, false⟩, 28, .separated [0, 1, 3, 4, 5, 7]⟩,
  ⟨⟨[0, 2, 3, 9], 1, false⟩, 28, .separated [0, 1, 2, 3, 4, 5, 7]⟩,
  ⟨⟨[0, 2, 3, 9], 2, false⟩, 28, .separated [0, 1, 2, 3, 4, 5, 6]⟩,
  ⟨⟨[0, 0, 1, 9], 7, false⟩, 28, .separated [0, 1, 2, 4, 5, 6]⟩,
  ⟨⟨[0, 2, 3, 9], 4, false⟩, 28, .separated [0, 1, 2, 4, 6, 7]⟩,
  ⟨⟨[0, 4, 7, 12], 0, false⟩, 28, .separated [0, 1, 3, 4, 5, 7]⟩,
  ⟨⟨[0, 4, 7, 10], 0, false⟩, 28, .separated [0, 1, 3, 4, 5, 7]⟩,
  ⟨⟨[0, 4, 7, 9], 0, false⟩, 28, .separated [0, 1, 2, 4, 5, 7]⟩,
  ⟨⟨[4, 4, 9, 12], 0, false⟩, 28, .separated [0, 1, 3, 4, 5, 7]⟩,
  ⟨⟨[0, 2, 3, 10], 1, false⟩, 28, .separated [0, 1, 2, 3, 4, 5, 7]⟩,
  ⟨⟨[0, 2, 3, 10], 2, false⟩, 28, .separated [0, 1, 2, 3, 4, 6]⟩,
  ⟨⟨[0, 4, 7, 8], 4, false⟩, 28, .separated [0, 1, 2, 3, 4, 6, 7]⟩,
  ⟨⟨[0, 2, 3, 10], 4, false⟩, 28, .separated [0, 1, 3, 4, 6, 7]⟩,
  ⟨⟨[0, 4, 7, 8], 2, false⟩, 28, .separated [0, 1, 2, 3, 4, 5, 6, 7]⟩,
  ⟨⟨[0, 4, 7, 8], 1, false⟩, 28, .separated [0, 1, 2, 4, 5, 7]⟩,
  ⟨⟨[0, 2, 3, 11], 0, false⟩, 28, .separated [0, 1, 2, 4, 6, 7]⟩,
  ⟨⟨[0, 4, 5, 14], 0, false⟩, 28, .separated [0, 1, 3, 5, 7]⟩,
  ⟨⟨[0, 4, 5, 13], 0, false⟩, 28, .separated [0, 1, 2, 4, 5, 7]⟩,
  ⟨⟨[0, 4, 5, 12], 4, false⟩, 28, .separated [0, 1, 2, 3, 4, 6, 7]⟩,
  ⟨⟨[0, 4, 5, 12], 2, false⟩, 28, .separated [0, 1, 2, 3, 5, 7]⟩,
  ⟨⟨[0, 4, 5, 12], 1, false⟩, 28, .separated [0, 1, 2, 4, 5, 7]⟩,
  ⟨⟨[0, 0, 5, 11], 4, false⟩, 28, .separated [0, 1, 2, 4, 6, 7]⟩,
  ⟨⟨[0, 4, 5, 11], 0, false⟩, 28, .separated [0, 1, 2, 4, 5, 7]⟩,
  ⟨⟨[0, 2, 3, 12], 1, false⟩, 28, .separated [0, 1, 2, 3, 4, 5, 7]⟩,
  ⟨⟨[0, 2, 3, 12], 2, false⟩, 28, .separated [0, 1, 2, 3, 4, 5, 6, 7]⟩,
  ⟨⟨[0, 4, 5, 10], 4, false⟩, 28, .separated [0, 1, 2, 3, 4, 6, 7]⟩,
  ⟨⟨[0, 2, 3, 12], 4, false⟩, 28, .separated [0, 1, 2, 4, 6, 7]⟩,
  ⟨⟨[0, 4, 5, 10], 2, false⟩, 28, .separated [0, 1, 2, 3, 5, 7]⟩,
  ⟨⟨[0, 4, 5, 10], 1, false⟩, 28, .separated [0, 1, 2, 4, 5, 7]⟩,
  ⟨⟨[0, 0, 5, 11], 2, false⟩, 28, .separated [0, 1, 2, 4, 5, 7]⟩,
  ⟨⟨[0, 2, 3, 13], 0, false⟩, 28, .separated [0, 1, 2, 4, 6, 7]⟩,
  ⟨⟨[0, 4, 5, 9], 4, false⟩, 28, .separated [0, 1, 2, 3, 4, 5, 6, 7]⟩,
  ⟨⟨[0, 4, 5, 9], 2, false⟩, 28, .separated [0, 1, 2, 3, 5, 7]⟩,
  ⟨⟨[0, 4, 5, 9], 1, false⟩, 28, .separated [0, 1, 2, 4, 5, 7]⟩,
  ⟨⟨[0, 0, 5, 11], 1, false⟩, 28, .separated [0, 1, 2, 4, 5, 7]⟩,
  ⟨⟨[0, 4, 5, 8], 6, false⟩, 28, .separated [0, 1, 2, 3, 4, 5, 6, 7]⟩,
  ⟨⟨[0, 4, 5, 8], 5, false⟩, 28, .separated [0, 1, 2, 3, 4, 5, 6, 7]⟩,
  ⟨⟨[0, 0, 5, 10], 6, false⟩, 28, .separated [0, 1, 3, 4, 5, 6]⟩,
  ⟨⟨[0, 2, 3, 14], 0, false⟩, 28, .separated [0, 1, 2, 4, 6, 7]⟩,
  ⟨⟨[0, 4, 5, 8], 3, false⟩, 28, .separated [0, 1, 2, 3, 5, 7]⟩,
  ⟨⟨[0, 0, 5, 10], 5, false⟩, 28, .separated [0, 1, 2, 4, 5, 6, 7]⟩,
  ⟨⟨[0, 0, 5, 10], 3, false⟩, 28, .separated [0, 1, 2, 4, 5, 7]⟩,
  ⟨⟨[4, 5, 8, 8], 1, false⟩, 28, .separated [0, 1, 2, 3, 4, 5, 7]⟩,
  ⟨⟨[0, 3, 9, 12], 0, false⟩, 28, .separated [0, 1, 2, 3, 4, 5, 6, 7]⟩,
  ⟨⟨[0, 3, 9, 10], 0, false⟩, 28, .separated [0, 1, 2, 3, 4, 5, 6]⟩,
  ⟨⟨[0, 3, 9, 9], 0, false⟩, 28, .separated [0, 1, 2, 3, 4, 5, 6]⟩,
  ⟨⟨[0, 3, 8, 14], 0, false⟩, 28, .separated [0, 1, 2, 3, 4, 6, 7]⟩,
  ⟨⟨[0, 3, 8, 13], 0, false⟩, 28, .separated [0, 1, 2, 3, 4, 5, 6, 7]⟩,
  ⟨⟨[0, 3, 8, 12], 4, false⟩, 28, .separated [0, 1, 2, 3, 4, 6, 7]⟩,
  ⟨⟨[0, 3, 8, 12], 2, false⟩, 28, .separated [0, 1, 2, 3, 4, 5, 6, 7]⟩,
  ⟨⟨[0, 0, 5, 9], 6, false⟩, 28, .separated [0, 1, 2, 4, 5, 6, 7]⟩,
  ⟨⟨[0, 0, 5, 9], 5, false⟩, 28, .separated [0, 1, 2, 4, 5, 6, 7]⟩,
  ⟨⟨[0, 0, 5, 9], 3, false⟩, 28, .separated [0, 1, 2, 4, 5, 7]⟩,
  ⟨⟨[0, 2, 5, 8], 3, false⟩, 28, .separated [0, 1, 2, 3, 4, 5, 6, 7]⟩,
  ⟨⟨[0, 0, 3, 11], 4, false⟩, 28, .separated [0, 1, 2, 4, 6, 7]⟩,
  ⟨⟨[0, 2, 5, 8], 5, false⟩, 28, .separated [0, 1, 2, 3, 4, 5, 6, 7]⟩,
  ⟨⟨[0, 2, 5, 8], 6, false⟩, 28, .separated [0, 1, 2, 3, 4, 6]⟩,
  ⟨⟨[0, 3, 8, 12], 1, false⟩, 28, .separated [0, 1, 2, 3, 4, 5, 7]⟩,
  ⟨⟨[0, 0, 5, 8], 7, false⟩, 28, .separated [0, 1, 3, 4, 5, 6, 7]⟩,
  ⟨⟨[0, 2, 5, 9], 1, false⟩, 28, .separated [0, 1, 2, 3, 4, 5, 7]⟩,
  ⟨⟨[0, 2, 5, 9], 2, false⟩, 28, .separated [0, 1, 2, 3, 4, 5, 6, 7]⟩,
  ⟨⟨[0, 2, 5, 9], 4, false⟩, 28, .separated [0, 1, 2, 4, 6, 7]⟩,
  ⟨⟨[0, 3, 8, 11], 0, false⟩, 28, .separated [0, 1, 2, 3, 4, 5, 6]⟩,
  ⟨⟨[0, 3, 8, 10], 4, false⟩, 28, .separated [0, 1, 2, 3, 4, 6]⟩,
  ⟨⟨[0, 3, 8, 10], 2, false⟩, 28, .separated [0, 1, 2, 3, 4, 6]⟩,
  ⟨⟨[0, 2, 5, 10], 1, false⟩, 28, .separated [0, 1, 2, 3, 4, 5, 7]⟩,
  ⟨⟨[0, 2, 5, 10], 2, false⟩, 28, .separated [0, 1, 2, 3, 4, 6]⟩,
  ⟨⟨[0, 3, 8, 10], 1, false⟩, 28, .separated [0, 1, 2, 3, 4, 5, 6, 7]⟩,
  ⟨⟨[0, 2, 5, 10], 4, false⟩, 28, .separated [0, 1, 3, 4, 6, 7]⟩,
  ⟨⟨[4, 8, 9, 12], 0, false⟩, 28, .separated [0, 1, 2, 3, 4, 7]⟩,
  ⟨⟨[0, 3, 8, 9], 4, false⟩, 28, .separated [0, 1, 2, 3, 4, 5, 6]⟩,
  ⟨⟨[0, 3, 8, 9], 2, false⟩, 28, .separated [0, 1, 2, 3, 4, 5, 6]⟩,
  ⟨⟨[0, 2, 5, 11], 0, false⟩, 28, .separated [0, 1, 2, 4, 6, 7]⟩,
  ⟨⟨[0, 3, 8, 9], 1, false⟩, 28, .separated [0, 1, 2, 3, 4, 5, 6, 7]⟩,
  ⟨⟨[4, 5, 8, 8], 2, false⟩, 28, .separated [0, 1, 2, 3, 4, 5, 7]⟩,
  ⟨⟨[0, 3, 8, 8], 6, false⟩, 28, .separated [0, 1, 2, 3, 4, 6]⟩,
  ⟨⟨[0, 3, 8, 8], 5, false⟩, 28, .separated [0, 1, 2, 3, 4, 5, 6]⟩,
  ⟨⟨[4, 5, 8, 8], 4, false⟩, 28, .separated [0, 1, 2, 3, 4, 6, 7]⟩,
  ⟨⟨[0, 3, 8, 8], 3, false⟩, 28, .separated [0, 1, 2, 3, 4, 5, 6]⟩,
  ⟨⟨[4, 5, 8, 9], 0, false⟩, 28, .separated [0, 1, 2, 3, 4, 5, 7]⟩,
  ⟨⟨[4, 5, 8, 10], 0, false⟩, 28, .separated [0, 1, 2, 3, 4, 6, 7]⟩,
  ⟨⟨[0, 2, 5, 12], 1, false⟩, 28, .separated [0, 1, 2, 3, 4, 5, 7]⟩,
  ⟨⟨[0, 2, 5, 12], 2, false⟩, 28, .separated [0, 1, 2, 3, 4, 5, 6, 7]⟩,
  ⟨⟨[4, 5, 8, 12], 0, false⟩, 28, .separated [0, 1, 2, 3, 4, 7]⟩,
  ⟨⟨[0, 2, 5, 12], 4, false⟩, 28, .separated [0, 1, 2, 4, 6, 7]⟩,
  ⟨⟨[4, 6, 8, 9], 0, false⟩, 28, .separated [0, 1, 2, 3, 4, 6, 7]⟩,
  ⟨⟨[0, 2, 5, 13], 0, false⟩, 28, .separated [0, 1, 2, 4, 6, 7]⟩,
  ⟨⟨[0, 0, 3, 15], 0, false⟩, 28, .separated [0, 1, 4, 5, 6, 7]⟩,
  ⟨⟨[0, 2, 5, 14], 0, false⟩, 28, .separated [0, 1, 2, 4, 6, 7]⟩,
  ⟨⟨[4, 7, 8, 8], 0, false⟩, 28, .separated [0, 2, 3, 4, 5, 6, 7]⟩,
  ⟨⟨[4, 8, 8, 9], 1, false⟩, 28, .separated [0, 1, 2, 3, 4, 5, 7]⟩,
  ⟨⟨[0, 0, 3, 14], 4, false⟩, 28, .separated [0, 1, 4, 6, 7]⟩,
  ⟨⟨[0, 2, 7, 8], 1, false⟩, 28, .separated [0, 1, 2, 3, 4, 5, 7]⟩,
  ⟨⟨[0, 2, 7, 8], 2, false⟩, 28, .separated [0, 1, 2, 3, 4, 6]⟩,
  ⟨⟨[0, 2, 7, 8], 4, false⟩, 28, .separated [0, 1, 3, 4, 6, 7]⟩,
  ⟨⟨[4, 8, 8, 9], 2, false⟩, 28, .separated [0, 1, 2, 3, 4, 5, 7]⟩,
  ⟨⟨[0, 2, 7, 9], 0, false⟩, 28, .separated [0, 1, 2, 4, 6, 7]⟩,
  ⟨⟨[0, 0, 3, 14], 2, false⟩, 28, .separated [0, 1, 2, 4, 5, 6, 7]⟩,
  ⟨⟨[0, 0, 3, 14], 1, false⟩, 28, .separated [0, 1, 2, 4, 5, 7]⟩,
  ⟨⟨[0, 2, 7, 10], 0, false⟩, 28, .separated [0, 1, 2, 4, 6]⟩,
  ⟨⟨[4, 8, 8, 9], 4, false⟩, 28, .separated [0, 1, 2, 3, 4, 6, 7]⟩,
  ⟨⟨[4, 8, 8, 11], 0, false⟩, 28, .separated [0, 1, 2, 4, 5, 6, 7]⟩,
  ⟨⟨[4, 8, 8, 13], 0, false⟩, 28, .separated [0, 1, 2, 3, 4, 7]⟩,
  ⟨⟨[0, 0, 3, 13], 4, false⟩, 28, .separated [0, 1, 2, 4, 6, 7]⟩,
  ⟨⟨[0, 2, 12, 13], 0, false⟩, 28, .separated [0, 1, 2, 4, 6, 7]⟩,
  ⟨⟨[0, 2, 11, 12], 0, false⟩, 28, .separated [0, 1, 2, 4, 6, 7]⟩,
  ⟨⟨[0, 2, 10, 13], 0, false⟩, 28, .separated [0, 1, 2, 4, 6, 7]⟩,
  ⟨⟨[0, 2, 10, 11], 0, false⟩, 28, .separated [0, 1, 2, 4, 6, 7]⟩,
  ⟨⟨[0, 2, 9, 14], 0, false⟩, 28, .separated [0, 1, 2, 4, 6, 7]⟩,
  ⟨⟨[0, 2, 7, 12], 0, false⟩, 28, .separated [0, 1, 2, 4, 6, 7]⟩,
  ⟨⟨[0, 2, 9, 13], 0, false⟩, 28, .separated [0, 1, 2, 4, 6, 7]⟩,
  ⟨⟨[0, 2, 9, 12], 4, false⟩, 28, .separated [0, 1, 2, 4, 6, 7]⟩,
  ⟨⟨[0, 2, 9, 12], 2, false⟩, 28, .separated [0, 1, 2, 3, 4, 5, 6, 7]⟩,
  ⟨⟨[0, 2, 9, 12], 1, false⟩, 28, .separated [0, 1, 2, 3, 4, 5, 6, 7]⟩,
  ⟨⟨[4, 8, 9, 9], 0, false⟩, 28, .separated [0, 1, 2, 3, 4, 5, 7]⟩,
  ⟨⟨[0, 2, 9, 11], 0, false⟩, 28, .separated [0, 1, 2, 4, 6, 7]⟩,
  ⟨⟨[0, 2, 9, 10], 4, false⟩, 28, .separated [0, 1, 3, 4, 6, 7]⟩,
  ⟨⟨[0, 2, 9, 10], 2, false⟩, 28, .separated [0, 1, 2, 3, 4, 6]⟩,
  ⟨⟨[0, 2, 9, 10], 1, false⟩, 28, .separated [0, 1, 2, 3, 4, 5, 6, 7]⟩,
  ⟨⟨[0, 0, 3, 13], 2, false⟩, 28, .separated [0, 1, 2, 4, 5, 6, 7]⟩,
  ⟨⟨[0, 2, 9, 9], 4, false⟩, 28, .separated [0, 1, 2, 4, 6, 7]⟩,
  ⟨⟨[0, 2, 9, 9], 2, false⟩, 28, .separated [0, 1, 2, 3, 4, 5, 6]⟩,
  ⟨⟨[0, 2, 9, 9], 1, false⟩, 28, .separated [0, 1, 2, 3, 4, 5, 6, 7]⟩,
  ⟨⟨[0, 0, 3, 13], 1, false⟩, 28, .separated [0, 1, 2, 4, 5, 7]⟩,
  ⟨⟨[0, 2, 8, 15], 0, false⟩, 28, .separated [0, 1, 2, 4, 6, 7]⟩,
  ⟨⟨[0, 2, 8, 13], 4, false⟩, 28, .separated [0, 1, 2, 4, 6, 7]⟩,
  ⟨⟨[0, 2, 8, 13], 2, false⟩, 28, .separated [0, 1, 2, 3, 4, 6]⟩,
  ⟨⟨[0, 2, 8, 13], 1, false⟩, 28, .separated [0, 1, 2, 3, 4, 5, 6, 7]⟩,
  ⟨⟨[4, 8, 9, 10], 0, false⟩, 28, .separated [0, 1, 2, 3, 4, 6, 7]⟩,
  ⟨⟨[0, 2, 8, 11], 4, false⟩, 28, .separated [0, 1, 2, 4, 6, 7]⟩,
  ⟨⟨[0, 2, 8, 11], 2, false⟩, 28, .separated [0, 1, 2, 3, 4, 6]⟩,
  ⟨⟨[0, 2, 8, 11], 1, false⟩, 28, .separated [0, 1, 2, 3, 4, 5, 6, 7]⟩,
  ⟨⟨[0, 0, 3, 12], 6, false⟩, 28, .separated [0, 1, 2, 4, 5, 6, 7]⟩,
  ⟨⟨[0, 2, 8, 9], 6, false⟩, 28, .separated [0, 1, 2, 3, 4, 6]⟩,
  ⟨⟨[0, 2, 8, 9], 5, false⟩, 28, .separated [0, 1, 2, 3, 4, 5, 6, 7]⟩,
  ⟨⟨[0, 0, 3, 12], 5, false⟩, 28, .separated [0, 1, 2, 4, 5, 6, 7]⟩,
  ⟨⟨[0, 2, 8, 9], 3, false⟩, 28, .separated [0, 1, 2, 3, 4, 5, 6, 7]⟩,
  ⟨⟨[0, 0, 3, 12], 3, false⟩, 28, .separated [0, 1, 2, 4, 5, 6, 7]⟩
]

private def fiveLookup (row : Nat) : Nat :=
  let block : Array Nat := match row / 64 with
    | 0 => #[0, 0, 0, 0, 0, 0, 0,
      0, 0, 0, 0, 0, 0, 0,
      0, 0, 0, 0, 0, 0, 0,
      0, 0, 0, 0, 0, 0, 0,
      0, 0, 0, 0, 0, 0, 0,
      0, 0, 0, 0, 0, 0, 0,
      0, 0, 0, 0, 0, 0, 0,
      0, 0, 0, 0, 0, 0, 0,
      0, 0, 0, 0, 0, 0, 0,
      0]
    | 1 => #[0, 0, 0, 0, 0, 0, 0,
      0, 0, 0, 0, 0, 0, 0,
      0, 0, 0, 0, 0, 0, 0,
      0, 0, 0, 0, 0, 0, 0,
      0, 0, 0, 0, 0, 0, 0,
      0, 0, 0, 0, 0, 0, 0,
      0, 0, 0, 0, 0, 0, 0,
      0, 0, 0, 0, 0, 0, 0,
      0, 0, 0, 0, 0, 0, 0,
      0]
    | 2 => #[0, 0, 0, 0, 0, 0, 0,
      0, 0, 0, 0, 0, 0, 0,
      0, 0, 0, 0, 0, 0, 0,
      0, 0, 0, 0, 0, 0, 0,
      0, 0, 0, 0, 0, 0, 0,
      0, 0, 0, 0, 0, 0, 0,
      0, 0, 0, 0, 0, 0, 0,
      0, 0, 0, 0, 0, 0, 0,
      0, 0, 0, 0, 0, 0, 0,
      0]
    | 3 => #[0, 0, 0, 0, 0, 0, 0,
      0, 0, 0, 0, 0, 0, 0,
      0, 0, 0, 0, 0, 0, 0,
      0, 0, 0, 0, 0, 0, 0,
      0, 0, 0, 0, 0, 0, 0,
      0, 0, 0, 0, 0, 0, 0,
      0, 0, 0, 0, 0, 0, 0,
      0, 0, 0, 0, 0, 0, 0,
      0, 0, 0, 0, 0, 0, 0,
      0]
    | 4 => #[0, 0, 0, 0, 0, 0, 0,
      0, 0, 0, 0, 0, 0, 0,
      0, 0, 0, 0, 0, 0, 0,
      0, 0, 0, 0, 0, 0, 0,
      0, 0, 0, 0, 0, 0, 0,
      0, 0, 0, 0, 0, 0, 0,
      0, 0, 0, 0, 0, 0, 0,
      0, 0, 0, 0, 0, 0, 0,
      0, 0, 0, 0, 0, 0, 0,
      0]
    | 5 => #[0, 0, 0, 0, 0, 0, 0,
      0, 0, 0, 0, 1181745669222511412225, 28335352945722971390977, 28620404906707175605249,
      0, 3545237007667534236675, 3545237007667534236675, 0, 7090474015335068473350, 0, 29515944566440382694401,
      3545237005468508881921, 3545237007667534236673, 29953327407254891136001, 7090474015335068473345, 29588646246757771047937, 3545237007667534236673, 3545237007667534236675,
      3545237007667534236675, 0, 0, 4726982676890045648900, 4726982676890045648900, 0, 8272219684557579885575,
      0, 4726982676890045648900, 4726982676890045648900, 4726982676890045648900, 4726982676890045648900, 0, 10635711023002602710025,
      0, 10635711023002602710025, 0, 519461467164166073615361, 4726982673591507616769, 4726982676890045648897, 514062826650917596562433,
      8272219684557579885569, 82723349770378941634561, 4726982676890045648897, 4726982676890045648900, 4726982676890045648900, 4726982676890045648900, 492787944734294186918913,
      10635711023002602710017, 132357820799229028843521, 10635711023002602710025, 367534432359739802573825, 4726982676890045648897, 4726982676890045648900, 4726982676890045648900,
      4726982676890045648900]
    | 6 => #[4726982676890045648900, 4611690416478093316, 0, 3545237007667534236675, 3545237007667534236675, 0, 7090474015335068473350,
      0, 3545237007667534236675, 3545237007667534236675, 3545237007667534236675, 3545237007667534236675, 0, 10635711023002602710025,
      0, 10635711023002602710025, 0, 3545237007667534236675, 3545237007667534236675, 3545237007667534236675, 3545237007667534236675,
      3545237007667534236675, 3545237007667534236675, 0, 7090474015335068473350, 0, 7090474015335068473350, 0,
      7090474015335068473350, 0, 29850620565863772718081, 3545237007667534236673, 3545237007667534236675, 29850621088132293421057, 7090474015335068473350,
      29588646246757771048015, 3545237007667534236675, 3545237007667534236675, 3545237007667534236675, 0, 29850620996872744349697, 10635711023002602710025,
      29646349796814245445753, 10635711023002602710025, 29850620923205387607376, 3545237007667534236675, 3545237007667534236675, 3545237007667534236675, 3545237007667534236675,
      3545237007667534236675, 3458767812358569987, 29850620907812215382328, 7090474015335068473350, 29588646246757771048015, 7090474015335068473350, 29850620907812215381304,
      7090474015335068473350, 0, 3458767812358569987, 3458767812358569987, 3458767812358569987, 0, 3458767812358569987,
      3458767812358569987]
    | 7 => #[0, 0, 0, 230221136282420704711685, 207987238721048468788229, 0, 9453965353780091297800,
      0, 230742766835649351783429, 9453965353780091297797, 118178025691163011420165, 9453965353780091297800, 0, 11817456692225114122250,
      0, 11817456692225114122250, 0, 230598510909950922855429, 11817456692225114122245, 177263003308179854612485, 11817456692225114122250,
      230598511409129675202565, 11817456692225114122250, 0, 9453965353780091297800, 0, 9453965353780091297800, 0,
      9453965353780091297800, 0, 230560426542921211491333, 9453965353780091297800, 118178025691163011420351, 9453965353780091297800, 230560426542921211491799,
      9453965353780091297800, 118178025691163011420351, 9223380832956186632, 0, 14182297983558928575499, 0, 14182298267233190934539,
      0, 14182157302145798563851, 0, 14182157302145798564030, 0, 0, 454528928024708451927041,
      28369973241987466265601, 0, 0, 3545237007667534236675, 3545237007667534236675, 0, 7090474015335068473350,
      0, 17817265821811655836673, 3545237007667534236673, 0, 17817266245124034526209, 7090474015335068473350, 17782678248141772354627,
      3545237007667534236675]
    | 8 => #[0, 3545237007667534236675, 0, 0, 4726982676890045648900, 4726982676890045648900, 0,
      8272219684557579885575, 0, 4726982676890045648900, 4726982676890045648900, 4726982676890045648900, 4726982676890045648900, 0,
      10635711023002602710025, 0, 10635711023002602710025, 0, 455026323582418689197057, 4726982676890045648897, 0,
      455026324068403291546625, 8272219684557579885575, 82723349770378941634635, 4726982676890045648900, 0, 4726982676890045648900, 0,
      455004396008810771545089, 10635711023002602710025, 132357820799229028843637, 10635711023002602710025, 367534432359739802574154, 4726982676890045648900, 0,
      4726982676890045648900, 0, 4726982676890045648900, 0, 0, 3545237007667534236675, 3545237007667534236675,
      0, 7090474015335068473350, 0, 3545237007667534236675, 3545237007667534236675, 3545237007667534236675, 3545237007667534236675,
      0, 10635711023002602710025, 0, 10635711023002602710025, 0, 3545237007667534236675, 3545237007667534236675,
      3545237007667534236675, 3545237007667534236675, 3545237007667534236675, 3545237007667534236675, 0, 7090474015335068473350, 0,
      7090474015335068473350]
    | 9 => #[0, 7090474015335068473350, 0, 17817266120879110385665, 3545237007667534236675, 0, 17817266120879110386142,
      7090474015335068473350, 17782678248141772354627, 3545237007667534236675, 0, 3545237007667534236675, 0, 17817266120879110386053,
      10635711023002602710025, 17817265947156100006005, 10635711023002602710025, 17817266120879110385994, 3545237007667534236675, 0, 3545237007667534236675,
      0, 3545237007667534236675, 0, 17817266120879110385976, 7090474015335068473350, 17782678248141772354627, 7090474015335068473350,
      17817266120879110385976, 7090474015335068473350, 0, 3458767812358569987, 0, 3458767812358569987, 0,
      3458767812358569987, 0, 0, 0, 216050574688296468744194, 216281383043510826960898, 203260255106273037694978,
      216642602133265949132802, 9453965353780091297794, 94540806462604055756802, 216281383538291532831746, 9453965353780091297800, 94540806462604055756905, 9453965353780091297800,
      216474111212050184144898, 11817456692225114122242, 147719361576517557679106, 11817456692225114122250, 216452170062757097719810, 216281383400852448158722, 11817456692225114122250,
      147719361576517557679260, 11817456692225114122250, 216281383400852448159181, 11817456692225114122250, 216403713530858176829442, 9453965353780091297800, 94540806462604055756989,
      9453965353780091297800]
    | 10 => #[216403713530858176829907, 9453965353780091297800, 94540806462604055756989, 216281383368966579464490, 9453965353780091297800, 94540806462604055756905, 9453965353780091297800,
      216281383368966579464490, 9453965353780091297800, 94540806462604055756905, 9223380832956186632, 216381787419603189630978, 14182103211671143069698, 216272150878673243931650,
      14182103211671143069971, 216381787947369269518338, 14182103211671143069759, 127628532276031232520300, 14182103211671143069759, 0, 173716614341082381026305,
      28369973493775868334081, 0, 173716614891938233442305, 9453965353780091297800, 94540806462604055756887, 28369973493775868334507, 0,
      28369973332147503710295, 0, 173716614731409382545409, 11817456692225114122250, 147719361576517557679242, 11817456692225114122250, 173716614730309863557494,
      28369973493775868334395, 0, 28369973380526062564490, 0, 28369973493775868334395, 0, 173716614675334234948913,
      9453965353780091297800, 94540806462604055756887, 9453965353780091297800, 173716614675334234948913, 9453965353780091297800, 94540806462604055756887, 28369973493775868334378,
      0, 28369973332147503710295, 0, 28369973493775868334378, 0, 28369973332147503710295, 0,
      173716614643448368355329, 14182103211671143069735, 173716614556586862642379, 14182103211671143069735, 173716614643448368355824, 14182103211671143069735, 127628532276031232520300,
      14182103211671143069735]
    | 11 => #[0, 34029884879900930, 0, 33993600996148427, 0, 34029884879900930, 0,
      33895744461189228, 0, 0, 0, 0, 301052017331444982481921, 28378051573826578285569,
      28378051841008159938561, 0, 3545237007667534236675, 3545237007667534236675, 0, 7090474015335068473350, 0,
      29728288163157825815553, 3545237007667534236673, 3545237007667534236675, 29728288595266305924097, 7090474015335068473350, 0, 3545237007667534236675,
      3545237007667534236675, 0, 0, 0, 4726982676890045648900, 4726982676890045648900, 0,
      8272219684557579885575, 0, 4726982676890045648900, 4726982676890045648900, 4726982676890045648900, 4726982676890045648900, 0,
      10635711023002602710025, 0, 10635711023002602710025, 0, 301534412524684544312321, 4726982676890045648897, 4726982676890045648900,
      301534413018365734353921, 8272219684557579885575, 82723349770378941634636, 4726982676890045648900, 4726982676890045648900, 4726982676890045648900, 4726982676890045648900,
      301520561024517776238593, 10635711023002602710025, 132357820799229028843639, 10635711023002602710025, 301421301599564769582414, 4726982676890045648900, 4726982676890045648900,
      4726982676890045648900]
    | 12 => #[4726982676890045648900, 4726982676890045648900, 4611690416478093316, 0, 3545237007667534236675, 3545237007667534236675, 0,
      7090474015335068473350, 0, 3545237007667534236675, 3545237007667534236675, 0, 0, 0,
      10635711023002602710025, 0, 10635711023002602710025, 0, 3545237007667534236675, 3545237007667534236675, 3545237007667534236675,
      3545237007667534236675, 3545237007667534236675, 3545237007667534236675, 0, 7090474015335068473350, 0, 0,
      0, 7090474015335068473350, 0, 29728288433637948650497, 3545237007667534236675, 3545237007667534236675, 29728288433637948650977,
      7090474015335068473350, 0, 3545237007667534236675, 3545237007667534236675, 0, 0, 29728288433637948650884,
      10635711023002602710025, 29646349796814245445751, 10635711023002602710025, 29728288433637948650830, 3545237007667534236675, 3545237007667534236675, 3545237007667534236675,
      3545237007667534236675, 3545237007667534236675, 3458767812358569987, 29728288433637948650808, 7090474015335068473350, 0, 0,
      29728288433637948650808, 7090474015335068473350, 0, 3458767812358569987, 3458767812358569987, 0, 0,
      3458767812358569987]
    | 13 => #[3458767812358569987, 0, 0, 0, 230456560827257412654085, 198533272429382992046085, 0,
      9453965353780091297800, 0, 230456561311042991752197, 9453965353780091297800, 118178025691163011420267, 9453965353780091297800, 0,
      11817456692225114122250, 0, 11817456692225114122250, 0, 230456561176902445110277, 11817456692225114122250, 177263003308179854612658,
      11817456692225114122250, 230456561176902445110734, 11817456692225114122250, 0, 9453965353780091297800, 0, 9453965353780091297800,
      0, 9453965353780091297800, 0, 230456561148315114448169, 9453965353780091297800, 118178025691163011420267, 9453965353780091297800,
      230456561148315114448169, 9453965353780091297800, 118178025691163011420267, 9223380832956186632, 0, 14182109970369124257803, 0,
      14182109970369124258080, 0, 14182109970369124257860, 0, 14182109970369124257860, 0, 170171377336713384821761,
      28378051828913518386177, 28378051748649093988512, 170171377883171186528257, 9453965353780091297800, 107538855899248538512475, 28378051828913518386602, 9453965353780091297800,
      28378051672782719249499, 9453965353780091297800, 170171377722642335631361, 11817456692225114122250, 164262648021929086299275, 11817456692225114122250, 170171377722642335631742,
      28378051828913518386490]
    | 14 => #[11817456692225114122250, 28378051725559327763595, 11817456692225114122250, 28378051828913518386490, 11817456692225114122250, 170171377669865726066992, 9453965353780091297800,
      107538855899248538512475, 9453965353780091297800, 170171377669865726066992, 9453965353780091297800, 107538855899248538512475, 28378051828913518386473, 9453965353780091297800,
      28378051672782719249499, 9453965353780091297800, 28378051828913518386473, 9453965353780091297800, 28378051672782719249499, 9223380832956186632, 170171377633581808764929,
      14182109970369124257835, 170171377559914458329292, 14182109970369124257835, 170171377633581808765438, 14182109970369124257835, 170171377559914458329292, 14182109970369124257835,
      0, 28378051828913518386433, 14182109970369124257835, 28378051797027651793100, 14182109970369124257835, 28378051828913518386433, 14182109970369124257835,
      28378051797027651793100, 14182109970369124257835, 0, 0, 0, 3545237007667534236675, 3545237007667534236675,
      0, 7090474015335068473350, 0, 3545237007667534236675, 3545237007667534236675, 0, 0,
      0, 11817456692225114122250, 0, 11817456692225114122250, 0, 3545237007667534236675, 3545237007667534236675,
      3545237007667534236675, 3545237007667534236675, 3545237007667534236675, 3545237007667534236675, 0, 7090474015335068473350, 0,
      0]
    | 15 => #[0, 7090474015335068473350, 0, 3545237007667534236675, 3545237007667534236675, 0, 0,
      3545237007667534236675, 3545237007667534236675, 0, 0, 0, 14182109970369124257843, 0,
      14182109970369124257843, 0, 14182109970369124257843, 0, 14182109970369124257843, 0, 3545237007667534236675,
      3545237007667534236675, 3545237007667534236675, 3545237007667534236675, 3545237007667534236675, 3545237007667534236675, 3545237007667534236675, 3545237007667534236675,
      0, 0, 0, 6448748550, 0, 0, 0,
      6448748550, 0, 0, 0, 0, 0, 0,
      226895172784337445716993, 28369973287067484987393, 0, 0, 3545237007667534236675, 3545237007667534236675, 0,
      7090474015335068473350, 0, 17817266300099612679169, 3545237007667534236675, 0, 17817266245124031290765, 7090474015335068473350,
      0, 0, 0, 0, 0, 0, 4726982676890045648900,
      4726982676890045648900]
    | 16 => #[0, 8272219684557579885575, 0, 4726982676890045648900, 4726982676890045648900, 4726982676890045648900, 0,
      0, 10635711023002602710025, 0, 10635711023002602710025, 0, 226895173226341550424065, 4726982676890045648900,
      0, 226895173226341550424518, 8272219684557579885575, 82723349770378941634635, 4726982676890045648900, 0, 4726982676890045648900,
      0, 226895173226341543072148, 10635711023002602710025, 132357820799229028843637, 10635711023002602710025, 226895173141679060606282, 4726982676890045648900,
      0, 4726982676890045648900, 0, 4726982676890045648900, 0, 0, 3545237007667534236675,
      3545237007667534236675, 0, 7090474015335068473350, 0, 3545237007667534236675, 3545237007667534236675, 0,
      0, 0, 10635711023002602710025, 0, 10635711023002602710025, 0, 3545237007667534236675,
      3545237007667534236675, 3545237007667534236675, 3545237007667534236675, 3545237007667534236675, 3545237007667534236675, 0, 7090474015335068473350,
      0, 0, 0, 7090474015335068473350, 0, 17817266079097622342891, 3545237007667534236675,
      0]
    | 17 => #[17817266079097622342891, 7090474015335068473350, 0, 0, 0, 0, 0,
      17817266079097622342891, 10635711023002602710025, 17817265947156100006005, 0, 17817266079097622342891, 3545237007667534236675, 0,
      3545237007667534236675, 0, 3545237007667534236675, 0, 17817266079097622342891, 7090474015335068473350, 0,
      0, 17817266079097622342891, 7090474015335068473350, 0, 0, 0, 0,
      0, 0, 0, 0, 0, 212714221390240851953666, 212714221621138513152002,
      197351526760159405841575, 212714221949892805788674, 9453965353780091297800, 94540806462604055756884, 212714221621138513152444, 9453965353780091297800, 94540806462604055756884,
      0, 212714221789363954891778, 11817456692225114122250, 147719361576517557679233, 11817456692225114122250, 212714221778368821807463, 212714221621138513152322,
      11817456692225114122250, 147719361576517557679233, 11817456692225114122250, 212714221621138513152322, 11817456692225114122250, 212714221725592218553651, 9453965353780091297800,
      94540806462604055756884, 9453965353780091297800, 212714221725592218553651, 9453965353780091297800, 94540806462604055756884, 212714221621138513152297, 9453965353780091297800,
      94540806462604055756884]
    | 18 => #[0, 212714221621138513152297, 9453965353780091297800, 94540806462604055756884, 0, 212714221701402940701698, 14182103211671143069722,
      212714221604645820892358, 14182103211671143069722, 212714221701402940702179, 14182103211671143069722, 127628532276031232520300, 14182103211671143069722, 0,
      166626139360375183916033, 28369973287067484987626, 0, 166626139360375183916529, 9453965353780091297800, 94540806462604055756884, 28369973287067484987626,
      0, 28369973287067484987476, 0, 166626139360375183916383, 11817456692225114122250, 147719361576517557679233, 11817456692225114122250,
      166626139360375183916383, 28369973287067484987626, 0, 28369973287067484987521, 0, 28369973287067484987626, 0,
      166626139360375183916336, 9453965353780091297800, 94540806462604055756884, 9453965353780091297800, 166626139360375183916336, 9453965353780091297800, 94540806462604055756884,
      28369973287067484987626, 0, 28369973287067484987476, 0, 28369973287067484987626, 0, 28369973287067484987476,
      0, 166626139360375183916302, 14182103211671143069722, 166626139360375183916230, 14182103211671143069722, 166626139360375183916302, 14182103211671143069722,
      127628532276031232520300, 14182103211671143069722, 0, 33823176693686506, 0, 33823176693686470, 0,
      33823176693686506]
    | 19 => #[0, 33823176693686380, 0, 0, 0, 125265040937589434071042, 3545237007667534236675,
      3545237007667534236675, 125265040937589434071529, 7090474015335068473350, 0, 3545237007667534236675, 3545237007667534236675, 0,
      0, 125265040937589434071384, 11817456692225114122250, 125265040937589434071169, 11817456692225114122250, 125265040937589434071384, 3545237007667534236675,
      3545237007667534236675, 3545237007667534236675, 3545237007667534236675, 3545237007667534236675, 3545237007667534236675, 125265040937589434071347, 7090474015335068473350,
      0, 0, 125265040937589434071347, 7090474015335068473350, 0, 3545237007667534236675, 3545237007667534236675,
      0, 0, 3545237007667534236675, 3545237007667534236675, 0, 0, 125265040937589434071303,
      14182103211671143069722, 125265040937589434071238, 14182103211671143069722, 125265040937589434071303, 14182103211671143069722, 125265040937588359278700, 14182103211671143069722,
      0, 3545237007667534236675, 3545237007667534236675, 3545237007667534236675, 3545237007667534236675, 3545237007667534236675, 3545237007667534236675,
      3545237007667534236675, 3545237007667534236675, 0, 0, 117152266503, 6448748550, 0,
      0]
    | 20 => #[117152266503, 6448748550, 0, 0, 0, 0, 0,
      16990772608988253, 3381001479785475, 0, 16990772608988253, 6762002959570950, 0, 0,
      0, 0, 0, 16990772608988253, 11270004932618250, 16990772608988253, 0,
      16990772608988253, 3381001479785475, 0, 3381001479785475, 0, 3381001479785475, 0,
      16990772608988253, 6762002959570950, 0, 0, 16990772608988253, 6762002959570950, 0,
      0, 0, 0, 0, 0, 0, 0,
      0, 16990772608988253, 15783502318417946, 16990772608988253, 0, 16990772608988253, 15783502318417946,
      16990772608988253, 0, 0, 3380998255414275, 0, 3380998255414275, 0,
      3380998255414275, 0, 3380998255414275, 0, 0, 0, 19424965725,
      6448748550]
    | 21 => #[0, 0, 19424965725, 6448748550, 0, 0, 0,
      0, 0, 0, 0, 0, 0, 0,
      0, 0, 0, 0, 0, 0, 0,
      0, 185354038501138674746369, 28390746095288040031233, 28390746358071570975745, 0, 3545237007667534236675, 3545237007667534236675,
      0, 7090474015335068473350, 0, 30107974263211824251905, 3545237007667534236673, 3545237007667534236675, 29953327854756548727809,
      7090474015335068473350, 29588646246757771048005, 3545237007667534236675, 3545237007667534236675, 3545237007667534236675, 0, 0,
      4726982676890045648900, 4726982676890045648900, 0, 8272219684557579885575, 0, 4726982676890045648900, 4726982676890045648900,
      4726982676890045648900, 4726982676890045648900, 0, 10635711023002602710025, 0, 10635711023002602710025, 0,
      185785653356731502167041, 4726982676890045648897, 4726982676890045648900, 185785653868004895046657, 8272219684557579885575, 82723349770378941634637, 4726982676890045648900,
      4726982676890045648900]
    | 22 => #[4726982676890045648900, 4726982676890045648900, 185785653795437061490689, 10635711023002602710025, 132357820799229028843640, 10635711023002602710025, 0,
      4726982676890045648900, 4726982676890045648900, 4726982676890045648900, 4726982676890045648900, 0, 0, 0,
      3545237007667534236675, 3545237007667534236675, 0, 7090474015335068473350, 0, 3545237007667534236675, 3545237007667534236675,
      3545237007667534236675, 3545237007667534236675, 0, 10635711023002602710025, 0, 10635711023002602710025, 0,
      3545237007667534236675, 3545237007667534236675, 3545237007667534236675, 3545237007667534236675, 0, 0, 0,
      7090474015335068473350, 0, 7090474015335068473350, 0, 0, 0, 29769835237566705798145,
      3545237007667534236675, 3545237007667534236675, 29769835237566705798635, 7090474015335068473350, 29588646246757771048005, 3545237007667534236675, 3545237007667534236675,
      3545237007667534236675, 0, 29769835237566705798531, 10635711023002602710025, 29646349796814245445752, 10635711023002602710025, 0,
      3545237007667534236675, 3545237007667534236675, 3545237007667534236675, 3545237007667534236675, 0, 0, 29769835237566705798456,
      7090474015335068473350]
    | 23 => #[29588646246757771048005, 7090474015335068473350, 0, 0, 0, 3458767812358569987, 3458767812358569987,
      3458767812358569987, 0, 0, 0, 0, 0, 0,
      230465793206502112105477, 192624544083270434984965, 0, 9453965353780091297800, 0, 230465793673795001048069, 9453965353780091297800,
      118178025691163011420271, 9453965353780091297800, 0, 11817456692225114122250, 0, 11817456692225114122250, 0,
      230465793550649581174789, 11817456692225114122250, 177263003308179854612668, 11817456692225114122250, 230465793550649581175249, 11817456692225114122250, 0,
      9453965353780091297800, 0, 9453965353780091297800, 0, 9453965353780091297800, 0, 230465793526460301222184,
      9453965353780091297800, 118178025691163011420271, 9453965353780091297800, 230465793526460301222184, 9453965353780091297800, 118178025691163011420271, 9223380832956186632,
      0, 14182117862663596829707, 0, 14182117862663596829998, 0, 14182117862663596829785, 0,
      14182117862663596829785, 0, 157172176113261379322881, 28390746355872543518721, 28390746269011043056799, 157172176654221617642497, 9453965353780091297800,
      108720601568471049924700]
    | 24 => #[28390746355872543519145, 9453965353780091297800, 28390746195343693672540, 9453965353780091297800, 157172176493692766745601, 11817456692225114122250, 157172176266093641478284,
      11817456692225114122250, 157172176493692766745990, 28390746355872543519033, 11817456692225114122250, 28390746248120302186636, 11817456692225114122250, 28390746355872543519033,
      11817456692225114122250, 157172176445314207890735, 9453965353780091297800, 108720601568471049924700, 9453965353780091297800, 157172176445314207890735, 9453965353780091297800,
      108720601568471049924700, 28390746355872543519016, 9453965353780091297800, 28390746195343693672540, 9453965353780091297800, 28390746355872543519016, 9453965353780091297800,
      28390746195343693672540, 9223380832956186632, 157172176404632239878145, 14182117862663596829741, 157172176339760990862543, 14182117862663596829741, 157172176404632239878595,
      14182117862663596829741, 157172176339760990862543, 14182117862663596829741, 0, 28390746355872543518976, 14182117862663596829741, 28390746321787651570895,
      14182117862663596829741, 28390746355872543518976, 14182117862663596829741, 28390746321787651570895, 14182117862663596829741, 0, 0,
      0, 3545237007667534236675, 3545237007667534236675, 0, 7090474015335068473350, 0, 3545237007667534236675,
      3545237007667534236675, 3545237007667534236675, 3545237007667534236675, 0, 11817456692225114122250, 0, 11817456692225114122250,
      0]
    | 25 => #[3545237007667534236675, 3545237007667534236675, 3545237007667534236675, 3545237007667534236675, 3545237007667534236675, 3545237007667534236675, 0,
      7090474015335068473350, 0, 7090474015335068473350, 0, 7090474015335068473350, 0, 3545237007667534236675,
      3545237007667534236675, 3545237007667534236675, 3545237007667534236675, 3545237007667534236675, 3545237007667534236675, 3545237007667534236675, 3458767812358569987,
      0, 14182117862663596829751, 0, 14182117862663596829751, 0, 14182117862663596829751, 0,
      14182117862663596829751, 0, 3545237007667534236675, 3545237007667534236675, 3545237007667534236675, 3545237007667534236675, 3545237007667534236675,
      3545237007667534236675, 3545237007667534236675, 3545237007667534236675, 0, 0, 0, 7090474015335068473350,
      0, 7090474015335068473350, 0, 7090474015335068473350, 0, 7090474015335068473350, 0,
      0, 0, 29614038689376041527297, 3545237007667534236675, 3545237007667534236675, 29614038689376041527783, 7090474015335068473350,
      29588646246757771048005, 3545237007667534236675, 3545237007667534236675, 3545237007667534236675, 0, 29614038689376041527638, 11817456692225114122250,
      29614038689376041527436]
    | 26 => #[11817456692225114122250, 29614038689376041527638, 3545237007667534236675, 3545237007667534236675, 3545237007667534236675, 3545237007667534236675, 3545237007667534236675,
      3545237007667534236675, 29614038689376041527599, 7090474015335068473350, 29588646246757771048005, 7090474015335068473350, 29614038689376041527599, 7090474015335068473350,
      29588646246757771048005, 3545237007667534236675, 3545237007667534236675, 3545237007667534236675, 0, 3545237007667534236675, 3545237007667534236675,
      3545237007667534236675, 0, 29614038689376041527556, 14182117862663596829741, 29614038689376041527503, 14182117862663596829741, 29614038689376041527556,
      14182117862663596829741, 29614038689376041527503, 14182117862663596829741, 0, 3545237007667534236675, 3545237007667534236675, 3545237007667534236675,
      3545237007667534236675, 3545237007667534236675, 3545237007667534236675, 3545237007667534236675, 3545237007667534236675, 0, 0,
      29614038689376041527556, 7090474015335068473350, 29588646246757771048005, 7090474015335068473350, 29614038689376041527556, 7090474015335068473350, 29588646246757771048005,
      7090474015335068473350, 0, 0, 0, 3381001479785475, 3381001479785475, 3381001479785475,
      0, 3381001479785475, 3381001479785475, 3381001479785475, 0, 0, 0,
      0]
    | 27 => #[0, 0, 4726982676890045648900, 4726982676890045648900, 0, 8272219684557579885575, 0,
      4726982676890045648900, 4726982676890045648900, 4726982676890045648900, 4726982676890045648900, 0, 10635711023002602710025, 0,
      10635711023002602710025, 0, 4726982676890045648900, 4726982676890045648900, 4726982676890045648900, 4726982676890045648900, 0,
      0, 0, 8272219684557579885575, 0, 8272219684557579885575, 0, 0,
      0, 4726982676890045648900, 4726982676890045648900, 4726982676890045648900, 4726982676890045648900, 0, 0,
      0, 0, 0, 14182117862663596829756, 0, 14182117862663596829756, 0,
      14182117862663596829756, 0, 14182117862663596829756, 0, 4726982676890045648900, 4726982676890045648900, 4726982676890045648900,
      4726982676890045648900, 4726982676890045648900, 4726982676890045648900, 4726982676890045648900, 4726982676890045648900, 0, 0,
      0, 8272219684557579885575, 0, 8272219684557579885575, 0, 8272219684557579885575, 0,
      8272219684557579885575]
    | 28 => #[0, 0, 0, 4726982676890045648900, 4726982676890045648900, 4726982676890045648900, 4726982676890045648900,
      4726982676890045648900, 4726982676890045648900, 4726982676890045648900, 4726982676890045648900, 0, 0, 0,
      0, 0, 0, 0, 0, 0, 0,
      0, 0, 0, 0, 0, 0, 0,
      0, 133537263876720638821377, 28369973300261637115905, 0, 0, 3545237007667534236675, 3545237007667534236675,
      0, 7090474015335068473350, 0, 17817266353975808484353, 3545237007667534236675, 0, 17817266245124034526620,
      7090474015335068473350, 17782678248141772354627, 3545237007667534236675, 0, 3545237007667534236675, 0, 0,
      4726982676890045648900, 4726982676890045648900, 0, 8272219684557579885575, 0, 4726982676890045648900, 4726982676890045648900,
      4726982676890045648900, 4726982676890045648900, 0, 10635711023002602710025, 0, 10635711023002602710025, 0,
      133537264275843748058113]
    | 29 => #[4726982676890045648900, 0, 133537264275843748058580, 8272219684557579885575, 82723349770378941634635, 4726982676890045648900, 0,
      4726982676890045648900, 0, 133537264275843748058511, 10635711023002602710025, 132356667877724421996661, 10635711023002602710025, 0,
      4611690416478093316, 0, 4611690416478093316, 0, 0, 0, 0,
      3545237007667534236675, 3545237007667534236675, 0, 7090474015335068473350, 0, 3545237007667534236675, 3545237007667534236675,
      3545237007667534236675, 3545237007667534236675, 0, 10635711023002602710025, 0, 10635711023002602710025, 0,
      3545237007667534236675, 3545237007667534236675, 3545237007667534236675, 3545237007667534236675, 0, 0, 0,
      7090474015335068473350, 0, 7090474015335068473350, 0, 0, 0, 17817266057107368795351,
      3545237007667534236675, 0, 17817266057107368795351, 7090474015335068473350, 17782678248141772354627, 3545237007667534236675, 0,
      3545237007667534236675, 0, 17817266057107368795351, 10635711023002602710025, 17817265947156100006005, 10635711023002602710025, 0,
      3458767812358569987]
    | 30 => #[0, 3458767812358569987, 0, 0, 0, 17817266057107368795351, 7090474015335068473350,
      17782678248141772354627, 7090474015335068473350, 0, 0, 0, 3458767812358569987, 0,
      3458767812358569987, 0, 0, 0, 0, 0, 186715824572846038845442,
      186715824812539801462786, 186715820245158776178850, 186715825128099941970946, 9453965353780091297800, 94540806462604055756885, 186715824812539801463213, 9453965353780091297800,
      94540806462604055756885, 9453965353780091297800, 186715824967571091074050, 11817456692225114122250, 147719361576517557679236, 11817456692225114122250, 186715824960974008699248,
      186715824812539801463101, 11817456692225114122250, 147719361576517557679236, 11817456692225114122250, 186715824812539801463101, 11529226041195233290, 186715824907097892768050,
      9453965353780091297800, 94540806462604055756885, 9453965353780091297800, 186715824907097892768050, 9453965353780091297800, 94540806462604055756885, 186715824812539801463080,
      9453965353780091297800, 94540806462604055756885, 9453965353780091297800, 186715824812539801463080, 9223380832956186632, 94540806462604055756885, 9223380832956186632,
      186715824879610076883970, 14182103211671143069729, 186715824787251007784136, 14182103211671143069729, 186715824879610076884452, 14182103211671143069729, 127628532276031232520300,
      14182103211671143069729]
    | 31 => #[0, 133537264016354455981057, 28369973300261637116146, 0, 133537264016354455981548, 9453965353780091297800, 94540806462604055756885,
      28369973300261637116146, 0, 28369973300261637115989, 0, 133537264016354455981402, 11817456692225114122250, 133537264015249571443844,
      11817456692225114122250, 133537264016354455981402, 28369973300261637116146, 0, 28369973300261637116036, 0, 28369973300261637116146,
      0, 133537264016354455981359, 9453965353780091297800, 94540806462604055756885, 9453965353780091297800, 133537264016354455981359, 9453965353780091297800,
      94540806462604055756885, 28369973300261637116146, 0, 28369973300261637115989, 0, 28369973300261637116146, 0,
      28369973300261637115989, 0, 133537264016354455981321, 14182103211671143069729, 133537264016354455981256, 14182103211671143069729, 133537264016354455981321,
      14182103211671143069729, 127628532276031232520300, 14182103211671143069729, 0, 33836370833232114, 0, 33836370833232072,
      0, 33836370833232114, 0, 33836370833231980, 0, 0, 0,
      115811075583809342773250, 3545237007667534236675, 3545237007667534236675, 115811075583809342773736, 7090474015335068473350, 94540806462604055756885, 3545237007667534236675,
      3545237007667534236675]
    | 32 => #[3545237007667534236675, 3545237007667534236675, 115811075583809342773591, 11817456692225114122250, 115811075583809342773380, 11817456692225114122250, 115811075583809342773591,
      3545237007667534236675, 3545237007667534236675, 3545237007667534236675, 3545237007667534236675, 3545237007667534236675, 3458767812358569987, 115811075583809342773554,
      7090474015335068473350, 94540806462604055756885, 7090474015335068473350, 115811075583809342773554, 7090474015335068473350, 94540806462604055756885, 3545237007667534236675,
      3545237007667534236675, 3545237007667534236675, 3545237007667534236675, 3545237007667534236675, 3458767812358569987, 3545237007667534236675, 3458767812358569987,
      115811075583809342773510, 14182103211671143069729, 115811075583809342773448, 14182103211671143069729, 115811075583809342773510, 14182103211671143069729, 115811075583809342773356,
      14182103211671143069729, 0, 3545237007667534236675, 3545237007667534236675, 3545237007667534236675, 3545237007667534236675, 3545237007667534236675,
      3545237007667534236675, 3545237007667534236675, 3545237007667534236675, 0, 0, 115811075583809342773510, 7090474015335068473350,
      94540806462604055756885, 7090474015335068473350, 115811075583809342773510, 7090474015335068473350, 94540806462604055756885, 7090474015335068473350, 0,
      0, 0, 17803430852816900540498, 3545237007667534236675, 0, 17803430852816900540498, 7090474015335068473350,
      17782678248141772354627]
    | 33 => #[3545237007667534236675, 0, 3545237007667534236675, 0, 17803430852816900540498, 11817456692225114122250, 17803430852816900540498,
      11817456692225114122250, 17803430852816900540498, 3545237007667534236675, 0, 3545237007667534236675, 0, 3545237007667534236675,
      0, 17803430852816900540498, 7090474015335068473350, 17782678248141772354627, 7090474015335068473350, 17803430852816900540498, 7090474015335068473350,
      17782678248141772354627, 3545237007667534236675, 0, 3545237007667534236675, 0, 3545237007667534236675, 0,
      3545237007667534236675, 0, 17803430852816900540498, 14182103211671143069729, 17803430852816900540498, 14182103211671143069729, 17803430852816900540498,
      14182103211671143069729, 17803430852816900540498, 14182103211671143069729, 0, 3380998255414275, 0, 3380998255414275,
      0, 3380998255414275, 0, 3380998255414275, 0, 0, 0,
      17803430852816900540498, 7090474015335068473350, 17782678248141772354627, 7090474015335068473350, 17803430852816900540498, 7090474015335068473350, 17782678248141772354627,
      7090474015335068473350, 0, 0, 0, 3380998255414275, 0, 3380998255414275,
      0]
    | 34 => #[3380998255414275, 0, 3380998255414275, 0, 0, 0, 0,
      0, 51996809445793726515202, 4726982676890045648900, 4726982676890045648900, 51996809445793726515686, 8272219684557579885575, 51996809445793726515285,
      4726982676890045648900, 4726982676890045648900, 4726982676890045648900, 4726982676890045648900, 51996809445793726515541, 10635711023002602710025, 51996809445793726515332,
      10635711023002602710025, 0, 4726982676890045648900, 4726982676890045648900, 4726982676890045648900, 4726982676890045648900, 0,
      0, 51996809445793726515506, 8272219684557579885575, 51996809445793726515285, 8272219684557579885575, 0, 0,
      0, 4726982676890045648900, 4726982676890045648900, 4726982676890045648900, 4726982676890045648900, 0, 0,
      0, 0, 51996809445793726515459, 14182103211671143069729, 51996809445793726515400, 14182103211671143069729, 51996809445793726515459,
      14182103211671143069729, 51996809445793726515308, 14182103211671143069729, 0, 4726982676890045648900, 4726982676890045648900, 4726982676890045648900,
      4726982676890045648900, 4726982676890045648900, 4726982676890045648900, 4726982676890045648900, 4726982676890045648900, 0, 0,
      51996809445793726515459]
    | 35 => #[8272219684557579885575, 51996809445793726515285, 8272219684557579885575, 51996809445793726515459, 8272219684557579885575, 51996809445793726515285, 8272219684557579885575,
      0, 0, 0, 4726982676890045648900, 4726982676890045648900, 4726982676890045648900, 4726982676890045648900,
      4726982676890045648900, 4726982676890045648900, 4726982676890045648900, 4726982676890045648900, 0, 0, 0,
      0, 0, 0, 0, 0, 0, 0,
      0, 0, 0, 0, 0, 0, 0,
      26543115592606440471, 4616194016105467908, 0, 26543115592606440471, 8078339528184568839, 26543115592606440471, 4616194016105467908,
      0, 4616194016105467908, 0, 26543115592606440471, 10386436536237302793, 26543115592606440471, 10386436536237302793,
      0, 4611690416478093316, 0, 4611690416478093316, 0, 0, 0,
      26543115592606440471, 8078339528184568839, 26543115592606440471, 8078339528184568839, 0, 0, 0,
      4611690416478093316]
    | 36 => #[0, 4611690416478093316, 0, 0, 0, 0, 0,
      26543115592606440471, 15003763049322526743, 26543115592606440471, 15003763049322526743, 26543115592606440471, 14988000450626715671, 26543115592606440471,
      14988000450626715671, 0, 4507997673885700, 0, 4507997673885700, 0, 4507997673885700,
      0, 4507997673885700, 0, 0, 0, 26543115592606440471, 8078339528184568839,
      26543115592606440471, 8078339528184568839, 26543115592606440471, 8070458228836663303, 26543115592606440471, 8070458228836663303, 0,
      0, 0, 4507997673885700, 0, 4507997673885700, 0, 4507997673885700,
      0, 4507997673885700, 0, 0, 0, 0, 0,
      0, 0, 0, 0, 0, 0, 0,
      0, 0, 0, 0, 0, 0, 0,
      0]
    | 37 => #[0, 0, 0, 0, 0, 0, 0,
      0, 0, 0, 0, 0, 0, 113447585266810519290881,
      28378051636498799845377, 28378051636498799845615, 0, 3545237007667534236675, 3545237007667534236675, 0, 7090474015335068473350,
      0, 29625580714844306767873, 3545237007667534236675, 3545237007667534236675, 29625580627982796856740, 7090474015335068473350, 0,
      3545237007667534236675, 3545237007667534236675, 0, 0, 0, 4726982676890045648900, 4726982676890045648900,
      0, 8272219684557579885575, 0, 4726982676890045648900, 4726982676890045648900, 4726982676890045648900, 4726982676890045648900,
      0, 10635711023002602710025, 0, 10635711023002602710025, 0, 113447585636246780989441, 4726982676890045648900,
      4726982676890045648900, 113447585636246780989910, 8272219684557579885575, 82723349770378941634636, 4726982676890045648900, 4726982676890045648900, 4726982676890045648900,
      4726982676890045648900, 113447585636246780989838, 10635711023002602710025, 113447585392154963460215, 10635711023002602710025, 0, 4726982676890045648900,
      4726982676890045648900]
    | 38 => #[4726982676890045648900, 4726982676890045648900, 0, 0, 0, 3545237007667534236675, 3545237007667534236675,
      0, 7090474015335068473350, 0, 3545237007667534236675, 3545237007667534236675, 0, 0,
      0, 10635711023002602710025, 0, 10635711023002602710025, 0, 3545237007667534236675, 3545237007667534236675,
      3545237007667534236675, 3545237007667534236675, 0, 0, 0, 0, 0,
      0, 0, 0, 0, 29625580420174902932685, 3545237007667534236675, 3545237007667534236675,
      29625580420174902932685, 7090474015335068473350, 0, 3545237007667534236675, 3545237007667534236675, 0, 0,
      29625580420174902932685, 10635711023002602710025, 29625580321218760917111, 10635711023002602710025, 0, 3545237007667534236675, 3545237007667534236675,
      3545237007667534236675, 3545237007667534236675, 0, 0, 0, 0, 0,
      0, 0, 0, 0, 0, 0, 0,
      0]
    | 39 => #[0, 0, 0, 0, 0, 230456561068050687948805, 190261052744824337368225,
      0, 9453965353780091297800, 0, 230456561068050687949228, 9453965353780091297800, 118178025691163011420267, 9453965353780091297800,
      0, 11817456692225114122250, 0, 11817456692225114122250, 0, 230456561068050687949116, 11817456692225114122250,
      177263003308179854612658, 11817456692225114122250, 230456561068050687949116, 11817456692225114122250, 0, 9453965353780091297800, 0,
      9453965353780091297800, 0, 9453965353780091297800, 0, 230456561068050687949096, 9453965353780091297800, 118178025691163011420267,
      9453965353780091297800, 230456561068050687949096, 9453965353780091297800, 0, 0, 0, 14182109970369124257828,
      0, 14182109970369124257828, 0, 14182109970369124257828, 0, 14182109970369124257828, 0,
      113447585399851554304001, 28378051636498799845625, 28378051636498799845535, 113447585399851554304490, 9453965353780091297800, 107538855899248538512475, 28378051636498799845625,
      9453965353780091297800, 28378051636498799845467, 9453965353780091297800, 113447585399851554304345, 11817456692225114122250, 113447585399851554304139, 11817456692225114122250,
      113447585399851554304345]
    | 40 => #[28378051636498799845625, 11817456692225114122250, 28378051636498799845515, 11817456692225114122250, 28378051636498799845625, 11817456692225114122250, 113447585399851554304303,
      9453965353780091297800, 107538855899248538512475, 9453965353780091297800, 113447585399851554304303, 9453965353780091297800, 0, 28378051636498799845625,
      9453965353780091297800, 28378051636498799845467, 9453965353780091297800, 28378051636498799845625, 9453965353780091297800, 0, 0,
      113447585399851554304264, 14182109970369124257828, 113447585399851554304204, 14182109970369124257828, 113447585399851554304264, 14182109970369124257828, 113447585399851554304204,
      14182109970369124257828, 0, 28378051636498799845625, 14182109970369124257828, 28378051636498799845580, 14182109970369124257828, 28378051636498799845625,
      14182109970369124257828, 28378051636498799845580, 14182109970369124257828, 0, 0, 0, 3545237007667534236675,
      3545237007667534236675, 0, 7090474015335068473350, 0, 3545237007667534236675, 3545237007667534236675, 0,
      0, 0, 11817456692225114122250, 0, 11817456692225114122250, 0, 3545237007667534236675,
      3545237007667534236675, 3545237007667534236675, 3545237007667534236675, 3545237007667534236675, 3545237007667534236675, 0, 7090474015335068473350,
      0]
    | 41 => #[0, 0, 7090474015335068473350, 0, 3545237007667534236675, 3545237007667534236675, 0,
      0, 3545237007667534236675, 3545237007667534236675, 0, 0, 0, 14182109970369124257828,
      0, 14182109970369124257828, 0, 14182109970369124257828, 0, 14182109970369124257828, 0,
      3545237007667534236675, 3545237007667534236675, 3545237007667534236675, 3545237007667534236675, 3545237007667534236675, 3545237007667534236675, 3545237007667534236675,
      3545237007667534236675, 0, 0, 0, 6448748550, 0, 0,
      0, 6448748550, 0, 0, 0, 0, 0,
      29600190107312690636874, 3545237007667534236675, 3545237007667534236675, 29600190107312690636874, 7090474015335068473350, 0, 3545237007667534236675,
      3545237007667534236675, 0, 0, 29600190107312690636874, 11817456692225114122250, 29600190107312690636874, 11817456692225114122250,
      29600190107312690636874, 3545237007667534236675, 3545237007667534236675, 3545237007667534236675, 3545237007667534236675, 3545237007667534236675, 3545237007667534236675,
      29600190107312690636874]
    | 42 => #[7090474015335068473350, 0, 0, 29600190107312690636874, 7090474015335068473350, 0, 3545237007667534236675,
      3545237007667534236675, 0, 0, 3545237007667534236675, 3545237007667534236675, 0, 0,
      29600190107312690636874, 14182109970369124257828, 29600190107312690636874, 14182109970369124257828, 29600190107312690636874, 14182109970369124257828, 29600190107312690636874,
      14182109970369124257828, 0, 3545237007667534236675, 3545237007667534236675, 3545237007667534236675, 3545237007667534236675, 3545237007667534236675,
      3545237007667534236675, 3545237007667534236675, 3545237007667534236675, 0, 0, 79534565450, 6448748550,
      0, 0, 79534565450, 6448748550, 0, 0, 0,
      0, 0, 3224374275, 3224374275, 0, 0, 3224374275,
      3224374275, 0, 0, 0, 0, 0, 0,
      0, 4726982676890045648900, 4726982676890045648900, 0, 8272219684557579885575, 0, 4726982676890045648900,
      4726982676890045648900]
    | 43 => #[4726982676890045648900, 4726982676890045648900, 0, 10635711023002602710025, 0, 10635711023002602710025, 0,
      4726982676890045648900, 4726982676890045648900, 4726982676890045648900, 4726982676890045648900, 0, 0, 0,
      8272219684557579885575, 0, 8272219684557579885575, 0, 0, 0, 4726982676890045648900,
      4726982676890045648900, 4726982676890045648900, 4726982676890045648900, 0, 0, 0, 0,
      0, 14182109970369124257828, 0, 14182109970369124257828, 0, 14182109970369124257828, 0,
      14182109970369124257828, 0, 4726982676890045648900, 4726982676890045648900, 4726982676890045648900, 4726982676890045648900, 4726982676890045648900,
      4726982676890045648900, 4726982676890045648900, 4726982676890045648900, 0, 0, 0, 8272219684557579885575,
      0, 8272219684557579885575, 0, 8272219684557579885575, 0, 8272219684557579885575, 0,
      0, 0, 4726982676890045648900, 4726982676890045648900, 4726982676890045648900, 4726982676890045648900, 4726982676890045648900,
      4726982676890045648900]
    | 44 => #[4726982676890045648900, 4726982676890045648900, 0, 0, 0, 0, 0,
      0, 0, 0, 0, 0, 0, 0,
      0, 0, 0, 0, 0, 20089676376782694007825, 4726982676890045648900,
      4726982676890045648900, 20089676376782694007825, 8272219684557579885575, 20089676376782694007825, 4726982676890045648900, 4726982676890045648900, 4726982676890045648900,
      4726982676890045648900, 20089676376782694007825, 10635711023002602710025, 20089676376782694007825, 10635711023002602710025, 0, 4726982676890045648900,
      4726982676890045648900, 4726982676890045648900, 4726982676890045648900, 0, 0, 20089676376782694007825, 8272219684557579885575,
      20089676376782694007825, 8272219684557579885575, 0, 0, 0, 4726982676890045648900, 4726982676890045648900,
      4726982676890045648900, 4726982676890045648900, 0, 0, 0, 0, 20089676376782694007825,
      14182106587171841393681, 20089676376782694007825, 14182106587171841393681, 20089676376782694007825, 14182106587171841393681, 20089676376782694007825, 14182106587171841393681,
      0]
    | 45 => #[4726982676890045648900, 4726982676890045648900, 4726982676890045648900, 4726982676890045648900, 4726982676890045648900, 4726982676890045648900, 4726982676890045648900,
      4726982676890045648900, 0, 0, 20089676376782694007825, 8272219684557579885575, 20089676376782694007825, 8272219684557579885575,
      20089676376782694007825, 8272219684557579885575, 20089676376782694007825, 8272219684557579885575, 0, 0, 0,
      4726982676890045648900, 4726982676890045648900, 4726982676890045648900, 4726982676890045648900, 4726982676890045648900, 4726982676890045648900, 4726982676890045648900,
      4726982676890045648900, 0, 0, 0, 0, 0, 0,
      0, 0, 0, 0, 0, 0, 0,
      0, 0, 0, 0, 0, 0, 0,
      0, 0, 0, 0, 0, 0, 0,
      0, 0, 0, 0, 0, 3224374275, 3224374275,
      0]
    | 46 => #[6448748550, 0, 3224374275, 3224374275, 0, 0, 0,
      9673122825, 0, 9673122825, 0, 3224374275, 3224374275, 3224374275,
      3224374275, 0, 0, 0, 0, 0, 0,
      0, 0, 0, 0, 0, 0, 0,
      0, 0, 0, 0, 0, 12906942500, 0,
      12906942500, 0, 12906942500, 0, 0, 0, 3224374275,
      3224374275, 3224374275, 3224374275, 3224374275, 3224374275, 0, 0,
      0, 0, 0, 6448748550, 0, 0, 0,
      6448748550, 0, 0, 0, 0, 0, 3224374275,
      3224374275]
    | 47 => #[0, 0, 3224374275, 3224374275, 0, 0, 0,
      0, 0, 0, 0, 0, 0, 0,
      0, 0, 0, 0, 0, 0, 0,
      0, 0, 0, 0, 0, 0, 0,
      0, 0, 0, 0, 0, 0, 0,
      0, 0, 0, 0, 0, 0, 0,
      0, 0, 0, 0, 0, 0, 0,
      0, 0, 0, 0, 75013152839030618113, 35774389849613705275, 0,
      0, 3462145515300326403, 3462145515300326403, 0, 6924291030600652806, 0, 74956857785706428885,
      3462145515300326403]
    | 48 => #[0, 74956857785706428813, 6924291030600652806, 0, 0, 0, 0,
      0, 0, 4616194020400435204, 4616194020400435204, 0, 8078339535700761607, 0,
      4616194020400435204, 4616194020400435204, 4616194020400435204, 0, 0, 10386436545900979209, 0,
      10386436545900979209, 0, 75013152839030618443, 4616194020400435204, 0, 75013152839030618443, 8078339535700761607,
      75013152836882077771, 4616194020400435204, 0, 4616194020400435204, 0, 75013152839030618443, 10386436545900979209,
      75013152839030618229, 10386436545900979209, 0, 4611690416478093316, 0, 4611690416478093316, 0,
      0, 0, 0, 3462145515300326403, 3462145515300326403, 0, 6924291030600652806,
      0, 3462145515300326403, 3462145515300326403, 0, 0, 0, 10386436545900979209,
      0, 10386436545900979209, 0, 3462145515300326403, 3462145515300326403, 3462145515300326403, 3462145515300326403,
      0]
    | 49 => #[0, 0, 0, 0, 0, 0, 0,
      0, 74939969267776356557, 3458767812358569987, 0, 74939969267776356557, 6917535624717139974, 0,
      0, 0, 0, 0, 74939969267776356557, 10376303437075709961, 74939969267776356469,
      0, 0, 3458767812358569987, 0, 3458767812358569987, 0, 0,
      0, 0, 0, 0, 0, 0, 0,
      0, 0, 0, 0, 0, 0, 0,
      0, 0, 175415372777366121474, 175415372777366121698, 175415372777366121633, 175415372777366121978, 9232388040800870408,
      93476805211151482964, 175415372777366121698, 9232388040800870408, 93476805211151482964, 0, 175415372777366121832, 11540485051001088010,
      145408986841144751233, 11540485051001088010, 175415372777366121831, 175415372777366121698, 11540485051001088010, 145408986841144751233, 11540485051001088010,
      175415372777366121698]
    | 50 => #[11529226041195233290, 175415372777366121778, 9232388040800870408, 93476805211151482964, 9232388040800870408, 175415372777366121778, 9232388040800870408,
      0, 175244235826169643234, 9223380832956186632, 93386733132704645204, 0, 175244235826169643234, 9223380832956186632,
      0, 0, 175415372777366121752, 15003763062207428634, 175415372777366121670, 15003763062207428634, 175415372777366121752,
      15003763062207428634, 124637238550811750508, 14988000450626715674, 0, 75013152839030618230, 35774389849613705275, 0,
      75013152839030618230, 9232388040800870408, 75013152839030618196, 35774389849613705275, 0, 35774389849613705275, 0,
      75013152839030618230, 11540485051001088010, 75013152839030618230, 11540485051001088010, 75013152839030618230, 35774389849613705275, 0,
      35774389849613705275, 0, 35774389849613705275, 0, 75013152839030618230, 9232388040800870408, 75013152839030618196,
      9232388040800870408, 75013152839030618230, 9232388040800870408, 0, 35740612822343614523, 0, 35740612822343614523,
      0, 35740612822343614523, 0, 0, 0, 75013152839030618230, 15003763062207428634,
      75013152839030618230]
    | 51 => #[15003763062207428634, 75013152839030618230, 15003763062207428634, 75013152839030618220, 14988000450626715674, 0, 33823176693686331,
      0, 33823176693686331, 0, 33823176693686331, 0, 33823176693686331, 0,
      0, 0, 109634607984510336095, 3462145515300326403, 3462145515300326403, 109634607984510336095, 6924291030600652806,
      0, 3462145515300326403, 3462145515300326403, 0, 0, 109634607984510336095, 11540485051001088010,
      109634607984510336095, 11540485051001088010, 109634607984510336095, 3462145515300326403, 3462145515300326403, 3462145515300326403, 3462145515300326403,
      3462145515300326403, 3458767812358569987, 109634607984510336095, 6924291030600652806, 0, 0, 109634607984510336095,
      6924291030600652806, 0, 3458767812358569987, 3458767812358569987, 0, 0, 3458767812358569987,
      3458767812358569987, 0, 0, 109634607984510336095, 15003763062207428634, 109634607984510336095, 15003763062207428634,
      109634607984510336095, 15003763062207428634, 109634607984510336095, 14988000450626715674, 0, 3462145515300326403, 3462145515300326403,
      3462145515300326403]
    | 52 => #[3462145515300326403, 3462145515300326403, 3462145515300326403, 3462145515300326403, 3458767812358569987, 0, 0,
      102105185375, 6448748550, 0, 0, 102105185375, 6448748550, 0,
      0, 0, 0, 0, 16959986261370954, 3381001479785475, 0,
      16959986261370954, 6762002959570950, 0, 0, 0, 0, 0,
      16959986261370954, 11270004932618250, 16959986261370954, 0, 16959986261370954, 3381001479785475, 0,
      3381001479785475, 0, 3381001479785475, 0, 16959986261370954, 6762002959570950, 0,
      0, 16959986261370954, 6762002959570950, 0, 0, 0, 0,
      0, 0, 0, 0, 0, 16959986261370954, 15783502318417946,
      16959986261370954, 0, 16959986261370954, 15783502318417946, 16959986261370954, 0, 0,
      3380998255414275]
    | 53 => #[0, 3380998255414275, 0, 3380998255414275, 0, 3380998255414275, 0,
      0, 0, 19402926154, 6448748550, 0, 0, 19402926154,
      6448748550, 0, 0, 0, 0, 0, 0,
      0, 0, 0, 0, 0, 0, 0,
      0, 0, 0, 0, 39237649173403699234, 4616194020400435204, 4616194020400435204,
      39237649173403699234, 8078339535700761607, 39237649173403699234, 4616194020400435204, 4616194020400435204, 4616194020400435204, 0,
      39237649173403699234, 10386436545900979209, 39237649173403699234, 10386436545900979209, 0, 4616194020400435204, 4616194020400435204,
      4616194020400435204, 4616194020400435204, 0, 0, 39237649173403699234, 8078339535700761607, 39237649173403699234,
      8078339535700761607, 0, 0, 0, 4611690416478093316, 4611690416478093316, 4611690416478093316,
      0]
    | 54 => #[0, 0, 0, 0, 39237649173403699234, 15003763062207428634, 39237649173403699234,
      15003763062207428634, 39237649173403699234, 15003763062207428634, 39237649173403699234, 14988000450626715674, 0, 4616194020400435204,
      4616194020400435204, 4616194020400435204, 4616194020400435204, 4616194020400435204, 4616194020400435204, 4616194020400435204, 4611690416478093316,
      0, 0, 39237649173403699234, 8078339535700761607, 39237649173403699234, 8078339535700761607, 39237649173403699234,
      8078339535700761607, 39237649173403699234, 8070458228836663303, 0, 0, 0, 4508001973047300,
      4508001973047300, 4508001973047300, 0, 4508001973047300, 4508001973047300, 4508001973047300, 0,
      0, 0, 0, 0, 0, 0, 0,
      0, 0, 0, 0, 0, 0, 0,
      0, 0, 0, 19618824568448238609, 4616194016105467908, 0, 19618824568448238609,
      8078339528184568839]
    | 55 => #[19618824568448238609, 4616194016105467908, 0, 4616194016105467908, 0, 19618824568448238609, 10386436536237302793,
      19618824568448238609, 10386436536237302793, 0, 4611690416478093316, 0, 4611690416478093316, 0,
      0, 0, 19618824568448238609, 8078339528184568839, 19618824568448238609, 8078339528184568839, 0,
      0, 0, 4611690416478093316, 0, 4611690416478093316, 0, 0,
      0, 0, 0, 19618824568448238609, 15003760850299271185, 19618824568448238609, 15003760850299271185,
      19618824568448238609, 14987998251603460113, 19618824568448238609, 14987998251603460113, 0, 4507997673885700, 0,
      4507997673885700, 0, 4507997673885700, 0, 4507997673885700, 0, 0,
      0, 19618824568448238609, 8078339528184568839, 19618824568448238609, 8078339528184568839, 19618824568448238609, 8070458228836663303,
      19618824568448238609, 8070458228836663303, 0, 0, 0, 4507997673885700, 0,
      4507997673885700]
    | 56 => #[0, 4507997673885700, 0, 4507997673885700, 0, 0, 0,
      0, 0, 0, 0, 0, 0, 0,
      0, 0, 0, 0, 0, 0, 0,
      0, 0, 0, 0, 0, 0, 0,
      0, 0, 0, 0, 0, 0, 0,
      0, 36542908450, 3224374275, 3224374275, 36542908450, 6448748550, 0,
      3224374275, 3224374275, 0, 0, 36542908450, 9673122825, 36542908450,
      9673122825, 0, 3224374275, 3224374275, 3224374275, 3224374275, 0,
      0, 0, 0, 0, 0, 0, 0,
      0]
    | 57 => #[0, 0, 0, 0, 0, 0, 0,
      0, 36542908450, 12901693466, 36542908450, 12901693466, 36542908450, 12901693466,
      0, 0, 0, 3224374275, 3224374275, 3224374275, 3224374275,
      3224374275, 3224374275, 0, 0, 0, 0, 36542908450,
      6448748550, 0, 0, 36542908450, 6448748550, 0, 0,
      0, 0, 0, 3224374275, 3224374275, 0, 0,
      3224374275, 3224374275, 0, 0, 0, 0, 0,
      0, 0, 0, 0, 0, 0, 0,
      0, 0, 0, 0, 0, 0, 0,
      0]
    | 58 => #[0, 0, 0, 0, 0, 0, 0,
      0, 0, 0, 0, 0, 0, 0,
      0, 0, 0, 0, 0, 0, 0,
      0, 0, 0, 0, 0, 0, 0,
      17825809, 3145731, 0, 17825809, 6291462, 0, 0,
      0, 0, 0, 17825809, 9437193, 17825809, 0,
      0, 3145731, 0, 3145731, 0, 0, 0,
      0, 0, 0, 0, 0, 0, 0,
      0, 0, 0, 0, 0, 0, 0,
      0]
    | 59 => #[17825809, 16777233, 17825809, 0, 17825809, 16777233, 0,
      0, 0, 3, 0, 3, 0, 3,
      0, 0, 0, 0, 0, 17825809, 6291462,
      0, 0, 17825809, 6291462, 0, 0, 0,
      0, 0, 0, 0, 0, 0, 0,
      0, 0, 0, 0, 0, 0, 0,
      0, 0, 0, 0, 0, 0, 0,
      0, 0, 0, 0, 0, 0, 0,
      0, 0, 0, 0, 0, 0, 0,
      0]
    | 60 => #[0, 0, 0, 0, 0, 0, 0,
      0, 0, 0, 0, 0, 0, 0,
      0, 0, 0, 0, 0, 0, 0,
      0, 0, 0, 0, 0, 0, 0,
      0, 0, 0, 0, 0, 0, 0,
      0]
    | _ => #[]
  block[row % 64]?.getD 0

private def fourCertificates : Array KernelCertificate := #[
  ⟨⟨[0, 0, 1, 4], 0, true⟩, 14, .triple [0]⟩,
  ⟨⟨[0, 0, 4, 5], 0, true⟩, 19, .deficit [0, 4, 5]⟩,
  ⟨⟨[0, 1, 2, 4], 0, true⟩, 28, .separated [0, 4, 5, 6]⟩,
  ⟨⟨[0, 1, 4, 4], 0, true⟩, 19, .deficit [0, 4, 5]⟩,
  ⟨⟨[1, 4, 4, 4], 0, true⟩, 19, .deficit [1, 4, 5]⟩,
  ⟨⟨[1, 2, 2, 4], 0, true⟩, 28, .separated [1, 4, 5, 6]⟩,
  ⟨⟨[1, 2, 4, 4], 0, true⟩, 28, .separated [1, 4, 5, 6]⟩,
  ⟨⟨[2, 2, 3, 4], 1, true⟩, 28, .separated [0, 4, 5, 6]⟩,
  ⟨⟨[2, 2, 3, 5], 0, true⟩, 28, .separated [0, 4, 5, 6]⟩,
  ⟨⟨[0, 1, 1, 7], 1, true⟩, 28, .separated [0, 4, 5, 6]⟩,
  ⟨⟨[2, 2, 5, 6], 0, true⟩, 28, .separated [0, 4, 5, 6]⟩,
  ⟨⟨[1, 1, 1, 6], 1, true⟩, 28, .separated [0, 4, 5, 6]⟩,
  ⟨⟨[2, 4, 5, 6], 0, true⟩, 28, .separated [0, 4, 5, 6]⟩,
  ⟨⟨[0, 4, 5, 6], 1, true⟩, 28, .separated [0, 4, 5, 6]⟩,
  ⟨⟨[0, 0, 3, 7], 1, true⟩, 28, .separated [0, 4, 5, 6]⟩,
  ⟨⟨[0, 2, 3, 5], 1, true⟩, 28, .separated [0, 4, 5, 6]⟩,
  ⟨⟨[0, 2, 3, 6], 1, true⟩, 28, .separated [0, 4, 5, 6]⟩,
  ⟨⟨[0, 2, 3, 7], 0, true⟩, 28, .separated [0, 4, 5, 6]⟩,
  ⟨⟨[0, 2, 5, 6], 1, true⟩, 28, .separated [0, 4, 5, 6]⟩
]

private def fourLookup (row : Nat) : Nat :=
  let block : Array Nat := match row / 64 with
    | 0 => #[0, 0, 0, 0, 0, 0, 0,
      0, 0, 0, 0, 0, 0, 0,
      0, 0, 0, 0, 0, 0, 0,
      0, 0, 0, 0, 0, 0, 0,
      0, 0, 0, 0, 0, 0, 0,
      0, 1025, 1025, 1025, 0, 3075, 3075,
      0, 6150, 0, 1025, 1025, 3073, 1025,
      6145, 8193, 3073, 3075, 3075, 0, 0,
      4100, 4100, 0, 7175, 0, 4100, 4100,
      4100]
    | 1 => #[4100, 0, 5125, 0, 5125, 0, 0,
      1025, 1025, 0, 0, 3075, 3075, 0,
      6150, 0, 1025, 3073, 0, 16385, 6150,
      8201, 3075, 0, 3075, 0, 2050, 2050,
      2050, 2050, 2050, 2050, 2050, 2050, 2050,
      2050, 2050, 2050, 2050, 2050, 0, 1025,
      2049, 0, 2049, 2050, 2050, 2050, 0,
      2050, 0, 2049, 2050, 2050, 2050, 0,
      2, 0, 2, 0, 0, 0, 0,
      1025]
    | 2 => #[1025, 12289, 0, 3075, 3075, 0, 6150,
      0, 1025, 3073, 3075, 17409, 6150, 0,
      3075, 3075, 0, 0, 0, 4100, 4100,
      0, 7175, 0, 4100, 4100, 4100, 4100,
      0, 5125, 0, 5125, 0, 1025, 4097,
      4100, 19457, 7175, 11275, 4100, 4100, 4100,
      4100, 14337, 5125, 13325, 5125, 0, 4100,
      4100, 4100, 4100, 0, 0, 0, 3075,
      3075, 0, 6150, 0, 3075, 3075, 0,
      0]
    | 3 => #[0, 5125, 0, 5125, 0, 3075, 3075,
      3075, 3075, 0, 0, 0, 0, 0,
      0, 0, 0, 0, 0, 1025, 10241,
      0, 0, 3075, 3075, 0, 6150, 0,
      15361, 3075, 0, 15378, 6150, 0, 0,
      0, 0, 0, 2050, 2050, 2050, 2050,
      2050, 2050, 2050, 2050, 2050, 0, 2050,
      2050, 2050, 2050, 0, 2049, 2050, 0,
      2050, 2050, 2050, 2050, 0, 2050, 0,
      2050]
    | 4 => #[2050, 2050, 2050, 0, 2, 0, 2,
      0, 0, 0, 2050, 2050, 2050, 2050,
      2050, 0, 2050, 2050, 0, 0, 2050,
      2050, 2050, 2050, 0, 2050, 2050, 2050,
      2050, 0, 0, 0, 0, 0, 0,
      0, 0, 0, 2, 2, 0, 2,
      2, 0, 0, 0, 0, 0, 2,
      2, 2, 0, 0, 2, 0, 2,
      0, 0, 0, 0, 0, 0, 0,
      0]
    | 5 => #[0, 0, 0, 0, 0, 0, 0,
      0, 0, 0]
    | _ => #[]
  block[row % 64]?.getD 0

private def rowRank (K : FourKernel) : Nat :=
  let a := kernelRow K 0
  let b := kernelRow K 1
  let c := kernelRow K 2
  let d := kernelRow K 3
  a + (b+1)*b/2 + (c+2)*(c+1)*c/6 + (d+3)*(d+2)*(d+1)*d/24

private def acceptedCertificates (short : Bool) : Array KernelCertificate :=
  if short then fourCertificates else fiveCertificates

private def lookupColumn (K : FourKernel) : Nat :=
  let table := if K.short then fourLookup else fiveLookup
  (table (rowRank K) >>> (10*K.chords)) % 1024

private def lookupCertificate (K : FourKernel) : Option KernelCertificate :=
  if lookupColumn K = 0 then none else (acceptedCertificates K.short)[lookupColumn K-1]?

private def coverageAt (K : FourKernel) : Bool :=
  match lookupCertificate K with
  | none => false
  | some C => kernelCoverage K C

private def validCoverage (K : FourKernel) : Bool :=
  coverageAt K || fiveCliqueTest (kernelEdge K) ||
    (K.short && fiveEarTest (by decide) (kernelEdge K))

private def certificateChecks (C : KernelCertificate) : Bool :=
  ruleCheck (kernelRule C.seed) C.bound C.proof

set_option Elab.async true

set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
private theorem coverageFour0 : (kernelCensusHead true 0).all validCoverage = true := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
private theorem coverageFour1 : (kernelCensusHead true 1).all validCoverage = true := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
private theorem coverageFour2 : (kernelCensusHead true 2).all validCoverage = true := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
private theorem coverageFour3 : (kernelCensusHead true 3).all validCoverage = true := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
private theorem coverageFour4 : (kernelCensusHead true 4).all validCoverage = true := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
private theorem coverageFour5 : (kernelCensusHead true 5).all validCoverage = true := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
private theorem coverageFour6 : (kernelCensusHead true 6).all validCoverage = true := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
private theorem coverageFour7 : (kernelCensusHead true 7).all validCoverage = true := by decide +kernel

private theorem coverageCensusShort : ∀ a : Fin 8, (kernelCensusHead true a.val).all validCoverage = true := by
  simp only [Fin.forall_fin_succ, Fin.forall_fin_zero]
  exact ⟨coverageFour0, coverageFour1, coverageFour2, coverageFour3, coverageFour4, coverageFour5, coverageFour6, coverageFour7, trivial⟩

set_option maxRecDepth 16384 in
set_option maxHeartbeats 22000000 in
private theorem coverageFive0 : (kernelCensusHead false 0).all validCoverage = true := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 22000000 in
private theorem coverageFive1 : (kernelCensusHead false 1).all validCoverage = true := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 22000000 in
private theorem coverageFive2 : (kernelCensusHead false 2).all validCoverage = true := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 22000000 in
private theorem coverageFive3 : (kernelCensusHead false 3).all validCoverage = true := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 22000000 in
private theorem coverageFive4 : (kernelCensusHead false 4).all validCoverage = true := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 22000000 in
private theorem coverageFive5 : (kernelCensusHead false 5).all validCoverage = true := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 22000000 in
private theorem coverageFive6 : (kernelCensusHead false 6).all validCoverage = true := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 22000000 in
private theorem coverageFive7 : (kernelCensusHead false 7).all validCoverage = true := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 22000000 in
private theorem coverageFive8 : (kernelCensusHead false 8).all validCoverage = true := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 22000000 in
private theorem coverageFive9 : (kernelCensusHead false 9).all validCoverage = true := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 22000000 in
private theorem coverageFive10 : (kernelCensusHead false 10).all validCoverage = true := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 22000000 in
private theorem coverageFive11 : (kernelCensusHead false 11).all validCoverage = true := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 22000000 in
private theorem coverageFive12 : (kernelCensusHead false 12).all validCoverage = true := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 22000000 in
private theorem coverageFive13 : (kernelCensusHead false 13).all validCoverage = true := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 22000000 in
private theorem coverageFive14 : (kernelCensusHead false 14).all validCoverage = true := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 22000000 in
private theorem coverageFive15 : (kernelCensusHead false 15).all validCoverage = true := by decide +kernel

private theorem coverageCensusLong : ∀ a : Fin 16, (kernelCensusHead false a.val).all validCoverage = true := by
  simp only [Fin.forall_fin_succ, Fin.forall_fin_zero]
  exact ⟨coverageFive0, coverageFive1, coverageFive2, coverageFive3, coverageFive4, coverageFive5, coverageFive6, coverageFive7, coverageFive8, coverageFive9, coverageFive10, coverageFive11, coverageFive12, coverageFive13, coverageFive14, coverageFive15, trivial⟩


set_option maxRecDepth 16384 in
set_option maxHeartbeats 16000000 in
private theorem shortChecks : fourCertificates.toList.all certificateChecks = true := by decide +kernel

private def fiveSlice (i : Nat) := (fiveCertificates.toList.drop (20*i)).take 20

set_option maxRecDepth 16384 in
set_option maxHeartbeats 22000000 in
private theorem fiveSliceCheck0 : (fiveSlice 0).all certificateChecks = true := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 22000000 in
private theorem fiveSliceCheck1 : (fiveSlice 1).all certificateChecks = true := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 22000000 in
private theorem fiveSliceCheck2 : (fiveSlice 2).all certificateChecks = true := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 22000000 in
private theorem fiveSliceCheck3 : (fiveSlice 3).all certificateChecks = true := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 22000000 in
private theorem fiveSliceCheck4 : (fiveSlice 4).all certificateChecks = true := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 22000000 in
private theorem fiveSliceCheck5 : (fiveSlice 5).all certificateChecks = true := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 22000000 in
private theorem fiveSliceCheck6 : (fiveSlice 6).all certificateChecks = true := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 22000000 in
private theorem fiveSliceCheck7 : (fiveSlice 7).all certificateChecks = true := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 22000000 in
private theorem fiveSliceCheck8 : (fiveSlice 8).all certificateChecks = true := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 22000000 in
private theorem fiveSliceCheck9 : (fiveSlice 9).all certificateChecks = true := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 22000000 in
private theorem fiveSliceCheck10 : (fiveSlice 10).all certificateChecks = true := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 22000000 in
private theorem fiveSliceCheck11 : (fiveSlice 11).all certificateChecks = true := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 22000000 in
private theorem fiveSliceCheck12 : (fiveSlice 12).all certificateChecks = true := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 22000000 in
private theorem fiveSliceCheck13 : (fiveSlice 13).all certificateChecks = true := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 22000000 in
private theorem fiveSliceCheck14 : (fiveSlice 14).all certificateChecks = true := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 22000000 in
private theorem fiveSliceCheck15 : (fiveSlice 15).all certificateChecks = true := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 22000000 in
private theorem fiveSliceCheck16 : (fiveSlice 16).all certificateChecks = true := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 22000000 in
private theorem fiveSliceCheck17 : (fiveSlice 17).all certificateChecks = true := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 22000000 in
private theorem fiveSliceCheck18 : (fiveSlice 18).all certificateChecks = true := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 22000000 in
private theorem fiveSliceCheck19 : (fiveSlice 19).all certificateChecks = true := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 22000000 in
private theorem fiveSliceCheck20 : (fiveSlice 20).all certificateChecks = true := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 22000000 in
private theorem fiveSliceCheck21 : (fiveSlice 21).all certificateChecks = true := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 22000000 in
private theorem fiveSliceCheck22 : (fiveSlice 22).all certificateChecks = true := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 22000000 in
private theorem fiveSliceCheck23 : (fiveSlice 23).all certificateChecks = true := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 22000000 in
private theorem fiveSliceCheck24 : (fiveSlice 24).all certificateChecks = true := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 22000000 in
private theorem fiveSliceCheck25 : (fiveSlice 25).all certificateChecks = true := by decide +kernel

private theorem fiveSlices : ∀ a : Fin 26, (fiveSlice a.val).all certificateChecks = true := by
  simp only [Fin.forall_fin_succ, Fin.forall_fin_zero]
  exact ⟨fiveSliceCheck0, fiveSliceCheck1, fiveSliceCheck2, fiveSliceCheck3, fiveSliceCheck4, fiveSliceCheck5, fiveSliceCheck6, fiveSliceCheck7, fiveSliceCheck8, fiveSliceCheck9, fiveSliceCheck10, fiveSliceCheck11, fiveSliceCheck12, fiveSliceCheck13, fiveSliceCheck14, fiveSliceCheck15, fiveSliceCheck16, fiveSliceCheck17, fiveSliceCheck18, fiveSliceCheck19, fiveSliceCheck20, fiveSliceCheck21, fiveSliceCheck22, fiveSliceCheck23, fiveSliceCheck24, fiveSliceCheck25, trivial⟩


set_option maxRecDepth 8192 in
private theorem longChecks : fiveCertificates.toList.all certificateChecks = true := by
  apply List.all_eq_true.mpr
  intro C mem
  obtain ⟨i,hi,e⟩ := List.getElem_of_mem mem
  have size : fiveCertificates.toList.length = 519 := by decide
  let j := i / 20
  let k := i % 20
  have eq : 20*j+k=i := by dsimp [j,k]; omega
  have jBound : j < 26 := by dsimp [j]; omega
  apply List.all_eq_true.mp (fiveSlices ⟨j,jBound⟩)
  apply List.mem_of_getElem? (i := k)
  have hk : k < 20 := Nat.mod_lt i (by decide)
  rw [fiveSlice,List.getElem?_take,List.getElem?_drop,ite_eq_left hk,eq,
    List.getElem?_eq_getElem hi,e]

private structure FourKernelEmbedding (G : Graph n) (clique : Fin 4 → Fin n) (short : Bool) where
  code : FourKernel
  mode : code.short = short
  head : Nat
  headBound : head < (if short then 8 else 16)
  present : code ∈ kernelCensusHead short head
  notFive : fiveCliqueTest (kernelEdge code) = false
  validEar : (code.short && fiveEarTest (by decide) (kernelEdge code)) = false
  label : Fin 8 → Fin n
  injective : Function.Injective label
  iso : ∀ i j, kernelEdge code i j = true ↔ G.Adj (label i) (label j)
  rank : Fin 4 → Fin 4
  rankInj : Function.Injective rank
  rankSurj : ∀ i, ∃ j, rank j = i
  labelsClique : ∀ i : Fin 4, label (i.castAdd 4) = clique (rank i)
  exterior : Fin 4 → Fin n
  labelsExterior : ∀ i : Fin 4, label (i.natAdd 4) = exterior i

private theorem noFiveEar_relabel {G : Graph n} {c d : Fin 4 → Fin n}
    (absent : NoFiveEarAt G c) (rank : Fin 4 → Fin 4)
    (injective : Function.Injective rank) (surjective : ∀ i, ∃ j, rank j = i)
    (same : ∀ i, d i = c (rank i)) : NoFiveEarAt G d := by
  intro x y a b ne xa yb P fresh
  rw [same] at xa yb
  exact absent (fun h => ne (injective h)) xa yb P (by
    intro i j
    obtain ⟨k,e⟩ := surjective j
    simpa only [same,e] using fresh i k)

private theorem exists_four_kernel {G : Graph n} {c : Fin 4 → Fin n} (Q : AttachmentFrame c)
    (clique : ∀ i j, i ≠ j → G.Adj (c i) (c j)) (noFive : ¬ G.ContainsClique 5)
    (o : Fin 4 → Fin n) (oInj : Function.Injective o) (oOut : ∀ i, o i ∈ Q.out)
    {short : Bool} (chords : Nat) (chordBound : chords < (if short then 2 else 8))
    (internal : ∀ i j, kernelInner short chords i j = true ↔ G.Adj (o i) (o j))
    (noExtra : short = true → ∀ i, ¬ G.Adj (o 3) (c i))
    (noEar : short = true → NoFiveEarAt G c)
    {a b : Fin 4} (ab : a ≠ b) (firstLink : G.Adj (o 0) (c a))
    (lastLink : G.Adj (o (if short then 2 else 3)) (c b)) :
    ∃ E : FourKernelEmbedding G c short, E.exterior = o := by
  classical
  let flag (i : Fin 4) (j : Fin 4) := decide (G.Adj (o j) (c i))
  let mask (i : Fin 4) := bitMask4 (flag i)
  let le (i j : Fin 4) := decide (mask i ≤ mask j)
  let sorted := (List.finRange 4).mergeSort le
  have perm := List.mergeSort_perm (List.finRange 4) le
  have len : sorted.length = 4 := perm.length_eq.trans List.length_finRange
  have nd : sorted.Nodup := perm.nodup_iff.mpr (List.nodup_finRange 4)
  let rank (i : Fin 4) := inList sorted (i.cast len.symm)
  have rinj : Function.Injective rank := fun _ _ e =>
    Fin.ext (congrArg (fun j : Fin sorted.length => j.val) (inList_injective sorted nd e))
  have rsurj (i : Fin 4) : ∃ j, rank j = i := by
    have mem := perm.mem_iff.mpr (List.mem_finRange i)
    obtain ⟨j,hj,e⟩ := List.getElem_of_mem mem
    exact ⟨⟨j,by exact len ▸ hj⟩,e⟩
  let f (i : Fin 8) := Fin.addCases (m := 4) (n := 4) (motive := fun _ => Fin n) (c ∘ rank) o i
  have inj : Function.Injective f := by
    intro i j
    change Fin (4+4) at i j
    induction i using Fin.addCases <;> induction j using Fin.addCases <;>
      simp only [f,Fin.addCases_left,Fin.addCases_right,Function.comp_apply]
    · exact fun e => congrArg _ (rinj (Q.injective e))
    · exact fun e => ((Q.fresh _ (oOut _) _) e.symm).elim
    · exact fun e => ((Q.fresh _ (oOut _) _) e).elim
    · exact fun e => congrArg _ (oInj e)
  let rows := sorted.map mask
  let K : FourKernel := ⟨rows,chords,short⟩
  have order : rows.Pairwise (· ≤ ·) := by
    apply List.pairwise_map.mpr
    have h := List.pairwise_mergeSort (le := le)
      (by intro x y z a b; simp only [le,decide_eq_true_eq] at a b ⊢; omega)
      (by intro x y; rcases Nat.le_total (mask x) (mask y) with h | h <;> simp [le,h])
      (List.finRange 4)
    simpa only [sorted,le,decide_eq_true_eq] using h
  have bound (m : Nat) (hm : m ∈ rows) : m < (if short then 8 else 16) := by
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp hm
    cases eq : short
    · exact bitMask4_lt _
    · exact bitMask4_lt_of_last_false _ (decide_eq_false (noExtra eq i))
  have length : rows.length = 4 := by simpa [rows] using len
  have bit (i : Fin 4) (j : Fin 4) : (mask i).testBit j.val = flag i j := bitMask4_bit _ _
  have countRows (p : Nat → Bool) : rows.countP p = (List.finRange 4).countP (p ∘ mask) := by
    rw [show rows = sorted.map mask from rfl,List.countP_map]
    exact perm.countP_eq _
  have rowCap (j : Fin 4) : rows.countP (fun p => p.testBit j.val) ≤ 3 := by
    rw [countRows]
    have eq : (List.finRange 4).countP (fun i => (mask i).testBit j.val) =
        G.degreeIn (labelList c) (o j) := by
      unfold labelList Graph.degreeIn
      rw [List.countP_map]
      apply List.countP_congr
      intro v _
      change (mask v).testBit j.val = true ↔ flag v j = true
      rw [bit]
    change (List.finRange 4).countP (fun i => (mask i).testBit j.val) ≤ 3
    rw [eq]
    exact Q.contact_le_three clique noFive (oOut j)
  let jlast : Fin 4 := if short then 2 else 3
  have jval : jlast.val = (if short then 2 else 3) := by cases short <;> rfl
  have ha : (mask a).testBit 0 = true := by rw [← show (0 : Fin 4).val = 0 from rfl,bit]; exact decide_eq_true firstLink
  have hb : (mask b).testBit jlast.val = true := (bit _ _).trans (decide_eq_true lastLink)
  have capBoth (p : Nat → Bool) (i : Fin 4) (h : p (mask i) = true) : 0 < rows.countP p := by
    rw [countRows]
    apply Nat.pos_of_ne_zero
    intro z
    exact List.countP_eq_zero.mp z i (List.mem_finRange i) h
  let anyEnd (m : Nat) := m.testBit 0 || m.testBit jlast.val
  have two : 2 ≤ rows.countP anyEnd := by
    rw [countRows,List.countP_eq_length_filter]
    have left : a ∈ (List.finRange 4).filter (anyEnd ∘ mask) :=
      List.mem_filter.mpr ⟨List.mem_finRange a,Bool.or_eq_true_iff.mpr (Or.inl ha)⟩
    have right : b ∈ (List.finRange 4).filter (anyEnd ∘ mask) :=
      List.mem_filter.mpr ⟨List.mem_finRange b,Bool.or_eq_true_iff.mpr (Or.inr hb)⟩
    have nodup : ([a,b] : List (Fin 4)).Nodup := by simp [ab]
    exact nodup.length_le_of_subset (by
      intro x h
      simp only [List.mem_cons,List.not_mem_nil,or_false] at h
      exact h.elim (· ▸ left) (· ▸ right))
  have admissible : kernelAdmissible K = true := by
    have col : (List.range 4).all (fun i => decide (rows.countP (fun m => m.testBit i) ≤ 3)) = true := by
      apply List.all_eq_true.mpr
      intro i hi
      exact decide_eq_true (rowCap ⟨i,List.mem_range.mp hi⟩)
    have first := capBoth (fun m => m.testBit 0) a ha
    have last := capBoth (fun m => m.testBit jlast.val) b hb
    unfold kernelAdmissible K
    rw [col]
    rw [jval] at last
    unfold anyEnd at two
    rw [jval] at two
    simp only [decide_eq_true first,decide_eq_true last,decide_eq_true two,Bool.and_self]
  have row (i : Fin 4) : kernelRow K i = mask (rank i) := by
    unfold kernelRow K
    have h : i.val < rows.length := by rw [length]; exact i.isLt
    rw [List.getElem?_eq_getElem h]
    simp only [Option.getD_some,rows,List.getElem_map]
    rfl
  have iso (i j : Fin 8) : kernelEdge K i j = true ↔ G.Adj (f i) (f j) := by
    change Fin (4+4) at i j
    induction i using Fin.addCases <;> induction j using Fin.addCases <;>
      simp only [f,kernelEdge,Fin.addCases_left,Fin.addCases_right,Function.comp_apply]
    · exact ⟨fun e => clique _ _ (fun eq => of_decide_eq_true e (rinj eq)),
        fun edge => decide_eq_true (fun eq => adj_ne edge (congrArg (c ∘ rank) eq))⟩
    · rw [row,bit]
      exact ⟨fun e => G.symmetric (of_decide_eq_true e),fun e => decide_eq_true (G.symmetric e)⟩
    · rw [row,bit]
      exact ⟨of_decide_eq_true,decide_eq_true⟩
    · exact internal _ _
  have fvalues (i : Fin 4) : f (i.castAdd 4) = c (rank i) := Fin.addCases_left ..
  have notFive : fiveCliqueTest (kernelEdge K) = false := by
    cases e : fiveCliqueTest (kernelEdge K)
    · rfl
    · exact (noFive (fiveCliqueTest_sound f inj _ (fun i j h => (iso i j).mp h) e)).elim
  have noShort : (K.short && fiveEarTest (by decide) (kernelEdge K)) = false := by
    have ks : K.short = short := rfl
    cases e : short
    · rw [ks,e,Bool.false_and]
    · cases hit : fiveEarTest (by decide) (kernelEdge K)
      · rw [Bool.and_false]
      · exact (fiveEarTest_sound _ f inj _ (fun i j h => (iso i j).mp h)
          (noFiveEar_relabel (noEar e) rank rinj rsurj fvalues) hit).elim
  have sortedMem := mem_sortedMasks rows 0 (if short then 8 else 16) order
    (fun m mm => ⟨Nat.zero_le _,bound m mm⟩)
  rw [length] at sortedMem
  obtain ⟨head,tail,eq⟩ : ∃ head tail, rows = head :: tail := by
    cases h : rows with
    | nil => simp [h] at length
    | cons a b => exact ⟨a,b,rfl⟩
  have hBound : head < (if short then 8 else 16) := bound head (by simp [eq])
  have tailBound (i : Nat) (hi : i ∈ tail) : head ≤ i ∧ i < (if short then 8 else 16) := by
    have h := order
    rw [eq] at h
    exact ⟨(List.pairwise_cons.mp h).1 i hi,bound i (by simp [eq,hi])⟩
  have tailOrder : tail.Pairwise (· ≤ ·) := by
    have h := order
    rw [eq] at h
    exact (List.pairwise_cons.mp h).2
  have tailLength : tail.length = 3 := by simp [eq] at length; omega
  have includeTail := mem_sortedMasks tail head (if short then 8 else 16) tailOrder tailBound
  rw [tailLength] at includeTail
  refine ⟨⟨K,rfl,head,hBound,?_,notFive,noShort,f,inj,iso,rank,rinj,rsurj,fvalues,o,fun _ => Fin.addCases_right ..⟩,rfl⟩
  apply List.mem_flatMap.mpr
  refine ⟨tail,includeTail,List.mem_filter.mpr ⟨?_,?_⟩⟩
  · exact List.mem_map.mpr ⟨chords,List.mem_range.mpr chordBound,by simp [K,eq]⟩
  · exact admissible


private theorem checked_kernel {K : FourKernel} (covered : coverageAt K = true) :
    ∃ C : KernelCertificate, K.short = C.seed.short ∧ kernelWeight K ≤ C.bound ∧
      (∀ i j, kernelEdge C.seed i j = true → kernelEdge K i j = true) ∧
      ruleCheck (kernelRule C.seed) C.bound C.proof = true := by
  unfold coverageAt at covered
  cases look : lookupCertificate K with
  | none => simp [look] at covered
  | some C =>
    have inc := kernel_coverage_sound (show kernelCoverage K C = true from by simpa only [look] using covered)
    have member : C ∈ acceptedCertificates K.short := by
      unfold lookupCertificate at look
      split at look
      · contradiction
      · exact Array.mem_of_getElem? look
    have all : (acceptedCertificates K.short).toList.all certificateChecks = true := by
      cases h : K.short
      · simpa only [acceptedCertificates,h,Bool.false_eq_true,ite_false] using longChecks
      · simpa only [acceptedCertificates,h,ite_true] using shortChecks
    exact ⟨C,inc.1,inc.2.1,inc.2.2,List.all_eq_true.mp all C (by simpa using member)⟩

private theorem FourKernelEmbedding.excluded {G : Graph n} {c : Fin 4 → Fin n} {short : Bool}
    (E : FourKernelEmbedding G c short) (lo : 23 ≤ n) (hi : n ≤ 33)
    (avoid : ¬ G.ContainsC9) (noFive : ¬ G.ContainsClique 5) (dense : densityBound n < G.edgeCount)
    (degree : ∀ v, 8 ≤ G.degreeIn (List.finRange n) v)
    (minimal : ∀ m (p : Fin m → Fin n), 16 ≤ m → m < n → Function.Injective p →
      (G.induced p).edgeCount ≤ densityBound m)
    (noEar : short = true → NoFiveEarAt G c)
    (middle : short = true → ∀ x, (∀ i, x ≠ E.label i) → G.Adj x (E.label 5) →
      ∀ i, i ≠ 5 → i ≠ 7 → ¬ G.Adj x (E.label i)) : False := by
  classical
  obtain ⟨F⟩ := exists_attachmentFrame E.label E.injective
  have all : (kernelCensusHead short E.head).all validCoverage = true := by
    cases short
    · exact coverageCensusLong ⟨E.head,E.headBound⟩
    · exact coverageCensusShort ⟨E.head,E.headBound⟩
  have hit := List.all_eq_true.mp all _ E.present
  simp only [validCoverage,E.notFive,E.validEar,Bool.or_false] at hit
  obtain ⟨C,mode,cap,sub,checks⟩ := checked_kernel hit
  have keep i j h := (E.iso i j).mp (sub i j h)
  have weights : G.edgeCountIn (labelList E.label) = kernelWeight E.code := by
    unfold labelList kernelWeight
    rw [← G.edgeCountIn_induced E.label (List.finRange 8),(G.induced E.label).edgeCountIn_finRange]
    apply List.countP_congr
    intro e _
    change (decide (G.Adj (E.label e.1) (E.label e.2)) = true) ↔ kernelEdge E.code e.1 e.2 = true
    rw [decide_eq_true_eq]
    exact (E.iso e.1 e.2).symm
  have sound : ProfileSound (G := G) F (kernelRule C.seed) := by
    unfold kernelRule
    split
    · rename_i side
      have trueShort : short = true := E.mode.symm.trans (mode.trans side)
      have noEar' : NoFiveEarAt G (E.label ∘ firstFour 8 (by decide)) := noFiveEar_relabel (noEar trueShort) E.rank E.rankInj E.rankSurj E.labelsClique
      exact fourEarRules_sound F _ keep avoid noFive noEar' (fun _ x hx => middle trueShort x (F.fresh x hx))
    · exact graphRules_sound F _ keep avoid
  exact ruleCheck_sound F lo hi degree (F.eight_incident_lower lo dense minimal) C.bound
    (weights ▸ cap) sound C.proof checks

private def outsideChordMask (p q r : Bool) : Nat :=
  (if p then 1 else 0) + (if q then 2 else 0) + (if r then 4 else 0)

private theorem outsideChordMask_properties (p q r : Bool) :
    outsideChordMask p q r < 8 ∧ (outsideChordMask p q r).testBit 0 = p ∧
    (outsideChordMask p q r).testBit 1 = q ∧ (outsideChordMask p q r).testBit 2 = r := by
  cases p <;> cases q <;> cases r <;> decide

open Classical in
private theorem long_kernelInner {G : Graph n} {x y} (P : G.SimplePath 3 x y) :
    let mask := outsideChordMask (decide (G.Adj (P.vertex 0) (P.vertex 2)))
      (decide (G.Adj (P.vertex 0) (P.vertex 3))) (decide (G.Adj (P.vertex 1) (P.vertex 3)))
    ∀ i j, kernelInner false mask i j = true ↔ G.Adj (P.vertex i) (P.vertex j) := by
  classical
  intro mask i j
  obtain ⟨_,h0,h1,h2⟩ := outsideChordMask_properties (decide (G.Adj (P.vertex 0) (P.vertex 2)))
      (decide (G.Adj (P.vertex 0) (P.vertex 3))) (decide (G.Adj (P.vertex 1) (P.vertex 3)))
  change mask.testBit 0 = _ at h0
  change mask.testBit 1 = _ at h1
  change mask.testBit 2 = _ at h2
  have base0 : G.Adj (P.vertex 0) (P.vertex 1) := P.consecutive 0
  have base1 : G.Adj (P.vertex 1) (P.vertex 2) := P.consecutive 1
  have base2 : G.Adj (P.vertex 2) (P.vertex 3) := P.consecutive 2
  have all : ∀ i : Fin 4, i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by decide
  rcases all i with rfl | rfl | rfl | rfl <;> rcases all j with rfl | rfl | rfl | rfl <;>
    simp [kernelInner,show (3 : Fin 4).val = 3 by decide,h0,h1,h2,base0,base1,base2,G.symmetric base0,G.symmetric base1,G.symmetric base2,
      G.loopless] <;> exact ⟨G.symmetric,G.symmetric⟩

private theorem AttachmentFrame.no_four_clique_five_ear {G : Graph n} {c : Fin 4 → Fin n}
    (Q : AttachmentFrame c) (lo : 23 ≤ n) (hi : n ≤ 33) (avoid : ¬ G.ContainsC9)
    (noFive : ¬ G.ContainsClique 5) (dense : densityBound n < G.edgeCount)
    (degree : ∀ v, 8 ≤ G.degreeIn (List.finRange n) v)
    (minimal : ∀ m (p : Fin m → Fin n), 16 ≤ m → m < n → Function.Injective p →
      (G.induced p).edgeCount ≤ densityBound m)
    (clique : ∀ i j, i ≠ j → G.Adj (c i) (c j)) (ear : Q.HasEarPath G 3) : False := by
  classical
  obtain ⟨x,y,a,b,ab,first,last,P,inside⟩ := ear
  let mask := outsideChordMask (decide (G.Adj (P.vertex 0) (P.vertex 2)))
      (decide (G.Adj (P.vertex 0) (P.vertex 3))) (decide (G.Adj (P.vertex 1) (P.vertex 3)))
  obtain ⟨E,_⟩ := exists_four_kernel Q clique noFive P.vertex P.injective inside (short := false) mask
    (outsideChordMask_properties _ _ _).1 (long_kernelInner P)
    (fun h => (Bool.noConfusion h : False).elim) (fun h => (Bool.noConfusion h : False).elim)
    ab (P.first.symm ▸ first) (show G.Adj (P.vertex (Fin.last 3)) (c b) from P.last.symm ▸ last)
  exact E.excluded lo hi avoid noFive dense degree minimal
    (fun h => (Bool.noConfusion h : False).elim) (fun h => (Bool.noConfusion h : False).elim)


private def extraMiddleCore (touchesEndpoint : Bool) : FourKernel :=
  ⟨if touchesEndpoint then [0, 0, 9, 4] else [8, 0, 1, 4], 0, true⟩

private theorem extraMiddleCoreCheck (touchesEndpoint : Bool) :
    let R := fourEarRules (kernelEdge (extraMiddleCore touchesEndpoint)) false
    separatesList R [0, 4, 6, 7] = true ∧
      25 < ([0, 4, 6, 7].map (fun i => 9-capAt R i)).sum := by
  cases touchesEndpoint <;> decide

private theorem chooseMiddleLabels (a b t : Fin 4) (ab : a ≠ b) (tb : t ≠ b) :
    ∃ u v : Fin 4, ([u,v,a,b] : List (Fin 4)).Nodup ∧ (t = a ∨ t = u) := by
  revert a b t
  decide

private theorem extra_middle_contact {G : Graph n} {c : Fin 4 → Fin n}
    (Q : AttachmentFrame c) (hi : n ≤ 33) (avoid : ¬ G.ContainsC9) (noFive : ¬ G.ContainsClique 5)
    (degree : ∀ v, 8 ≤ G.degreeIn (List.finRange n) v)
    (clique : ∀ i j, i ≠ j → G.Adj (c i) (c j)) (absent : NoFiveEarAt G c)
    (o : Fin 4 → Fin n) (inj : Function.Injective o) (out : ∀ i, o i ∈ Q.out)
    (path01 : G.Adj (o 0) (o 1)) (path12 : G.Adj (o 1) (o 2)) (path13 : G.Adj (o 1) (o 3))
    {a b t : Fin 4} (ab : a ≠ b) (tb : t ≠ b)
    (atA : G.Adj (o 0) (c a)) (atB : G.Adj (o 2) (c b)) (atT : G.Adj (o 3) (c t)) : False := by
  classical
  obtain ⟨u,v,nd,ut⟩ := chooseMiddleLabels a b t ab tb
  let labels := [u,v,a,b]
  let rank (i : Fin 4) := inList labels (i.cast (by rfl))
  have rankInj : Function.Injective rank := fun _ _ e => Fin.ext
    (congrArg (fun j : Fin labels.length => j.val) (inList_injective labels nd e))
  have surj (i : Fin 4) : ∃ j, rank j = i := by
    have len : labels.length = 4 := rfl
    have sub : labels ⊆ List.finRange 4 := fun _ _ => List.mem_finRange _
    have back : List.finRange 4 ⊆ labels := by
      intro j hj
      apply Classical.byContradiction
      intro miss
      have sub' : j :: labels ⊆ List.finRange 4 := by
        intro k hk
        rcases List.mem_cons.mp hk with rfl | rest
        · exact hj
        · exact sub rest
      have bound := (List.nodup_cons.mpr ⟨miss,nd⟩).length_le_of_subset sub'
      simp [len] at bound
    obtain ⟨j,hj,e⟩ := List.getElem_of_mem (back (List.mem_finRange i))
    exact ⟨⟨j, len ▸ hj⟩,e⟩
  let f (i : Fin 8) := Fin.addCases (m := 4) (n := 4) (motive := fun _ => Fin n) (c ∘ rank) o i
  have fi : Function.Injective f := by
    intro i j
    change Fin (4+4) at i j
    induction i using Fin.addCases <;> induction j using Fin.addCases <;>
      simp only [f,Fin.addCases_left,Fin.addCases_right,Function.comp_apply]
    · exact fun e => congrArg _ (rankInj (Q.injective e))
    · exact fun e => ((Q.fresh _ (out _) _) e.symm).elim
    · exact fun e => ((Q.fresh _ (out _) _) e).elim
    · exact fun e => congrArg _ (inj e)
  obtain ⟨F⟩ := exists_attachmentFrame f fi
  have blank : NoFiveEarAt G (f ∘ firstFour 8 (by decide)) :=
    noFiveEar_relabel absent rank rankInj surj (by
      intro i
      change f (i.castAdd 4) = c (rank i)
      exact Fin.addCases_left ..)
  have embed (endpoint : Bool)
      (edge : if endpoint then G.Adj (o 3) (c a) else G.Adj (o 3) (c u)) :
      ∀ i j, kernelEdge (extraMiddleCore endpoint) i j = true → G.Adj (f i) (f j) := by
    have all : ∀ i : Fin 4, i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by decide
    intro i j
    change Fin (4+4) at i j
    induction i using Fin.addCases <;> induction j using Fin.addCases <;>
      simp only [f,kernelEdge,Fin.addCases_left,Fin.addCases_right,Function.comp_apply]
    · exact fun e => clique _ _ (fun eq => of_decide_eq_true e (rankInj eq))
    · rename_i i j
      rcases all i with rfl | rfl | rfl | rfl <;> rcases all j with rfl | rfl | rfl | rfl <;>
        cases endpoint <;> intro h <;>
        first | exact (Bool.noConfusion h : False).elim | exact G.symmetric atA |
          exact G.symmetric atB | exact G.symmetric edge
    · rename_i i j
      rcases all i with rfl | rfl | rfl | rfl <;> rcases all j with rfl | rfl | rfl | rfl <;>
        cases endpoint <;> intro h <;>
        first | exact (Bool.noConfusion h : False).elim | exact atA | exact atB | exact edge
    · rename_i i j
      rcases all i with rfl | rfl | rfl | rfl <;> rcases all j with rfl | rfl | rfl | rfl <;>
        cases endpoint <;> intro h <;>
        first | exact (Bool.noConfusion h : False).elim |
          exact path01 | exact path12 | exact path13 | exact G.symmetric path01 |
          exact G.symmetric path12 | exact G.symmetric path13
  obtain ⟨endpoint,edge⟩ : ∃ endpoint : Bool, if endpoint then G.Adj (o 3) (c a) else G.Adj (o 3) (c u) := by
    rcases ut with rfl | rfl
    · exact ⟨true,atT⟩
    · exact ⟨false,atT⟩
  have rules := fourEarRules_sound F _ (embed endpoint edge) avoid noFive blank
    (plain := false) (fun h => (Bool.noConfusion h : False).elim)
  obtain ⟨checked,many⟩ := extraMiddleCoreCheck endpoint
  obtain ⟨unique,sep⟩ := separatesList_sound checked
  exact no_neighbourhood_size_case F hi degree rules [0,4,6,7] unique sep many

private theorem middle_has_no_other_contact {G : Graph n} {c : Fin 4 → Fin n}
    (Q : AttachmentFrame c) (hi : n ≤ 33) (avoid : ¬ G.ContainsC9) (noFive : ¬ G.ContainsClique 5)
    (degree : ∀ v, 8 ≤ G.degreeIn (List.finRange n) v)
    (clique : ∀ i j, i ≠ j → G.Adj (c i) (c j)) (absent : ¬ Q.HasEarPath G 3)
    {x y z w : Fin n} (xy : G.Adj x y) (yz : G.Adj y z) (yw : G.Adj y w)
    (hx : x ∈ Q.out) (hy : y ∈ Q.out) (hz : z ∈ Q.out) (hw : w ∈ Q.out)
    (xz : x ≠ z) (wx : w ≠ x) (wz : w ≠ z)
    {a b : Fin 4} (ab : a ≠ b) (atA : G.Adj x (c a)) (atB : G.Adj z (c b)) :
    ¬ G.Adj w x ∧ ¬ G.Adj w z ∧ ∀ j, ¬ G.Adj w (c j) := by
  have noEar : NoFiveEarAt G c := Q.noFiveEarAt absent
  refine ⟨?_,?_,?_⟩
  · intro e
    exact absent ⟨x,z,a,b,ab,atA,atB,
      G.pathIn_three (adj_ne xy) xz wz (G.symmetric e) (G.symmetric yw) yz hx hw hy hz⟩
  · intro e
    exact absent ⟨x,z,a,b,ab,atA,atB,
      G.pathIn_three wx.symm xz (adj_ne yz) xy yw e hx hy hw hz⟩
  · have run {x y z : Fin n} (xy : G.Adj x y) (yz : G.Adj y z) (yw : G.Adj y w)
        (hx : x ∈ Q.out) (hy : y ∈ Q.out) (hz : z ∈ Q.out)
        (xz : x ≠ z) (wx : w ≠ x) (wz : w ≠ z)
        {a b j : Fin 4} (ab : a ≠ b) (jb : j ≠ b)
        (atA : G.Adj x (c a)) (atB : G.Adj z (c b)) (contact : G.Adj w (c j)) : False := by
      let xs := [x,y,z,w]
      have distinct : xs.Nodup := by simp [xs,adj_ne xy,adj_ne yz,adj_ne yw,xz,wx.symm,wz.symm]
      let o (i : Fin 4) := inList xs (i.cast (by rfl))
      have inj : Function.Injective o := fun _ _ e => Fin.ext
        (congrArg (fun j : Fin xs.length => j.val) (inList_injective xs distinct e))
      have out (i : Fin 4) : o i ∈ Q.out := by
        have four : ∀ k : Fin 4, k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by decide
        rcases four i with rfl | rfl | rfl | rfl
        · exact hx
        · exact hy
        · exact hz
        · exact hw
      exact extra_middle_contact Q hi avoid noFive degree clique noEar o inj out xy yz yw ab jb atA atB contact
    intro j contact
    by_cases e : j = b
    · exact run (G.symmetric yz) (G.symmetric xy) yw hz hy hx xz.symm wz wx ab.symm
        (fun h => ab (h.symm.trans e)) atB atA contact
    · exact run xy yz yw hx hy hz xz wx wz ab e atA atB contact


private theorem AttachmentFrame.no_four_clique_four_ear {G : Graph n} {c : Fin 4 → Fin n}
    (Q : AttachmentFrame c) (lo : 23 ≤ n) (hi : n ≤ 33) (avoid : ¬ G.ContainsC9)
    (noFive : ¬ G.ContainsClique 5) (dense : densityBound n < G.edgeCount)
    (degree : ∀ v, 8 ≤ G.degreeIn (List.finRange n) v)
    (minimal : ∀ m (p : Fin m → Fin n), 16 ≤ m → m < n → Function.Injective p →
      (G.induced p).edgeCount ≤ densityBound m)
    (clique : ∀ i j, i ≠ j → G.Adj (c i) (c j)) (absent : ¬ Q.HasEarPath G 3)
    (ear : Q.HasEarPath G 2) : False := by
  classical
  obtain ⟨x,y,a,b,ab,xa,yb,P,inside⟩ := ear
  have atA : G.Adj (P.vertex 0) (c a) := P.first.symm ▸ xa
  have atB : G.Adj (P.vertex 2) (c b) := P.last.symm ▸ yb
  have edge01 : G.Adj (P.vertex 0) (P.vertex 1) := P.consecutive 0
  have edge12 : G.Adj (P.vertex 1) (P.vertex 2) := P.consecutive 1
  have endDiff : P.vertex 0 ≠ P.vertex 2 := fun e => (by decide : (0 : Fin 3) ≠ 2) (P.injective e)
  obtain ⟨z,hz,edge13,fresh⟩ := G.neighbour_outside_given_list Q.nodup (labelList P.vertex)
    (x := P.vertex 1) (by
      have h := Q.degree_split (G := G) (P.vertex 1)
      have one := Q.contact_le_three clique noFive (inside 1)
      have two := degree (P.vertex 1)
      have three : (labelList P.vertex).length = 3 := by simp [labelList]
      omega)
  have znew (i : Fin 3) : z ≠ P.vertex i := fun e => fresh (e ▸ by
    exact List.mem_map.mpr ⟨i,List.mem_finRange i,rfl⟩)
  let o : Fin 4 → Fin n := Fin.lastCases z P.vertex
  have oi : Function.Injective o := injective_lastCases z P.injective (fun i => (znew i).symm)
  have oo (i : Fin 4) : o i ∈ Q.out := by
    induction i using Fin.lastCases with
    | last => exact hz
    | cast i => simpa [o, Fin.lastCases_castSucc] using inside i
  have restrictions {w : Fin n} (hw : w ∈ Q.out) (wx : w ≠ o 0) (wz : w ≠ o 2)
      (contact : G.Adj (o 1) w) :
      ¬G.Adj w (o 0) ∧ ¬G.Adj w (o 2) ∧ ∀ j, ¬G.Adj w (c j) :=
    middle_has_no_other_contact Q hi avoid noFive degree clique absent edge01 edge12 contact
      (inside 0) (inside 1) (inside 2) hw endDiff wx wz ab atA atB
  obtain ⟨no30,no32,noQ⟩ := restrictions hz (znew 0) (znew 2) edge13
  let chord := if G.Adj (o 0) (o 2) then 1 else 0
  have bound : chord < 2 := by unfold chord; split <;> decide
  have bit : chord.testBit 0 = true ↔ G.Adj (o 0) (o 2) := by
    unfold chord
    split <;> simp_all
  have bmod : chord % 2 = 1 ↔ G.Adj (o 0) (o 2) := by simpa using bit
  have inner (i j : Fin 4) : kernelInner true chord i j = true ↔ G.Adj (o i) (o j) := by
    have all : ∀ i : Fin 4, i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by decide
    have h01 : G.Adj (o 0) (o 1) := edge01
    have h12 : G.Adj (o 1) (o 2) := edge12
    have h13 : G.Adj (o 1) (o 3) := edge13
    have no30' : ¬ G.Adj (o 3) (o 0) := no30
    have no32' : ¬ G.Adj (o 3) (o 2) := no32
    have no03 : ¬ G.Adj (o 0) (o 3) := fun h => no30 (G.symmetric h)
    have no23 : ¬ G.Adj (o 2) (o 3) := fun h => no32 (G.symmetric h)
    rcases all i with rfl | rfl | rfl | rfl <;> rcases all j with rfl | rfl | rfl | rfl <;>
      simp [kernelInner,show (3 : Fin 4).val = 3 by decide,bmod,h01,h12,h13,no30',no32',no03,no23,
        G.symmetric h01,G.symmetric h12,G.symmetric h13,G.loopless] <;>
      exact ⟨G.symmetric,G.symmetric⟩
  have noEar : NoFiveEarAt G c := Q.noFiveEarAt absent
  obtain ⟨E,exterior⟩ := exists_four_kernel Q clique noFive o oi oo (short := true)
    chord bound inner (fun _ => noQ) (fun _ => noEar) ab atA atB
  have outLabel (i : Fin 4) : E.label (i.natAdd 4) = o i :=
    (E.labelsExterior i).trans (congrFun exterior i)
  have oldLabel (i : Fin 4) : E.label (i.castAdd 4) = c (E.rank i) := E.labelsClique i
  apply E.excluded lo hi avoid noFive dense degree minimal (fun _ => noEar)
  intro _ w outside attach i notMiddle notAdded e
  have wOut : w ∈ Q.out := by
    have total := Q.partition.mem_iff.mp (List.mem_finRange w)
    rcases List.mem_append.mp total with out | core
    · exact out
    · obtain ⟨j,_,rfl⟩ := List.mem_map.mp core
      obtain ⟨k,hk⟩ := E.rankSurj j
      exact (outside (k.castAdd 4) ((oldLabel k).trans (congrArg c hk)).symm).elim
  obtain ⟨no0,no2,noc⟩ := restrictions wOut
    (fun h => outside 4 (h.trans (outLabel 0).symm))
    (fun h => outside 6 (h.trans (outLabel 2).symm))
    (G.symmetric ((outLabel 1) ▸ attach))
  change Fin (4+4) at i
  induction i using Fin.addCases with
  | left j =>
    rw [oldLabel] at e
    exact noc _ e
  | right j =>
    rw [outLabel] at e
    have all : ∀ i : Fin 4, i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by decide
    rcases all j with rfl | rfl | rfl | rfl
    · exact no0 e
    · exact notMiddle rfl
    · exact no2 e
    · exact notAdded rfl

theorem fourCliqueEarExclusions : FourCliqueEarExclusions where
  lengthFive _ _ Q lo hi rules noFive dense degree minimal clique ear :=
    Q.no_four_clique_five_ear lo hi rules.noCycle noFive dense degree minimal clique ear
  lengthFour _ _ Q lo hi rules noFive dense degree minimal clique absent ear :=
    Q.no_four_clique_four_ear lo hi rules.noCycle noFive dense degree minimal clique absent ear

theorem Graph.no_four_clique_of_minimal_density {G : Graph n}
    (lo : 23 ≤ n) (hi : n ≤ 33) (restricted : DensityRestrictions G)
    (noFive : ¬ G.ContainsClique 5) (dense : densityBound n < G.edgeCount)
    (degree : ∀ v, 8 ≤ G.degreeIn (List.finRange n) v)
    (minimal : ∀ m (p : Fin m → Fin n), 16 ≤ m → m < n → Function.Injective p →
      (G.induced p).edgeCount ≤ densityBound m) : ¬ G.ContainsClique 4 :=
  G.no_four_clique_of_ear_exclusions fourCliqueEarExclusions lo hi restricted noFive dense degree minimal

theorem isRamseyNumber33_of_large_clique_three_cases
    (exclude : ∀ (n : Nat) (G : Graph n),
      23 ≤ n → n ≤ 33 → DensityRestrictions G → densityBound n < G.edgeCount →
      ¬ G.Bipartite → G.IsThreeConnected → G.HasLongCycle →
      (∀ v, 8 ≤ G.degreeIn (List.finRange n) v) → G.ContainsClique 3 → ¬ G.ContainsClique 4 →
      (∀ (m : Nat) (p : Fin m → Fin n), 16 ≤ m → m < n → Function.Injective p →
        (G.induced p).edgeCount ≤ densityBound m) → False) : IsRamseyNumber 33 :=
  isRamseyNumber33_of_large_triangle_cases_and_four_clique_ears fourCliqueEarExclusions exclude

#print axioms Graph.no_four_clique_of_minimal_density
#print axioms isRamseyNumber33_of_large_clique_three_cases

end RamseyC9
