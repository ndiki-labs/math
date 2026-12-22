module
import all RamseyC9.TriangleFreeExclusion
import all RamseyC9.K5EarKernels

namespace RamseyC9

private abbrev EarKernel := List Nat × Bool

private def earRow (K : EarKernel) (i : Fin 5) : Nat := K.1[i.val]?.getD 0

private def k5CoreEdge (K : EarKernel) (i j : Fin 8) : Bool :=
  Fin.addCases (m := 5) (n := 3) (motive := fun _ => Bool)
    (fun a => Fin.addCases (m := 5) (n := 3) (motive := fun _ => Bool)
      (fun b => decide (a ≠ b)) (fun b => (earRow K a).testBit b.val) j)
    (fun a => Fin.addCases (m := 5) (n := 3) (motive := fun _ => Bool)
      (fun b => (earRow K b).testBit a.val)
      (fun b => decide (a.val + 1 = b.val ∨ b.val + 1 = a.val) ||
        (decide (a.val + b.val = 2 ∧ a ≠ b) && K.2)) j) i

private def bareEar : EarKernel := ([0,0,0,1,4],false)

/-- Labelled subgraphs of the non-bare kernels. Covering the census by
edge inclusion lets the same path certificates serve many kernels. -/
private def k5CoreSeeds : List EarKernel :=
  [([0,0,0,1,4],true), ([0,0,0,1,5],false), ([0,0,0,1,6],false),
   ([0,0,0,3,4],false), ([0,0,0,4,5],false), ([0,0,1,1,4],false),
   ([0,0,1,2,4],false), ([0,0,1,4,4],false), ([0,1,2,2,4],false),
   ([0,1,2,4,4],false), ([0,1,4,4,4],false), ([1,2,2,2,4],false),
   ([1,2,2,4,4],false), ([1,2,4,4,4],false), ([1,4,4,4,4],false)]

private def k5Includes (sub host : EarKernel) : Bool :=
  (!sub.2 || host.2) && (List.finRange 5).all (fun i =>
    (List.finRange 3).all (fun j => !(earRow sub i).testBit j.val || (earRow host i).testBit j.val))

private theorem k5Includes_edges {sub host : EarKernel} (yes : k5Includes sub host = true)
    (a b : Fin 8) (edge : k5CoreEdge sub a b = true) : k5CoreEdge host a b = true := by
  obtain ⟨chord,rows⟩ := Bool.and_eq_true_iff.mp yes
  have links (i : Fin 5) (j : Fin 3) (e : (earRow sub i).testBit j.val = true) :
      (earRow host i).testBit j.val = true := by
    have h := List.all_eq_true.mp (List.all_eq_true.mp rows i (List.mem_finRange _)) j (List.mem_finRange _)
    simpa [e] using h
  change Fin (5 + 3) at a b
  induction a using Fin.addCases <;> induction b using Fin.addCases <;>
    simp only [k5CoreEdge,Fin.addCases_left,Fin.addCases_right] at edge ⊢
  · exact edge
  · exact links _ _ edge
  · exact links _ _ edge
  · rcases Bool.or_eq_true_iff.mp edge with h | h
    · exact Bool.or_eq_true_iff.mpr (Or.inl h)
    · obtain ⟨e,c⟩ := Bool.and_eq_true_iff.mp h
      exact Bool.or_eq_true_iff.mpr (Or.inr (Bool.and_eq_true_iff.mpr ⟨e,(Bool.or_eq_true_iff.mp chord).resolve_left (by simp [c])⟩))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem k5KernelCoverage :
    k5EarKernels.all (fun host => host == bareEar || k5CoreSeeds.any (fun sub => k5Includes sub host)) = true := by
  decide

private def corePath (K : EarKernel) (d : Nat) (u v : Fin 8) : Bool :=
  searchPath (k5CoreEdge K) (fun w => w == v) d u []

private def crowdedLabels : List (Fin 8) := [0,1,2,3]

/-- A profile containing `u` can only use this list of labels. Counting
individual compatible labels suffices for the four selected neighbourhoods. -/
private def compatibleLabels (K : EarKernel) (u : Fin 8) : List (Fin 8) :=
  (List.finRange 8).filter (fun v => u == v || !corePath K 7 u v)

private def k5SeedCheck (K : EarKernel) : Bool :=
  decide ((crowdedLabels.map (fun u => (compatibleLabels K u).length)).sum ≤ 10) &&
    crowdedLabels.all (fun u => crowdedLabels.all (fun v => u == v ||
      (corePath K 5 u v && corePath K 6 u v && corePath K 7 u v)))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
private theorem k5SeedChecks : k5CoreSeeds.all k5SeedCheck = true := by decide

private def bareProfiles : List (List (Fin 8)) :=
  compatibleSubsets (fun a b => !corePath bareEar 7 a b) (List.finRange 8)

private def jointEnds : List (Fin 8) := [3,4]
private def otherLabels : List (Fin 8) := [0,1,2,5,6,7]

private def bareCanClose (P Q : List (Fin 8)) (d : Nat) : Bool :=
  markedConnection (k5CoreEdge bareEar) P.contains Q.contains (7-d)

private def bareProfileChecks : Bool :=
  bareProfiles.all fun P =>
    decide (P.length ≤ 3) && decide ((P.filter fun i => !jointEnds.contains i).length ≤ 2) &&
      (if P.length ≥ 2 then
        bareProfiles.all (fun Q => decide (Q.length < 2) || bareCanClose P Q 4) &&
          (if P = jointEnds then true else
            bareCanClose P jointEnds 1 &&
              bareProfiles.all (fun Q => Q.isEmpty || bareCanClose P Q 2))
       else true)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem bareProfileChecks_hold : bareProfileChecks = true := by decide


def labelList (f : Fin m → α) := (List.finRange m).map f

def Graph.HasPathIn (G : Graph n) (d : Nat) (x y : Fin n) (vertices : List (Fin n)) :
    Prop := ∃ P : G.SimplePath d x y, ∀ i, P.vertex i ∈ vertices

theorem adj_ne {G : Graph n} {x y : Fin n} (e : G.Adj x y) : x ≠ y :=
  fun h => G.loopless x (h ▸ e)

theorem Graph.pathIn_two {G : Graph n} {R : List (Fin n)} {x y z : Fin n}
    (xz : x ≠ z) (xy : G.Adj x y) (yz : G.Adj y z) (hx : x ∈ R) (hy : y ∈ R) (hz : z ∈ R) :
    G.HasPathIn 2 x z R := by
  let xs := [x,y,z]
  have nd : xs.Nodup := by simp [xs,adj_ne xy,adj_ne yz,xz]
  let f (i : Fin 3) := inList xs (i.cast (by rfl))
  refine ⟨⟨f,fun i j e => Fin.ext (congrArg (fun a : Fin xs.length => a.val)
    (inList_injective xs nd e)),rfl,rfl,?_⟩,?_⟩
  · intro i
    have test : ∀ i : Fin 2, i = 0 ∨ i = 1 := by decide
    rcases test i with rfl | rfl
    · exact xy
    · exact yz
  · intro i
    have test : ∀ i : Fin 3, i = 0 ∨ i = 1 ∨ i = 2 := by decide
    rcases test i with rfl | rfl | rfl
    · exact hx
    · exact hy
    · exact hz

theorem Graph.pathIn_three {G : Graph n} {R : List (Fin n)} {x y z t : Fin n}
    (xz : x ≠ z) (xt : x ≠ t) (yt : y ≠ t)
    (xy : G.Adj x y) (yz : G.Adj y z) (zt : G.Adj z t)
    (hx : x ∈ R) (hy : y ∈ R) (hz : z ∈ R) (ht : t ∈ R) :
    G.HasPathIn 3 x t R := by
  let xs := [x,y,z,t]
  have nd : xs.Nodup := by simp [xs,adj_ne xy,adj_ne yz,adj_ne zt,xz,xt,yt]
  let f (i : Fin 4) := inList xs (i.cast (by rfl))
  refine ⟨⟨f,fun i j e => Fin.ext (congrArg (fun a : Fin xs.length => a.val)
    (inList_injective xs nd e)),rfl,rfl,?_⟩,?_⟩
  · intro i
    have test : ∀ i : Fin 3, i = 0 ∨ i = 1 ∨ i = 2 := by decide
    rcases test i with rfl | rfl | rfl
    · exact xy
    · exact yz
    · exact zt
  · intro i
    have test : ∀ i : Fin 4, i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by decide
    rcases test i with rfl | rfl | rfl | rfl
    · exact hx
    · exact hy
    · exact hz
    · exact ht

structure AttachmentFrame {n m : Nat} (f : Fin m → Fin n) where
  injective : Function.Injective f
  out : List (Fin n)
  nodup : out.Nodup
  fresh : ∀ x ∈ out, ∀ i, x ≠ f i
  partition : (List.finRange n).Perm (out ++ labelList f)
  size : m + out.length = n

theorem exists_attachmentFrame (f : Fin m → Fin n) (inj : Function.Injective f) :
    Nonempty (AttachmentFrame f) := by
  obtain ⟨out,nd,fresh,_,part,size⟩ := Graph.partition_around f inj
  exact ⟨⟨inj,out,nd,fresh,part,size⟩⟩

noncomputable def AttachmentFrame.cut {f : Fin m → Fin n} (A : AttachmentFrame f) (G : Graph n) :=
  (A.out.map (G.degreeIn (labelList f))).sum

theorem AttachmentFrame.degree_split {f : Fin m → Fin n} (A : AttachmentFrame f) (G : Graph n)
    (v : Fin n) :
    G.degreeIn (List.finRange n) v = G.degreeIn A.out v + G.degreeIn (labelList f) v := by
  have eq : G.degreeIn (List.finRange n) v = G.degreeIn (A.out ++ labelList f) v :=
    A.partition.countP_eq _
  rw [eq,G.degreeIn_append]

private theorem AttachmentFrame.edgeCount_split {f : Fin m → Fin n} (A : AttachmentFrame f) (G : Graph n) :
    G.edgeCount = G.edgeCountIn A.out + G.edgeCountIn (labelList f) + A.cut G := by
  rw [← G.edgeCountIn_finRange,G.edgeCountIn_perm A.partition,G.edgeCountIn_append]
  rfl

theorem AttachmentFrame.density_cut {f : Fin m → Fin n} (A : AttachmentFrame f) (G : Graph n)
    (dense : densityBound n < G.edgeCount)
    (minimal : ∀ (b : Nat) (p : Fin b → Fin n), 16 ≤ b → b < n →
      Function.Injective p → (G.induced p).edgeCount ≤ densityBound b)
    (large : 16 ≤ A.out.length) (pos : 0 < m) :
    7*m + (if A.out.length = 16 then 0 else 1) ≤ G.edgeCountIn (labelList f) + A.cut G := by
  have size := A.size
  have loss := G.density_loss_lower_bound dense minimal A.out A.nodup large (by omega)
  rw [A.edgeCount_split] at loss
  have eq : n - A.out.length = m := by omega
  rw [eq] at loss
  omega

private theorem AttachmentFrame.no_long_clique_ear {G : Graph n} {f : Fin 5 → Fin n}
    (A : AttachmentFrame f) (clique : ∀ u v, u ≠ v → G.Adj (f u) (f v))
    (avoid : ¬ G.ContainsC9) {x y : Fin n} {d : Nat}
    (len : 3 ≤ d ∧ d ≤ 6) (path : G.HasPathIn d x y A.out)
    {i j : Fin 5} (ij : i ≠ j) (xi : G.Adj x (f i)) (yj : G.Adj y (f j)) : False := by
  obtain ⟨P,inside⟩ := path
  obtain ⟨ear,fresh⟩ := G.attach_exterior_path f A.injective ij P
    (fun a b => A.fresh _ (inside a) b) (G.symmetric xi) yj
  obtain ⟨returnPath,stays⟩ := G.clique_paths f A.injective clique j i ij.symm
    (length := 7-d) (by omega) (by omega)
  have space (a : Fin (d+2+1)) (b : Fin (7-d+1)) (ha : a.val < d+2) (hb : b.val < 7-d) :
      ear.vertex a ≠ returnPath.vertex b := by
    intro eq
    by_cases zero : a.val = 0
    · have a0 : a = ⟨0,Nat.succ_pos _⟩ := Fin.ext zero
      rw [a0,ear.first] at eq
      have same := congrArg Fin.val (returnPath.injective (eq.symm.trans returnPath.last.symm))
      change b.val = 7-d at same
      omega
    · obtain ⟨c,hc⟩ := stays b
      exact fresh a (by omega) ha c (eq.trans hc)
  have cyc := G.cycle_of_two_paths ear returnPath (by omega) (by omega) space
  rw [show d + 2 + (7-d) = 9 by omega] at cyc
  exact avoid cyc

theorem degree_count_of_bounded_cover {G : Graph n} {R S : List (Fin n)} {x : Fin n}
    (nd : R.Nodup) (cover : ∀ y ∈ R, G.Adj x y → y ∈ S) : G.degreeIn R x ≤ S.length := by
  classical
  let N := R.filter (fun v => decide (G.Adj x v))
  have eq : G.degreeIn R x = N.length := by simp [N,Graph.degreeIn,List.countP_eq_length_filter]
  rw [eq]
  have ndN : N.Nodup := nd.filter _
  exact ndN.length_le_of_subset (fun y hy =>
    cover y (List.mem_filter.mp hy).1 (of_decide_eq_true (List.mem_filter.mp hy).2))

/-- The two attachment arguments use the same disjoint-neighbourhood
count. The middle vertex chosen for a multiple profile has at least
seven exterior neighbours, six of which have empty profiles. -/
theorem Graph.six_empty_neighbours_per_multiple {G : Graph n} {R D Z : List (Fin n)}
    (ndR : R.Nodup) (ndD : D.Nodup) (Dsub : D ⊆ R) (Zsub : Z ⊆ R)
    (DnotZ : ∀ x ∈ D, x ∉ Z)
    (choose : ∀ x ∈ D, ∃ y ∈ R, y ∉ D ∧ G.Adj x y ∧ 7 ≤ G.degreeIn R y)
    (noTwo : ∀ x ∈ D, ∀ z ∈ R, z ∉ Z → ¬ G.HasPathIn 2 x z R)
    (noFour : ∀ x ∈ D, ∀ z ∈ D, ¬ G.HasPathIn 4 x z R) :
    6 * D.length ≤ Z.length := by
  classical
  let y (x : {x // x ∈ D}) := Classical.choose (choose x.val x.property)
  have data (x : {x // x ∈ D}) :
      y x ∈ R ∧ y x ∉ D ∧ G.Adj x.val (y x) ∧ 7 ≤ G.degreeIn R (y x) :=
    Classical.choose_spec (choose x.val x.property)
  have sameY (x w : {x // x ∈ D}) (same : y x = y w) : x = w := by
    apply Subtype.ext
    by_cases eq : x.val = w.val
    · exact eq
    · exact (noTwo _ x.property _ (Dsub w.property) (DnotZ _ w.property)
        (G.pathIn_two eq (data x).2.2.1
          (G.symmetric (same.symm ▸ (data w).2.2.1)) (Dsub x.property)
          (data x).1 (Dsub w.property))).elim
  let Y := D.attach.map y
  have ndY : Y.Nodup := by
    have nd : D.attach.Nodup := by
      have val : (D.attach.map (fun x => x.val)).Nodup := by
        have eq : D.attach.map (fun x => x.val) = D := by
          simpa only [List.map_id_fun,id_eq] using (List.attach_map_val (l := D) (f := id))
        rwa [eq]
      exact (List.pairwise_map.mp val).imp (fun neq e => neq (congrArg Subtype.val e))
    exact nd.map _ (fun x w h eq => h (sameY x w eq))
  have inEmpty (x : {x // x ∈ D}) (z : Fin n) (hz : z ∈ R)
      (edge : G.Adj (y x) z) (neq : x.val ≠ z) : z ∈ Z := by
    by_cases mem : z ∈ Z
    · exact mem
    · exact (noTwo _ x.property _ hz mem
        (G.pathIn_two neq (data x).2.2.1 edge (Dsub x.property) (data x).1 hz)).elim
  have lower (u : Fin n) (hu : u ∈ Y) : 6 ≤ G.degreeIn Z u := by
    obtain ⟨x,_,rfl⟩ := List.mem_map.mp hu
    have eq : G.degreeIn R (y x) = G.degreeIn (x.val :: R.erase x.val) (y x) :=
      (List.perm_cons_erase (Dsub x.property)).countP_eq _
    have restDegree : G.degreeIn (R.erase x.val) (y x) ≤ G.degreeIn Z (y x) := by
      have eqF := degree_eq_filter (G := G) (v := y x) (out := R.erase x.val)
        (fun z => decide (z ∈ Z)) (fun z hz h =>
          decide_eq_true (inEmpty x z (List.mem_of_mem_erase hz) h
            (fun e => ndR.not_mem_erase (e.symm ▸ hz))))
      rw [eqF]
      exact G.degreeIn_le_of_subset ((ndR.erase _).filter _)
        (fun _ h => of_decide_eq_true (List.mem_filter.mp h).2) (y x)
    have big := (data x).2.2.2
    rw [eq,show x.val :: R.erase x.val = [x.val] ++ R.erase x.val from rfl,G.degreeIn_append] at big
    have first : G.degreeIn [x.val] (y x) ≤ 1 := List.countP_le_length
    omega
  have upper (z : Fin n) (hz : z ∈ Z) : G.degreeIn Y z ≤ 1 := by
    apply degree_le_one_of_unique ndY
    intro u hu v hv zu zv
    obtain ⟨x,_,rfl⟩ := List.mem_map.mp hu
    obtain ⟨w,_,rfl⟩ := List.mem_map.mp hv
    by_cases ends : x.val = w.val
    · exact congrArg y (Subtype.ext ends)
    · by_cases centres : y x = y w
      · exact centres
      · obtain ⟨P,all⟩ := G.path_four_of_alternating_edges ends
          (fun e => DnotZ _ x.property (e.symm ▸ hz))
          (fun e => DnotZ _ w.property (e.symm ▸ hz)) centres
          (fun e => (data w).2.1 (e ▸ x.property))
          (fun e => (data x).2.1 (e ▸ w.property))
          (data x).2.2.1 zu zv (data w).2.2.1
        have subset : [x.val,y x,z,y w,w.val] ⊆ R := by
          intro a ha
          simp only [List.mem_cons,List.not_mem_nil,or_false] at ha
          rcases ha with rfl | rfl | rfl | rfl | rfl
          · exact Dsub x.property
          · exact (data x).1
          · exact Zsub hz
          · exact (data w).1
          · exact Dsub w.property
        exact (noFour _ x.property _ w.property ⟨P,fun i => subset (all i)⟩).elim
  have low := sum_at_least lower
  have hi := sum_bounded upper
  rw [cut_sum_comm G Y Z] at low
  have size : Y.length = D.length := by simp [Y]
  omega


theorem AttachmentFrame.contact_of_positive {G : Graph n} {f : Fin m → Fin n}
    (A : AttachmentFrame f) {x : Fin n} (pos : 0 < G.degreeIn (labelList f) x) :
    ∃ i, G.Adj x (f i) := by
  have nd : (labelList f).Nodup := (List.nodup_finRange m).map _ (fun _ _ h e => h (A.injective e))
  obtain ⟨y,hy,e,_⟩ := G.neighbour_outside_given_list nd [] pos
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp hy
  exact ⟨i,e⟩

theorem AttachmentFrame.different_contact_of_double {G : Graph n} {f : Fin m → Fin n}
    (A : AttachmentFrame f) {x : Fin n} (big : 2 ≤ G.degreeIn (labelList f) x) (j : Fin m) :
    ∃ i, i ≠ j ∧ G.Adj x (f i) := by
  have nd : (labelList f).Nodup := (List.nodup_finRange m).map _ (fun _ _ h e => h (A.injective e))
  obtain ⟨y,hy,e,fresh⟩ := G.neighbour_outside_given_list nd [f j] (x := x) (by simp; omega)
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp hy
  exact ⟨i,fun eq => fresh (by simp [eq]),e⟩

private theorem AttachmentFrame.contact_le_four {G : Graph n} {f : Fin 5 → Fin n}
    (A : AttachmentFrame f) (clique : ∀ u v, u ≠ v → G.Adj (f u) (f v))
    (noSix : ¬ G.ContainsClique 6) {x : Fin n} (hx : x ∈ A.out) :
    G.degreeIn (labelList f) x ≤ 4 := by
  classical
  obtain ⟨j,missing⟩ : ∃ j, ¬ G.Adj x (f j) := by
    apply Classical.byContradiction
    intro no
    apply noSix
    exact G.contains_clique_of_complete_attachment f A.injective clique x
      (fun j => (A.fresh x hx j).symm)
      (fun j => Classical.byContradiction fun ne => no ⟨j,ne⟩)
  have nd : (labelList f).Nodup := (List.nodup_finRange 5).map _ (fun _ _ h e => h (A.injective e))
  have mem : f j ∈ labelList f := List.mem_map.mpr ⟨j,List.mem_finRange _,rfl⟩
  have cap := degree_count_of_bounded_cover (G := G) (x := x) nd
    (S := (labelList f).erase (f j)) (fun y hy e => by
      have ne : y ≠ f j := fun eq => missing ((show y = f j from eq) ▸ e)
      exact (List.mem_erase_of_ne ne).mpr hy)
  have len := List.length_erase_of_mem mem
  have full : (labelList f).length = 5 := by simp [labelList]
  rw [full] at len
  omega

private theorem contact_budget_four {α : Type} (xs : List α) (q : α → Nat)
    (cap : ∀ x ∈ xs, q x ≤ 4) :
    (xs.map q).sum + (xs.filter fun x => decide (q x = 0)).length ≤
      xs.length + 3 * (xs.filter fun x => decide (2 ≤ q x)).length := by
  induction xs with
  | nil => simp
  | cons x tail ih =>
    have h := cap x (List.mem_cons_self ..)
    have hh := ih (fun a ha => cap a (List.mem_cons_of_mem _ ha))
    by_cases e : q x = 0 <;> by_cases d : 2 ≤ q x <;>
      simp only [List.map_cons,List.sum_cons,List.filter_cons,List.length_cons,e,d,
        decide_true,decide_false,Bool.false_eq_true,ite_true,ite_false] <;> simp <;> omega

theorem length_disjoint_bubbles {α β : Type} {xs : List α} {R : List β}
    (nd : xs.Nodup) (b : α → List β) (ndb : ∀ i ∈ xs, (b i).Nodup)
    (sub : ∀ i ∈ xs, b i ⊆ R)
    (sep : ∀ i ∈ xs, ∀ j ∈ xs, i ≠ j → ∀ z ∈ b i, z ∉ b j) :
    (xs.map (fun a => (b a).length)).sum ≤ R.length := by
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
  have bound := unique.length_le_of_subset (show xs.flatMap b ⊆ R from fun z hz => by
    obtain ⟨j,hj,hz⟩ := List.mem_flatMap.mp hz
    exact sub j hj hz)
  rw [List.length_flatMap] at bound
  exact bound

private theorem AttachmentFrame.exists_four_ear {G : Graph n} {f : Fin 5 → Fin n}
    (A : AttachmentFrame f) (order : n ≤ 33) (avoid : ¬ G.ContainsC9) (noSix : ¬ G.ContainsClique 6)
    (clique : ∀ u v, u ≠ v → G.Adj (f u) (f v))
    (degree : ∀ x, 8 ≤ G.degreeIn (List.finRange n) x) (bigCut : 26 ≤ A.cut G) :
    ∃ x y, ∃ i j : Fin 5, i ≠ j ∧ G.Adj x (f i) ∧ G.Adj y (f j) ∧ G.HasPathIn 2 x y A.out := by
  classical
  apply Classical.byContradiction
  intro noFourEar
  let R := A.out
  let q := G.degreeIn (labelList f)
  let D := R.filter (fun x => decide (2 ≤ q x))
  let Z := R.filter (fun x => decide (q x = 0))
  have ndD : D.Nodup := A.nodup.filter _
  have ndZ : Z.Nodup := A.nodup.filter _
  have dMem (x : Fin n) : x ∈ D ↔ x ∈ R ∧ 2 ≤ q x := by simp [D]
  have zMem (x : Fin n) : x ∈ Z ↔ x ∈ R ∧ q x = 0 := by simp [Z]
  have dSub : D ⊆ R := fun x hx => ((dMem x).mp hx).1
  have zSub : Z ⊆ R := fun x hx => ((zMem x).mp hx).1
  have dNonzero (x : Fin n) (hx : x ∈ D) : x ∉ Z := by
    intro hz
    have := ((dMem x).mp hx).2
    have := ((zMem x).mp hz).2
    omega
  have noPath {x y : Fin n} {d : Nat} (len : 2 ≤ d ∧ d ≤ 6)
      (path : G.HasPathIn d x y R) {i j : Fin 5} (ij : i ≠ j)
      (xi : G.Adj x (f i)) (yj : G.Adj y (f j)) : False := by
    by_cases eq : d = 2
    · subst d
      exact noFourEar ⟨x,y,i,j,ij,xi,yj,path⟩
    · exact A.no_long_clique_ear clique avoid (by omega) path ij xi yj
  have fromDouble (x : Fin n) (hx : x ∈ D) (z : Fin n) (hz : z ∈ R) (nonzero : z ∉ Z)
      (d : Nat) (hlen : 2 ≤ d ∧ d ≤ 6) : ¬ G.HasPathIn d x z R := by
    intro P
    have pos : 0 < q z := by
      by_cases h : q z = 0
      · exact (nonzero ((zMem z).mpr ⟨hz,h⟩)).elim
      · omega
    obtain ⟨j,zj⟩ := A.contact_of_positive pos
    obtain ⟨i,ij,xi⟩ := A.different_contact_of_double ((dMem x).mp hx).2 j
    exact noPath hlen P ij xi zj
  have minR (x : Fin n) (hx : x ∈ R) : 4 ≤ G.degreeIn R x := by
    have h := degree x
    rw [A.degree_split] at h
    have cap := A.contact_le_four clique noSix hx
    change 8 ≤ G.degreeIn R x + q x at h
    change q x ≤ 4 at cap
    omega
  have smallD (x : Fin n) (hx : x ∈ R) : G.degreeIn D x ≤ 1 := by
    apply degree_le_one_of_unique ndD
    intro y hy z hz xy xz
    by_cases eq : y = z
    · exact eq
    · exact (fromDouble y hy z (dSub hz) (dNonzero z hz) 2 (by decide)
        (G.pathIn_two eq (G.symmetric xy) xz (dSub hy) hx (dSub hz))).elim
  have choose (x : Fin n) (hx : x ∈ D) :
      ∃ y ∈ R, y ∉ D ∧ G.Adj x y ∧ 7 ≤ G.degreeIn R y := by
    have nD := smallD x (dSub hx)
    have nR := minR x (dSub hx)
    obtain ⟨y,hy,e,outside⟩ := G.neighbour_outside_given_list A.nodup
      (D.filter (fun y => decide (G.Adj x y))) (by
        change (D.filter fun y => decide (G.Adj x y)).length < G.degreeIn R x
        rw [← List.countP_eq_length_filter]
        change G.degreeIn D x < G.degreeIn R x
        omega)
    have noD : y ∉ D := fun h => outside (List.mem_filter.mpr ⟨h,decide_eq_true e⟩)
    have atMostOne : q y ≤ 1 := by
      by_cases h : 2 ≤ q y
      · exact (noD ((dMem y).mpr ⟨hy,h⟩)).elim
      · omega
    have dy := degree y
    rw [A.degree_split] at dy
    exact ⟨y,hy,noD,e,by change 8 ≤ G.degreeIn R y + q y at dy; omega⟩
  have manyZ := G.six_empty_neighbours_per_multiple A.nodup ndD dSub zSub dNonzero
    choose (fun x hx y hy z => fromDouble x hx y hy z 2 (by decide))
    (fun x hx y hy => fromDouble x hx y (dSub hy) (dNonzero y hy) 4 (by decide))
  have budget := contact_budget_four R q (fun x hx => A.contact_le_four clique noSix hx)
  change A.cut G + Z.length ≤ R.length + 3 * D.length at budget
  have rLimit : R.length ≤ 28 := by
    have size := A.size
    change 5 + R.length = n at size
    omega
  have empty : D = [] := List.length_eq_zero_iff.mp (by omega)
  have atMostTwoZ : Z.length ≤ 2 := by omega
  have one (x : Fin n) (hx : x ∈ R) : q x ≤ 1 := by
    by_cases h : 2 ≤ q x
    · have e := (dMem x).mpr ⟨hx,h⟩
      simp [empty] at e
    · omega
  have exteriorDegree (x : Fin n) (hx : x ∈ R) : 7 ≤ G.degreeIn R x := by
    have h := degree x
    rw [A.degree_split] at h
    change 8 ≤ G.degreeIn R x + q x at h
    have := one x hx
    omega
  have labelUnique (x : Fin n) (hx : x ∈ R) {i j : Fin 5}
      (iEdge : G.Adj x (f i)) (jEdge : G.Adj x (f j)) : i = j := by
    have nd : (labelList f).Nodup := (List.nodup_finRange 5).map _ (fun _ _ h e => h (A.injective e))
    have hle := one x hx
    apply A.injective
    by_cases eq : f i = f j
    · exact eq
    · have bound : 2 ≤ q x := by
        have comp := G.degreeIn_le_of_subset (xs := [f i,f j]) (ys := labelList f)
          (by simp [eq]) (by
            intro a ha
            have mem (k : Fin 5) : f k ∈ labelList f :=
              List.mem_map.mpr ⟨k,List.mem_finRange _,rfl⟩
            simp only [List.mem_cons,List.not_mem_nil,or_false] at ha
            exact ha.elim (· ▸ mem i) (· ▸ mem j)) x
        change G.degreeIn [f i,f j] x ≤ q x at comp
        simpa [Graph.degreeIn,iEdge,jEdge] using comp
      omega
  have distinctLabelsNonadj {x y : Fin n} (hx : x ∈ R) (hy : y ∈ R) {i j : Fin 5}
      (ij : i ≠ j) (xi : G.Adj x (f i)) (yj : G.Adj y (f j)) : ¬ G.Adj x y := by
    intro xy
    obtain ⟨z,hz,yz,zFresh⟩ := G.neighbour_outside_given_list A.nodup (x := y) (Z ++ [x]) (by
      have h := exteriorDegree y hy
      change (Z ++ [x]).length < G.degreeIn R y
      simp only [List.length_append,List.length_cons,List.length_nil]
      omega)
    obtain ⟨t,ht,xt,tFresh⟩ := G.neighbour_outside_given_list A.nodup (x := x) (Z ++ [y,z]) (by
      have h := exteriorDegree x hx
      change (Z ++ [y,z]).length < G.degreeIn R x
      simp only [List.length_append,List.length_cons,List.length_nil]
      omega)
    have zx : z ≠ x := fun e => zFresh (by simp [e])
    have ty : t ≠ y := fun e => tFresh (by simp [e])
    have tz : t ≠ z := fun e => tFresh (by simp [e])
    have posZ : 0 < q z := by
      by_cases h : q z = 0
      · exact (zFresh (List.mem_append_left _ ((zMem z).mpr ⟨hz,h⟩))).elim
      · omega
    have posT : 0 < q t := by
      by_cases h : q t = 0
      · exact (tFresh (List.mem_append_left _ ((zMem t).mpr ⟨ht,h⟩))).elim
      · omega
    obtain ⟨k,zk⟩ := A.contact_of_positive posZ
    obtain ⟨l,tl⟩ := A.contact_of_positive posT
    have ki : k = i := by
      apply Classical.byContradiction
      intro ne
      exact noPath (by decide) (G.pathIn_two zx.symm xy yz hx hy hz) (Ne.symm ne) xi zk
    have lj : l = j := by
      apply Classical.byContradiction
      intro ne
      exact noPath (by decide) (G.pathIn_two ty (G.symmetric xt) xy ht hx hy) ne tl yj
    exact noPath (by decide) (G.pathIn_three ty tz zx.symm (G.symmetric xt) xy yz ht hx hy hz)
      (by simpa [ki,lj] using ij.symm) tl zk
  have pick (i : Fin 5) : ∃ x ∈ R, G.Adj x (f i) := by
    have d := degree (f i)
    rw [A.degree_split] at d
    have inside : f i ∈ labelList f := List.mem_map.mpr ⟨i,List.mem_finRange _,rfl⟩
    have small := G.degreeIn_le_pred_length inside
    have cap : G.degreeIn (labelList f) (f i) ≤ 4 := by simpa [labelList] using small
    obtain ⟨x,hx,ex,_⟩ := G.neighbour_outside_given_list A.nodup [] (x := f i) (by
      change 0 < G.degreeIn A.out (f i)
      omega)
    exact ⟨x,hx,G.symmetric ex⟩
  let x (i : Fin 5) := Classical.choose (pick i)
  have repr (i : Fin 5) : x i ∈ R ∧ G.Adj (x i) (f i) := Classical.choose_spec (pick i)
  let bubble (i : Fin 5) := x i :: R.filter (fun y => decide (G.Adj (x i) y))
  have bmem (i : Fin 5) (z : Fin n) : z ∈ bubble i ↔
      z = x i ∨ z ∈ R ∧ G.Adj (x i) z := by simp [bubble]
  have bSub (i : Fin 5) : bubble i ⊆ R := fun z hz => ((bmem i z).mp hz).elim (· ▸ (repr i).1) And.left
  have bNd (i : Fin 5) : (bubble i).Nodup := by
    apply List.nodup_cons.mpr
    refine ⟨?_,A.nodup.filter _⟩
    intro h
    exact G.loopless _ (of_decide_eq_true (List.mem_filter.mp h).2)
  have bBig (i : Fin 5) : 8 ≤ (bubble i).length := by
    have h := exteriorDegree _ (repr i).1
    simpa only [bubble,List.length_cons,← List.countP_eq_length_filter,Graph.degreeIn] using Nat.succ_le_succ h
  have bDisj (i j : Fin 5) (ij : i ≠ j) (z : Fin n) (zi : z ∈ bubble i) : z ∉ bubble j := by
    intro zj
    have ne : x i ≠ x j := fun e => ij
      (labelUnique _ (repr i).1 (repr i).2 (e.symm ▸ (repr j).2))
    have off := distinctLabelsNonadj (repr i).1 (repr j).1 ij (repr i).2 (repr j).2
    rcases (bmem i z).mp zi with ei | ⟨_,e⟩ <;>
      rcases (bmem j z).mp zj with ej | ⟨hz,g⟩
    · exact ne (ei.symm.trans ej)
    · exact off (G.symmetric (ei ▸ g))
    · exact off (ej ▸ e)
    · exact noPath (by decide) (G.pathIn_two ne e (G.symmetric g) (repr i).1 hz (repr j).1)
        ij (repr i).2 (repr j).2
  have total := length_disjoint_bubbles (List.nodup_finRange 5) bubble
    (fun i _ => bNd i) (fun i _ => bSub i) (fun i _ j _ => bDisj i j)
  have lower := sum_at_least (xs := List.finRange 5) (fun i _ => bBig i)
  simp only [List.length_finRange] at lower
  omega


private def threeBitMask (flag : Fin 3 → Bool) : Nat :=
  (if flag 0 then 1 else 0) + (if flag 1 then 2 else 0) + (if flag 2 then 4 else 0)

private theorem threeBitMask_lt (flag : Fin 3 → Bool) : threeBitMask flag < 8 := by
  unfold threeBitMask
  split <;> split <;> split <;> decide

private theorem threeBitMask_bit (flag : Fin 3 → Bool) (j : Fin 3) :
    (threeBitMask flag).testBit j.val = flag j := by
  have trichotomy : ∀ j : Fin 3, j = 0 ∨ j = 1 ∨ j = 2 := by decide
  rcases trichotomy j with rfl | rfl | rfl <;>
    cases h0 : flag 0 <;> cases h1 : flag 1 <;> cases h2 : flag 2 <;>
    simp [threeBitMask,h0,h1,h2] <;> decide

private structure K5Embedding (G : Graph n) where
  code : EarKernel
  present : code ∈ k5EarKernels
  label : Fin 8 → Fin n
  injective : Function.Injective label
  correct : ∀ i j, k5CoreEdge code i j = true ↔ G.Adj (label i) (label j)

private theorem AttachmentFrame.encode_four_ear {G : Graph n} {c : Fin 5 → Fin n}
    (A : AttachmentFrame c) (clique : ∀ a b, a ≠ b → G.Adj (c a) (c b)) (noSix : ¬ G.ContainsClique 6)
    {x y : Fin n} {a b : Fin 5} (ab : a ≠ b) (xa : G.Adj x (c a)) (yb : G.Adj y (c b))
    (path : G.HasPathIn 2 x y A.out) : Nonempty (K5Embedding G) := by
  classical
  obtain ⟨P,inside⟩ := path
  have first : P.vertex 0 = x := P.first
  have last : P.vertex 2 = y := P.last
  let flag (i : Fin 5) (j : Fin 3) := decide (G.Adj (P.vertex j) (c i))
  let mask (i : Fin 5) := threeBitMask (flag i)
  let le (i j : Fin 5) := decide (mask i ≤ mask j)
  let sorted := (List.finRange 5).mergeSort le
  have perm := List.mergeSort_perm (List.finRange 5) le
  have length : sorted.length = 5 := perm.length_eq.trans List.length_finRange
  have nd : sorted.Nodup := perm.nodup_iff.mpr (List.nodup_finRange 5)
  let iSort (i : Fin 5) := inList sorted (i.cast length.symm)
  have iInj : Function.Injective iSort := fun _ _ e =>
    Fin.ext (congrArg (fun j : Fin sorted.length => j.val) (inList_injective sorted nd e))
  let f (i : Fin 8) := Fin.addCases (m := 5) (n := 3) (motive := fun _ => Fin n)
    (c ∘ iSort) P.vertex i
  have inj : Function.Injective f := by
    intro i j
    change Fin (5 + 3) at i j
    induction i using Fin.addCases <;> induction j using Fin.addCases <;>
      simp only [f,Fin.addCases_left,Fin.addCases_right,Function.comp_apply]
    · exact fun e => congrArg _ (iInj (A.injective e))
    · exact fun e => ((A.fresh _ (inside _) _) e.symm).elim
    · exact fun e => ((A.fresh _ (inside _) _) e).elim
    · exact fun e => congrArg _ (P.injective e)
  let masks := sorted.map mask
  let chord := decide (G.Adj (P.vertex 0) (P.vertex 2))
  let code := (masks,chord)
  have sortedRows : masks.Pairwise (· ≤ ·) := by
    apply List.pairwise_map.mpr
    have p := List.pairwise_mergeSort
      (le := le)
      (by intro a b c ab bc; simp only [le,decide_eq_true_eq] at ab bc ⊢; omega)
      (by intro a b; rcases Nat.le_total (mask a) (mask b) with h | h <;> simp [le,h])
      (List.finRange 5)
    simpa only [sorted,le,decide_eq_true_eq] using p
  have masksSize : masks.length = 5 := by simpa [masks] using length
  have bound (m : Nat) (hm : m ∈ masks) : m < 8 := by
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp hm
    exact threeBitMask_lt _
  have bit (i : Fin 5) (j : Fin 3) : (mask i).testBit j.val = flag i j := threeBitMask_bit _ _
  have countRows (p : Nat → Bool) : masks.countP p = (List.finRange 5).countP (p ∘ mask) := by
    rw [show masks = sorted.map mask from rfl,List.countP_map]
    exact perm.countP_eq _
  have count4 (j : Fin 3) : masks.countP (fun p => p.testBit j.val) ≤ 4 := by
    rw [countRows]
    have eq : ((List.finRange 5).countP (fun k => (mask k).testBit j.val)) =
        G.degreeIn (labelList c) (P.vertex j) := by
      unfold Graph.degreeIn labelList
      rw [List.countP_map]
      apply List.countP_congr
      intro v _
      change (mask v).testBit j.val = true ↔ flag v j = true
      rw [bit]
    change (List.finRange 5).countP (fun k => (mask k).testBit j.val) ≤ 4
    rw [eq]
    exact A.contact_le_four clique noSix (inside j)
  have aEdge : flag a 0 = true := decide_eq_true (first.symm ▸ xa)
  have bEdge : flag b 2 = true := decide_eq_true (last.symm ▸ yb)
  have countPos {p : Nat → Bool} (i : Fin 5) (yes : p (mask i) = true) : 0 < masks.countP p := by
    rw [countRows]
    apply Nat.pos_of_ne_zero
    intro e
    exact List.countP_eq_zero.mp e i (List.mem_finRange i) yes
  have two : 2 ≤ masks.countP (fun k => k.testBit 0 || k.testBit 2) := by
    rw [countRows,List.countP_eq_length_filter]
    have aMem : a ∈ (List.finRange 5).filter ((fun k => k.testBit 0 || k.testBit 2) ∘ mask) := by
      apply List.mem_filter.mpr
      refine ⟨List.mem_finRange _,?_⟩
      exact Bool.or_eq_true_iff.mpr (Or.inl ((bit a 0).trans aEdge))
    have bMem : b ∈ (List.finRange 5).filter ((fun k => k.testBit 0 || k.testBit 2) ∘ mask) := by
      apply List.mem_filter.mpr
      refine ⟨List.mem_finRange _,?_⟩
      exact Bool.or_eq_true_iff.mpr (Or.inr ((bit b 2).trans bEdge))
    have nd2 : ([a,b] : List (Fin 5)).Nodup := by simp [ab]
    have h := nd2.length_le_of_subset (show [a,b] ⊆ _ from by
      intro i hi
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hi
      exact hi.elim (· ▸ aMem) (· ▸ bMem))
    exact h
  have admissible : k5EarAdmissible masks = true := by
    unfold k5EarAdmissible
    have columns : (List.range 3).all (fun i => decide (masks.countP (fun m => m.testBit i) ≤ 4)) = true := by
      apply List.all_eq_true.mpr
      intro i hi
      exact decide_eq_true (count4 ⟨i,List.mem_range.mp hi⟩)
    have aPos := countPos (p := fun m => m.testBit 0) a ((bit a 0).trans aEdge)
    have bPos := countPos (p := fun m => m.testBit 2) b ((bit b 2).trans bEdge)
    simp only [columns,decide_eq_true aPos,decide_eq_true bPos,decide_eq_true two,Bool.and_self]
  have row (i : Fin 5) : earRow code i = mask (iSort i) := by
    unfold earRow code
    have lt : i.val < masks.length := by rw [masksSize]; exact i.isLt
    rw [List.getElem?_eq_getElem lt]
    simp only [Option.getD_some, masks,List.getElem_map]
    rfl
  have innerEdges (i j : Fin 3) :
      (decide (i.val + 1 = j.val ∨ j.val + 1 = i.val) ||
        (decide (i.val + j.val = 2 ∧ i ≠ j) && chord)) = true ↔ G.Adj (P.vertex i) (P.vertex j) := by
    have test : ∀ k : Fin 3, k = 0 ∨ k = 1 ∨ k = 2 := by decide
    have p01 : G.Adj (P.vertex 0) (P.vertex 1) := P.consecutive 0
    have p12 : G.Adj (P.vertex 1) (P.vertex 2) := P.consecutive 1
    have q01 := G.symmetric p01
    have q12 := G.symmetric p12
    have sym : G.Adj (P.vertex 0) (P.vertex 2) ↔ G.Adj (P.vertex 2) (P.vertex 0) :=
      ⟨G.symmetric,G.symmetric⟩
    rcases test i with rfl | rfl | rfl <;> rcases test j with rfl | rfl | rfl
    · simp [G.loopless]
    · simp [p01]
    · simp [chord]
    · simp [q01]
    · simp [G.loopless]
    · simp [p12]
    · simp [chord,sym]
    · simp [q12]
    · simp [G.loopless]
  refine ⟨⟨code,mem_k5EarKernels chord masksSize sortedRows bound admissible,f,inj,?_⟩⟩
  intro i j
  change Fin (5 + 3) at i j
  induction i using Fin.addCases <;> induction j using Fin.addCases <;>
    simp only [f,k5CoreEdge,Fin.addCases_left,Fin.addCases_right,Function.comp_apply]
  · exact ⟨fun h => clique _ _ (fun e => (of_decide_eq_true h) (iInj e)),
      fun e => decide_eq_true (fun same => adj_ne e (congrArg (c ∘ iSort) same))⟩
  · rw [row,bit]
    exact ⟨fun h => G.symmetric (of_decide_eq_true h),fun h => decide_eq_true (G.symmetric h)⟩
  · rw [row,bit]
    exact ⟨of_decide_eq_true,decide_eq_true⟩
  · exact innerEdges _ _


private theorem AttachmentFrame.no_contact_path_of_core_path {G : Graph n} {f : Fin 8 → Fin n}
    (F : AttachmentFrame f) {K : EarKernel}
    (preserves : ∀ i j, k5CoreEdge K i j = true → G.Adj (f i) (f j))
    (avoid : ¬ G.ContainsC9) {x y : Fin n} {i j : Fin 8} {d : Nat}
    (small : d < 7) (path : G.HasPathIn d x y F.out) (xi : G.Adj x (f i)) (yj : G.Adj y (f j))
    (connect : corePath K (7-d) i j = true) : False := by
  obtain ⟨P,stay⟩ := path
  let a (k : Fin 8) := k == i
  let b (k : Fin 8) := k == j
  have conn : markedConnection (k5CoreEdge K) a b (7-d) = true := by
    apply List.any_eq_true.mpr
    exact ⟨i,List.mem_finRange _, Bool.and_eq_true_iff.mpr ⟨by simp [a],connect⟩⟩
  have cyc := G.has_cycle_of_marked_connection_and_exterior f F.injective preserves P
    (fun u v => F.fresh _ (stay u) v) a b
    (fun z h => (show z = i from eq_of_beq h).symm ▸ xi)
    (fun z h => (show z = j from eq_of_beq h).symm ▸ yj)
    (by omega : 0 < 7-d) conn
  rw [show d + 2 + (7-d) = 9 by omega] at cyc
  exact avoid cyc

theorem sum_add_pointwise {α : Type} (xs : List α) (f g : α → Nat) :
    (xs.map (fun i => f i + g i)).sum = (xs.map f).sum + (xs.map g).sum := by
  induction xs with
  | nil => rfl
  | cons i xs ih =>
    simp only [List.map_cons,List.sum_cons,ih]
    omega

private theorem AttachmentFrame.no_seed {G : Graph n} {f : Fin 8 → Fin n} (F : AttachmentFrame f)
    (upper : n ≤ 33) (avoid : ¬ G.ContainsC9)
    (degree : ∀ v, 8 ≤ G.degreeIn (List.finRange n) v) {K : EarKernel}
    (cert : k5SeedCheck K = true)
    (preserves : ∀ i j, k5CoreEdge K i j = true → G.Adj (f i) (f j)) : False := by
  classical
  obtain ⟨numbers,connections⟩ := Bool.and_eq_true_iff.mp cert
  let cap (i : Fin 8) := (compatibleLabels K i).length
  have capSum : (crowdedLabels.map cap).sum ≤ 10 := of_decide_eq_true numbers
  have paths (i : Fin 8) (hi : i ∈ crowdedLabels) (j : Fin 8) (hj : j ∈ crowdedLabels) (ij : i ≠ j) :
      corePath K 5 i j = true ∧ corePath K 6 i j = true ∧ corePath K 7 i j = true := by
    have test := List.all_eq_true.mp (List.all_eq_true.mp connections i hi) j hj
    have no : (i == j) = false := by simp [ij]
    rw [no,Bool.false_or] at test
    simp only [Bool.and_eq_true] at test
    exact ⟨test.1.1,test.1.2,test.2⟩
  let R := F.out
  let T (i : Fin 8) (z : Fin n) := ∃ x ∈ R, G.Adj x (f i) ∧ (z = x ∨ G.Adj x z)
  let bubble (i : Fin 8) := R.filter (fun z => decide (T i z))
  have inside (i : Fin 8) (z : Fin n) : z ∈ bubble i ↔ z ∈ R ∧ T i z := by simp [bubble]
  have capRow (i : Fin 8) {x : Fin n} (hx : x ∈ R) (xi : G.Adj x (f i)) :
      G.degreeIn (labelList f) x ≤ cap i := by
    let row := (List.finRange 8).filter (fun j => decide (G.Adj x (f j)))
    have eq : G.degreeIn (labelList f) x = row.length := by
      unfold Graph.degreeIn labelList row
      rw [List.countP_map,List.countP_eq_length_filter]
      rfl
    rw [eq]
    have nd : row.Nodup := (List.nodup_finRange 8).filter _
    apply nd.length_le_of_subset
    intro j hj
    apply List.mem_filter.mpr
    refine ⟨List.mem_finRange _,?_⟩
    have xj : G.Adj x (f j) := of_decide_eq_true (List.mem_filter.mp hj).2
    by_cases e : i = j
    · exact Bool.or_eq_true_iff.mpr (Or.inl (by simp [e]))
    · have bad : corePath K 7 i j = false := by
        cases h : corePath K 7 i j
        · rfl
        · exact (F.no_contact_path_of_core_path preserves avoid (d := 0) (by decide)
            ⟨Graph.SimplePath.single G x,fun _ => hx⟩ xi xj h).elim
      exact Bool.or_eq_true_iff.mpr (Or.inr (by simp [bad]))
  have big (i : Fin 8) : 9 ≤ cap i + (bubble i).length := by
    have labelMem : f i ∈ labelList f := List.mem_map.mpr ⟨i,List.mem_finRange _,rfl⟩
    have capped : G.degreeIn (labelList f) (f i) ≤ 7 := by
      simpa [labelList] using G.degreeIn_le_pred_length labelMem
    have h := degree (f i)
    rw [F.degree_split] at h
    obtain ⟨x,hx,ix,_⟩ := G.neighbour_outside_given_list F.nodup [] (x := f i) (by
      change 0 < G.degreeIn F.out (f i)
      omega)
    have xi := G.symmetric ix
    have capX := capRow i hx xi
    have degX := degree x
    rw [F.degree_split] at degX
    let row := R.filter (fun y => decide (G.Adj x y))
    have nd : (x :: row).Nodup := List.nodup_cons.mpr ⟨fun mem =>
      G.loopless x (of_decide_eq_true (List.mem_filter.mp mem).2),F.nodup.filter _⟩
    have lo := nd.length_le_of_subset (show x :: row ⊆ bubble i from by
      intro z hz
      apply (inside i z).mpr
      rcases List.mem_cons.mp hz with e | mem
      · exact ⟨e ▸ hx,x,hx,xi,Or.inl e⟩
      · have both := List.mem_filter.mp mem
        exact ⟨both.1,x,hx,xi,Or.inr (of_decide_eq_true both.2)⟩)
    have len : row.length = G.degreeIn F.out x := by simp [row,R,Graph.degreeIn,List.countP_eq_length_filter]
    rw [List.length_cons,len] at lo
    omega
  have sep (i : Fin 8) (hi : i ∈ crowdedLabels) (j : Fin 8) (hj : j ∈ crowdedLabels) (ij : i ≠ j)
      (z : Fin n) (zi : z ∈ bubble i) : z ∉ bubble j := by
    intro zj
    obtain ⟨hz,x,hx,xi,first⟩ := (inside i z).mp zi
    obtain ⟨_,y,hy,yj,last⟩ := (inside j z).mp zj
    obtain ⟨five,six,seven⟩ := paths i hi j hj ij
    by_cases eq : x = y
    · exact F.no_contact_path_of_core_path preserves avoid (d := 0) (by decide)
        ⟨Graph.SimplePath.single G x,fun _ => hx⟩ xi (eq.symm ▸ yj) seven
    · have closeEdge (edge : G.Adj x y) : False := by
        let P := Graph.SimplePath.one edge
        have path : G.HasPathIn 1 x y R := by
          refine ⟨P,?_⟩
          intro j
          change (if j.val = 0 then x else y) ∈ R
          split
          · exact hx
          · exact hy
        exact F.no_contact_path_of_core_path preserves avoid (by decide) path xi yj six
      rcases first with e | ex <;> rcases last with g | ey
      · exact eq (e.symm.trans g)
      · exact closeEdge (G.symmetric (e ▸ ey))
      · exact closeEdge (g ▸ ex)
      · exact F.no_contact_path_of_core_path preserves avoid (by decide)
          (G.pathIn_two eq ex (G.symmetric ey) hx hz hy) xi yj five
  have total := length_disjoint_bubbles (show crowdedLabels.Nodup by decide) bubble
    (fun _ _ => F.nodup.filter _) (fun _ _ _ h => (List.mem_filter.mp h).1) sep
  have low := sum_at_least (xs := crowdedLabels) (fun i _ => big i)
  rw [sum_add_pointwise] at low
  have few : R.length ≤ 25 := by
    have size := F.size
    change 8 + R.length = n at size
    omega
  have four : crowdedLabels.length = 4 := rfl
  omega


def incidentNeed (n : Nat) := if n = 23 then 49 else if n = 24 then 56 else 57

theorem AttachmentFrame.eight_incident_lower {G : Graph n} {f : Fin 8 → Fin n}
    (F : AttachmentFrame f) (lo : 23 ≤ n)
    (dense : densityBound n < G.edgeCount)
    (minimal : ∀ (m : Nat) (p : Fin m → Fin n), 16 ≤ m → m < n →
      Function.Injective p → (G.induced p).edgeCount ≤ densityBound m) :
    incidentNeed n ≤ G.edgeCountIn (labelList f) + F.cut G := by
  have size := F.size
  by_cases eq : n = 23
  · have nd : (F.out ++ [f 0]).Nodup := List.nodup_append.mpr
      ⟨F.nodup,by simp,fun x hx y hy e => F.fresh x hx 0 (by simpa using e.trans (List.mem_singleton.mp hy))⟩
    have len : (F.out ++ [f 0]).length = 16 := by
      simp only [List.length_append,List.length_cons,List.length_nil]
      omega
    have loss := G.density_loss_lower_bound dense minimal (F.out ++ [f 0]) nd (by omega) (by omega)
    rw [len,F.edgeCount_split,G.edgeCountIn_append] at loss
    simp only [ite_true] at loss
    unfold incidentNeed
    rw [ite_eq_left eq]
    omega
  · have lower := F.density_cut G dense minimal (by omega) (by decide)
    by_cases eq24 : n = 24
    · have ol : F.out.length = 16 := by omega
      simp [incidentNeed,eq24,ol] at lower ⊢
      exact lower
    · have ol : F.out.length ≠ 16 := by omega
      simp [incidentNeed,eq,eq24,ol] at lower ⊢
      exact lower

private def coreDegree (K : EarKernel) (i : Fin 8) : Nat :=
  (List.finRange 8).countP (k5CoreEdge K i)

private theorem bareCoreEdges : (edgePairs 8).countP (fun p => k5CoreEdge bareEar p.1 p.2) = 14 := by decide

private theorem bareOtherNeed : (otherLabels.map (fun i => 8-coreDegree bareEar i)).sum = 30 := by decide

private theorem AttachmentFrame.core_edges_of_code {G : Graph n} {f : Fin 8 → Fin n}
    (_ : AttachmentFrame f) {K : EarKernel}
    (correct : ∀ i j, k5CoreEdge K i j = true ↔ G.Adj (f i) (f j)) :
    G.edgeCountIn (labelList f) = (edgePairs 8).countP (fun p => k5CoreEdge K p.1 p.2) := by
  classical
  unfold labelList
  rw [← G.edgeCountIn_induced f (List.finRange 8),(G.induced f).edgeCountIn_finRange]
  apply List.countP_congr
  intro e _
  change (decide (G.Adj (f e.1) (f e.2)) = true) ↔ k5CoreEdge K e.1 e.2 = true
  rw [decide_eq_true_eq]
  exact (correct e.1 e.2).symm

private theorem AttachmentFrame.core_degree_of_code {G : Graph n} {f : Fin 8 → Fin n}
    (_ : AttachmentFrame f) {K : EarKernel}
    (correct : ∀ i j, k5CoreEdge K i j = true ↔ G.Adj (f i) (f j)) (i : Fin 8) :
    G.degreeIn (labelList f) (f i) = coreDegree K i := by
  classical
  unfold Graph.degreeIn labelList coreDegree
  rw [List.countP_map]
  apply List.countP_congr
  intro j _
  simpa using (correct i j).symm

theorem sum_le_pointwise {α : Type} (xs : List α) (f g : α → Nat)
    (bounded : ∀ i ∈ xs, f i ≤ g i) : (xs.map f).sum ≤ (xs.map g).sum := by
  induction xs with
  | nil => simp
  | cons i xs ih =>
    have before := bounded i (List.mem_cons_self ..)
    have after := ih (fun j hj => bounded j (List.mem_cons_of_mem _ hj))
    simp only [List.map_cons,List.sum_cons]
    omega

private theorem profile_sum_budget {α : Type} (xs : List α) (profile : α → List (Fin 8))
    (cap : ∀ x ∈ xs, (profile x).length ≤ 3) :
    (xs.map (fun x => (profile x).length)).sum + (xs.filter (fun x => (profile x).isEmpty)).length ≤
    xs.length + (xs.filter (fun x => decide (profile x = jointEnds))).length +
      2 * (xs.filter (fun x => decide (2 ≤ (profile x).length ∧ profile x ≠ jointEnds))).length := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    have limit := cap x (List.mem_cons_self ..)
    have step := ih (fun y hy => cap y (List.mem_cons_of_mem _ hy))
    have rule :
        (profile x).length + (if (profile x).isEmpty then 1 else 0) ≤
          1 + (if profile x = jointEnds then 1 else 0) +
            2 * (if 2 ≤ (profile x).length ∧ profile x ≠ jointEnds then 1 else 0) := by
      by_cases ends : profile x = jointEnds
      · rw [ends]
        decide
      · by_cases empty : profile x = []
        · rw [empty]
          decide
        · have live : 0 < (profile x).length := by
            cases h : profile x with
            | nil => exact (empty h).elim
            | cons x xs => simp
          have flag : (profile x).isEmpty = false := by
            cases h : profile x <;> simp_all
          by_cases multi : 2 ≤ (profile x).length
          · have valid : 2 ≤ (profile x).length ∧ profile x ≠ jointEnds := ⟨multi,ends⟩
            rw [ite_eq_left valid,ite_eq_right ends,flag]
            change (profile x).length + 0 ≤ 1 + 0 + 2 * 1
            omega
          · have invalid : ¬ (2 ≤ (profile x).length ∧ profile x ≠ jointEnds) := fun h => multi h.1
            rw [ite_eq_right invalid,ite_eq_right ends,flag]
            change (profile x).length + 0 ≤ 1 + 0 + 2 * 0
            omega
    have length_step (f : α → Bool) :
        ((x :: xs).filter f).length = (xs.filter f).length + (if f x then 1 else 0) := by
      cases h : f x <;> simp [h]
    rw [length_step,length_step,length_step,List.map_cons,List.sum_cons,List.length_cons]
    simp only [decide_eq_true_eq]
    omega

private theorem marked_degree_sum_budget {α : Type} (xs : List α) (q : α → Nat)
    (isJoint : α → Bool) (cap : ∀ x ∈ xs, q x ≤ 2)
    (zero : ∀ x ∈ xs, isJoint x = true → q x = 0) :
    (xs.map q).sum + 2 * (xs.filter isJoint).length ≤ 2 * xs.length := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    have before := cap x (List.mem_cons_self ..)
    have rest := ih (fun y hy => cap y (List.mem_cons_of_mem _ hy))
      (fun y hy => zero y (List.mem_cons_of_mem _ hy))
    cases e : isJoint x
    · simp [e]
      omega
    · have h := zero x (List.mem_cons_self ..) e
      simp [e,h]
      omega

private theorem AttachmentFrame.no_bare_ear {G : Graph n} {f : Fin 8 → Fin n}
    (F : AttachmentFrame f) (lo : 23 ≤ n) (hi : n ≤ 33) (avoid : ¬ G.ContainsC9)
    (degree : ∀ v, 8 ≤ G.degreeIn (List.finRange n) v)
    (need : incidentNeed n ≤ G.edgeCountIn (labelList f) + F.cut G)
    (correct : ∀ i j, k5CoreEdge bareEar i j = true ↔ G.Adj (f i) (f j)) : False := by
  classical
  let R := F.out
  let P (x : Fin n) := (List.finRange 8).filter (fun i => decide (G.Adj x (f i)))
  let Z := R.filter (fun x => (P x).isEmpty)
  let D := R.filter (fun x => decide (2 ≤ (P x).length ∧ P x ≠ jointEnds))
  let M := R.filter (fun x => decide (2 ≤ (P x).length))
  let J := R.filter (fun x => decide (P x = jointEnds))
  have inP (x : Fin n) (i : Fin 8) : i ∈ P x ↔ G.Adj x (f i) := by simp [P]
  have cnt (x : Fin n) : G.degreeIn (labelList f) x = (P x).length := by
    unfold P labelList Graph.degreeIn
    rw [List.countP_map,List.countP_eq_length_filter]
    rfl
  have pres (i j : Fin 8) (h : k5CoreEdge bareEar i j = true) : G.Adj (f i) (f j) := (correct i j).mp h
  have pAllowed (x : Fin n) (hx : x ∈ R) : P x ∈ bareProfiles := by
    apply filter_mem_compatibleSubsets
    intro i _ j _ iEdge jEdge
    cases e : corePath bareEar 7 i j
    · rfl
    · exact (F.no_contact_path_of_core_path pres avoid (d := 0) (by decide)
        ⟨Graph.SimplePath.single G x,fun _ => hx⟩ (of_decide_eq_true iEdge)
        (of_decide_eq_true jEdge) e).elim
  have profileInfo (x : Fin n) (hx : x ∈ R) := List.all_eq_true.mp bareProfileChecks_hold (P x) (pAllowed x hx)
  have cap (x : Fin n) (hx : x ∈ R) : (P x).length ≤ 3 := by
    obtain ⟨h,_⟩ := Bool.and_eq_true_iff.mp (profileInfo x hx)
    exact of_decide_eq_true (Bool.and_eq_true_iff.mp h).1
  have capOther (x : Fin n) (hx : x ∈ R) :
      ((P x).filter fun i => !jointEnds.contains i).length ≤ 2 := by
    obtain ⟨h,_⟩ := Bool.and_eq_true_iff.mp (profileInfo x hx)
    exact of_decide_eq_true (Bool.and_eq_true_iff.mp h).2
  have dMem (x : Fin n) : x ∈ D ↔ x ∈ R ∧ 2 ≤ (P x).length ∧ P x ≠ jointEnds := by simp [D]
  have mMem (x : Fin n) : x ∈ M ↔ x ∈ R ∧ 2 ≤ (P x).length := by simp [M]
  have zMem (x : Fin n) : x ∈ Z ↔ x ∈ R ∧ P x = [] := by simp [Z,List.isEmpty_iff]
  have dOut : D ⊆ R := fun x h => ((dMem x).mp h).1
  have zOut : Z ⊆ R := fun x h => ((zMem x).mp h).1
  have dNotZ (x : Fin n) (hx : x ∈ D) : x ∉ Z := by
    intro hz
    have h := ((dMem x).mp hx).2.1
    simp [((zMem x).mp hz).2] at h
  have noLink {x y : Fin n} {d : Nat} (hlen : d < 7) (path : G.HasPathIn d x y R)
      (blocked : bareCanClose (P x) (P y) d = true) : False := by
    obtain ⟨W,stay⟩ := path
    have cyc := G.has_cycle_of_marked_connection_and_exterior f F.injective pres W
      (fun i j => F.fresh _ (stay i) j) (P x).contains (P y).contains
      (fun i h => (inP x i).mp (by simpa using h))
      (fun i h => (inP y i).mp (by simpa using h))
      (by omega : 0 < 7-d) blocked
    rw [show d + 2 + (7-d) = 9 by omega] at cyc
    exact avoid cyc
  have twoBlocked (x : Fin n) (hx : x ∈ D) (y : Fin n) (hy : y ∈ R) (hyZ : y ∉ Z) :
      ¬ G.HasPathIn 2 x y R := by
    intro path
    have info := (Bool.and_eq_true_iff.mp (profileInfo x (dOut hx))).2
    have d := (dMem x).mp hx
    rw [ite_eq_left d.2.1,ite_eq_right d.2.2] at info
    have test := List.all_eq_true.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp info).2).2
      (P y) (pAllowed y hy)
    have e : (P y).isEmpty = false := by
      cases eq : (P y).isEmpty
      · rfl
      · exact (hyZ (List.mem_filter.mpr ⟨hy,eq⟩)).elim
    rw [e,Bool.false_or] at test
    exact noLink (by decide) path test
  have fourBlocked (x : Fin n) (hx : x ∈ D) (y : Fin n) (hy : y ∈ D) :
      ¬ G.HasPathIn 4 x y R := by
    intro path
    have info := (Bool.and_eq_true_iff.mp (profileInfo x (dOut hx))).2
    have d := (dMem x).mp hx
    rw [ite_eq_left d.2.1] at info
    have test := List.all_eq_true.mp (Bool.and_eq_true_iff.mp info).1 (P y) (pAllowed y (dOut hy))
    have ge := ((dMem y).mp hy).2.1
    rw [decide_eq_false (by omega : ¬ (P y).length < 2),Bool.false_or] at test
    exact noLink (by decide) path test
  have adjNoJoint (x : Fin n) (hx : x ∈ D) (y : Fin n) (hy : y ∈ R)
      (edge : G.Adj x y) : P y ≠ jointEnds := by
    intro eq
    have d := (dMem x).mp hx
    have info := (Bool.and_eq_true_iff.mp (profileInfo x d.1)).2
    rw [ite_eq_left d.2.1,ite_eq_right d.2.2] at info
    have test := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp info).2).1
    rw [← eq] at test
    let L := Graph.SimplePath.one edge
    apply noLink (d := 1) (by decide) ⟨L,?_⟩ test
    intro i
    change (if i.val = 0 then x else y) ∈ R
    split
    · exact d.1
    · exact hy
  have oneMulti (x : Fin n) (hx : x ∈ D) : G.degreeIn M x ≤ 1 := by
    apply degree_le_one_of_unique (F.nodup.filter _)
    intro y hy z hz xy xz
    by_cases e : y = z
    · exact e
    · obtain ⟨yr,ym⟩ := (mMem y).mp hy
      obtain ⟨zr,zm⟩ := (mMem z).mp hz
      have yd := (dMem y).mpr ⟨yr,ym,adjNoJoint x hx y yr xy⟩
      have zd := (dMem z).mpr ⟨zr,zm,adjNoJoint x hx z zr xz⟩
      exact (twoBlocked y yd z zr (dNotZ z zd)
        (G.pathIn_two e (G.symmetric xy) xz yr (dOut hx) zr)).elim
  have pick (x : Fin n) (hx : x ∈ D) :
      ∃ y ∈ R, y ∉ D ∧ G.Adj x y ∧ 7 ≤ G.degreeIn R y := by
    have px := cap x (dOut hx)
    have dx := degree x
    rw [F.degree_split,cnt] at dx
    have h := oneMulti x hx
    obtain ⟨y,hy,edge,exclude⟩ := G.neighbour_outside_given_list F.nodup
      (M.filter (fun y => decide (G.Adj x y))) (x := x) (by
        rw [← List.countP_eq_length_filter]
        change G.degreeIn M x < G.degreeIn F.out x
        omega)
    have noM : y ∉ M := fun hm => exclude (List.mem_filter.mpr ⟨hm,decide_eq_true edge⟩)
    have capY : (P y).length ≤ 1 := by
      by_cases more : 2 ≤ (P y).length
      · exact (noM ((mMem y).mpr ⟨hy,more⟩)).elim
      · omega
    have dy := degree y
    rw [F.degree_split,cnt] at dy
    refine ⟨y,hy,fun hd => noM ((mMem y).mpr ⟨hy,((dMem y).mp hd).2.1⟩),edge,?_⟩
    change 7 ≤ G.degreeIn F.out y
    omega
  have voids := G.six_empty_neighbours_per_multiple F.nodup (F.nodup.filter _)
    dOut zOut dNotZ pick twoBlocked fourBlocked
  change 6 * D.length ≤ Z.length at voids
  have cutBound := profile_sum_budget R P cap
  have cutEq : F.cut G = (R.map (fun x => (P x).length)).sum := by
    unfold AttachmentFrame.cut
    congr 1
    apply List.map_congr_left
    exact fun x _ => cnt x
  rw [← cutEq] at cutBound
  change F.cut G + Z.length ≤ R.length + J.length + 2 * D.length at cutBound
  have lastCut : F.cut G ≤ R.length + J.length := by omega
  let others := otherLabels.map f
  have markEq : ((List.finRange 8).filter fun i => !jointEnds.contains i) = otherLabels := by decide
  have otherCount (x : Fin n) : G.degreeIn others x =
      ((P x).filter (fun i => !jointEnds.contains i)).length := by
    unfold others P Graph.degreeIn
    rw [← markEq,List.countP_map,List.countP_eq_length_filter]
    simp only [List.filter_filter,Function.comp_apply]
    have eq : (fun i => decide (G.Adj x (f i)) && !jointEnds.contains i) =
        (fun i => !jointEnds.contains i && decide (G.Adj x (f i))) := by
      funext i
      apply Bool.and_comm
    rw [eq]
  have otherZero (x : Fin n) (hx : x ∈ R)
      (h : decide (P x = jointEnds) = true) : G.degreeIn others x = 0 := by
    rw [otherCount,of_decide_eq_true h]
    rfl
  have otherCap := marked_degree_sum_budget R (G.degreeIn others) (fun x => decide (P x = jointEnds))
    (fun x hx => by rw [otherCount]; exact capOther x hx) otherZero
  have lower := sum_le_pointwise otherLabels (fun i => 8-coreDegree bareEar i) (fun i => G.degreeIn R (f i))
    (fun i _ => by
      have h := degree (f i)
      rw [F.degree_split,F.core_degree_of_code correct] at h
      change 8-coreDegree bareEar i ≤ G.degreeIn F.out (f i)
      omega)
  have sumEq : (otherLabels.map (fun i => G.degreeIn R (f i))).sum = (others.map (G.degreeIn R)).sum := by
    simp only [others,List.map_map,Function.comp_def]
  rw [bareOtherNeed,sumEq,cut_sum_comm G others R] at lower
  change (R.map (G.degreeIn others)).sum + 2 * J.length ≤ 2 * R.length at otherCap
  have edges : G.edgeCountIn (labelList f) = 14 := (F.core_edges_of_code correct).trans bareCoreEdges
  rw [edges] at need
  have size := F.size
  change 8 + R.length = n at size
  by_cases n23 : n = 23
  · simp only [incidentNeed,n23,ite_true] at need
    omega
  · by_cases n24 : n = 24
    · simp only [incidentNeed,n24,show (24 : Nat) ≠ 23 by decide,ite_true,ite_false] at need
      omega
    · simp only [incidentNeed,n23,n24,ite_false] at need
      omega


/-- The (K_5) branch of the hereditary minimal-density reduction,
including the two endpoint orders 23 and 24. -/
theorem Graph.no_five_clique_of_minimal_density {G : Graph n}
    (lo : 23 ≤ n) (hi : n ≤ 33) (restricted : DensityRestrictions G)
    (dense : densityBound n < G.edgeCount)
    (degree : ∀ v, 8 ≤ G.degreeIn (List.finRange n) v)
    (minimal : ∀ (m : Nat) (p : Fin m → Fin n), 16 ≤ m → m < n →
      Function.Injective p → (G.induced p).edgeCount ≤ densityBound m) :
    ¬ G.ContainsClique 5 := by
  rintro ⟨c,injective,clique⟩
  obtain ⟨F⟩ := exists_attachmentFrame c injective
  have size := F.size
  have loss := F.density_cut G dense minimal (by omega) (by decide)
  rw [ite_eq_right (by omega : F.out.length ≠ 16)] at loss
  have own (x : Fin n) (hx : x ∈ labelList c) : G.degreeIn (labelList c) x ≤ 4 := by
    simpa [labelList] using G.degreeIn_le_pred_length hx
  have rows := sum_bounded own
  rw [G.degree_sum] at rows
  have bound : (labelList c).length = 5 := by simp [labelList]
  rw [bound] at rows
  have cut : 26 ≤ F.cut G := by omega
  obtain ⟨x,y,a,b,diff,xa,yb,outer⟩ :=
    F.exists_four_ear hi restricted.noCycle restricted.noClique clique degree cut
  obtain ⟨E⟩ := F.encode_four_ear clique restricted.noClique diff xa yb outer
  obtain ⟨N⟩ := exists_attachmentFrame E.label E.injective
  have covered := List.all_eq_true.mp k5KernelCoverage E.code E.present
  rcases Bool.or_eq_true_iff.mp covered with bare | enriched
  · have eq : E.code = bareEar := eq_of_beq bare
    have correct (i j : Fin 8) : k5CoreEdge bareEar i j = true ↔ G.Adj (E.label i) (E.label j) := by
      rw [← eq]
      exact E.correct i j
    exact N.no_bare_ear lo hi restricted.noCycle degree (N.eight_incident_lower lo dense minimal) correct
  · obtain ⟨seed,member,sub⟩ := List.any_eq_true.mp enriched
    have cert := List.all_eq_true.mp k5SeedChecks seed member
    exact N.no_seed hi restricted.noCycle degree cert
      (fun i j e => (E.correct i j).mp (k5Includes_edges sub i j e))

/-- The minimal graph has clique number three or four in the remaining
branches of obligation five. -/
theorem isRamseyNumber33_of_large_clique_three_or_four_cases
    (exclude : ∀ (n : Nat) (G : Graph n),
      23 ≤ n → n ≤ 33 → DensityRestrictions G → densityBound n < G.edgeCount →
      ¬ G.Bipartite → G.IsThreeConnected → G.HasLongCycle →
      (∀ v, 8 ≤ G.degreeIn (List.finRange n) v) → G.ContainsClique 3 → ¬ G.ContainsClique 5 →
      (∀ (m : Nat) (p : Fin m → Fin n), 16 ≤ m → m < n → Function.Injective p →
        (G.induced p).edgeCount ≤ densityBound m) → False) : IsRamseyNumber 33 := by
  apply isRamseyNumber33_of_large_triangle_cases
  intro n G lo hi restricted dense nonbipartite connected cycle degree triangle minimal
  exact exclude n G lo hi restricted dense nonbipartite connected cycle degree triangle
    (G.no_five_clique_of_minimal_density lo hi restricted dense degree minimal) minimal

#print axioms Graph.no_five_clique_of_minimal_density
#print axioms isRamseyNumber33_of_large_clique_three_or_four_cases

end RamseyC9
