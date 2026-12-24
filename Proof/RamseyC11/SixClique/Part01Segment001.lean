module
import all RamseyC11.SevenClique.Part01
import all RamseyC9.K4Exclusion

section
namespace RamseyC11

open RamseyC9

/-- Close a clique ear using a path in the clique of complementary length. -/
theorem no_long_clique_ear {G : Graph n} {f : Fin m → Fin n}
    (F : AttachmentFrame f) (clique : ∀ i j, i ≠ j → G.Adj (f i) (f j))
    (avoid : ¬ ContainsC11 G) {d : Nat} (long : 10 ≤ d+m) (short : d ≤ 8) :
    ¬ F.HasEarPath G d := by
  rintro ⟨x,y,i,j,ne,xi,yj,P,outer⟩
  obtain ⟨Q, loc⟩ := G.clique_paths f F.injective clique j i ne.symm
    (length := 9-d) (by omega) (by omega)
  have label_mem (a : Fin m) : f a ∈ labelList f :=
    List.mem_map.mpr ⟨a, List.mem_finRange a, rfl⟩
  apply avoid (containsC11_of_exterior_and_interior_paths
    ((List.nodup_finRange m).map _ (fun _ _ diff eq => diff (F.injective eq)))
    (label_mem i) (label_mem j) (fun e => ne (F.injective e)) P ?_ (G.symmetric xi) yj
    ⟨Q, ?_⟩ (by omega) (by omega))
  · intro a mem
    obtain ⟨k, _, eq⟩ := List.mem_map.mp mem
    exact F.fresh _ (outer a) k eq.symm
  · intro a
    obtain ⟨k, eq⟩ := loc a
    exact eq ▸ label_mem k

theorem no_long_sixClique_ear {G : Graph n} {f : Fin 6 → Fin n}
    (F : AttachmentFrame f) (clique : ∀ i j, i ≠ j → G.Adj (f i) (f j))
    (avoid : ¬ ContainsC11 G) {d : Nat} (long : 4 ≤ d) (short : d ≤ 8) :
    ¬ F.HasEarPath G d :=
  no_long_clique_ear F clique avoid (by omega) short

private theorem sixClique_cut_floor : ∀ n : Fin 42,
    (n.val=29 ∨ n.val=30 ∨ (32≤n.val ∧ n.val≤41)) → n.val-6+14≤incidentFloor n.val 6 := by decide

theorem clique_contact_cap {G : Graph n} {f : Fin m → Fin n}
    (A : AttachmentFrame f) (clique : ∀ u v, u ≠ v → G.Adj (f u) (f v))
    (noSeven : ¬ G.ContainsClique (m+1)) {x : Fin n} (hx : x ∈ A.out) :
    G.degreeIn (labelList f) x ≤ m-1 := by
  classical
  obtain ⟨j,missing⟩ : ∃ j, ¬ G.Adj x (f j) := by
    apply Classical.byContradiction
    intro no
    apply noSeven
    exact G.contains_clique_of_complete_attachment f A.injective clique x
      (fun j => (A.fresh x hx j).symm)
      (fun j => Classical.byContradiction fun ne => no ⟨j,ne⟩)
  have nd : (labelList f).Nodup := (List.nodup_finRange m).map _ (fun _ _ h e => h (A.injective e))
  have mem : f j ∈ labelList f := List.mem_map.mpr ⟨j,List.mem_finRange _,rfl⟩
  have cap := degree_count_of_bounded_cover (G := G) (x := x) nd
    (S := (labelList f).erase (f j)) (fun y hy e => by
      have ne : y ≠ f j := fun eq => missing ((show y = f j from eq) ▸ e)
      exact (List.mem_erase_of_ne ne).mpr hy)
  have len := List.length_erase_of_mem mem
  have full : (labelList f).length = m := by simp [labelList]
  rw [full] at len
  omega

private theorem sixClique_contact_budget {α : Type} (xs : List α) (q : α → Nat)
    (cap : ∀ x ∈ xs, q x ≤ 5) :
    (xs.map q).sum + (xs.filter fun x => decide (q x = 0)).length ≤
      xs.length + 4 * (xs.filter fun x => decide (2 ≤ q x)).length := by
  induction xs with
  | nil => simp
  | cons x tail ih =>
    have h := cap x (List.mem_cons_self ..)
    have hh := ih (fun a ha => cap a (List.mem_cons_of_mem _ ha))
    by_cases e : q x = 0 <;> by_cases d : 2 ≤ q x <;>
      simp only [List.map_cons,List.sum_cons,List.filter_cons,List.length_cons,e,d,
        decide_true,decide_false,Bool.false_eq_true,ite_true,ite_false] <;> simp <;> omega

/-- The hereditary cut forces a four- or five-edge ear on a six-clique. -/
theorem sixClique_has_short_ear {G : Graph n} {f : Fin 6 → Fin n}
    (A : AttachmentFrame f) (h : MinimalDensityCounterexample G)
    (clique : ∀ i j, i ≠ j → G.Adj (f i) (f j)) :
    A.HasEarPath G 2 ∨ A.HasEarPath G 3 := by
  classical
  apply Classical.byContradiction
  intro neither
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
  have digits (x : Fin n) (hx : x∈R) (pos : x∉Z) : 0<q x := by
    by_cases z : q x=0
    · exact (pos ((zMem x).mpr ⟨hx,z⟩)).elim
    · omega
  have noFour : ¬ A.HasEarPath G 2 := fun e => neither (.inl e)
  have noFive : ¬ A.HasEarPath G 3 := fun e => neither (.inr e)
  have noSix : ¬ A.HasEarPath G 4 := no_long_sixClique_ear A clique h.restrictions.noCycle (by decide) (by decide)
  have fromDouble (x : Fin n) (hx : x ∈ D) (z : Fin n) (hz : z ∈ R) (nonzero : z ∉ Z)
      (d : Nat) (hlen : d = 2 ∨ d = 4) : ¬ G.HasPathIn d x z R := by
    intro P
    obtain ⟨j,zj⟩ := A.contact_of_positive (digits z hz nonzero)
    obtain ⟨i,ij,xi⟩ := A.different_contact_of_double ((dMem x).mp hx).2 j
    rcases hlen with rfl | rfl
    · exact noFour ⟨x,z,i,j,ij,xi,zj,P⟩
    · exact noSix ⟨x,z,i,j,ij,xi,zj,P⟩
  have deg (x : Fin n) : 9≤G.degreeIn R x+q x := by
    have d := minimum_degree_nine h x
    rwa [A.degree_split] at d
  have noSeven := h.no_seven_clique
  have minR (x : Fin n) (hx : x ∈ R) : 4 ≤ G.degreeIn R x := by
    have n := deg x
    have cap := clique_contact_cap A clique noSeven hx
    change q x ≤ 5 at cap
    omega
  have smallD (x : Fin n) (hx : x ∈ R) : G.degreeIn D x ≤ 1 := by
    apply degree_le_one_of_unique ndD
    intro y hy z hz xy xz
    by_cases eq : y = z
    · exact eq
    · exact (fromDouble y hy z (dSub hz) (dNonzero z hz) 2 (by decide)
        (G.pathIn_two eq (G.symmetric xy) xz (dSub hy) hx (dSub hz))).elim
  have choose (x : Fin n) (hx : x ∈ D) : ∃ y ∈ R, y ∉ D ∧ G.Adj x y ∧ 7 ≤ G.degreeIn R y := by
    have nD := smallD x (dSub hx)
    have nR := minR x (dSub hx)
    obtain ⟨y,hy,e,outside⟩ := G.neighbour_outside_given_list A.nodup
      (D.filter (fun y => decide (G.Adj x y))) (by
        rw [← List.countP_eq_length_filter]
        change G.degreeIn D x < G.degreeIn R x
        omega)
    have noD : y ∉ D := fun h => outside (List.mem_filter.mpr ⟨h,decide_eq_true e⟩)
    have one : q y ≤ 1 := by
      by_cases h : 2 ≤ q y
      · exact (noD ((dMem y).mpr ⟨hy,h⟩)).elim
      · omega
    have dy := deg y
    exact ⟨y,hy,noD,e,by omega⟩
  have manyZ := G.six_empty_neighbours_per_multiple A.nodup ndD dSub zSub dNonzero
    choose (fun x hx y hy z => fromDouble x hx y hy z 2 (by decide))
    (fun x hx y hy => fromDouble x hx y (dSub hy) (dNonzero y hy) 4 (by decide))
  have budget := sixClique_contact_budget R q (fun x hx => clique_contact_cap A clique noSeven hx)
  change A.cut G + Z.length ≤ R.length + 4 * D.length at budget
  have ord := h.remaining_order
  have top := h.orderUpper
  have size := A.size
  have rEq : R.length=n-6 := by change 6+R.length=n at size; omega
  have floor := sixClique_cut_floor ⟨n,by omega⟩ ord
  change n-6+14≤incidentFloor n 6 at floor
  have inside (x) (hx : x ∈ labelList f) : G.degreeIn (labelList f) x ≤5 := by
    simpa [labelList] using G.degreeIn_le_pred_length hx
  have cap := sum_bounded inside
  rw [G.degree_sum] at cap
  have count : (labelList f).length=6 := by simp [labelList]
  rw [count] at cap
  have cut := incident_floor_of_minimal h A (by decide) (by omega)
  have dEmpty : D=[] := List.length_eq_zero_iff.mp (by omega)
  have zSmall : Z.length≤1 := by
    have e : D.length=0 := by simp [dEmpty]
    omega
  have onlyOne (x) (hx : x ∈ R) : q x≤1 := by
    by_cases many : 2≤q x
    · have inD := (dMem x).mpr ⟨hx,many⟩
      simp [dEmpty] at inD
    · omega
  have minExt (x) (hx : x ∈ R) : 8≤G.degreeIn R x := by
    have a := deg x
    have b := onlyOne x hx
    omega
  have unique (x) (hx : x ∈ R) {i j : Fin 6}
      (xi : G.Adj x (f i)) (xj : G.Adj x (f j)) : i=j := by
    apply Classical.byContradiction
    intro ne
    have nd : ([f i,f j] : List (Fin n)).Nodup := by simp [show f i ≠ f j from fun e => ne (A.injective e)]
    have m (k : Fin 6) : f k ∈ labelList f := List.mem_map.mpr ⟨k,List.mem_finRange _,rfl⟩
    have sub : [f i,f j] ⊆ labelList f := by
      intro w hw
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hw
      rcases hw with rfl | rfl
      · exact m i
      · exact m j
    have compare := G.degreeIn_le_of_subset nd sub x
    have big : 2≤q x := by simpa [Graph.degreeIn,xi,xj,q] using compare
    have small := onlyOne x hx
    omega
  have differentOff {x y} (hx : x∈R) (hy : y∈R) {i j : Fin 6} (ij : i≠j)
      (xi : G.Adj x (f i)) (yj : G.Adj y (f j)) : ¬ G.Adj x y := by
    intro xy
    obtain ⟨z,zr,yz,znew⟩ := G.neighbour_outside_given_list A.nodup [x] (x:=y) (by
      have d := minExt y hy
      change 1<G.degreeIn R y
      omega)
    have zx : z≠x := fun e => znew (by simp [e])
    obtain ⟨t,tr,zt,tnew⟩ := G.neighbour_outside_given_list A.nodup (Z++[x,y]) (x:=z) (by
      have d := minExt z zr
      change (Z++[x,y]).length<G.degreeIn R z
      simp
      omega)
    have tx : t≠x := fun e => tnew (by simp [e])
    have ty : t≠y := fun e => tnew (by simp [e])
    have tNo : t∉Z := fun e => tnew (List.mem_append_left _ e)
    obtain ⟨l,tl⟩ := A.contact_of_positive (digits t tr tNo)
    have lj : l=j := by
      apply Classical.byContradiction
      intro ne
      exact noFour ⟨y,t,j,l,(fun e => ne e.symm),yj,tl,G.pathIn_two ty.symm yz zt hy zr tr⟩
    subst l
    exact noFive ⟨x,t,i,j,ij,xi,tl,G.pathIn_three zx.symm tx.symm ty.symm xy yz zt hx hy zr tr⟩
  have representatives (i : Fin 6) : ∃ x ∈ R, G.Adj x (f i) := by
    have d := deg (f i)
    have own := inside (f i) (List.mem_map.mpr ⟨i,List.mem_finRange i,rfl⟩)
    change q (f i) ≤ 5 at own
    obtain ⟨x,hx,e,_⟩ := G.neighbour_outside_given_list A.nodup [] (x:=f i) (by
      change 0 < G.degreeIn R (f i)
      omega)
    exact ⟨x,hx,G.symmetric e⟩
  let x (i : Fin 6) := Classical.choose (representatives i)
  have hit (i : Fin 6) : x i ∈ R ∧ G.Adj (x i) (f i) := Classical.choose_spec (representatives i)
  let bubble (i : Fin 6) := x i :: R.filter (fun z => decide (G.Adj (x i) z))
  have coords (i : Fin 6) (z : Fin n) : z∈bubble i ↔ z=x i ∨ z∈R ∧ G.Adj (x i) z := by simp [bubble]
  have bSub (i : Fin 6) : bubble i ⊆ R := fun z hz =>
    ((coords i z).mp hz).elim (· ▸ (hit i).1) And.left
  have bNd (i : Fin 6) : (bubble i).Nodup := by
    apply List.nodup_cons.mpr
    exact ⟨fun e => G.loopless _ (of_decide_eq_true (List.mem_filter.mp e).2),A.nodup.filter _⟩
  have bBig (i : Fin 6) : 9≤(bubble i).length := by
    have h := minExt (x i) (hit i).1
    rw [Graph.degreeIn,List.countP_eq_length_filter] at h
    simp only [bubble,List.length_cons]
    omega
  have bDisj (i j : Fin 6) (ij : i≠j) (z : Fin n) (zi : z∈bubble i) : z∉bubble j := by
    intro zj
    have ne : x i≠x j := fun e => ij (unique _ (hit i).1 (hit i).2 (e.symm ▸ (hit j).2))
    have off := differentOff (hit i).1 (hit j).1 ij (hit i).2 (hit j).2
    rcases (coords i z).mp zi with eq | ⟨_,e⟩ <;>
      rcases (coords j z).mp zj with eq' | ⟨zr,g⟩
    · exact ne (eq.symm.trans eq')
    · exact off (G.symmetric (eq ▸ g))
    · exact off (eq' ▸ e)
    · exact noFour ⟨x i,x j,i,j,ij,(hit i).2,(hit j).2,
        G.pathIn_two ne e (G.symmetric g) (hit i).1 zr (hit j).1⟩
  have total := length_disjoint_bubbles (List.nodup_finRange 6) bubble
    (fun i _ => bNd i) (fun i _ => bSub i) (fun i _ j _ => bDisj i j)
  have lower := sum_at_least (xs:=List.finRange 6) (fun i _ => bBig i)
  simp only [List.length_finRange] at lower
  omega

end RamseyC11
end

section
namespace RamseyC11.K6EarCores

open RamseyC9

/-- Six clique rows, followed by the six possible edges among four
internal labels. The fourth label is the added neighbour in the short case. -/
structure Core where
  rows : List Nat
  inner : Nat
  deriving Inhabited

def row (K : Core) (a : Fin 6) : Nat := K.rows[a.val]?.getD 0

def innerIndex (a b : Fin 4) : Nat :=
  let i := min a.val b.val
  let j := max a.val b.val
  if i = 0 then j-1 else if i=1 then j+1 else 5

def innerEdge (inner : Nat) (a b : Fin 4) : Bool :=
  decide (a≠b) && inner.testBit (innerIndex a b)

def edge (K : Core) (i j : Fin 10) : Bool :=
  Fin.addCases (m:=6) (n:=4) (motive:=fun _=>Bool)
    (fun a => Fin.addCases (m:=6) (n:=4) (motive:=fun _=>Bool)
      (fun b => decide (a≠b)) (fun b => (row K a).testBit b.val) j)
    (fun a => Fin.addCases (m:=6) (n:=4) (motive:=fun _=>Bool)
      (fun b => (row K b).testBit a.val) (innerEdge K.inner a) j) i

def column (rows : List Nat) (i : Nat) : Nat := rows.countP (fun m => m.testBit i)

def ends (rows : List Nat) (last : Nat) : Bool :=
  decide (0<column rows 0 ∧ 0<column rows last ∧
    2≤rows.countP (fun m => m.testBit 0 || m.testBit last))

def common (rows : List Nat) (is : List (Fin 4)) : Nat :=
  rows.countP (fun m => is.all (fun i => m.testBit i.val))

def cliqueFree (K : Core) : Bool :=
  (compatibleSubsets (innerEdge K.inner) (List.finRange 4)).all
    (fun labels => decide (common K.rows labels + labels.length ≤ 6))

def weight (K : Core) : Nat :=
  (edgePairs 10).countP (fun e => edge K e.1 e.2)

def shortShape (K : Core) : Bool :=
  (K.inner == 25 || (K.inner == 27 && column K.rows 3 == 0))

def middleOnly (K : Core) : Bool := column K.rows 3 == 0 && (K.inner == 25 || K.inner == 27)

def starCase (K : Core) : Bool :=
  (K.inner == 25) && decide (0 < column K.rows 3 ∧ weight K ≤ 32)

def longShape (inner : Nat) : Bool := (inner &&& 41) == 41

def admissible (short : Bool) (K : Core) : Bool :=
  (if short then shortShape K else longShape K.inner) &&
  ends K.rows (if short then 2 else 3) && cliqueFree K

def mask4 (flag : Fin 4 → Bool) : Nat :=
  (if flag 0 then 1 else 0) + (if flag 1 then 2 else 0) +
  (if flag 2 then 4 else 0) + (if flag 3 then 8 else 0)

theorem mask4_lt (flag : Fin 4 → Bool) : mask4 flag < 16 := by
  unfold mask4
  split <;> split <;> split <;> split <;> decide

theorem mask4_bit (flag : Fin 4 → Bool) (i : Fin 4) :
    (mask4 flag).testBit i.val = flag i := by
  have test : ∀ i : Fin 4, i=0 ∨ i=1 ∨ i=2 ∨ i=3 := by decide
  rcases test i with rfl|rfl|rfl|rfl <;>
    cases h0 : flag 0 <;> cases h1 : flag 1 <;> cases h2 : flag 2 <;> cases h3 : flag 3 <;>
    simp [mask4,h0,h1,h2,h3] <;> decide

def innerMask (flag : Fin 4 → Fin 4 → Bool) : Nat :=
  (if flag 0 1 then 1 else 0) + (if flag 0 2 then 2 else 0) +
  (if flag 0 3 then 4 else 0) + (if flag 1 2 then 8 else 0) +
  (if flag 1 3 then 16 else 0) + (if flag 2 3 then 32 else 0)

theorem innerMask_lt (flag : Fin 4 → Fin 4 → Bool) : innerMask flag < 64 := by
  unfold innerMask
  split <;> split <;> split <;> split <;> split <;> split <;> decide

private def bitVector (a b c d e f : Bool) (i : Fin 6) : Bool :=
  match i.val with
  | 0 => a
  | 1 => b
  | 2 => c
  | 3 => d
  | 4 => e
  | _ => f

private theorem index_lt : ∀ i j : Fin 4, innerIndex i j < 6 := by decide

theorem innerMask_edge (flag : Fin 4 → Fin 4 → Bool)
    (symm : ∀ a b, flag a b=flag b a) (diag : ∀ a, flag a a=false) (i j : Fin 4) :
    innerEdge (innerMask flag) i j = flag i j := by
  let table (f : Fin 6 → Bool) (i j : Fin 4) : Bool :=
    decide (i≠j) && f ⟨innerIndex i j,index_lt i j⟩
  have equal : table (bitVector (flag 0 1) (flag 0 2) (flag 0 3) (flag 1 2) (flag 1 3) (flag 2 3)) i j=flag i j := by
    have test : ∀ i : Fin 4, i=0∨i=1∨i=2∨i=3 := by decide
    rcases test i with rfl|rfl|rfl|rfl <;> rcases test j with rfl|rfl|rfl|rfl
    · exact (diag _).symm
    · rfl
    · rfl
    · rfl
    · exact symm _ _
    · exact (diag _).symm
    · rfl
    · rfl
    · exact symm _ _
    · exact symm _ _
    · exact (diag _).symm
    · rfl
    · exact symm _ _
    · exact symm _ _
    · exact symm _ _
    · exact (diag _).symm
  rw [←equal]
  have bits : ∀ (a b c d e f : Bool) (i : Fin 6),
    ((if a then 1 else 0)+(if b then 2 else 0)+(if c then 4 else 0)+
      (if d then 8 else 0)+(if e then 16 else 0)+(if f then 32 else 0)).testBit i.val =
      bitVector a b c d e f i := by decide +kernel
  unfold table innerEdge innerMask
  rw [bits (flag 0 1) (flag 0 2) (flag 0 3) (flag 1 2) (flag 1 3) (flag 2 3)
    ⟨innerIndex i j,index_lt i j⟩]

end RamseyC11.K6EarCores
end

section
namespace RamseyC11.K6EarCores
open RamseyC9

def includes (sub host : Core) : Bool :=
  (sub.inner &&& host.inner) == sub.inner &&
    (List.finRange 6).all (fun i => ((row sub i) &&& (row host i)) == row sub i)

private theorem bit_of_subset {a b : Nat} (inc : a &&& b = a)
    (i : Nat) (ok : a.testBit i=true) : b.testBit i=true := by
  have bit := congrArg (fun m : Nat => m.testBit i) inc
  simpa [Nat.testBit_and,ok] using bit

theorem includes_edge {sub host : Core} (yes : includes sub host = true)
    (i j : Fin 10) (ok : edge sub i j = true) : edge host i j = true := by
  obtain ⟨inside,rows⟩ := Bool.and_eq_true_iff.mp yes
  have links (i : Fin 6) (j : Fin 4) :=
    bit_of_subset (eq_of_beq (List.all_eq_true.mp rows i (List.mem_finRange i))) j.val
  change Fin (6+4) at i j
  induction i using Fin.addCases <;> induction j using Fin.addCases <;>
    simp only [edge,Fin.addCases_left,Fin.addCases_right] at ok ⊢
  · exact ok
  · exact links _ _ ok
  · exact links _ _ ok
  · obtain ⟨ne,bit⟩ := Bool.and_eq_true_iff.mp ok
    exact Bool.and_eq_true_iff.mpr ⟨ne,bit_of_subset (eq_of_beq inside) _ bit⟩

/-- A covering subgraph stores paths within its ten labels and upper
bounds on the sizes of the exterior profiles at selected labels. -/
structure Seed where
  core : Core
  separated : List (Fin 10 × Nat)
  words : Array Nat
  deriving Inhabited

def coreDegree (K : Core) (i : Fin 10) : Nat :=
  (List.finRange 10).countP (edge K i)

def Seed.covers (s : Seed) (K : Core) : Bool :=
  includes s.core K && s.separated.all (fun (i,_) => coreDegree K i ≤ 8)

def Seed.profileCap (s : Seed) (p : List (Fin 10)) : Bool :=
  if s.separated.isEmpty then p.length ≤ 1 else
    s.separated.all (fun (i,c) => !p.contains i || decide (p.length ≤ c))

private def Seed.word (s : Seed) (d : Nat) (i j : Fin 10) : Nat :=
  s.words[(9-d)*100+10*i.val+j.val]?.getD 0

def Seed.hasPath (s : Seed) (d : Nat) (i j : Fin 10) : Bool :=
  if i.val < j.val then s.word d i j != 0
  else if j.val < i.val then s.word d j i != 0 else false

private def unpackWord : Nat → Nat → List (Fin 10)
  | 0, _ => []
  | fuel+1, word =>
    if valid : 0 < word%16 ∧ word%16 ≤ 10 then
      ⟨word%16-1,by omega⟩ :: unpackWord fuel (word/16)
    else []

private def follows (K : Core) (target : Fin 10) :
    List (Fin 10) → List (Fin 10) → Bool
  | [], _ => false
  | [v], used => !used.contains v && v == target
  | v :: next :: rest, used => (!used.contains v && edge K v next) &&
      follows K target (next :: rest) (v :: used)

private def checkWord (K : Core) (d : Nat) (i j : Fin 10) (word : Nat) : Bool :=
  match unpackWord (d+1) word with
  | [] => false
  | v :: tail => (v == i && tail.length == d) && follows K j (v :: tail) []

private theorem follows_sound {K : Core} {target : Fin 10}
    (v : Fin 10) (rest used : List (Fin 10))
    (checked : follows K target (v::rest) used=true) :
    searchPath (edge K) (fun w => w == target) rest.length v used=true := by
  induction rest generalizing v used with
  | nil => exact checked
  | cons u rest ih =>
    have parts := Bool.and_eq_true_iff.mp checked
    have step := Bool.and_eq_true_iff.mp parts.1
    apply Bool.and_eq_true_iff.mpr
    refine ⟨step.1,List.any_eq_true.mpr ⟨u,List.mem_finRange _,Bool.and_eq_true_iff.mpr ⟨step.2,?_⟩⟩⟩
    exact ih u (v::used) parts.2

private theorem checkWord_sound {K : Core} {i j : Fin 10} {d word : Nat}
    (valid : checkWord K d i j word = true) :
    searchPath (edge K) (fun w => w == j) d i [] = true := by
  cases e : unpackWord (d+1) word with
  | nil => simp [checkWord,e] at valid
  | cons v tail =>
    simp only [checkWord,e] at valid
    obtain ⟨start,walk⟩ := Bool.and_eq_true_iff.mp valid
    obtain ⟨atI,len⟩ := Bool.and_eq_true_iff.mp start
    have path := follows_sound v tail [] walk
    rwa [eq_of_beq atI,eq_of_beq len] at path

private def Seed.wordsChecked (s : Seed) : Bool :=
  [7,8,9].all (fun d => (List.finRange 10).all fun i => (List.finRange 10).all fun j =>
    (s.word d i j == 0) || checkWord s.core d i j (s.word d i j))

private def Seed.profileChecked (s : Seed) : Bool :=
  (compatibleSubsets (fun i j => !s.hasPath 9 i j) (List.finRange 10)).all s.profileCap

private def Seed.separationChecked (s : Seed) : Bool :=
  s.separated.isEmpty ||
    (decide (31 < (s.separated.map fun (_,c) => 10-c).sum ∧
      (s.separated.map Prod.fst).Nodup) &&
      s.separated.all (fun (i,_) => s.separated.all fun (j,_) =>
        (i == j) || (s.hasPath 7 i j && s.hasPath 8 i j && s.hasPath 9 i j)))

def Seed.checked (s : Seed) : Bool :=
  s.wordsChecked && s.profileChecked && s.separationChecked

theorem Seed.profile_cap {s : Seed} (ok : s.checked = true) (p : Fin 10 → Bool)
    (apart : ∀ i j, p i = true → p j = true → s.hasPath 9 i j = false) :
    s.profileCap ((List.finRange 10).filter p) = true := by
  have test := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp ok).1).2
  exact List.all_eq_true.mp test _ (filter_mem_compatibleSubsets
    (fun i j => !s.hasPath 9 i j) (List.finRange 10) p
    (fun i _ j _ pi pj => by simp [apart i j pi pj]))

theorem Seed.separated_data {s : Seed} (ok : s.checked = true) (nonempty : s.separated ≠ []) :
    31 < (s.separated.map fun (_,c) => 10-c).sum ∧
      (s.separated.map Prod.fst).Nodup ∧
      ∀ i c, (i,c) ∈ s.separated → ∀ j d, (j,d) ∈ s.separated → i≠j →
        s.hasPath 7 i j = true ∧ s.hasPath 8 i j = true ∧ s.hasPath 9 i j = true := by
  have test := (Bool.and_eq_true_iff.mp ok).2
  have data := (Bool.or_eq_true_iff.mp test).resolve_left (by simpa using nonempty)
  obtain ⟨size,pairs⟩ := Bool.and_eq_true_iff.mp data
  obtain ⟨sum,nd⟩ : 31 < (s.separated.map fun (_,c) => 10-c).sum ∧
    (s.separated.map Prod.fst).Nodup := of_decide_eq_true size
  refine ⟨sum,nd,fun i c hi j d hj ne => ?_⟩
  have pair := List.all_eq_true.mp (List.all_eq_true.mp pairs (i,c) hi) (j,d) hj
  have result := (Bool.or_eq_true_iff.mp pair).resolve_left (fun same => ne (eq_of_beq same))
  obtain ⟨⟨p7,p8⟩,p9⟩ := Bool.and_eq_true_iff.mp result |>.imp (Bool.and_eq_true_iff.mp) id
  exact ⟨p7,p8,p9⟩

theorem Seed.degree_in_host {s : Seed} {K : Core} (cover : s.covers K = true)
    {i : Fin 10} {c : Nat} (mem : (i,c) ∈ s.separated) : coreDegree K i ≤ 8 :=
  of_decide_eq_true (List.all_eq_true.mp (Bool.and_eq_true_iff.mp cover).2 (i,c) mem)

theorem Seed.path_in_host {G : Graph n} {f : Fin 10→Fin n}
    (inj : Function.Injective f) {s : Seed} {K : Core}
    (keep : ∀ i j, edge K i j = true → G.Adj (f i) (f j))
    (ok : s.checked = true) (cover : s.covers K = true)
    {i j : Fin 10} {d : Nat} (len : d ∈ [7,8,9]) (yes : s.hasPath d i j = true) :
    G.HasPathIn d (f i) (f j) (labelList f) := by
  have words := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp ok).1).1
  have one (i j : Fin 10) (nz : s.word d i j != 0) :
      G.HasPathIn d (f i) (f j) (labelList f) := by
    have r := List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp words d len)
      i (List.mem_finRange i)) j (List.mem_finRange j)
    have check := (Bool.or_eq_true_iff.mp r).resolve_left (by simpa using nz)
    have actual (a b : Fin 10) (e : edge s.core a b=true) : G.Adj (f a) (f b) :=
      keep a b (includes_edge (Bool.and_eq_true_iff.mp cover).1 a b e)
    obtain ⟨k,eq,P,loc⟩ := searchPath_sound f inj actual (fun w => w == j) d i []
      (checkWord_sound check)
    have eq' : k=j := eq_of_beq eq
    subst k
    refine ⟨P,fun v => ?_⟩
    obtain ⟨u,_,e⟩ := loc v
    exact e ▸ List.mem_map.mpr ⟨u,List.mem_finRange u,rfl⟩
  unfold Seed.hasPath at yes
  split at yes
  · exact one i j yes
  · split at yes
    · obtain ⟨P,loc⟩ := one j i yes
      exact ⟨P.reverse,fun v => loc v.rev⟩
    · contradiction

end RamseyC11.K6EarCores
end

section
namespace RamseyC11.SixEarExtension
open RamseyC9 K6EarCores

def NoCliqueEarAt (G : Graph n) (q : Fin k → Fin n) : Prop :=
  ∀ (d : Nat), 3≤d → d≤8 → ∀ {x y : Fin n} {a b : Fin k}, a≠b →
  G.Adj x (q a) → G.Adj y (q b) →
  ∀ P : G.SimplePath d x y, (∀ i j, P.vertex i ≠ q j) → False

abbrev NoLongEarAt (G : Graph n) (q : Fin 6 → Fin n) := NoCliqueEarAt G q

theorem noLongEarAt_of_forbidden {G : Graph n} {q : Fin k → Fin n}
    (A : AttachmentFrame q) (absent : ∀ d, 3≤d → d≤8 → ¬ A.HasEarPath G d) : NoCliqueEarAt G q := by
  intro d dl du x y a b ab xa yb P pure
  have ear : A.HasEarPath G d := by
    refine ⟨x,y,a,b,ab,xa,yb,P,?_⟩
    intro i
    have all := A.partition.mem_iff.mp (List.mem_finRange (P.vertex i))
    rcases List.mem_append.mp all with hi | hi
    · exact hi
    · obtain ⟨k,_,e⟩ := List.mem_map.mp hi
      exact (pure i k e.symm).elim
  exact absent d dl du ear

theorem noLongEarAt_of_no_five {G : Graph n} {q : Fin 6 → Fin n}
    (A : AttachmentFrame q) (clique : ∀ i j, i≠j → G.Adj (q i) (q j))
    (avoid : ¬ ContainsC11 G) (absent : ¬ A.HasEarPath G 3) : NoLongEarAt G q := by
  apply noLongEarAt_of_forbidden A
  intro d lo hi
  by_cases eq : d=3
  · subst d
    exact absent
  · exact no_long_sixClique_ear A clique avoid (by omega) hi

def extendedEdgesFor (edge : Fin m → Fin m → Bool) (d : Nat)
    (P Q : List (Fin m)) (i j : Fin (m+d+1)) : Bool :=
  Fin.addCases (m := m) (n := d+1) (motive := fun _ => Bool)
    (fun a => Fin.addCases (m := m) (n := d+1) (motive := fun _ => Bool) (edge a)
      (fun b => (decide (b.val = 0) && P.contains a) || (decide (b.val = d) && Q.contains a)) j)
    (fun a => Fin.addCases (m := m) (n := d+1) (motive := fun _ => Bool)
      (fun b => (decide (a.val = 0) && P.contains b) || (decide (a.val = d) && Q.contains b))
      (fun b => decide (a.val + 1 = b.val ∨ b.val + 1 = a.val)) j) i

def extendLabelFor {G : Graph n} (f : Fin m → Fin n)
    {d : Nat} {x y : Fin n} (P : G.SimplePath d x y) : Fin (m+d+1) → Fin n :=
  Fin.addCases (m := m) (n := d+1) (motive := fun _ => Fin n) f P.vertex

theorem extendLabel_injectiveFor {G : Graph n} {f : Fin m → Fin n} (F : AttachmentFrame f)
    {d : Nat} {x y : Fin n} (P : G.SimplePath d x y) (inside : ∀ i, P.vertex i ∈ F.out) :
    Function.Injective (extendLabelFor f P) := by
  intro i j same
  change Fin (m+(d+1)) at i j
  induction i using Fin.addCases <;> induction j using Fin.addCases <;>
    simp only [extendLabelFor,Fin.addCases_left,Fin.addCases_right] at same
  · exact congrArg _ (F.injective same)
  · exact (F.fresh _ (inside _) _ same.symm).elim
  · exact (F.fresh _ (inside _) _ same).elim
  · exact congrArg _ (P.injective same)

theorem extendLabel_preserveFor {G : Graph n} {f : Fin m → Fin n}
    {d : Nat} {x y : Fin n} (P : G.SimplePath d x y)
    (edge : Fin m → Fin m → Bool) (keep : ∀ i j, edge i j = true → G.Adj (f i) (f j))
    (first last : List (Fin m))
    (ax : ∀ i ∈ first, G.Adj x (f i)) (ay : ∀ i ∈ last, G.Adj y (f i)) :
    ∀ i j, extendedEdgesFor edge d first last i j = true → G.Adj (extendLabelFor f P i) (extendLabelFor f P j) := by
  have attached (a : Fin m) (b : Fin (d+1))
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
  change Fin (m+(d+1)) at i j
  induction i using Fin.addCases <;> induction j using Fin.addCases <;>
    simp only [extendLabelFor,extendedEdgesFor,Fin.addCases_left,Fin.addCases_right]
  · exact keep _ _
  · exact fun h => G.symmetric (attached _ _ h)
  · exact attached _ _
  · intro h
    rcases of_decide_eq_true h with step | step
    · exact next _ _ step
    · exact G.symmetric (next _ _ step)

abbrev extendedEdges (edge : Fin 10 → Fin 10 → Bool) :=
  extendedEdgesFor edge

abbrev extendLabel {G : Graph n} (f : Fin 10 → Fin n)
    {d : Nat} {x y : Fin n} (P : G.SimplePath d x y) := extendLabelFor f P

theorem extendLabel_injective {G : Graph n} {f : Fin 10 → Fin n} (F : AttachmentFrame f)
    {d : Nat} {x y : Fin n} (P : G.SimplePath d x y) (inside : ∀ i, P.vertex i ∈ F.out) :
    Function.Injective (extendLabel f P) := extendLabel_injectiveFor F P inside

theorem extendLabel_preserve {G : Graph n} {f : Fin 10 → Fin n}
    {d : Nat} {x y : Fin n} (P : G.SimplePath d x y)
    (edge : Fin 10 → Fin 10 → Bool) (keep : ∀ i j, edge i j = true → G.Adj (f i) (f j))
    (first last : List (Fin 10))
    (ax : ∀ i ∈ first, G.Adj x (f i)) (ay : ∀ i ∈ last, G.Adj y (f i)) :
    ∀ i j, extendedEdges edge d first last i j = true → G.Adj (extendLabel f P i) (extendLabel f P j) :=
  extendLabel_preserveFor P edge keep first last ax ay

private def unpack (m : Nat) : Nat → Nat → List (Fin m)
  | 0, _ => []
  | fuel+1, word =>
    if ok : 0<word%16 ∧ word%16≤m then
      ⟨word%16-1,by omega⟩ :: unpack m fuel (word/16)
    else []

private def follows {m : Nat} (edge : Fin m→Fin m→Bool) (target : Fin m→Bool)
    (x : Fin m) (tail used : List (Fin m)) : Bool :=
  match tail with
  | [] => !used.contains x && target x
  | next::rest =>
    (!used.contains x && edge x next) && follows edge target next rest (x::used)

private theorem follows_sound {m : Nat} {edge : Fin m→Fin m→Bool} {target : Fin m→Bool}
    (x : Fin m) (tail used : List (Fin m))
    (yes : follows edge target x tail used=true) :
    searchPath edge target tail.length x used = true := by
  induction tail generalizing x used with
  | nil => exact yes
  | cons y rest ih =>
    obtain ⟨head,walk⟩ := Bool.and_eq_true_iff.mp yes
    obtain ⟨fresh,adj⟩ := Bool.and_eq_true_iff.mp head
    exact Bool.and_eq_true_iff.mpr ⟨fresh,List.any_eq_true.mpr
      ⟨y,List.mem_finRange _,Bool.and_eq_true_iff.mpr ⟨adj, ih y (x::used) walk⟩⟩⟩

def NoEarAtLengths (G : Graph n) (q : Fin k → Fin n) (lo hi : Nat) : Prop :=
  ∀ (d : Nat), lo≤d → d≤hi → ∀ {x y : Fin n} {a b : Fin k}, a≠b →
  G.Adj x (q a) → G.Adj y (q b) →
  ∀ P : G.SimplePath d x y, (∀ i j, P.vertex i ≠ q j) → False

theorem noEarAtLengths_of_forbidden {G : Graph n} {q : Fin k → Fin n}
    (A : AttachmentFrame q) {lo hi : Nat} (absent : ∀ d, lo≤d → d≤hi → ¬ A.HasEarPath G d) :
    NoEarAtLengths G q lo hi := by
  intro d dl du x y a b ab xa yb P pure
  have outside (i : Fin (d+1)) : P.vertex i ∈ A.out := by
    have all := A.partition.mem_iff.mp (List.mem_finRange (P.vertex i))
    rcases List.mem_append.mp all with hi | hi
    · exact hi
    · obtain ⟨k,_,e⟩ := List.mem_map.mp hi
      exact (pure i k e.symm).elim
  exact absent d dl du ⟨x,y,a,b,ab,xa,yb,P,outside⟩

private def cliqueLabels (m k : Nat) (wide : k≤m) : List (Fin m) :=
  (List.finRange k).map (fun i => i.castLE wide)

def checkedEarWordFor {m k : Nat} (wide : k≤m) (lo hi : Nat) (edge : Fin m→Fin m→Bool) (word : Nat) : Bool :=
  match unpack m 11 word with
  | a::x::tail =>
      let b := tail.getLast?.getD a
      let pathTail := tail.dropLast
      decide (a.val<k ∧ b.val<k ∧ a≠b ∧ lo≤pathTail.length ∧ pathTail.length≤hi) &&
        edge a x && follows edge (fun y => edge y b) x pathTail (cliqueLabels m k wide)
  | _ => false

theorem checkedEarWordFor_sound {G : Graph n} {m k : Nat} (wide : k≤m) (lo hi : Nat)
    (label : Fin m→Fin n) (inj : Function.Injective label)
    (edge : Fin m→Fin m→Bool) (keep : ∀ i j, edge i j=true → G.Adj (label i) (label j))
    (absent : NoEarAtLengths G (fun i : Fin k => label (i.castLE wide)) lo hi)
    {word : Nat} (yes : checkedEarWordFor wide lo hi edge word=true) : False := by
  cases eq : unpack m 11 word with
  | nil => simp [checkedEarWordFor,eq] at yes
  | cons a rest =>
    cases rest with
    | nil => simp [checkedEarWordFor,eq] at yes
    | cons x tail =>
      simp only [checkedEarWordFor,eq] at yes
      let b := tail.getLast?.getD a
      let len := tail.dropLast.length
      obtain ⟨head,walk⟩ := Bool.and_eq_true_iff.mp yes
      obtain ⟨test,ax⟩ := Bool.and_eq_true_iff.mp head
      obtain ⟨aSmall,bSmall,ne,long,short⟩ :
          a.val<k ∧ b.val<k ∧ a≠b ∧ lo≤len ∧ len≤hi := of_decide_eq_true test
      obtain ⟨y,byes,P,loc⟩ := searchPath_sound label inj keep (fun y => edge y b) len x
        (cliqueLabels m k wide) (follows_sound x tail.dropLast _ walk)
      let a₀ : Fin k := ⟨a.val,aSmall⟩
      let b₀ : Fin k := ⟨b.val,bSmall⟩
      have na : a₀≠b₀ := fun eq => ne (Fin.ext (congrArg (fun k : Fin k => k.val) eq))
      exact absent len long short na (G.symmetric (keep _ _ ax)) (keep _ _ byes) P (by
        intro i j eq
        obtain ⟨t,unused,labeled⟩ := loc i
        have castEq := inj (labeled.symm.trans eq)
        exact unused (List.mem_map.mpr ⟨j,List.mem_finRange _,castEq.symm⟩))

abbrev checkedEarWord {m : Nat} (wide : 6≤m) :=
  checkedEarWordFor wide 3 8

theorem checkedEarWord_sound {G : Graph n} {m : Nat} (wide : 6≤m)
    (label : Fin m→Fin n) (inj : Function.Injective label)
    (edge : Fin m→Fin m→Bool) (keep : ∀ i j, edge i j=true → G.Adj (label i) (label j))
    (absent : NoLongEarAt G (fun i : Fin 6 => label (i.castLE wide)))
    {word : Nat} (yes : checkedEarWord wide edge word=true) : False :=
  checkedEarWordFor_sound wide 3 8 label inj edge keep absent yes

end RamseyC11.SixEarExtension
end

section
namespace RamseyC11
open RamseyC9 K6EarCores

structure SeedHost (G : Graph n) where
  label : Fin 10 → Fin n
  injective : Function.Injective label
  code : Core
  correct : ∀ i j, edge code i j = true ↔ G.Adj (label i) (label j)
  seed : Seed
  valid : seed.checked = true
  covered : seed.covers code = true

theorem core_incident_floor : ∀ n : Fin 42,
    (n.val = 29 ∨ n.val = 30 ∨ (32 ≤ n.val ∧ n.val ≤ 41)) →
    82 ≤ incidentFloor n.val 10 := by decide

private theorem SeedHost.no_link {G : Graph n} (E : SeedHost G)
    (F : AttachmentFrame E.label) (avoid : ¬ ContainsC11 G)
    {i j : Fin 10} {x y : Fin n} {d : Nat} (small : d≤2) (path : G.HasPathIn d x y F.out)
    (xi : G.Adj x (E.label i)) (yj : G.Adj y (E.label j))
    (link : E.seed.hasPath (9-d) j i = true) : False := by
  have ne : i≠j := by
    intro same
    subst j
    simp [Seed.hasPath] at link
  have eligible : 9-d ∈ [7,8,9] := by
    rcases (show d=0 ∨ d=1 ∨ d=2 by omega) with rfl|rfl|rfl <;> decide
  have internal := E.seed.path_in_host E.injective (fun i j yes => (E.correct i j).mp yes)
    E.valid E.covered eligible link
  have m (a : Fin 10) : E.label a ∈ labelList E.label :=
    List.mem_map.mpr ⟨a,List.mem_finRange _,rfl⟩
  obtain ⟨P,stays⟩ := path
  have outside (a) : P.vertex a ∉ labelList E.label := by
    intro member
    obtain ⟨b,_,eq⟩ := List.mem_map.mp member
    exact F.fresh _ (stays a) b eq.symm
  have nd : (labelList E.label).Nodup :=
    (List.nodup_finRange 10).map _ (fun _ _ ne eq => ne (E.injective eq))
  exact avoid (containsC11_of_exterior_and_interior_paths nd (m i) (m j)
    (fun e => ne (E.injective e)) P outside (G.symmetric xi) yj internal (by omega) (by omega))

private noncomputable def SeedHost.profileFlag {G : Graph n} (E : SeedHost G)
    (x : Fin n) (i : Fin 10) : Bool :=
  @decide (G.Adj x (E.label i)) (Classical.propDecidable _)

private theorem SeedHost.exterior_cap {G : Graph n} (E : SeedHost G)
    (F : AttachmentFrame E.label) (avoid : ¬ ContainsC11 G)
    (x : Fin n) (hx : x∈F.out) :
    E.seed.profileCap ((List.finRange 10).filter (E.profileFlag x)) = true := by
  classical
  let p := E.profileFlag x
  have apart (i j : Fin 10) (pi : p i=true) (pj : p j=true) : E.seed.hasPath 9 i j = false := by
    cases route : E.seed.hasPath 9 i j
    · rfl
    · exact (E.no_link F avoid (d:=0) (i:=j) (j:=i) (by omega)
        ⟨Graph.SimplePath.single G x,fun _ => hx⟩ (of_decide_eq_true pj) (of_decide_eq_true pi) route).elim
  exact E.seed.profile_cap E.valid p apart

private theorem SeedHost.exterior_degree {G : Graph n} (E : SeedHost G) (x : Fin n) :
    G.degreeIn (labelList E.label) x =
      ((List.finRange 10).filter (E.profileFlag x)).length := by
  classical
  unfold Graph.degreeIn labelList
  rw [List.countP_map,List.countP_eq_length_filter]
  rfl

private theorem SeedHost.degree_eq {G : Graph n} (E : SeedHost G) (i : Fin 10) :
    G.degreeIn (labelList E.label) (E.label i) = K6EarCores.coreDegree E.code i := by
  classical
  unfold Graph.degreeIn labelList K6EarCores.coreDegree
  rw [List.countP_map]
  apply List.countP_congr
  intro j _
  simpa using (E.correct i j).symm

theorem SeedHost.impossible {G : Graph n}
    (E : SeedHost G) (h : MinimalDensityCounterexample G) : False := by
  classical
  obtain ⟨F⟩ := exists_attachmentFrame E.label E.injective
  have order := h.remaining_order
  have limit := h.orderUpper
  have size := F.size
  have low := incident_floor_of_minimal h F (by decide) (by omega)
  have floor := core_incident_floor ⟨n,by omega⟩ order
  change 82 ≤ incidentFloor n 10 at floor
  have contact := E.exterior_cap F h.restrictions.noCycle
  by_cases empty : E.seed.separated=[]
  · have cap : (F.out.map (G.degreeIn (labelList E.label))).sum ≤ 1*F.out.length :=
      sum_map_le _ _ 1 (fun x hx => by
        rw [E.exterior_degree]
        have c := contact x hx
        simpa [Seed.profileCap,empty] using c)
    rw [Nat.one_mul] at cap
    change F.cut G≤F.out.length at cap
    have int := ten_vertex_core_bound (G:=G) E.label
    omega
  have ⟨over,distinct,links⟩ := E.seed.separated_data E.valid empty
  have pick (i : Fin 10) : i∈(E.seed.separated.map Prod.fst) → ∃ x∈F.out, G.Adj x (E.label i) := by
    intro hi
    have deg := minimum_degree_nine h (E.label i)
    rw [F.degree_split] at deg
    -- The internal degree check is made on the induced host, after expanding the seed.
    obtain ⟨⟨j,c⟩,mem,eq⟩ := List.mem_map.mp hi
    change j = i at eq
    subst j
    have inner := E.seed.degree_in_host E.covered mem
    rw [← E.degree_eq] at inner
    have pos : 0<G.degreeIn F.out (E.label i) := by omega
    obtain ⟨x,hx,e,_⟩ := G.neighbour_outside_given_list F.nodup [] (by simpa using pos)
    exact ⟨x,hx,G.symmetric e⟩
  let X (i : Fin 10) := if present : i∈(E.seed.separated.map Prod.fst) then Classical.choose (pick i present) else E.label i
  have own (i : Fin 10) (hi : i∈(E.seed.separated.map Prod.fst)) : X i∈F.out ∧ G.Adj (X i) (E.label i) := by
    dsimp only [X]
    rw [dite_eq_left hi]
    exact Classical.choose_spec (pick i hi)
  let U (i : Fin 10) := X i :: F.out.filter (fun v => decide (G.Adj (X i) v))
  have coords (i : Fin 10) (v : Fin n) :
      v∈U i ↔ v=X i ∨ v∈F.out ∧ G.Adj (X i) v := by simp [U]
  have included (i : Fin 10) (hi : i∈(E.seed.separated.map Prod.fst)) : U i ⊆ F.out := fun v hv =>
    ((coords i v).mp hv).elim (fun eq => eq.symm ▸ (own i hi).1) And.left
  have nodup (i : Fin 10) : (U i).Nodup := by
    apply List.nodup_cons.mpr
    exact ⟨fun e => G.loopless _ (of_decide_eq_true (List.mem_filter.mp e).2),F.nodup.filter _⟩
  have large (ic : Fin 10 × Nat) (hi : ic∈E.seed.separated) : 10-ic.2 ≤ (U ic.1).length := by
    obtain ⟨i,c⟩ := ic
    have mem : i ∈ E.seed.separated.map Prod.fst := List.mem_map.mpr ⟨(i,c),hi,rfl⟩
    have ownI := own i mem
    have degree := minimum_degree_nine h (X i)
    rw [F.degree_split] at degree
    have cap := contact _ ownI.1
    simp only [Seed.profileCap,empty,List.isEmpty_iff,ite_false] at cap
    have p := List.all_eq_true.mp cap (i,c) hi
    have provides : i ∈ (List.finRange 10).filter (E.profileFlag (X i)) :=
      List.mem_filter.mpr ⟨List.mem_finRange i,decide_eq_true ownI.2⟩
    have up : G.degreeIn (labelList E.label) (X i) ≤ c := by
      rw [E.exterior_degree]
      exact of_decide_eq_true ((Bool.or_eq_true_iff.mp p).resolve_left (by simp [provides]))
    have len : (U i).length = 1 + G.degreeIn F.out (X i) := by
      simp [U,Graph.degreeIn,List.countP_eq_length_filter,Nat.add_comm]
    change 10-c ≤ (U i).length
    omega
  have disjoint (i : Fin 10) (hi : i∈(E.seed.separated.map Prod.fst)) (j : Fin 10) (hj : j∈(E.seed.separated.map Prod.fst))
      (different : i≠j) (z : Fin n) (zi : z∈U i) : z∉U j := by
    intro zj
    have ai := own i hi
    have aj := own j hj
    obtain ⟨⟨i',ci⟩,mi,ei⟩ := List.mem_map.mp hi
    obtain ⟨⟨j',cj⟩,mj,ej⟩ := List.mem_map.mp hj
    change i'=i at ei
    change j'=j at ej
    subst i'
    subst j'
    obtain ⟨p7,p8,p9⟩ := links j cj mj i ci mi different.symm
    have distinctX : X i ≠ X j := by
      intro eq
      exact E.no_link F h.restrictions.noCycle (d:=0) (by omega)
        ⟨(Graph.SimplePath.single G (X i)).reframe rfl eq,fun _ => ai.1⟩ ai.2 aj.2 p9
    have apart : ¬ G.Adj (X i) (X j) := by
      intro e
      have path : G.HasPathIn 1 (X i) (X j) F.out := by
        refine ⟨Graph.SimplePath.one e,?_⟩
        intro a
        rcases (show ∀ a : Fin 2, a=0 ∨ a=1 by decide) a with rfl|rfl
        · exact ai.1
        · exact aj.1
      exact E.no_link F h.restrictions.noCycle (d:=1) (by omega) path ai.2 aj.2 p8
    rcases (coords i z).mp zi with eq | ⟨zr,iz⟩ <;>
      rcases (coords j z).mp zj with eq' | ⟨zr',jz⟩
    · exact distinctX (eq.symm.trans eq')
    · exact apart (G.symmetric (eq ▸ jz))
    · exact apart (eq' ▸ iz)
    · exact E.no_link F h.restrictions.noCycle (d:=2) (by omega)
        (G.pathIn_two distinctX iz (G.symmetric jz) ai.1 zr aj.1) ai.2 aj.2 p7
  have together := length_disjoint_bubbles distinct U (fun i _ => nodup i) included disjoint
  have count := sum_le_pointwise E.seed.separated (fun p => 10-p.2) (fun p => (U p.1).length) large
  have rewrite : ((E.seed.separated.map Prod.fst).map fun i => (U i).length).sum =
      (E.seed.separated.map fun p => (U p.1).length).sum := by rw [List.map_map]; rfl
  rw [rewrite] at together
  change 31 < (E.seed.separated.map (fun p => 10-p.2)).sum at over
  change (E.seed.separated.map (fun p => (U p.1).length)).sum ≤ F.out.length at together
  omega

end RamseyC11
end

section
namespace RamseyC11

open RamseyC9

def sideCap (m : Nat) : Nat :=
  if 20 ≤ m then densityBound m else cycleFreeEdgeBound m

private def cutProfile (a b s : Nat) : Prop :=
  s ≤ 4 ∨ (9 ≤ a ∧ 17 ≤ b ∧ s ≤ 7) ∨
    (13 ≤ a ∧ 13 ≤ b ∧ s ≤ 9) ∨ (17 ≤ a ∧ 9 ≤ b ∧ s ≤ 7) ∨
    (12 ≤ a ∧ 16 ≤ b ∧ s ≤ 9) ∨ (19 ≤ a ∧ 12 ≤ b ∧ s ≤ 9)

private instance (a b s : Nat) : Decidable (cutProfile a b s) := by
  unfold cutProfile
  infer_instance

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem separator_budget (n : Fin 42)
    (ord : n.val = 29 ∨ n.val = 30 ∨ (32 ≤ n.val ∧ n.val ≤ 41)) :
    ∀ (a : Fin 42) (s : Fin 10),
    let b := n.val - (a.val+s.val)
    0<a.val → a.val+s.val<n.val →
    densityMinDegree n.val+1 ≤ a.val+s.val →
    densityMinDegree n.val+1 ≤ b+s.val →
    cutProfile a.val b s.val →
    sideCap (a.val+s.val) + sideCap (b+s.val) ≤ densityBound n.val := by
  revert n
  decide +kernel

/-- Two parts with no crossing edges are covered by the two induced
subgraphs obtained by including the separator in both parts. -/
theorem separatorBounds {G : Graph n} (h : MinimalDensityCounterexample G)
    (A B S : List (Fin n)) (part : (A ++ B ++ S).Perm (List.finRange n))
    (nonA : A ≠ []) (nonB : B ≠ [])
    (off : ∀ a∈A, ∀ b∈B, ¬ G.Adj a b) :
    densityMinDegree n+1 ≤ A.length+S.length ∧
      densityMinDegree n+1 ≤ B.length+S.length ∧
      densityBound n < sideCap (A.length+S.length)+sideCap (B.length+S.length) := by
  classical
  have nd := part.nodup_iff.mpr (List.nodup_finRange n)
  obtain ⟨ndAB,ndS,disj⟩ := List.nodup_append.mp nd
  obtain ⟨ndA,ndB,_⟩ := List.nodup_append.mp ndAB
  have ndX : (A++S).Nodup := List.nodup_append.mpr ⟨ndA,ndS,fun a ha b hb => disj _ (List.mem_append_left _ ha) _ hb⟩
  have ndY : (B++S).Nodup := List.nodup_append.mpr ⟨ndB,ndS,fun a ha b hb => disj _ (List.mem_append_right _ ha) _ hb⟩
  have len := part.length_eq
  simp only [List.length_append,List.length_finRange] at len
  have positiveA := List.length_pos_iff.mpr nonA
  have positiveB := List.length_pos_iff.mpr nonB
  have cutA (a : Fin n) (ha : a∈A) : G.degreeIn B a = 0 := by
    classical
    exact List.countP_eq_zero.mpr (fun b hb e => off a ha b hb (of_decide_eq_true e))
  have cutB (b : Fin n) (hb : b∈B) : G.degreeIn A b = 0 := by
    classical
    exact List.countP_eq_zero.mpr (fun a ha e => off a ha b hb (G.symmetric (of_decide_eq_true e)))
  obtain ⟨a,ha⟩ := List.exists_mem_of_ne_nil A nonA
  obtain ⟨b,hb⟩ := List.exists_mem_of_ne_nil B nonB
  have degA := h.degree_lower h.order_gt_twenty a
  have degB := h.degree_lower h.order_gt_twenty b
  have degreeA : G.degreeIn (A++S) a = G.degreeIn (List.finRange n) a := by
    have eq : G.degreeIn (A++B++S) a = G.degreeIn (List.finRange n) a :=
      part.countP_eq (fun x => decide (G.Adj a x))
    rw [← eq]
    simp only [Graph.degreeIn_append,cutA a ha,Nat.add_zero]
  have degreeB : G.degreeIn (B++S) b = G.degreeIn (List.finRange n) b := by
    have eq : G.degreeIn (A++B++S) b = G.degreeIn (List.finRange n) b :=
      part.countP_eq (fun x => decide (G.Adj b x))
    rw [← eq]
    simp only [Graph.degreeIn_append,cutB b hb,Nat.zero_add]
  rw [← degreeA] at degA
  rw [← degreeB] at degB
  have boundA := G.degreeIn_le_pred_length (xs := A++S) (List.mem_append_left _ ha)
  have boundB := G.degreeIn_le_pred_length (xs := B++S) (List.mem_append_left _ hb)
  simp only [List.length_append] at boundA boundB
  have small (Z : List (Fin n)) (ndZ : Z.Nodup) (lt : Z.length<n) :
      G.edgeCountIn Z ≤ sideCap Z.length := by
    rw [← induced_list_edge_count]
    unfold sideCap
    split
    · exact h.induced_bound _ (inList_injective Z ndZ) (by assumption) lt
    · exact edgeCount_le_cycleFreeEdgeBound (by omega)
        (fun cycle => h.restrictions.noCycle (containsC11_of_induced _ (inList_injective Z ndZ) cycle))
  have capA := small (A++S) ndX (by simp only [List.length_append]; omega)
  have capB := small (B++S) ndY (by simp only [List.length_append]; omega)
  simp only [List.length_append] at capA capB
  have absent : (A.map (G.degreeIn B)).sum = 0 := by
    have eq : A.map (G.degreeIn B) = A.map (fun _ => (0 : Nat)) :=
      List.map_congr_left cutA
    rw [eq]
    change (A.map (Function.const (Fin n) 0)).sum = 0
    rw [List.map_const,List.sum_replicate_nat,Nat.mul_zero]
  have total := G.edgeCountIn_perm part
  rw [G.edgeCountIn_finRange,G.edgeCountIn_append (A++B) S,G.edgeCountIn_append A B,
    absent,Nat.add_zero,List.map_append,List.sum_append] at total
  have left := G.edgeCountIn_append A S
  have right := G.edgeCountIn_append B S
  have dense := h.dense
  exact ⟨by omega,by omega,by omega⟩

private theorem no_separator_profile {G : Graph n} (h : MinimalDensityCounterexample G)
    (A B S : List (Fin n)) (part : (A ++ B ++ S).Perm (List.finRange n))
    (nonA : A ≠ []) (nonB : B ≠ []) (sbound : S.length ≤ 9)
    (off : ∀ a∈A, ∀ b∈B, ¬ G.Adj a b) :
    ¬ cutProfile A.length B.length S.length := by
  classical
  intro profile
  have len := part.length_eq
  simp only [List.length_append,List.length_finRange] at len
  have positiveA := List.length_pos_iff.mpr nonA
  have positiveB := List.length_pos_iff.mpr nonB
  have limit := h.orderUpper
  have ⟨degA,degB,dense⟩ := separatorBounds h A B S part nonA nonB off
  have sumCap := separator_budget ⟨n,by omega⟩ h.remaining_order
    ⟨A.length,by omega⟩ ⟨S.length,by omega⟩
  change 0<A.length → A.length+S.length<n →
    densityMinDegree n+1 ≤ A.length+S.length →
    densityMinDegree n+1 ≤ (n-(A.length+S.length))+S.length →
    cutProfile A.length (n-(A.length+S.length)) S.length →
    sideCap (A.length+S.length)+sideCap ((n-(A.length+S.length))+S.length)≤densityBound n at sumCap
  rw [show n-(A.length+S.length)=B.length by omega] at sumCap
  have upper := sumCap positiveA (by omega) degA degB profile
  omega

def SixEarReaches {G : Graph n} (R : List (Fin n)) (v : Fin n) (d : Nat) (x : Fin n) : Prop :=
  ∃ y, G.Adj y v ∧ ∃ l ≤ d, G.HasPathIn l y x R

private theorem reaches_mem {G : Graph n} {R : List (Fin n)} {v x : Fin n} {d : Nat}
    (r : SixEarReaches (G:=G) R v d x) : x ∈ R := by
  obtain ⟨y,ey,l,ld,P,within⟩ := r
  exact P.last ▸ within (Fin.last l)

private theorem reaches_step {G : Graph n} {R : List (Fin n)} {v x z : Fin n} {d : Nat}
    (r : SixEarReaches (G:=G) R v d x) (xz : G.Adj x z) (zr : z∈R) :
    SixEarReaches (G:=G) R v (d+1) z := by
  obtain ⟨y,vy,l,ld,P,within⟩ := r
  by_cases present : ∃ i, P.vertex i = z
  · obtain ⟨i,hit⟩ := present
    let first : Fin (l+1) := ⟨0,by omega⟩
    have orig : P.vertex first = y := P.first
    let q := P.segment first i (by change 0 ≤ i.val; omega)
    refine ⟨y,vy,i.val,by have := i.isLt; omega,
      (q.reframe orig hit),?_⟩
    intro j
    simpa only [q,Graph.SimplePath.reframe,Graph.SimplePath.segment] using
      within ⟨first.val+j.val,by have a := i.isLt; have b := j.isLt; change j.val < i.val - 0 + 1 at b; change 0+j.val<l+1; omega⟩
  · refine ⟨y,vy,l+1,by omega,P.snoc z (fun i eq => present ⟨i,eq⟩) xz,?_⟩
    intro i
    induction i using Fin.lastCases with
    | last => simpa [Graph.SimplePath.snoc] using zr
    | cast i => simpa [Graph.SimplePath.snoc] using within i

private theorem reaches_mono {G : Graph n} {R : List (Fin n)} {v x : Fin n} {d e : Nat}
    (h : d≤e) (r : SixEarReaches (G:=G) R v d x) : SixEarReaches (G:=G) R v e x := by
  obtain ⟨y,vy,l,d,P⟩ := r
  exact ⟨y,vy,l,by omega,P⟩

/-- Five attachment-free layers already force more exterior vertices
than are available. A sixth radius suffices to witness the separators. -/
private theorem attachment_layers_impossible {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin m → Fin n} (F : AttachmentFrame f) (lo : 8 ≤ m) (hi : m ≤ 9)
    (v : Fin n) (hv : v ∈ labelList f) (radius : Nat)
    (route : radius=5 ∨ (radius=4 ∧ m=9 ∧ 4≤G.degreeIn F.out v))
    (closed : ∀ x, SixEarReaches (G:=G) F.out v radius x →
      ∀ i, f i≠v → ¬ G.Adj x (f i)) : False := by
  classical
  obtain ⟨mid,_,emid⟩ := List.mem_map.mp hv
  have minD := minimum_degree_nine h v
  rw [F.degree_split] at minD
  have cap := G.degreeIn_le_pred_length hv
  have nine : (labelList f).length = m := by simp [labelList]
  rw [nine] at cap
  have positive : 0<G.degreeIn F.out v := by omega
  obtain ⟨x,hx,vx,_⟩ := G.neighbour_outside_given_list F.nodup [] (by simpa using positive)
  have reaches0 : SixEarReaches (G:=G) F.out v 0 x :=
    ⟨x,G.symmetric vx,0,Nat.le_refl _,Graph.SimplePath.single G x,fun _ => hx⟩
  let ball (d : Nat) := (List.finRange n).filter (fun z => decide (SixEarReaches (G:=G) F.out v d z))
  let count (d : Nat) := (ball d).length
  have mem (d : Nat) (z : Fin n) : z ∈ ball d ↔ SixEarReaches (G:=G) F.out v d z := by
    simp [ball]
  have inside (d : Nat) : ball d ⊆ F.out := fun x hx => reaches_mem ((mem _ _).mp hx)
  have nonzero (d : Nat) : 1 ≤ count d :=
    List.length_pos_of_mem ((mem _ _).mpr (reaches_mono (Nat.zero_le d) reaches0))
  have ballNd (d : Nat) : (ball d).Nodup := (List.nodup_finRange n).filter _
  have countBound (d : Nat) : count d ≤ F.out.length :=
    (ballNd d).length_le_of_subset (inside d)
  have splitAtRadius (d : Nat) (up : d≤radius) :
      ∃ A B S : List (Fin n), (A ++ B ++ S).Perm (List.finRange n) ∧
      A ≠ [] ∧ B ≠ [] ∧ (∀ a∈A, ∀ b∈B, ¬ G.Adj a b) ∧
      A.length = count d ∧ B.length + 1 + count (d+1) = n ∧
      S.length + count d = 1 + count (d+1) := by
    let p (z : Fin n) := decide (SixEarReaches (G:=G) F.out v d z)
    let q (z : Fin n) := decide (z≠v ∧ ¬ SixEarReaches (G:=G) F.out v (d+1) z)
    let all := List.finRange n
    let A := ball d
    let rest := all.filter (fun z => !p z)
    let B := rest.filter q
    let S := rest.filter (fun z => !q z)
    have part : (A++B++S).Perm all :=
      (List.Perm.of_eq (List.append_assoc A B S)).trans
        (((List.filter_append_perm q rest).append_left A).trans (List.filter_append_perm p all))
    have border (z : Fin n) :
        z∈B ↔ z≠v ∧ ¬ SixEarReaches (G:=G) F.out v (d+1) z := by
      simp only [B,rest,all,p,q,List.mem_filter,List.mem_finRange,true_and,
        Bool.not_eq_true',decide_eq_false_iff_not,decide_eq_true_eq]
      exact ⟨And.right,fun e => ⟨fun r => e.2 (reaches_mono (by omega) r),e⟩⟩
    have vertexOut (z : Fin n) (nz : z ∉ F.out) :
        ¬ SixEarReaches (G:=G) F.out v (d+1) z := fun r => nz (reaches_mem r)
    have vOut : v ∉ F.out := fun hr => F.fresh _ hr mid emid.symm
    have perm : (ball (d+1) ++ [v] ++ B).Perm all := by
      have uniq := part.nodup_iff.mpr (List.nodup_finRange n)
      refine (List.perm_ext_iff_of_nodup ?_ (List.nodup_finRange n)).mpr ?_
      · apply List.nodup_append.mpr
        refine ⟨List.nodup_append.mpr ⟨(List.nodup_finRange n).filter _,by simp,?_⟩,
          (List.nodup_append.mp (List.nodup_append.mp uniq).1).2.1,?_⟩
        · intro a ha b hb eq
          subst b
          have eq := List.mem_singleton.mp hb
          exact vOut (inside _ (eq ▸ ha))
        · intro a ha b hb eq
          subst b
          rcases List.mem_append.mp ha with ballMem | same
          · exact ((border a).mp hb).2 ((mem _ _).mp ballMem)
          · exact ((border a).mp hb).1 (List.mem_singleton.mp same)
      · intro z
        simp only [List.mem_append,List.mem_singleton,List.mem_finRange,iff_true]
        by_cases reach : SixEarReaches (G:=G) F.out v (d+1) z
        · exact .inl (.inl ((mem _ _).mpr reach))
        · by_cases same : z=v
          · exact .inl (.inr same)
          · exact .inr ((border z).mpr ⟨same,reach⟩)
    have sz := perm.length_eq
    simp only [all,List.length_append,List.length_singleton,List.length_finRange] at sz
    change count (d+1)+1+B.length=n at sz
    have plen := part.length_eq
    simp only [all,List.length_append,List.length_finRange] at plen
    change count d+B.length+S.length=n at plen
    have nb : B≠[] := by
      have idx : ∃ i : Fin m, i≠mid := by
        by_cases z : mid.val=0
        · exact ⟨⟨1,by omega⟩,fun e => by have eq := congrArg Fin.val e; change 1=mid.val at eq; omega⟩
        · exact ⟨⟨0,by omega⟩,fun e => z ((congrArg Fin.val e).symm)⟩
      obtain ⟨i,ne⟩ := idx
      have belong := (border (f i)).mpr ⟨fun eq => ne (F.injective (eq.trans emid.symm)),
        vertexOut _ (fun hr => F.fresh _ hr i rfl)⟩
      intro emp
      simp [emp] at belong
    have off : ∀ a∈A, ∀ b∈B, ¬ G.Adj a b := by
      intro a ha b hb e
      have r := (mem _ _).mp ha
      obtain ⟨bv,bfar⟩ := (border b).mp hb
      by_cases br : b∈F.out
      · exact bfar (reaches_step r e br)
      · obtain ⟨i,atI⟩ : ∃ i, f i=b := by
          have yes := F.partition.mem_iff.mp (List.mem_finRange b)
          rcases List.mem_append.mp yes with inR | inCore
          · exact (br inR).elim
          · obtain ⟨i,_,e⟩ := List.mem_map.mp inCore
            exact ⟨i,e⟩
        exact closed a (reaches_mono up r) i (atI.symm ▸ bv) (atI.symm ▸ e)
    refine ⟨A,B,S,part,?_,nb,off,rfl,by omega,by omega⟩
    intro emp
    have := nonzero d
    change 1≤A.length at this
    simp [emp] at this
  have grow (d : Nat) (up : d≤radius) :
      count d+4 ≤ count (d+1) ∧
      (9≤count d → count (d+1)+18≤n → count d+7 ≤ count (d+1)) ∧
      (13≤count d → count (d+1)+14≤n → count d+9 ≤ count (d+1)) ∧
      (17≤count d → count (d+1)+10≤n → count d+7 ≤ count (d+1)) ∧
      (12≤count d → count (d+1)+17≤n → count d+9 ≤ count (d+1)) ∧
      (19≤count d → count (d+1)+13≤n → count d+9 ≤ count (d+1)) := by
    obtain ⟨A,B,S,part,na,nb,off,alen,blen,slen⟩ := splitAtRadius d up
    have impossible (sb : S.length≤9) := no_separator_profile h A B S part na nb sb off
    refine ⟨?_,?_,?_,?_,?_,?_⟩
    · apply Nat.le_of_not_gt
      intro bad
      exact impossible (by omega) (.inl (by omega))
    · intro a b
      apply Nat.le_of_not_gt
      intro bad
      exact impossible (by omega) (.inr (.inl ⟨by omega,by omega,by omega⟩))
    · intro a b
      apply Nat.le_of_not_gt
      intro bad
      exact impossible (by omega) (.inr (.inr (.inl ⟨by omega,by omega,by omega⟩)))
    · intro a b
      apply Nat.le_of_not_gt
      intro bad
      exact impossible (by omega) (.inr (.inr (.inr (.inl ⟨by omega,by omega,by omega⟩))))
    · intro a b
      apply Nat.le_of_not_gt
      intro bad
      exact impossible (by omega) (.inr (.inr (.inr (.inr (.inl ⟨by omega,by omega,by omega⟩)))))
    · intro a b
      apply Nat.le_of_not_gt
      intro bad
      exact impossible (by omega) (.inr (.inr (.inr (.inr (.inr ⟨by omega,by omega,by omega⟩)))))
  have zero := nonzero 0
  have r : 4≤radius := by rcases route with e | ⟨e,_,_⟩ <;> omega
  have g0 : count 0+4≤count 1 := (grow 0 (by omega)).1
  have g1 : count 1+4≤count 2 := (grow 1 (by omega)).1
  have g2 : count 2+4≤count 3 := (grow 2 (by omega)).1
  have g3 : count 3+4≤count 4 := (grow 3 (by omega)).1
  have g4 : count 4+4≤count 5 := (grow 4 (by omega)).1
  have size := F.size
  have order := h.orderUpper
  rcases route with full | ⟨short,core,starts⟩
  · have g5 : count 5+4≤count 6 := (grow 5 (by omega)).1
    have room := countBound 6
    have size3 : count 2+7 ≤ count 3 := (grow 2 (by omega)).2.1
      (by omega) (by change count 3+18≤n; omega)
    have size4 : count 3+9 ≤ count 4 := (grow 3 (by omega)).2.2.1
      (by omega) (by change count 4+14≤n; omega)
    have size5 : count 4+7 ≤ count 5 := (grow 4 (by omega)).2.2.2.1
      (by omega) (by change count 5+10≤n; omega)
    omega
  · let neighbours := F.out.filter (fun z => decide (G.Adj v z))
    have number : neighbours.length = G.degreeIn F.out v := by
      simp [neighbours,Graph.degreeIn,List.countP_eq_length_filter]
    have subset : neighbours ⊆ ball 0 := fun z hz => by
      obtain ⟨out,edge⟩ := List.mem_filter.mp hz
      exact (mem _ _).mpr ⟨z,G.symmetric (of_decide_eq_true edge),0,by omega,
        Graph.SimplePath.single G z,fun _ => out⟩
    have four : 4≤count 0 := by
      have nd : neighbours.Nodup := F.nodup.filter _
      have length : neighbours.length≤count 0 := nd.length_le_of_subset subset
      omega
    have room := countBound 5
    have size3 : count 2+9 ≤ count 3 := (grow 2 (by omega)).2.2.2.2.1
      (by omega) (by change count 3+17≤n; omega)
    have size4 : count 3+9 ≤ count 4 := (grow 3 (by omega)).2.2.2.2.2
      (by omega) (by change count 4+13≤n; omega)
    omega

theorem short_ear_layers_impossible {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin m → Fin n} (F : AttachmentFrame f) (lo : 8≤m) (hi : m≤9)
    (v : Fin n) (hv : v∈labelList f)
    (closed : ∀ x, SixEarReaches (G:=G) F.out v 5 x →
      ∀ i, f i≠v → ¬G.Adj x (f i)) : False :=
  attachment_layers_impossible h F lo hi v hv 5 (.inl rfl) closed

/-- Four exterior neighbours suffice to exclude the shorter isolation radius. -/
theorem four_neighbours_layers_impossible {G : Graph n} (h : MinimalDensityCounterexample G)
    {f : Fin 9 → Fin n} (F : AttachmentFrame f)
    (v : Fin n) (hv : v∈labelList f) (degree : 4≤G.degreeIn F.out v)
    (closed : ∀ x, SixEarReaches (G:=G) F.out v 4 x →
      ∀ i, f i≠v → ¬G.Adj x (f i)) : False :=
  attachment_layers_impossible h F (by decide) (by decide) v hv 4 (.inr ⟨rfl,rfl,degree⟩) closed

end RamseyC11
end

section
namespace RamseyC11.K6EarCores

-- Paths and bounds for the covering subgraphs of the archived census.
private def seed0_0 : Seed :=
  ⟨⟨[0, 0, 0, 0, 1, 8], 41⟩, [(0,2), (1,2), (2,2), (3,2), (5,3), (9,3)], #[
    0, 166052975665, 234772452385, 303491928865, 375971529505, 457824355105, 517986403105, 0, 0, 728120050465, 0, 0,
    234772452370, 303491928850, 375971529490, 457824355090, 517986403090, 0, 0, 728120050450, 0, 0, 0, 303491928595,
    375971529235, 457824354835, 517986402835, 0, 0, 728120050195, 0, 0, 0, 0, 375971525140, 457824350740,
    517986398740, 0, 0, 728120046100, 0, 0, 0, 0, 0, 0, 517986333205, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 728119915030,
    0, 0, 0, 0, 0, 0, 0, 591199936855, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 663105967480, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 714090829705, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 10378310961, 14673278241, 18968245537, 23498220321, 28614021921, 32374145825, 36950065953,
    40925283105, 45507494689, 0, 0, 14673278226, 18968245522, 23498220306, 28614021906, 32374145810, 36950065938, 40925283090, 45507494674,
    0, 0, 0, 18968245523, 23498220051, 28614021651, 32374145555, 36950065683, 40925282835, 45507494419, 0, 0,
    0, 0, 23498220052, 28614021652, 32374141460, 36950061588, 40925278740, 45507490324, 0, 0, 0, 0,
    0, 0, 32374141461, 36949996053, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 40925147670, 45507490326, 0, 0, 0, 0, 0, 0, 0, 36949926231,
    41444122967, 0, 0, 0, 0, 0, 0, 0, 0, 0, 41443005816, 44630676856,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 44612802441, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 648644433, 917079889, 1185515345,
    1468638753, 1788376353, 2023383841, 2309374753, 2590327585, 2844218145, 0, 0, 917079890, 1185515346, 1468638738, 1788376338,
    2023383826, 2309374738, 2590327570, 2844218130, 0, 0, 0, 1185515347, 1468638739, 1788376339, 2023383571, 2309374483,
    2590327315, 2844217875, 0, 0, 0, 0, 1468638740, 1788376340, 2023383572, 2309370388, 2590323220, 2844217876,
    0, 0, 0, 0, 0, 0, 2023383573, 2309370389, 2590257685, 0, 0, 0,
    0, 0, 0, 0, 0, 2270442006, 2557817366, 2844217878, 0, 0, 0, 0,
    0, 0, 0, 2309366103, 2590187863, 2789417303, 0, 0, 0, 0, 0, 0,
    0, 0, 2590119288, 2788300152, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 2787202953, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩

private def seed0_1 : Seed :=
  ⟨⟨[0, 0, 0, 1, 2, 8], 41⟩, [(0,2), (1,2), (2,2), (4,2), (6,1), (8,2), (9,3)], #[
    0, 160702166065, 229421642785, 307252056865, 372211401505, 457824293665, 517986403105, 0, 663128326945, 728119005985, 0, 0,
    229421642770, 307252056850, 372211401490, 457824293650, 517986403090, 0, 663128326930, 728119005970, 0, 0, 0, 307252056595,
    372211401235, 457824293395, 517986402835, 0, 663128326675, 728119005715, 0, 0, 0, 0, 357042919540, 0,
    517986398740, 0, 663088093300, 0, 0, 0, 0, 0, 0, 457824285205, 517986333205, 0,
    663088088965, 728118997525, 0, 0, 0, 0, 0, 0, 499056478630, 0, 0, 728118931990,
    0, 0, 0, 0, 0, 0, 0, 591200985415, 663105967495, 728087339335, 0, 0,
    0, 0, 0, 0, 0, 0, 663122744440, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 714359261065, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 10378302513, 14673269793, 18968236833, 23784211233, 28613886753, 32374145825, 36950065953,
    40924238625, 45505463073, 0, 0, 14673269778, 18968236818, 23784211218, 28613886738, 32374145810, 36950065938, 40924238610, 45505463058,
    0, 0, 0, 18968236563, 23784210963, 28613886483, 32374145555, 36950065683, 40924238355, 45505462803, 0, 0,
    0, 0, 23784206868, 28613882388, 32374141460, 36950061588, 41441908852, 45505458708, 0, 0, 0, 0,
    0, 28614017557, 32374141461, 36949996053, 40924230165, 45507424789, 0, 0, 0, 0, 0, 0,
    31173478822, 0, 40924164630, 45505327638, 0, 0, 0, 0, 0, 0, 0, 36949926215,
    41445171527, 45505257799, 0, 0, 0, 0, 0, 0, 0, 0, 41444122968, 44647453816,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 44630676873, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 643331121, 911766561, 1199924001,
    1486512929, 1703363361, 2018919201, 2309374753, 2590327585, 2844082977, 0, 0, 911766546, 1199923986, 1486512914, 1703363346,
    2018919186, 2309374738, 2590327570, 2844082962, 0, 0, 0, 1199923731, 1486512659, 1703363091, 2018918931, 2309374483,
    2590327315, 2844082707, 0, 0, 0, 0, 1486512660, 1788367380, 2018914836, 2309370388, 2590323220, 2844078612,
    0, 0, 0, 0, 0, 1788376085, 2023383573, 2309370389, 2590257685, 2844213781, 0, 0,
    0, 0, 0, 0, 2018783766, 2269458966, 2555654678, 2844078614, 0, 0, 0, 0,
    0, 0, 0, 2237866311, 2555584839, 2790465863, 0, 0, 0, 0, 0, 0,
    0, 0, 2590187864, 2789417304, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 2788300169, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩

private def seed0_2 : Seed :=
  ⟨⟨[0, 0, 0, 1, 4, 8], 41⟩, [(0,2), (1,2), (2,2), (4,2), (6,3), (7,2), (9,1)], #[
    0, 160702166065, 229421642785, 307252056865, 372211401505, 457824293665, 517986403105, 581006086945, 0, 714466607905, 0, 0,
    229421642770, 307252056850, 372211401490, 457824293650, 517986403090, 581006086930, 0, 714466607890, 0, 0, 0, 307252056595,
    372211401235, 457824293395, 517986402835, 581006086675, 0, 714466607635, 0, 0, 0, 0, 357042919540, 0,
    517986398740, 0, 0, 713804847220, 0, 0, 0, 0, 0, 457824285205, 517986333205, 580946848405,
    0, 728118997525, 0, 0, 0, 0, 0, 0, 0, 580946844070, 0, 728118931990,
    0, 0, 0, 0, 0, 0, 0, 591200985415, 0, 714090830215, 0, 0,
    0, 0, 0, 0, 0, 0, 663122744440, 727295595640, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 714359261065, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 10378310705, 14673277985, 19203253025, 24032600865, 28614017825, 32374145825, 36950065953,
    40924238625, 45507433249, 0, 0, 14673277970, 19203253010, 24032600850, 28614017810, 32374145810, 36950065938, 40924238610, 45507433234,
    0, 0, 0, 19203252755, 24032600595, 28614017555, 32374145555, 36950065683, 40924238355, 45507432979, 0, 0,
    0, 0, 22035470452, 26610079860, 32374141460, 36950061588, 0, 44595255412, 0, 0, 0, 0,
    0, 28614017557, 32374141461, 36949996053, 40924230165, 45507424789, 0, 0, 0, 0, 0, 0,
    32368767510, 36308081062, 40924164630, 45507424790, 0, 0, 0, 0, 0, 0, 0, 36949926215,
    41445171527, 45455974727, 0, 0, 0, 0, 0, 0, 0, 0, 41443005560, 44630676888,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 44612798345, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 648631345, 917066785, 1185501985,
    1504068385, 1788166945, 2023047969, 2309374753, 2590327585, 2841002785, 0, 0, 917066770, 1185501970, 1504068370, 1788166930,
    2023047954, 2309374738, 2590327570, 2841002770, 0, 0, 0, 1185501715, 1504068115, 1788166675, 2023047699, 2309374483,
    2590327315, 2841002515, 0, 0, 0, 0, 1504064020, 1788162580, 2023043604, 2309370388, 2590323220, 2840998420,
    0, 0, 0, 0, 0, 1788376085, 2023383573, 2309370389, 2590257685, 2844213781, 0, 0,
    0, 0, 0, 0, 2023043606, 2303996438, 2557751830, 2840867350, 0, 0, 0, 0,
    0, 0, 0, 2303926599, 2590187847, 2840797511, 0, 0, 0, 0, 0, 0,
    0, 0, 2503087224, 2788300184, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 2789417305, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩

private def seed0_3 : Seed :=
  ⟨⟨[0, 0, 0, 1, 8, 8], 41⟩, [(0,2), (1,2), (2,2), (4,2), (5,2), (8,2), (9,3)], #[
    0, 164728697905, 233448174625, 307252056865, 372211401505, 436635910945, 517986403105, 0, 654788154145, 728119005985, 0, 0,
    233448174610, 307252056850, 372211401490, 436635910930, 517986403090, 0, 654788154130, 728119005970, 0, 0, 0, 307252056595,
    372211401235, 436635910675, 517986402835, 0, 654788153875, 728119005715, 0, 0, 0, 0, 357042919540, 425761347700,
    517986398740, 0, 0, 0, 0, 0, 0, 0, 0, 457824285205, 517986333205, 0,
    654784468645, 728118997525, 0, 0, 0, 0, 0, 0, 517985284630, 0, 654784468390, 728118931990,
    0, 0, 0, 0, 0, 0, 0, 591200985415, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 663122744440, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 714359261065, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 10109875249, 14404842529, 19203248929, 24319050529, 28614017825, 32374080289, 36950065953,
    40924238625, 45507433249, 0, 0, 14404842514, 19203248914, 24319050514, 28614017810, 32374080274, 36950065938, 40924238610, 45507433234,
    0, 0, 0, 19203248659, 24319050259, 28614017555, 32374080019, 36950065683, 40924238355, 45507432979, 0, 0,
    0, 0, 22035470452, 26329389172, 32374075924, 36950061588, 0, 0, 0, 0, 0, 0,
    0, 28614017557, 32374141461, 36949996053, 40924230165, 45507424789, 0, 0, 0, 0, 0, 0,
    32374075926, 36948947478, 40924164630, 45507424790, 0, 0, 0, 0, 0, 0, 0, 36948877639,
    41445171527, 0, 0, 0, 0, 0, 0, 0, 0, 0, 41426228344, 44647453816,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 44344362889, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 631867201, 900302657, 1200203041,
    1519940641, 1788376097, 2023379745, 2309309217, 2590327585, 2844214049, 0, 0, 900302658, 1200203026, 1519940626, 1788376082,
    2023379730, 2309309202, 2590327570, 2844214034, 0, 0, 0, 1200203027, 1519940627, 1788376083, 2023379475, 2309308947,
    2590327315, 2844213779, 0, 0, 0, 0, 1365940340, 1633327220, 2023379476, 2309304852, 2590323220, 0,
    0, 0, 0, 0, 0, 1788376085, 2023383573, 2309370389, 2590257685, 2844213781, 0, 0,
    0, 0, 0, 0, 2023379478, 2309304854, 2589209110, 2844213782, 0, 0, 0, 0,
    0, 0, 0, 2309300551, 2589139271, 2790465863, 0, 0, 0, 0, 0, 0,
    0, 0, 2589070456, 2771522680, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 2770421641, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩

private def seed0_4 : Seed :=
  ⟨⟨[0, 0, 0, 0, 8, 9], 41⟩, [(0,2), (1,2), (2,2), (3,2), (5,3), (6,2)], #[
    0, 165232137265, 233951613985, 302671090465, 389104943905, 444690940705, 517986403105, 0, 654825571105, 728121033505, 0, 0,
    233951613970, 302671090450, 389104943890, 444690940690, 517986403090, 0, 654825571090, 728121033490, 0, 0, 0, 302671090195,
    389104943635, 444690940435, 517986402835, 0, 654825570835, 728121033235, 0, 0, 0, 0, 389104939540, 444690936340,
    517986398740, 0, 654825566740, 728121029140, 0, 0, 0, 0, 0, 0, 517986333205, 0,
    0, 728120963605, 0, 0, 0, 0, 0, 0, 517985284630, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 591183159655, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 662837532280, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 709795866505, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 10327008561, 14621975841, 18916943137, 24319058721, 27793183521, 32374080289, 36350280481,
    40926266145, 45507560225, 0, 0, 14621975826, 18916943122, 24319058706, 27793183506, 32374080274, 36350280466, 40926266130, 45507560210,
    0, 0, 0, 18916943123, 24319058451, 27793183251, 32374080019, 36350280211, 40926265875, 45507559955, 0, 0,
    0, 0, 24319058452, 27793183252, 32374075924, 36350276116, 40926261780, 45507555860, 0, 0, 0, 0,
    0, 0, 32374141461, 36949996053, 40926196245, 45507555861, 0, 0, 0, 0, 0, 0,
    32374075926, 36948947478, 0, 0, 0, 0, 0, 0, 0, 0, 0, 36948877671,
    41427345767, 0, 0, 0, 0, 0, 0, 0, 0, 0, 41426228856, 44362241656,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 44344371081, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 645438033, 913873489, 1182308945,
    1519941153, 1737073953, 1990542113, 2309309217, 2590327585, 2844222241, 0, 0, 913873490, 1182308946, 1519941138, 1737073938,
    1990542098, 2309309202, 2590327570, 2844222226, 0, 0, 0, 1182308947, 1519941139, 1737073939, 1990541843, 2309308947,
    2590327315, 2844221971, 0, 0, 0, 0, 1519941140, 1737073940, 1990537748, 2309304852, 2590323220, 2844221972,
    0, 0, 0, 0, 0, 0, 2023383573, 2271490581, 2590257685, 2844221973, 0, 0,
    0, 0, 0, 0, 2023379478, 2309304854, 2589209110, 0, 0, 0, 0, 0,
    0, 0, 0, 2309300583, 2589139303, 2772640103, 0, 0, 0, 0, 0, 0,
    0, 0, 2589070968, 2771523192, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 2770429833, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩

private def seed0_5 : Seed :=
  ⟨⟨[0, 0, 1, 2, 2, 8], 41⟩, [(0,2), (1,2), (3,2), (4,2), (6,1), (8,2), (9,3)], #[
    0, 160099305265, 238532580385, 298141119265, 362565628705, 457824228385, 517986403105, 0, 663124210465, 728117957665, 0, 0,
    238532580370, 298141119250, 362565628690, 457824228370, 517986403090, 0, 663124210450, 728117957650, 0, 0, 0, 296913377395,
    361337886835, 0, 517986402835, 0, 663121643635, 0, 0, 0, 0, 0, 372211397140, 457824227860,
    517986398740, 0, 663128322580, 728117957140, 0, 0, 0, 0, 0, 457824223765, 517986333205, 0,
    663111545365, 728117953045, 0, 0, 0, 0, 0, 0, 495298316710, 0, 0, 728117887510,
    0, 0, 0, 0, 0, 0, 0, 591201050935, 663128121655, 728087404855, 0, 0,
    0, 0, 0, 0, 0, 0, 663123792760, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 714376034185, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 10378302513, 14673269793, 19489248033, 23784211233, 28613886753, 32374145825, 36950065953,
    41445507873, 45505463073, 0, 0, 14673269778, 19489248018, 23784211218, 28613886738, 32374145810, 36950065938, 41445507858, 45505463058,
    0, 0, 0, 19489247763, 23784210963, 28613886483, 32374145555, 36950065683, 41445507603, 45505462803, 0, 0,
    0, 0, 23784206868, 28613882388, 32374141460, 36950061588, 40923189780, 45505458708, 0, 0, 0, 0,
    0, 28613816853, 32374141461, 36949996053, 40923185685, 45504410133, 0, 0, 0, 0, 0, 0,
    30904977830, 0, 40923120150, 45505327638, 0, 0, 0, 0, 0, 0, 0, 36949991735,
    41445237047, 45505323319, 0, 0, 0, 0, 0, 0, 0, 0, 41445171528, 44648502136,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 44647453833, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 648643633, 931488801, 1218077473,
    1486512929, 1788363553, 2018919201, 2309374753, 2590327585, 2844082977, 0, 0, 931488786, 1218077458, 1486512914, 1788363538,
    2018919186, 2309374738, 2590327570, 2844082962, 0, 0, 0, 1218077203, 1486512659, 1788363283, 2018918931, 2309374483,
    2590327315, 2844082707, 0, 0, 0, 0, 1486512660, 1703358996, 2018914836, 2309370388, 2590323220, 2844078612,
    0, 0, 0, 0, 0, 1686581781, 2017866261, 2309370389, 2590257685, 2844013077, 0, 0,
    0, 0, 0, 0, 2018783766, 2268414486, 2555654678, 2844013078, 0, 0, 0, 0,
    0, 0, 0, 2237931831, 2555650359, 2790531383, 0, 0, 0, 0, 0, 0,
    0, 0, 2590187848, 2790465864, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 2788299913, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩

private def seed0_6 : Seed :=
  ⟨⟨[0, 0, 1, 2, 4, 8], 41⟩, [(0,1), (1,1), (3,1), (4,1), (6,1), (7,2), (8,2), (9,1)], #[
    0, 160099305265, 238532580385, 298141119265, 362565628705, 457771086625, 517986403105, 580737651745, 663124210465, 714132189985, 0, 0,
    238532580370, 298141119250, 362565628690, 457771086610, 517986403090, 580737651730, 663124210450, 714132189970, 0, 0, 0, 296913377395,
    361337886835, 457768519795, 517986402835, 0, 663121643635, 714073282675, 0, 0, 0, 0, 372211397140, 457824227860,
    517986398740, 580737651220, 663121639300, 714466603540, 0, 0, 0, 0, 0, 457824223765, 517986333205, 580695190165,
    663111545365, 728117953045, 0, 0, 0, 0, 0, 0, 516522334630, 580695185830, 0, 727267619350,
    0, 0, 0, 0, 0, 0, 0, 591201050935, 663122744455, 714466402615, 0, 0,
    0, 0, 0, 0, 0, 0, 663123792760, 727296643960, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 714180075865, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 10043884593, 14908285985, 19489248033, 23263200033, 28613825313, 32374145825, 36950065953,
    41444471585, 44654150433, 0, 0, 14908285970, 19489248018, 23263200018, 28613825298, 32374145810, 36950065938, 41444471570, 44654150418,
    0, 0, 0, 19489247763, 23263199763, 28613825043, 32374145555, 36950065683, 41441904755, 44654150163, 0, 0,
    0, 0, 24032535060, 28614013460, 32374141460, 36950061588, 40923189780, 45507367444, 0, 0, 0, 0,
    0, 28613816853, 32374141461, 36949996053, 40923185685, 45504410133, 0, 0, 0, 0, 0, 0,
    32368767510, 35485997478, 40072851990, 45504344598, 0, 0, 0, 0, 0, 0, 0, 36949991735,
    41445237047, 45456040247, 0, 0, 0, 0, 0, 0, 0, 0, 41445171528, 44630676888,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 44636254553, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 648631345, 917066785, 1185501985,
    1504068385, 1788166945, 2023047969, 2309374753, 2590327585, 2841002785, 0, 0, 917066770, 1185501970, 1504068370, 1788166930,
    2023047954, 2309374738, 2590327570, 2841002770, 0, 0, 0, 1185501715, 1504068115, 1788166675, 2023047699, 2309374483,
    2590327315, 2841002515, 0, 0, 0, 0, 1504064020, 1788162580, 2023043604, 2309370388, 2590323220, 2840998420,
    0, 0, 0, 0, 0, 1686581781, 2017866261, 2309370389, 2590257685, 2844013077, 0, 0,
    0, 0, 0, 0, 2023043606, 2303996438, 2554671638, 2840867350, 0, 0, 0, 0,
    0, 0, 0, 2303992119, 2590253367, 2840863031, 0, 0, 0, 0, 0, 0,
    0, 0, 2590187848, 2788300184, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 2789417305, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩

private def seed0_7 : Seed :=
  ⟨⟨[0, 0, 1, 4, 4, 8], 41⟩, [(0,2), (1,2), (3,2), (4,2), (6,3), (7,2), (9,1)], #[
    0, 160099305265, 238532580385, 298141119265, 362565628705, 457824228385, 517986403105, 580716762145, 0, 714383848225, 0, 0,
    238532580370, 298141119250, 362565628690, 457824228370, 517986403090, 580716762130, 0, 714383848210, 0, 0, 0, 296913377395,
    361337886835, 0, 517986402835, 0, 0, 714341652595, 0, 0, 0, 0, 372211397140, 457824227860,
    517986398740, 580737651220, 0, 714466603540, 0, 0, 0, 0, 0, 457824223765, 517986333205, 580737647125,
    0, 714198168085, 0, 0, 0, 0, 0, 0, 0, 580711958950, 0, 728117887510,
    0, 0, 0, 0, 0, 0, 0, 591201050935, 0, 714359261575, 0, 0,
    0, 0, 0, 0, 0, 0, 663123792760, 714462073720, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 714376034185, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 9775449905, 14908285985, 18968245025, 23263212321, 27189080865, 32374145825, 36950065953,
    40923190305, 44637385505, 0, 0, 14908285970, 18968245010, 23263212306, 27189080850, 32374145810, 36950065938, 40923190290, 44637385490,
    0, 0, 0, 17740503155, 22035470451, 27146885235, 32374145555, 36950065683, 0, 44595189875, 0, 0,
    0, 0, 24032535060, 28614013460, 32374141460, 36950061588, 40923189780, 45507367444, 0, 0, 0, 0,
    0, 28614013461, 32374141461, 36949996053, 40923185685, 45507363349, 0, 0, 0, 0, 0, 0,
    32368767510, 36294967830, 40923120150, 45507363350, 0, 0, 0, 0, 0, 0, 0, 36949991735,
    41445237047, 44653879607, 0, 0, 0, 0, 0, 0, 0, 0, 41444053880, 44647453848,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 44629571465, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 627741745, 896177185, 1185501985,
    1453933345, 1788166945, 2023047969, 2309374753, 2590327585, 2790867745, 0, 0, 896177170, 1185501970, 1453933330, 1788166930,
    2023047954, 2309374738, 2590327570, 2790867730, 0, 0, 0, 1185501715, 1453933075, 1788166675, 2023047699, 2309374483,
    2590327315, 2790867475, 0, 0, 0, 0, 1504064020, 1788162580, 2023043604, 2309370388, 2590323220, 2840998420,
    0, 0, 0, 0, 0, 1788097045, 2022978069, 2309370389, 2590257685, 2839949845, 0, 0,
    0, 0, 0, 0, 2022978070, 2303996438, 2557690390, 2840867350, 0, 0, 0, 0,
    0, 0, 0, 2303992119, 2590253367, 2840863031, 0, 0, 0, 0, 0, 0,
    0, 0, 2504135544, 2788299928, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 2790465865, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩

private def seed0_8 : Seed :=
  ⟨⟨[0, 0, 1, 2, 8, 8], 41⟩, [(0,2), (1,2), (3,2), (4,2), (5,2), (6,1), (8,1), (9,3)], #[
    0, 164377495345, 238532580385, 302167651105, 362565628705, 431016669985, 517986403105, 0, 663124210465, 728117957665, 0, 0,
    238532580370, 302167651090, 362565628690, 431016669970, 517986403090, 0, 663124210450, 728117957650, 0, 0, 0, 301207296115,
    361337886835, 430056314995, 517986402835, 0, 663121643635, 0, 0, 0, 0, 0, 372211397140, 436635906580,
    517986398740, 0, 654771376660, 728117957140, 0, 0, 0, 0, 0, 457824223765, 517986333205, 0,
    663111545365, 728117953045, 0, 0, 0, 0, 0, 0, 517985284630, 0, 662843109910, 728117887510,
    0, 0, 0, 0, 0, 0, 0, 591201050935, 654020256055, 728070693175, 0, 0,
    0, 0, 0, 0, 0, 0, 663123792760, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 714376034185, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 10295542833, 14908281889, 19489248033, 23263200033, 27289731873, 32374080289, 36950065953,
    40876266273, 45504418593, 0, 0, 14908281874, 19489248018, 23263200018, 27289731858, 32374080274, 36950065938, 40876266258, 45504418578,
    0, 0, 0, 19489247763, 23263199763, 27289731603, 32374080019, 36950065683, 40876266003, 45504418323, 0, 0,
    0, 0, 24319046164, 28614013460, 32374075924, 36950061588, 40923189780, 45507367444, 0, 0, 0, 0,
    0, 28613816853, 32374141461, 36949996053, 40923185685, 45504410133, 0, 0, 0, 0, 0, 0,
    32374075926, 36948947478, 40923120150, 45504344598, 0, 0, 0, 0, 0, 0, 0, 36948943159,
    41445237047, 45504340279, 0, 0, 0, 0, 0, 0, 0, 0, 41445171528, 44648502136,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 44647453833, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 631866417, 900301857, 1218073377,
    1519928097, 1788363553, 2023379745, 2309309217, 2590327585, 2844021537, 0, 0, 900301842, 1218073362, 1519928082, 1788363538,
    2023379730, 2309309202, 2590327570, 2844021522, 0, 0, 0, 1218073107, 1519927827, 1788363283, 2023379475, 2309308947,
    2590327315, 2844021267, 0, 0, 0, 0, 1519940372, 1788375828, 2023379476, 2309304852, 2590323220, 2844209684,
    0, 0, 0, 0, 0, 1686581781, 2017866261, 2309370389, 2590257685, 2844013077, 0, 0,
    0, 0, 0, 0, 2017800726, 2309304854, 2589209110, 2844013078, 0, 0, 0, 0,
    0, 0, 0, 2309300535, 2589204791, 2790531383, 0, 0, 0, 0, 0, 0,
    0, 0, 2589139272, 2790465864, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 2771522697, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩

private def seed0_9 : Seed :=
  ⟨⟨[0, 0, 1, 4, 8, 8], 41⟩, [(0,1), (1,1), (3,1), (4,1), (5,1), (7,2), (8,2), (9,1)], #[
    0, 164377495345, 238532580385, 302167651105, 362565628705, 431016669985, 517986403105, 580732490785, 654771377185, 714383848225, 0, 0,
    238532580370, 302167651090, 362565628690, 431016669970, 517986403090, 580732490770, 654771377170, 714383848210, 0, 0, 0, 301207296115,
    361337886835, 430056314995, 517986402835, 0, 0, 714341652595, 0, 0, 0, 0, 372211397140, 436635906580,
    517986398740, 580728740500, 654771376660, 728117957140, 0, 0, 0, 0, 0, 457824223765, 517986333205, 580737647125,
    654768740005, 714198168085, 0, 0, 0, 0, 0, 0, 517985284630, 580720869910, 654768739750, 709903200790,
    0, 0, 0, 0, 0, 0, 0, 591201050935, 0, 714359261575, 0, 0,
    0, 0, 0, 0, 0, 0, 663123792760, 727029257080, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 714376034185, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 9758672689, 14908281889, 18699809569, 23263212321, 27289744161, 32374080289, 36950065953,
    40923190305, 44368950049, 0, 0, 14908281874, 18699809554, 23263212306, 27289744146, 32374080274, 36950065938, 40923190290, 44368950034,
    0, 0, 0, 17739454579, 22035470451, 26329389171, 32374080019, 36950065683, 0, 44326754419, 0, 0,
    0, 0, 24319046164, 28614013460, 32374075924, 36950061588, 40923189780, 45507367444, 0, 0, 0, 0,
    0, 28614013461, 32374141461, 36949996053, 40923185685, 45507363349, 0, 0, 0, 0, 0, 0,
    32374075926, 36948947478, 40923120150, 45507363350, 0, 0, 0, 0, 0, 0, 0, 36948943159,
    41445237047, 45439328567, 0, 0, 0, 0, 0, 0, 0, 0, 41427276664, 44647453848,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 44361136009, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 643470385, 911905825, 1235637025,
    1453933345, 1705591585, 2023379745, 2309309217, 2590327585, 2839958305, 0, 0, 911905810, 1235637010, 1453933330, 1705591570,
    2023379730, 2309309202, 2590327570, 2839958290, 0, 0, 0, 1235636755, 1453933075, 1705591315, 2023379475, 2309308947,
    2590327315, 2839958035, 0, 0, 0, 0, 1519940372, 1788375828, 2023379476, 2309304852, 2590323220, 2844209684,
    0, 0, 0, 0, 0, 1788097045, 2022978069, 2309370389, 2590257685, 2839949845, 0, 0,
    0, 0, 0, 0, 2022978070, 2309304854, 2589209110, 2839884310, 0, 0, 0, 0,
    0, 0, 0, 2309300535, 2589204791, 2790531383, 0, 0, 0, 0, 0, 0,
    0, 0, 2589070200, 2771522712, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 2790465865, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩

private def seed0_10 : Seed :=
  ⟨⟨[0, 0, 1, 8, 8, 8], 41⟩, [(0,2), (1,2), (3,2), (4,2), (5,2), (8,2), (9,3)], #[
    0, 164629153585, 238532580385, 302167651105, 370618692385, 435043201825, 517986403105, 0, 654771069985, 728117957665, 0, 0,
    238532580370, 302167651090, 370618692370, 435043201810, 517986403090, 0, 654771069970, 728117957650, 0, 0, 0, 301207296115,
    369925724275, 434350233715, 517986402835, 0, 0, 0, 0, 0, 0, 0, 372211397140, 436635906580,
    517986398740, 0, 654771376660, 728117957140, 0, 0, 0, 0, 0, 432340939285, 517986333205, 0,
    654771372565, 728117953045, 0, 0, 0, 0, 0, 0, 517985284630, 0, 654770323990, 728117887510,
    0, 0, 0, 0, 0, 0, 0, 591201050935, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 663123792760, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 714376034185, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 10010330929, 14908281889, 18699809569, 22726341409, 27021308705, 32374080289, 36950065953,
    40923145249, 45507367969, 0, 0, 14908281874, 18699809554, 22726341394, 27021308690, 32374080274, 36950065938, 40923145234, 45507367954,
    0, 0, 0, 17739454579, 22033373299, 26328340595, 32374080019, 36950065683, 0, 0, 0, 0,
    0, 0, 24319046164, 28614013460, 32374075924, 36950061588, 40923189780, 45507367444, 0, 0, 0, 0,
    0, 28614013461, 32374010389, 36949996053, 40923185685, 45507363349, 0, 0, 0, 0, 0, 0,
    32374010390, 36948947478, 40923120150, 45507363350, 0, 0, 0, 0, 0, 0, 0, 36948943159,
    41445237047, 0, 0, 0, 0, 0, 0, 0, 0, 0, 41427276664, 44648502136,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 44361136009, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 615089969, 931767329, 1251504929,
    1519940385, 1788375841, 2023375649, 2309309217, 2590327585, 2844210209, 0, 0, 931767314, 1251504914, 1519940370, 1788375826,
    2023375634, 2309309202, 2590327570, 2844210194, 0, 0, 0, 1096456307, 1363843187, 1632278643, 2023375379, 2309308947,
    2590327315, 0, 0, 0, 0, 0, 1519940372, 1788375828, 2023379476, 2309304852, 2590323220, 2844209684,
    0, 0, 0, 0, 0, 1788375829, 2023375381, 2309239317, 2590257685, 2844209685, 0, 0,
    0, 0, 0, 0, 2023375382, 2309239318, 2589209110, 2844209686, 0, 0, 0, 0,
    0, 0, 0, 2309234999, 2589204791, 2790531383, 0, 0, 0, 0, 0, 0,
    0, 0, 2588021624, 2772571000, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 2753640329, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩

private def seed0_11 : Seed :=
  ⟨⟨[0, 1, 2, 2, 2, 8], 41⟩, [(0,2), (2,2), (3,2), (4,2), (6,1), (8,2), (9,3)], #[
    0, 169813103665, 228818781985, 297269823265, 361694332705, 457824162865, 517986403105, 0, 663123887905, 728116909105, 0, 0,
    228730771570, 297181812850, 361606322290, 0, 517986403090, 0, 663123736690, 0, 0, 0, 0, 298141118995,
    362565628435, 457824162835, 517986402835, 0, 663124210195, 728116909075, 0, 0, 0, 0, 358270661140, 457824162580,
    517986398740, 0, 663123161620, 728116908820, 0, 0, 0, 0, 0, 457824158485, 517986333205, 0,
    663106384405, 728116904725, 0, 0, 0, 0, 0, 0, 491036838310, 0, 0, 728116839190,
    0, 0, 0, 0, 0, 0, 0, 591201055015, 663128125735, 728087408935, 0, 0,
    0, 0, 0, 0, 0, 0, 663123858040, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 714377078665, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 10378302513, 15194280993, 19489248033, 23784211233, 28613886753, 32374145825, 36950065953,
    41445507873, 45505463073, 0, 0, 15194280978, 19489248018, 23784211218, 28613886738, 32374145810, 36950065938, 41445507858, 45505463058,
    0, 0, 0, 19489247763, 23784210963, 28613886483, 32374145555, 36950065683, 41445507603, 45505462803, 0, 0,
    0, 0, 23784206868, 28613882388, 32374141460, 36950061588, 41445503508, 45505458708, 0, 0, 0, 0,
    0, 28613816853, 32374141461, 36949996053, 41444454933, 45504410133, 0, 0, 0, 0, 0, 0,
    30670031270, 0, 40922071830, 45505327638, 0, 0, 0, 0, 0, 0, 0, 36949995815,
    41445241127, 45505327399, 0, 0, 0, 0, 0, 0, 0, 0, 41445237048, 44648567416,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 44648502153, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 663053361, 949642273, 1218077473,
    1486512929, 1788363553, 2018919201, 2309374753, 2590327585, 2844082977, 0, 0, 949642258, 1218077458, 1486512914, 1788363538,
    2018919186, 2309374738, 2590327570, 2844082962, 0, 0, 0, 1218077203, 1486512659, 1788363283, 2018918931, 2309374483,
    2590327315, 2844082707, 0, 0, 0, 0, 1486512660, 1788359188, 2018914836, 2309370388, 2590323220, 2844078612,
    0, 0, 0, 0, 0, 1788359189, 2017866261, 2309370389, 2590257685, 2844013077, 0, 0,
    0, 0, 0, 0, 2018783766, 2267366166, 2555654678, 2844013078, 0, 0, 0, 0,
    0, 0, 0, 2237935911, 2555654439, 2790535463, 0, 0, 0, 0, 0, 0,
    0, 0, 2590253368, 2790531384, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 2789348233, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩

private def seed0_12 : Seed :=
  ⟨⟨[0, 1, 2, 2, 4, 8], 41⟩, [(0,1), (2,1), (3,1), (4,1), (6,1), (7,2), (8,2), (9,1)], #[
    0, 169813103665, 228818781985, 297269823265, 361694332705, 457770764065, 517986403105, 580469216305, 663123887905, 714094511905, 0, 0,
    228730771570, 297181812850, 361606322290, 457770612850, 517986403090, 0, 663123736690, 714090059890, 0, 0, 0, 298141118995,
    362565628435, 457771086355, 517986402835, 580469216275, 663124210195, 714132189715, 0, 0, 0, 0, 358270661140, 457770037780,
    517986398740, 580469216020, 663123161620, 713863754260, 0, 0, 0, 0, 0, 457824158485, 517986333205, 580427803285,
    663106384405, 728116904725, 0, 0, 0, 0, 0, 0, 516522334630, 580427798950, 0, 727262458390,
    0, 0, 0, 0, 0, 0, 0, 591201055015, 663124193575, 714466406695, 0, 0,
    0, 0, 0, 0, 0, 0, 663123858040, 727296709240, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 714097500505, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 10612991025, 15194280993, 19489248033, 23263200033, 28613825313, 32374145825, 36950065953,
    41445262113, 44654150433, 0, 0, 15194280978, 19489248018, 23263200018, 28613825298, 32374145810, 36950065938, 41445262098, 44654150418,
    0, 0, 0, 19489247763, 23263199763, 28613825043, 32374145555, 36950065683, 41444471315, 44654150163, 0, 0,
    0, 0, 23263195668, 28613759508, 32374141460, 36950061588, 41443422740, 44654146068, 0, 0, 0, 0,
    0, 28613816853, 32374141461, 36949996053, 41444454933, 45504410133, 0, 0, 0, 0, 0, 0,
    32368767510, 35485997478, 40067691030, 45504344598, 0, 0, 0, 0, 0, 0, 0, 36949995815,
    41445241127, 45456044327, 0, 0, 0, 0, 0, 0, 0, 0, 41445237048, 44630676888,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 44635988313, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 648631345, 917066785, 1185501985,
    1504068385, 1788166945, 2023047969, 2309374753, 2590327585, 2841002785, 0, 0, 917066770, 1185501970, 1504068370, 1788166930,
    2023047954, 2309374738, 2590327570, 2841002770, 0, 0, 0, 1185501715, 1504068115, 1788166675, 2023047699, 2309374483,
    2590327315, 2841002515, 0, 0, 0, 0, 1504064020, 1788162580, 2023043604, 2309370388, 2590323220, 2840998420,
    0, 0, 0, 0, 0, 1788359189, 2017866261, 2309370389, 2590257685, 2844013077, 0, 0,
    0, 0, 0, 0, 2023043606, 2303996438, 2554671638, 2840867350, 0, 0, 0, 0,
    0, 0, 0, 2303996199, 2590257447, 2840867111, 0, 0, 0, 0, 0, 0,
    0, 0, 2590253368, 2788300184, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 2789417305, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩

private def seed0_13 : Seed :=
  ⟨⟨[0, 1, 2, 4, 4, 8], 41⟩, [(0,1), (2,1), (3,1), (4,1), (6,1), (7,2), (8,2), (9,1)], #[
    0, 169813103665, 228818781985, 297269823265, 361694332705, 457770764065, 517986403105, 580448326705, 663123887905, 714361898785, 0, 0,
    228730771570, 297181812850, 361606322290, 457770612850, 517986403090, 0, 663123736690, 714358429810, 0, 0, 0, 298141118995,
    362565628435, 457824162835, 517986402835, 580448326675, 663123732355, 714383847955, 0, 0, 0, 0, 358270661140, 457770037780,
    517986398740, 580469216020, 663123161620, 713863754260, 0, 0, 0, 0, 0, 457753260565, 517986333205, 580469211925,
    663106384405, 713846977045, 0, 0, 0, 0, 0, 0, 516287449510, 580444572070, 0, 727262458390,
    0, 0, 0, 0, 0, 0, 0, 591201055015, 663123792775, 714383831335, 0, 0,
    0, 0, 0, 0, 0, 0, 663123858040, 714462139000, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 714365935945, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 10612991025, 15194280993, 18633818913, 22660350753, 28613760033, 32374145825, 36950065953,
    41444149025, 44648989473, 0, 0, 15194280978, 18633818898, 22660350738, 28613760018, 32374145810, 36950065938, 41443997810, 44648989458,
    0, 0, 0, 18968244755, 23263212051, 27189080595, 32374145555, 36950065683, 40922141715, 44637385235, 0, 0,
    0, 0, 23263195668, 28613759508, 32374141460, 36950061588, 41443422740, 44654146068, 0, 0, 0, 0,
    0, 28613755413, 32374141461, 36949996053, 41443422741, 44637368853, 0, 0, 0, 0, 0, 0,
    32368767510, 36278190870, 40067691030, 45503300118, 0, 0, 0, 0, 0, 0, 0, 36949995815,
    41445241127, 44653883687, 0, 0, 0, 0, 0, 0, 0, 0, 41445237048, 44647453848,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 44619473225, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 627741745, 896177185, 1185501985,
    1453933345, 1788166945, 2023047969, 2309374753, 2590327585, 2790867745, 0, 0, 896177170, 1185501970, 1453933330, 1788166930,
    2023047954, 2309374738, 2590327570, 2790867730, 0, 0, 0, 1185501715, 1453933075, 1788166675, 2023047699, 2309374483,
    2590327315, 2790867475, 0, 0, 0, 0, 1504064020, 1788162580, 2023043604, 2309370388, 2590323220, 2840998420,
    0, 0, 0, 0, 0, 1788097045, 2022978069, 2309370389, 2590257685, 2839949845, 0, 0,
    0, 0, 0, 0, 2022978070, 2303996438, 2553627158, 2840867350, 0, 0, 0, 0,
    0, 0, 0, 2303996199, 2590257447, 2840867111, 0, 0, 0, 0, 0, 0,
    0, 0, 2590253368, 2788299928, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 2790465865, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩

private def seed0_14 : Seed :=
  ⟨⟨[0, 1, 4, 4, 4, 8], 41⟩, [(0,2), (2,2), (3,2), (4,2), (6,3), (7,2), (9,1)], #[
    0, 169813103665, 228818781985, 297269823265, 361694332705, 457824162865, 517986403105, 580448326705, 0, 714377627425, 0, 0,
    228730771570, 297181812850, 361606322290, 0, 517986403090, 0, 0, 714375141490, 0, 0, 0, 298141118995,
    362565628435, 457824162835, 517986402835, 580448326675, 0, 714383847955, 0, 0, 0, 0, 358270661140, 457824162580,
    517986398740, 580448326420, 0, 714367070740, 0, 0, 0, 0, 0, 457824158485, 517986333205, 580431549205,
    0, 714098635285, 0, 0, 0, 0, 0, 0, 0, 580445616550, 0, 728116839190,
    0, 0, 0, 0, 0, 0, 0, 591201055015, 0, 714376034695, 0, 0,
    0, 0, 0, 0, 0, 0, 663123858040, 714383495800, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 714377078665, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 10612991025, 14070417185, 18096949025, 22391916321, 27182860065, 32374145825, 36950065953,
    40922141745, 44631164705, 0, 0, 13982406770, 18008938610, 22303905906, 27180374130, 32374145810, 36950065938, 0, 44628678770,
    0, 0, 0, 18968244755, 23263212051, 27189080595, 32374145555, 36950065683, 40922141715, 44637385235, 0, 0,
    0, 0, 23263212052, 27172303380, 32374141460, 36950061588, 40922141460, 44620608020, 0, 0, 0, 0,
    0, 26903867925, 32374141461, 36949996053, 40922137365, 44620608021, 0, 0, 0, 0, 0, 0,
    32368767510, 36277883670, 40922071830, 45507298070, 0, 0, 0, 0, 0, 0, 0, 36949995815,
    41445241127, 44648968487, 0, 0, 0, 0, 0, 0, 0, 0, 41444119160, 44648502168,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 44630615945, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 627741745, 896177185, 1164612385,
    1416270625, 1788166945, 2023047969, 2309374753, 2590327585, 2790560545, 0, 0, 896177170, 1164612370, 1416270610, 1788166930,
    2023047954, 2309374738, 2590327570, 2790560530, 0, 0, 0, 1185501715, 1453933075, 1788166675, 2023047699, 2309374483,
    2590327315, 2790867475, 0, 0, 0, 0, 1453928980, 1788162580, 2023043604, 2309370388, 2590323220, 2790863380,
    0, 0, 0, 0, 0, 1788097045, 2022978069, 2309370389, 2590257685, 2789814805, 0, 0,
    0, 0, 0, 0, 2022978070, 2303996438, 2557625110, 2840867350, 0, 0, 0, 0,
    0, 0, 0, 2303996199, 2590257447, 2789814567, 0, 0, 0, 0, 0, 0,
    0, 0, 2504200824, 2789348248, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 2790531385, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩

private def seed0_15 : Seed :=
  ⟨⟨[0, 1, 2, 2, 8, 8], 41⟩, [(0,2), (2,2), (3,2), (4,2), (5,2), (6,1), (8,1), (9,3)], #[
    0, 169813103665, 233096972065, 301548013345, 361694332705, 430397032225, 517986403105, 0, 663123887905, 728116909105, 0, 0,
    233024690290, 301475731570, 361606322290, 430324750450, 517986403090, 0, 663123736690, 0, 0, 0, 0, 302167650835,
    362565628435, 431016669715, 517986402835, 0, 663124210195, 728116909075, 0, 0, 0, 0, 358270661140, 426721702420,
    517986398740, 0, 663123161620, 728116908820, 0, 0, 0, 0, 0, 457824158485, 517986333205, 0,
    663106384405, 728116904725, 0, 0, 0, 0, 0, 0, 517985284630, 0, 662837948950, 728116839190,
    0, 0, 0, 0, 0, 0, 0, 591201055015, 654020260135, 728070697255, 0, 0,
    0, 0, 0, 0, 0, 0, 663123858040, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 714377078665, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 10613314609, 15194280993, 19489248033, 23263200033, 27289731873, 32374080289, 36950065953,
    40876266273, 45504418593, 0, 0, 15194280978, 19489248018, 23263200018, 27289731858, 32374080274, 36950065938, 40876266258, 45504418578,
    0, 0, 0, 19489247763, 23263199763, 27289731603, 32374080019, 36950065683, 40876266003, 45504418323, 0, 0,
    0, 0, 23263195668, 27289727508, 32374075924, 36950061588, 40859488788, 45503369748, 0, 0, 0, 0,
    0, 28613816853, 32374141461, 36949996053, 41444454933, 45504410133, 0, 0, 0, 0, 0, 0,
    32374075926, 36948947478, 41427677718, 45504344598, 0, 0, 0, 0, 0, 0, 0, 36948947239,
    41445241127, 45504344359, 0, 0, 0, 0, 0, 0, 0, 0, 41445237048, 44648567416,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 44648502153, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 631866417, 949638177, 1218073377,
    1519928097, 1788363553, 2023379745, 2309309217, 2590327585, 2844021537, 0, 0, 949638162, 1218073362, 1519928082, 1788363538,
    2023379730, 2309309202, 2590327570, 2844021522, 0, 0, 0, 1218073107, 1519927827, 1788363283, 2023379475, 2309308947,
    2590327315, 2844021267, 0, 0, 0, 0, 1519923732, 1788359188, 2023379476, 2309304852, 2590323220, 2843955732,
    0, 0, 0, 0, 0, 1788359189, 2017866261, 2309370389, 2590257685, 2844013077, 0, 0,
    0, 0, 0, 0, 2017800726, 2309304854, 2589209110, 2844013078, 0, 0, 0, 0,
    0, 0, 0, 2309304615, 2589208871, 2790535463, 0, 0, 0, 0, 0, 0,
    0, 0, 2589204792, 2790531384, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 2772571017, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩

private def seed0_16 : Seed :=
  ⟨⟨[0, 1, 2, 4, 8, 8], 41⟩, [(0,1), (2,1), (3,1), (4,1), (5,1), (6,1), (7,2), (8,1), (9,1)], #[
    0, 169813103665, 233096972065, 301548013345, 361694332705, 430397032225, 517986403105, 580464055345, 663123887905, 714361898785, 0, 0,
    233024690290, 301475731570, 361606322290, 430324750450, 517986403090, 0, 663123736690, 714358429810, 0, 0, 0, 302167650835,
    362565628435, 431016669715, 517986402835, 580464055315, 654754599955, 714383847955, 0, 0, 0, 0, 358270661140, 426721702420,
    517986398740, 580461353620, 663123161620, 728116908820, 0, 0, 0, 0, 0, 457753260565, 517986333205, 580469211925,
    663106384405, 713846977045, 0, 0, 0, 0, 0, 0, 517985284630, 580452434710, 662837948950, 709552009750,
    0, 0, 0, 0, 0, 0, 0, 591201055015, 653751828775, 714383831335, 0, 0,
    0, 0, 0, 0, 0, 0, 663123858040, 727029322360, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 714365935945, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 10613314609, 15194280993, 18885477153, 22660350753, 26938540833, 32374080289, 36950065953,
    40859489313, 44648989473, 0, 0, 15194280978, 18885477138, 22660350738, 26938540818, 32374080274, 36950065938, 40859489298, 44648989458,
    0, 0, 0, 18699809299, 23263212051, 27289743891, 32374080019, 36950065683, 40922141715, 44368949779, 0, 0,
    0, 0, 23263195668, 27289727508, 32374075924, 36950061588, 40859488788, 45503369748, 0, 0, 0, 0,
    0, 28613755413, 32374141461, 36949996053, 41443422741, 44637368853, 0, 0, 0, 0, 0, 0,
    32374075926, 36948947478, 41426645526, 44368933398, 0, 0, 0, 0, 0, 0, 0, 36948947239,
    41445241127, 45439332647, 0, 0, 0, 0, 0, 0, 0, 0, 41445237048, 44647453848,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 44351037769, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 643470385, 911905825, 1235637025,
    1453933345, 1705591585, 2023379745, 2309309217, 2590327585, 2839958305, 0, 0, 911905810, 1235637010, 1453933330, 1705591570,
    2023379730, 2309309202, 2590327570, 2839958290, 0, 0, 0, 1235636755, 1453933075, 1705591315, 2023379475, 2309308947,
    2590327315, 2839958035, 0, 0, 0, 0, 1519923732, 1788359188, 2023379476, 2309304852, 2590323220, 2843955732,
    0, 0, 0, 0, 0, 1788097045, 2022978069, 2309370389, 2590257685, 2839949845, 0, 0,
    0, 0, 0, 0, 2022978070, 2309304854, 2589209110, 2839884310, 0, 0, 0, 0,
    0, 0, 0, 2309304615, 2589208871, 2790535463, 0, 0, 0, 0, 0, 0,
    0, 0, 2589204792, 2771522712, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 2790465865, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩

private def seed0_17 : Seed :=
  ⟨⟨[0, 1, 4, 4, 8, 8], 41⟩, [(0,1), (2,1), (3,1), (4,1), (5,1), (7,2), (8,2), (9,1)], #[
    0, 169813103665, 233096972065, 301548013345, 361694332705, 430397032225, 517986403105, 580464055345, 654754599985, 714377627425, 0, 0,
    233024690290, 301475731570, 361606322290, 430324750450, 517986403090, 0, 0, 714375141490, 0, 0, 0, 302167650835,
    362565628435, 431016669715, 517986402835, 580464055315, 654754599955, 714383847955, 0, 0, 0, 0, 358270661140, 426721702420,
    517986398740, 580464055060, 654754599700, 714367070740, 0, 0, 0, 0, 0, 457824158485, 517986333205, 580431549205,
    654752028325, 714098635285, 0, 0, 0, 0, 0, 0, 517985284630, 580430500630, 654752028070, 709803667990,
    0, 0, 0, 0, 0, 0, 0, 591201055015, 0, 714376034695, 0, 0,
    0, 0, 0, 0, 0, 0, 663123858040, 714383495800, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 714377078665, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 10613314609, 14053639969, 18080171809, 22391916321, 26670106401, 32374080289, 36950065953,
    40922141745, 44362729249, 0, 0, 13981358194, 18007890034, 22303905906, 26597824626, 32374080274, 36950065938, 0, 44360243314,
    0, 0, 0, 18699809299, 23263212051, 27289743891, 32374080019, 36950065683, 40922141715, 44368949779, 0, 0,
    0, 0, 23263212052, 27289743892, 32374075924, 36950061588, 40922141460, 44352172564, 0, 0, 0, 0,
    0, 26903867925, 32374141461, 36949996053, 40922137365, 44620608021, 0, 0, 0, 0, 0, 0,
    32374075926, 36948947478, 40922071830, 44352172566, 0, 0, 0, 0, 0, 0, 0, 36948947239,
    41445241127, 44648968487, 0, 0, 0, 0, 0, 0, 0, 0, 41427341944, 44648502168,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 44362180489, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 643470385, 911905825, 1180341025,
    1416270625, 1683657505, 2023379745, 2309309217, 2590327585, 2790560545, 0, 0, 911905810, 1180341010, 1416270610, 1683657490,
    2023379730, 2309309202, 2590327570, 2790560530, 0, 0, 0, 1235636755, 1453933075, 1705591315, 2023379475, 2309308947,
    2590327315, 2839958035, 0, 0, 0, 0, 1453928980, 1705587220, 2023379476, 2309304852, 2590323220, 2838909460,
    0, 0, 0, 0, 0, 1788097045, 2022978069, 2309370389, 2590257685, 2789814805, 0, 0,
    0, 0, 0, 0, 2022978070, 2309304854, 2589209110, 2773037590, 0, 0, 0, 0,
    0, 0, 0, 2309304615, 2589208871, 2773037351, 0, 0, 0, 0, 0, 0,
    0, 0, 2589135480, 2772571032, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 2790531385, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩

private def seed0_18 : Seed :=
  ⟨⟨[0, 1, 2, 8, 8, 8], 41⟩, [(0,2), (2,2), (3,2), (4,2), (5,2), (6,1), (8,1), (9,3)], #[
    0, 169813103665, 233348630305, 301548013345, 370250712865, 434675222305, 517986403105, 0, 663123887905, 728116909105, 0, 0,
    233292077170, 301475731570, 370194159730, 434618669170, 517986403090, 0, 663123736690, 0, 0, 0, 0, 302167650835,
    370618692115, 435043201555, 517986402835, 0, 654754599955, 728116909075, 0, 0, 0, 0, 358270661140, 426721702420,
    517986398740, 0, 663123161620, 728116908820, 0, 0, 0, 0, 0, 426453266965, 517986333205, 0,
    663106384405, 728116904725, 0, 0, 0, 0, 0, 0, 517985284630, 0, 662837948950, 728116839190,
    0, 0, 0, 0, 0, 0, 0, 591201055015, 653746913575, 728053924135, 0, 0,
    0, 0, 0, 0, 0, 0, 663123858040, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 714377078665, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 10613314609, 15194280993, 18885477153, 23163667233, 27190199073, 32374080289, 36950065953,
    40859182113, 45503370273, 0, 0, 15194280978, 18885477138, 23163667218, 27190199058, 32374080274, 36950065938, 40859182098, 45503370258,
    0, 0, 0, 18699809299, 22726341139, 27021308435, 32374080019, 36950065683, 40922141715, 45507302419, 0, 0,
    0, 0, 23263195668, 27289727508, 32374075924, 36950061588, 40859488788, 45503369748, 0, 0, 0, 0,
    0, 27021292053, 32374010389, 36949996053, 40859484693, 45503365653, 0, 0, 0, 0, 0, 0,
    32374010390, 36948947478, 40858436118, 45503300118, 0, 0, 0, 0, 0, 0, 0, 36948947239,
    41445241127, 45503299879, 0, 0, 0, 0, 0, 0, 0, 0, 41445237048, 44648567416,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 44648502153, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 663331889, 949638177, 1168737057,
    1420395297, 1688830753, 2023375649, 2309309217, 2590327585, 2843956257, 0, 0, 949638162, 1168737042, 1420395282, 1688830738,
    2023375634, 2309309202, 2590327570, 2843956242, 0, 0, 0, 1251504659, 1519940115, 1788375571, 2023375379, 2309308947,
    2590327315, 2844206099, 0, 0, 0, 0, 1519923732, 1788359188, 2023379476, 2309304852, 2590323220, 2843955732,
    0, 0, 0, 0, 0, 1788359189, 2023375381, 2309239317, 2590257685, 2843951637, 0, 0,
    0, 0, 0, 0, 2023375382, 2309239318, 2589209110, 2843951638, 0, 0, 0, 0,
    0, 0, 0, 2309239079, 2589208871, 2790535463, 0, 0, 0, 0, 0, 0,
    0, 0, 2589204792, 2790531384, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 2772571017, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩

private def seed0_19 : Seed :=
  ⟨⟨[0, 1, 4, 8, 8, 8], 41⟩, [(0,1), (2,1), (3,1), (4,1), (5,1), (7,2), (8,2), (9,1)], #[
    0, 169813103665, 233348630305, 301548013345, 370250712865, 434675222305, 517986403105, 580463667505, 654754599985, 714377627425, 0, 0,
    233292077170, 301475731570, 370194159730, 434618669170, 517986403090, 0, 0, 714375141490, 0, 0, 0, 302167650835,
    370618692115, 435043201555, 517986402835, 580463446675, 654754599955, 728116909075, 0, 0, 0, 0, 358270661140, 426721702420,
    517986398740, 580464055060, 654754599700, 714367070740, 0, 0, 0, 0, 0, 426453266965, 517986333205, 580463006485,
    654754595605, 714098635285, 0, 0, 0, 0, 0, 0, 517985284630, 580446229270, 654753547030, 709803667990,
    0, 0, 0, 0, 0, 0, 0, 591201055015, 0, 714376034695, 0, 0,
    0, 0, 0, 0, 0, 0, 663123858040, 726760952440, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 714377078665, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 10613314609, 14305298209, 18080171809, 22358361889, 26653329185, 32374080289, 36950065953,
    40922141745, 44362729249, 0, 0, 14248745074, 18007890034, 22301808754, 26596776050, 32374080274, 36950065938, 0, 44360243314,
    0, 0, 0, 18699809299, 22726341139, 27021308435, 32374080019, 36950065683, 40922141715, 45507302419, 0, 0,
    0, 0, 23263212052, 27289743892, 32374075924, 36950061588, 40922141460, 44352172564, 0, 0, 0, 0,
    0, 27021308437, 32374010389, 36949996053, 40922137365, 44083737109, 0, 0, 0, 0, 0, 0,
    32374010390, 36948947478, 40922071830, 44083737110, 0, 0, 0, 0, 0, 0, 0, 36948947239,
    41445241127, 45422559527, 0, 0, 0, 0, 0, 0, 0, 0, 41427341944, 44648502168,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 44362180489, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 663331889, 967201825, 1180341025,
    1447727905, 1699386145, 2023375649, 2309309217, 2590327585, 2838909985, 0, 0, 967201810, 1180341010, 1447727890, 1699386130,
    2023375634, 2309309202, 2590327570, 2838909970, 0, 0, 0, 1251504659, 1519940115, 1788375571, 2023375379, 2309308947,
    2590327315, 2844206099, 0, 0, 0, 0, 1453928980, 1705587220, 2023379476, 2309304852, 2590323220, 2838909460,
    0, 0, 0, 0, 0, 1688810005, 2023375381, 2309239317, 2590257685, 2838905365, 0, 0,
    0, 0, 0, 0, 2023375382, 2309239318, 2589209110, 2838839830, 0, 0, 0, 0,
    0, 0, 0, 2309239079, 2589208871, 2790535463, 0, 0, 0, 0, 0, 0,
    0, 0, 2588086904, 2772571032, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 2790531385, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩

private def seed0_20 : Seed :=
  ⟨⟨[0, 1, 8, 8, 8, 8], 41⟩, [(0,2), (2,2), (3,2), (4,2), (5,2), (8,2), (9,3)], #[
    0, 169813103665, 233348630305, 302051329825, 370502371105, 434926880545, 517986403105, 0, 654754599985, 728116909105, 0, 0,
    233292077170, 302010505330, 370461546610, 434886056050, 517986403090, 0, 0, 0, 0, 0, 0, 302167650835,
    370618692115, 435043201555, 517986402835, 0, 654754599955, 728116909075, 0, 0, 0, 0, 370350256660, 434774766100,
    517986398740, 0, 654754599700, 728116908820, 0, 0, 0, 0, 0, 430479798805, 517986333205, 0,
    654754595605, 728116904725, 0, 0, 0, 0, 0, 0, 517985284630, 0, 654753547030, 728116839190,
    0, 0, 0, 0, 0, 0, 0, 591201055015, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 663123858040, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 714377078665, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 10613314609, 14305298209, 18583488289, 22610020129, 26904987425, 32374080289, 36950065953,
    40922141745, 45507302449, 0, 0, 14248745074, 18542663794, 22569195634, 26864162930, 32374080274, 36950065938, 0, 0,
    0, 0, 0, 18699809299, 22726341139, 27021308435, 32374080019, 36950065683, 40922141715, 45507302419, 0, 0,
    0, 0, 22457905684, 26752872980, 32374075924, 36950061588, 40922141460, 45507302164, 0, 0, 0, 0,
    0, 26752872981, 32374010389, 36949996053, 40922137365, 45507298069, 0, 0, 0, 0, 0, 0,
    32374010390, 36948947478, 40922071830, 45507298070, 0, 0, 0, 0, 0, 0, 0, 36948947239,
    41445241127, 0, 0, 0, 0, 0, 0, 0, 0, 0, 41427341944, 44648567416,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 44362180489, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 663331889, 883525409, 1135183649,
    1403619105, 1672054561, 2023375649, 2309309217, 2590327585, 2844206129, 0, 0, 826972274, 1094359154, 1362794610, 1631230066,
    2023375634, 2309309202, 2590327570, 0, 0, 0, 0, 1251504659, 1519940115, 1788375571, 2023375379, 2309308947,
    2590327315, 2844206099, 0, 0, 0, 0, 1519940116, 1788375572, 2023371284, 2309304852, 2590323220, 2844205844,
    0, 0, 0, 0, 0, 1788375573, 2023371285, 2309239317, 2590257685, 2844205845, 0, 0,
    0, 0, 0, 0, 2023371286, 2309239318, 2589209110, 2844205846, 0, 0, 0, 0,
    0, 0, 0, 2309239079, 2589208871, 2790535463, 0, 0, 0, 0, 0, 0,
    0, 0, 2588086904, 2772636280, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 2754684809, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩

private def seed0_21 : Seed :=
  ⟨⟨[0, 0, 0, 0, 1, 15], 41⟩, [(0,1), (1,1), (2,1), (3,1), (7,3), (8,3), (9,1)], #[
    0, 166052975665, 234772452385, 303491928865, 375971529505, 457824355105, 517986403105, 591203222305, 663177478945, 728121033505, 0, 0,
    234772452370, 303491928850, 375971529490, 457824355090, 517986403090, 591203222290, 663177478930, 728121033490, 0, 0, 0, 303491928595,
    375971529235, 457824354835, 517986402835, 591203222035, 663177478675, 728121033235, 0, 0, 0, 0, 375971525140, 457824350740,
    517986398740, 591203217940, 663177474580, 728121029140, 0, 0, 0, 0, 0, 0, 517986333205, 0,
    0, 728120963605, 0, 0, 0, 0, 0, 0, 0, 0, 0, 728119915030,
    0, 0, 0, 0, 0, 0, 0, 591199936855, 0, 728102019415, 0, 0,
    0, 0, 0, 0, 0, 0, 663105967480, 727530476920, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 714090829705, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 10360411185, 14655378465, 18950345505, 23497949985, 28327625505, 32369885985, 36950065953,
    40926266145, 45506446113, 0, 0, 14655378450, 18950345490, 23497949970, 28327625490, 32369885970, 36950065938, 40926266130, 45506446098,
    0, 0, 0, 18950345235, 23497949715, 28327625235, 32369885715, 36950065683, 40926265875, 45506445843, 0, 0,
    0, 0, 23497945620, 28327621140, 32369881620, 36950061588, 40926261780, 45506441748, 0, 0, 0, 0,
    0, 0, 32369816085, 36949996053, 40926196245, 45506376213, 0, 0, 0, 0, 0, 0,
    0, 0, 40925147670, 45507490326, 0, 0, 0, 0, 0, 0, 0, 36880720215,
    41444122967, 45470654807, 0, 0, 0, 0, 0, 0, 0, 0, 40335709560, 44630676856,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 44612802441, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 646403121, 914838561, 1183273761,
    1468416801, 1752515361, 2019902241, 2305114913, 2590327585, 2841985825, 0, 0, 914838546, 1183273746, 1468416786, 1752515346,
    2019902226, 2305114898, 2590327570, 2841985810, 0, 0, 0, 1183273491, 1468416531, 1752515091, 2019901971, 2305114643,
    2590327315, 2841985555, 0, 0, 0, 0, 1468412436, 1752510996, 2019897876, 2305110548, 2590323220, 2841981460,
    0, 0, 0, 0, 0, 0, 2019832341, 2305045013, 2590257685, 2841915925, 0, 0,
    0, 0, 0, 0, 0, 2270442006, 2557817366, 2844217878, 0, 0, 0, 0,
    0, 0, 0, 2252546391, 2520981847, 2789417303, 0, 0, 0, 0, 0, 0,
    0, 0, 2519864696, 2788300152, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 2787202953, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩

private def seed0_22 : Seed :=
  ⟨⟨[0, 0, 0, 0, 8, 15], 41⟩, [(0,1), (1,1), (2,1), (3,1), (6,1), (8,3), (9,3)], #[
    0, 165232137265, 233951613985, 302671090465, 389104943905, 444690940705, 517168513825, 581593023265, 654825571105, 728121033505, 0, 0,
    233951613970, 302671090450, 389104943890, 444690940690, 517168513810, 581593023250, 654825571090, 728121033490, 0, 0, 0, 302671090195,
    389104943635, 444690940435, 517168513555, 581593022995, 654825570835, 728121033235, 0, 0, 0, 0, 389104939540, 444690936340,
    517168509460, 581593018900, 654825566740, 728121029140, 0, 0, 0, 0, 0, 0, 517986333205, 0,
    0, 728120963605, 0, 0, 0, 0, 0, 0, 517985284630, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 591183159655, 662837532295, 709795867015, 0, 0,
    0, 0, 0, 0, 0, 0, 662837532280, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 709795866505, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 10344879153, 14639846433, 18934813473, 24318984993, 28079112993, 31837209377, 36132176673,
    40913683233, 45506446113, 0, 0, 14639846418, 18934813458, 24318984978, 28079112978, 31837209362, 36132176658, 40913683218, 45506446098,
    0, 0, 0, 18934813203, 24318984723, 28079112723, 31837209107, 36132176403, 40913682963, 45506445843, 0, 0,
    0, 0, 24318980628, 28079108628, 31837205012, 36132172308, 40913678868, 45506441748, 0, 0, 0, 0,
    0, 0, 32369816085, 36949996053, 40926196245, 45506376213, 0, 0, 0, 0, 0, 0,
    32374075926, 36948947478, 0, 0, 0, 0, 0, 0, 0, 0, 0, 36948877671,
    41427345767, 44344371591, 0, 0, 0, 0, 0, 0, 0, 0, 41427345768, 44362241688,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 44362241673, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 647648305, 916083745, 1184518945,
    1519797025, 1772438305, 1990542113, 2309309217, 2527413025, 2841985825, 0, 0, 916083730, 1184518930, 1519797010, 1772438290,
    1990542098, 2309309202, 2527413010, 2841985810, 0, 0, 0, 1184518675, 1519796755, 1772438035, 1990541843, 2309308947,
    2527412755, 2841985555, 0, 0, 0, 0, 1519792660, 1772433940, 1990537748, 2309304852, 2527408660, 2841981460,
    0, 0, 0, 0, 0, 0, 2019832341, 2305045013, 2590257685, 2841915925, 0, 0,
    0, 0, 0, 0, 2023379478, 2309304854, 2589209110, 0, 0, 0, 0, 0,
    0, 0, 0, 2309300583, 2589139303, 2772640103, 0, 0, 0, 0, 0, 0,
    0, 0, 2589139304, 2771523224, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 2772640105, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩

private def seed0_23 : Seed :=
  ⟨⟨[1, 2, 2, 2, 2, 8], 41⟩, [(1,2), (2,2), (3,2), (4,2), (6,1), (8,2), (9,3)], #[
    0, 160044849265, 228747548785, 297198590065, 361623099505, 0, 517986403105, 0, 663123863665, 0, 0, 0,
    228818781970, 297269823250, 361694332690, 457824097330, 517986403090, 0, 663123887890, 728115860530, 0, 0, 0, 297001387795,
    361425897235, 457824097315, 517986402835, 0, 663123822355, 728115860515, 0, 0, 0, 0, 357130929940, 457824097060,
    517986398740, 0, 663122773780, 728115860260, 0, 0, 0, 0, 0, 457824092965, 517986333205, 0,
    663105996565, 728115856165, 0, 0, 0, 0, 0, 0, 486743902630, 0, 0, 728115790630,
    0, 0, 0, 0, 0, 0, 0, 591201055255, 663128125975, 728087409175, 0, 0,
    0, 0, 0, 0, 0, 0, 663123861880, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 714377140105, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 10899313713, 15194280993, 19489248033, 23784211233, 28613886753, 32374145825, 36950065953,
    41445507873, 45505463073, 0, 0, 15194280978, 19489248018, 23784211218, 28613886738, 32374145810, 36950065938, 41445507858, 45505463058,
    0, 0, 0, 19489247763, 23784210963, 28613886483, 32374145555, 36950065683, 41445507603, 45505462803, 0, 0,
    0, 0, 23784206868, 28613882388, 32374141460, 36950061588, 41445503508, 45505458708, 0, 0, 0, 0,
    0, 28613816853, 32374141461, 36949996053, 41444454933, 45504410133, 0, 0, 0, 0, 0, 0,
    30403627430, 0, 40921023270, 45505327638, 0, 0, 0, 0, 0, 0, 0, 36949996055,
    41445241367, 45505327639, 0, 0, 0, 0, 0, 0, 0, 0, 41445241128, 44648571256,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 44648567433, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 681206833, 949642273, 1218077473,
    1486512929, 1788363553, 2018919201, 2309374753, 2590327585, 2844082977, 0, 0, 949642258, 1218077458, 1486512914, 1788363538,
    2018919186, 2309374738, 2590327570, 2844082962, 0, 0, 0, 1218077203, 1486512659, 1788363283, 2018918931, 2309374483,
    2590327315, 2844082707, 0, 0, 0, 0, 1486512660, 1788359188, 2018914836, 2309370388, 2590323220, 2844078612,
    0, 0, 0, 0, 0, 1788359189, 2017866261, 2309370389, 2590257685, 2844013077, 0, 0,
    0, 0, 0, 0, 2018783766, 2266317606, 2555654678, 2844013078, 0, 0, 0, 0,
    0, 0, 0, 2237936151, 2555654679, 2790535703, 0, 0, 0, 0, 0, 0,
    0, 0, 2590257448, 2790535464, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 2789413513, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩

private def seed0_24 : Seed :=
  ⟨⟨[1, 2, 2, 2, 4, 8], 41⟩, [(1,1), (2,1), (3,1), (4,1), (6,1), (7,2), (8,2), (9,1)], #[
    0, 160044849265, 228747548785, 297198590065, 361623099505, 457770739825, 517986403105, 0, 663123863665, 714091108465, 0, 0,
    228818781970, 297269823250, 361694332690, 457770764050, 517986403090, 580200780850, 663123887890, 714094511890, 0, 0, 0, 297001387795,
    361425897235, 457770698515, 517986402835, 580200780835, 663123822355, 714077734675, 0, 0, 0, 0, 357130929940, 457769649940,
    517986398740, 580200780580, 663122773780, 713809299220, 0, 0, 0, 0, 0, 457824092965, 517986333205, 580159433365,
    663105996565, 728115856165, 0, 0, 0, 0, 0, 0, 516522334630, 580159429030, 0, 727262070550,
    0, 0, 0, 0, 0, 0, 0, 591201055255, 663124193815, 714466406935, 0, 0,
    0, 0, 0, 0, 0, 0, 663123861880, 727296713080, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 714091295065, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 10899313713, 15194280993, 19489248033, 23263200033, 28613825313, 32374145825, 36950065953,
    41445262113, 44654150433, 0, 0, 15194280978, 19489248018, 23263200018, 28613825298, 32374145810, 36950065938, 41445262098, 44654150418,
    0, 0, 0, 19489247763, 23263199763, 28613825043, 32374145555, 36950065683, 41445261843, 44654150163, 0, 0,
    0, 0, 23263195668, 28613759508, 32374141460, 36950061588, 41445196308, 44654146068, 0, 0, 0, 0,
    0, 28613816853, 32374141461, 36949996053, 41444454933, 45504410133, 0, 0, 0, 0, 0, 0,
    32368767510, 35485997478, 40067303190, 45504344598, 0, 0, 0, 0, 0, 0, 0, 36949996055,
    41445241367, 45456044567, 0, 0, 0, 0, 0, 0, 0, 0, 41445241128, 45456044328,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 44635988313, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 648631345, 917066785, 1185501985,
    1504068385, 1788166945, 2023047969, 2309374753, 2590327585, 2841002785, 0, 0, 917066770, 1185501970, 1504068370, 1788166930,
    2023047954, 2309374738, 2590327570, 2841002770, 0, 0, 0, 1185501715, 1504068115, 1788166675, 2023047699, 2309374483,
    2590327315, 2841002515, 0, 0, 0, 0, 1504064020, 1788162580, 2023043604, 2309370388, 2590323220, 2840998420,
    0, 0, 0, 0, 0, 1788359189, 2017866261, 2309370389, 2590257685, 2844013077, 0, 0,
    0, 0, 0, 0, 2023043606, 2303996438, 2554671638, 2840867350, 0, 0, 0, 0,
    0, 0, 0, 2303996439, 2590257687, 2840867351, 0, 0, 0, 0, 0, 0,
    0, 0, 2590257448, 2840867112, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 2789417305, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩

private def seed0_25 : Seed :=
  ⟨⟨[1, 2, 2, 4, 4, 8], 41⟩, [(1,1), (2,1), (3,1), (4,1), (6,1), (7,2), (8,2), (9,1)], #[
    0, 160044849265, 228747548785, 297198590065, 361623099505, 457770739825, 517986403105, 0, 663123863665, 714359478385, 0, 0,
    228818781970, 297269823250, 361694332690, 457770764050, 517986403090, 580179891250, 663123887890, 714361898770, 0, 0, 0, 297001387795,
    361425897235, 457770698515, 517986402835, 580179891235, 663123822355, 714345121555, 0, 0, 0, 0, 357130929940, 457769649940,
    517986398740, 580200780580, 663122773780, 713809299220, 0, 0, 0, 0, 0, 457752872725, 517986333205, 580200776485,
    663105996565, 713808250645, 0, 0, 0, 0, 0, 0, 516287449510, 580176202150, 0, 727262070550,
    0, 0, 0, 0, 0, 0, 0, 591201055255, 663123886615, 714383831575, 0, 0,
    0, 0, 0, 0, 0, 0, 663123861880, 714462142840, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 714359730505, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 10899313713, 15194280993, 18633818913, 22660350753, 28613760033, 32374145825, 36950065953,
    41445242913, 44648989473, 0, 0, 15194280978, 18633818898, 22660350738, 28613760018, 32374145810, 36950065938, 41444149010, 44648989458,
    0, 0, 0, 18633818643, 22660350483, 28613694483, 32374145555, 36950065683, 41444083475, 44648989203, 0, 0,
    0, 0, 23263195668, 28613759508, 32374141460, 36950061588, 41445196308, 44654146068, 0, 0, 0, 0,
    0, 28613755413, 32374141461, 36949996053, 41444147733, 44637368853, 0, 0, 0, 0, 0, 0,
    32368767510, 36261413670, 40067303190, 45503300118, 0, 0, 0, 0, 0, 0, 0, 36949996055,
    41445241367, 44653883927, 0, 0, 0, 0, 0, 0, 0, 0, 41445241128, 44647453848,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 44647850313, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 627741745, 896177185, 1185501985,
    1453933345, 1788166945, 2023047969, 2309374753, 2590327585, 2790867745, 0, 0, 896177170, 1185501970, 1453933330, 1788166930,
    2023047954, 2309374738, 2590327570, 2790867730, 0, 0, 0, 1185501715, 1453933075, 1788166675, 2023047699, 2309374483,
    2590327315, 2790867475, 0, 0, 0, 0, 1504064020, 1788162580, 2023043604, 2309370388, 2590323220, 2840998420,
    0, 0, 0, 0, 0, 1788097045, 2022978069, 2309370389, 2590257685, 2839949845, 0, 0,
    0, 0, 0, 0, 2022978070, 2303996438, 2553627158, 2840867350, 0, 0, 0, 0,
    0, 0, 0, 2303996439, 2590257687, 2840867351, 0, 0, 0, 0, 0, 0,
    0, 0, 2590257448, 2788299928, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 2790465865, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩

private def seed0_26 : Seed :=
  ⟨⟨[1, 2, 4, 4, 4, 8], 41⟩, [(1,1), (2,1), (3,1), (4,1), (6,1), (7,2), (8,2), (9,1)], #[
    0, 160044849265, 228747548785, 297198590065, 361623099505, 457770739825, 517986403105, 0, 663123863665, 714376190065, 0, 0,
    228818781970, 297269823250, 361694332690, 457824097330, 517986403090, 580179891250, 663123859330, 714377627410, 0, 0, 0, 297001387795,
    361425897235, 457770698515, 517986402835, 580179891235, 663123822355, 714345121555, 0, 0, 0, 0, 357130929940, 457769649940,
    517986398740, 580179890980, 663122773780, 714344072980, 0, 0, 0, 0, 0, 457752872725, 517986333205, 580163113765,
    663105996565, 714075637525, 0, 0, 0, 0, 0, 0, 516021107110, 580177246630, 0, 727262070550,
    0, 0, 0, 0, 0, 0, 0, 591201055255, 663123858055, 714377626135, 0, 0,
    0, 0, 0, 0, 0, 0, 663123861880, 714383499640, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 714376507705, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 10899313713, 14301173793, 18579363873, 22605895713, 28613694513, 32374145825, 36950065953,
    41444124785, 44648601633, 0, 0, 14070417170, 18096949010, 22391916306, 27182860050, 32374145810, 36950065938, 40921093170, 44631164690,
    0, 0, 0, 18633818643, 22660350483, 28613694483, 32374145555, 36950065683, 41444083475, 44648989203, 0, 0,
    0, 0, 22391915028, 28613694228, 32374141460, 36950061588, 41443034900, 44647940628, 0, 0, 0, 0,
    0, 28613690133, 32374141461, 36949996053, 41443034901, 44631163413, 0, 0, 0, 0, 0, 0,
    32368767510, 36261106470, 40067303190, 45502251798, 0, 0, 0, 0, 0, 0, 0, 36949996055,
    41445241367, 44648968727, 0, 0, 0, 0, 0, 0, 0, 0, 41445241128, 44648502168,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 44630044985, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 627741745, 896177185, 1164612385,
    1416270625, 1788166945, 2023047969, 2309374753, 2590327585, 2790560545, 0, 0, 896177170, 1164612370, 1416270610, 1788166930,
    2023047954, 2309374738, 2590327570, 2790560530, 0, 0, 0, 1185501715, 1453933075, 1788166675, 2023047699, 2309374483,
    2590327315, 2790867475, 0, 0, 0, 0, 1453928980, 1788162580, 2023043604, 2309370388, 2590323220, 2790863380,
    0, 0, 0, 0, 0, 1788097045, 2022978069, 2309370389, 2590257685, 2789814805, 0, 0,
    0, 0, 0, 0, 2022978070, 2303996438, 2552578838, 2840867350, 0, 0, 0, 0,
    0, 0, 0, 2303996439, 2590257687, 2789814807, 0, 0, 0, 0, 0, 0,
    0, 0, 2590257448, 2789348248, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 2790531385, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩

private def seed0_27 : Seed :=
  ⟨⟨[1, 4, 4, 4, 4, 8], 41⟩, [(1,2), (2,2), (3,2), (4,2), (6,3), (7,2), (9,1)], #[
    0, 160044849265, 228747548785, 297198590065, 361623099505, 0, 517986403105, 0, 0, 714377173105, 0, 0,
    228818781970, 297269823250, 361694332690, 457824097330, 517986403090, 580179891250, 0, 714377627410, 0, 0, 0, 297001387795,
    361425897235, 457824097315, 517986402835, 580179891235, 0, 714376578835, 0, 0, 0, 0, 357130929940, 457824097060,
    517986398740, 580179890980, 0, 714359801620, 0, 0, 0, 0, 0, 457824092965, 517986333205, 580163113765,
    0, 714091366165, 0, 0, 0, 0, 0, 0, 0, 580177308070, 0, 728115790630,
    0, 0, 0, 0, 0, 0, 0, 591201055255, 0, 714377079175, 0, 0,
    0, 0, 0, 0, 0, 0, 663123861880, 714383499640, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 714377140105, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 10288863345, 14583765105, 18877683825, 23155873905, 27182405745, 32374145825, 36950065953,
    0, 44630710385, 0, 0, 14070417170, 18096949010, 22391916306, 27182860050, 32374145810, 36950065938, 40921093170, 44631164690,
    0, 0, 0, 18877089555, 23155279635, 27181811475, 32374145555, 36950065683, 40921093155, 44630116115, 0, 0,
    0, 0, 23138502420, 27165034260, 32374141460, 36950061588, 40921092900, 44613338900, 0, 0, 0, 0,
    0, 26896598805, 32374141461, 36949996053, 40921088805, 44613338901, 0, 0, 0, 0, 0, 0,
    32368767510, 36261106470, 40921023270, 45507232550, 0, 0, 0, 0, 0, 0, 0, 36949996055,
    41445241367, 44648968727, 0, 0, 0, 0, 0, 0, 0, 0, 41444123000, 44648567448,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 44630677385, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 627741745, 896177185, 1164612385,
    1416270625, 1788166945, 2023047969, 2309374753, 2590327585, 2790560545, 0, 0, 896177170, 1164612370, 1416270610, 1788166930,
    2023047954, 2309374738, 2590327570, 2790560530, 0, 0, 0, 1164612115, 1416270355, 1788166675, 2023047699, 2309374483,
    2590327315, 2790560275, 0, 0, 0, 0, 1399493140, 1788162580, 2023043604, 2309370388, 2590323220, 2790494740,
    0, 0, 0, 0, 0, 1788097045, 2022978069, 2309370389, 2590257685, 2789446165, 0, 0,
    0, 0, 0, 0, 2022978070, 2303996438, 2557559590, 2840867350, 0, 0, 0, 0,
    0, 0, 0, 2303996439, 2590257687, 2789814807, 0, 0, 0, 0, 0, 0,
    0, 0, 2504204664, 2789413528, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 2790535465, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩

private def seed0_28 : Seed :=
  ⟨⟨[1, 2, 2, 2, 8, 8], 41⟩, [(1,2), (2,2), (3,2), (4,2), (5,2), (6,1), (8,1), (9,3)], #[
    0, 164338767985, 233041467505, 301492508785, 361623099505, 430341527665, 517986403105, 0, 663123863665, 0, 0, 0,
    233096972050, 301548013330, 361694332690, 430397032210, 517986403090, 0, 663123887890, 728115860530, 0, 0, 0, 301279577875,
    361425897235, 430128596755, 517986402835, 0, 663123822355, 728115860515, 0, 0, 0, 0, 357130929940, 425833629460,
    517986398740, 0, 663122773780, 728115860260, 0, 0, 0, 0, 0, 457824092965, 517986333205, 0,
    663105996565, 728115856165, 0, 0, 0, 0, 0, 0, 517985284630, 0, 662837561110, 728115790630,
    0, 0, 0, 0, 0, 0, 0, 591201055255, 654020260375, 728070697495, 0, 0,
    0, 0, 0, 0, 0, 0, 663123861880, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 714377140105, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 10899313713, 15194280993, 19489248033, 23263200033, 27289731873, 32374080289, 36950065953,
    40876266273, 45504418593, 0, 0, 15194280978, 19489248018, 23263200018, 27289731858, 32374080274, 36950065938, 40876266258, 45504418578,
    0, 0, 0, 19489247763, 23263199763, 27289731603, 32374080019, 36950065683, 40876266003, 45504418323, 0, 0,
    0, 0, 23263195668, 27289727508, 32374075924, 36950061588, 40859488788, 45503369748, 0, 0, 0, 0,
    0, 28613816853, 32374141461, 36949996053, 41444454933, 45504410133, 0, 0, 0, 0, 0, 0,
    32374075926, 36948947478, 41427677718, 45504344598, 0, 0, 0, 0, 0, 0, 0, 36948947479,
    41445241367, 45504344599, 0, 0, 0, 0, 0, 0, 0, 0, 41445241128, 44648571256,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 44648567433, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 681202737, 949638177, 1218073377,
    1519928097, 1788363553, 2023379745, 2309309217, 2590327585, 2844021537, 0, 0, 949638162, 1218073362, 1519928082, 1788363538,
    2023379730, 2309309202, 2590327570, 2844021522, 0, 0, 0, 1218073107, 1519927827, 1788363283, 2023379475, 2309308947,
    2590327315, 2844021267, 0, 0, 0, 0, 1519923732, 1788359188, 2023379476, 2309304852, 2590323220, 2843955732,
    0, 0, 0, 0, 0, 1788359189, 2017866261, 2309370389, 2590257685, 2844013077, 0, 0,
    0, 0, 0, 0, 2017800726, 2309304854, 2589209110, 2844013078, 0, 0, 0, 0,
    0, 0, 0, 2309304855, 2589209111, 2790535703, 0, 0, 0, 0, 0, 0,
    0, 0, 2589208872, 2790535464, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 2772636297, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩

private def seed0_29 : Seed :=
  ⟨⟨[1, 2, 2, 4, 8, 8], 41⟩, [(1,1), (2,1), (3,1), (4,1), (5,1), (6,1), (7,2), (8,1), (9,1)], #[
    0, 164338767985, 233041467505, 301492508785, 361623099505, 430341527665, 517986403105, 0, 663123863665, 714359478385, 0, 0,
    233096972050, 301548013330, 361694332690, 430397032210, 517986403090, 580195619890, 663123887890, 714361898770, 0, 0, 0, 301279577875,
    361425897235, 430128596755, 517986402835, 580195619875, 663123822355, 714345121555, 0, 0, 0, 0, 357130929940, 425833629460,
    517986398740, 580192983700, 663122773780, 728115860260, 0, 0, 0, 0, 0, 457752872725, 517986333205, 580200776485,
    663105996565, 713808250645, 0, 0, 0, 0, 0, 0, 517985284630, 580183999270, 662837561110, 709513283350,
    0, 0, 0, 0, 0, 0, 0, 591201055255, 653751829015, 714383831575, 0, 0,
    0, 0, 0, 0, 0, 0, 663123861880, 727029326200, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 714359730505, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 10899313713, 15194280993, 18885477153, 22660350753, 26938540833, 32374080289, 36950065953,
    40859489313, 44648989473, 0, 0, 15194280978, 18885477138, 22660350738, 26938540818, 32374080274, 36950065938, 40859489298, 44648989458,
    0, 0, 0, 18885476883, 22660350483, 26938540563, 32374080019, 36950065683, 40842712083, 44648989203, 0, 0,
    0, 0, 23263195668, 27289727508, 32374075924, 36950061588, 40859488788, 45503369748, 0, 0, 0, 0,
    0, 28613755413, 32374141461, 36949996053, 41444147733, 44637368853, 0, 0, 0, 0, 0, 0,
    32374075926, 36948947478, 41427370518, 44368933398, 0, 0, 0, 0, 0, 0, 0, 36948947479,
    41445241367, 45439332887, 0, 0, 0, 0, 0, 0, 0, 0, 41445241128, 44647453848,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 44647850313, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 643470385, 911905825, 1235637025,
    1453933345, 1705591585, 2023379745, 2309309217, 2590327585, 2839958305, 0, 0, 911905810, 1235637010, 1453933330, 1705591570,
    2023379730, 2309309202, 2590327570, 2839958290, 0, 0, 0, 1235636755, 1453933075, 1705591315, 2023379475, 2309308947,
    2590327315, 2839958035, 0, 0, 0, 0, 1519923732, 1788359188, 2023379476, 2309304852, 2590323220, 2843955732,
    0, 0, 0, 0, 0, 1788097045, 2022978069, 2309370389, 2590257685, 2839949845, 0, 0,
    0, 0, 0, 0, 2022978070, 2309304854, 2589209110, 2839884310, 0, 0, 0, 0,
    0, 0, 0, 2309304855, 2589209111, 2790535703, 0, 0, 0, 0, 0, 0,
    0, 0, 2589208872, 2771522712, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 2790465865, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩

private def seed0_30 : Seed :=
  ⟨⟨[1, 2, 4, 4, 8, 8], 41⟩, [(1,1), (2,1), (3,1), (4,1), (5,1), (6,1), (7,2), (8,1), (9,1)], #[
    0, 164338767985, 233041467505, 301492508785, 361623099505, 430341527665, 517986403105, 0, 663123863665, 714376190065, 0, 0,
    233096972050, 301548013330, 361694332690, 430397032210, 517986403090, 580195619890, 654737822770, 714377627410, 0, 0, 0, 301279577875,
    361425897235, 430128596755, 517986402835, 580195619875, 663123822355, 714345121555, 0, 0, 0, 0, 357130929940, 425833629460,
    517986398740, 580195619620, 663122773780, 714344072980, 0, 0, 0, 0, 0, 457752872725, 517986333205, 580163113765,
    663105996565, 714075637525, 0, 0, 0, 0, 0, 0, 517985284630, 580162065190, 662837561110, 709780670230,
    0, 0, 0, 0, 0, 0, 0, 591201055255, 653483393815, 714377626135, 0, 0,
    0, 0, 0, 0, 0, 0, 663123861880, 714383499640, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 714376507705, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 10899313713, 14568560673, 18846750753, 22605895713, 26899814433, 32374080289, 36950065953,
    40842712113, 44648601633, 0, 0, 14053639954, 18080171794, 22391916306, 26670106386, 32374080274, 36950065938, 40921093170, 44362729234,
    0, 0, 0, 18885476883, 22660350483, 26938540563, 32374080019, 36950065683, 40842712083, 44648989203, 0, 0,
    0, 0, 22391915028, 26670105108, 32374075924, 36950061588, 40842711828, 44647940628, 0, 0, 0, 0,
    0, 28613690133, 32374141461, 36949996053, 41443034901, 44631163413, 0, 0, 0, 0, 0, 0,
    32374075926, 36948947478, 41426257686, 44362727958, 0, 0, 0, 0, 0, 0, 0, 36948947479,
    41445241367, 44648968727, 0, 0, 0, 0, 0, 0, 0, 0, 41445241128, 44648502168,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 44361609529, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 643470385, 911905825, 1180341025,
    1416270625, 1683657505, 2023379745, 2309309217, 2590327585, 2790560545, 0, 0, 911905810, 1180341010, 1416270610, 1683657490,
    2023379730, 2309309202, 2590327570, 2790560530, 0, 0, 0, 1235636755, 1453933075, 1705591315, 2023379475, 2309308947,
    2590327315, 2839958035, 0, 0, 0, 0, 1453928980, 1705587220, 2023379476, 2309304852, 2590323220, 2838909460,
    0, 0, 0, 0, 0, 1788097045, 2022978069, 2309370389, 2590257685, 2789814805, 0, 0,
    0, 0, 0, 0, 2022978070, 2309304854, 2589209110, 2773037590, 0, 0, 0, 0,
    0, 0, 0, 2309304855, 2589209111, 2773037591, 0, 0, 0, 0, 0, 0,
    0, 0, 2589208872, 2772571032, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 2790531385, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩

private def seed0_31 : Seed :=
  ⟨⟨[1, 4, 4, 4, 8, 8], 41⟩, [(1,1), (2,1), (3,1), (4,1), (5,1), (7,2), (8,2), (9,1)], #[
    0, 165981427825, 234700839025, 303419267185, 388228094065, 456679135345, 517986403105, 0, 0, 714377173105, 0, 0,
    233096972050, 301548013330, 361694332690, 430397032210, 517986403090, 580195619890, 654737822770, 714377627410, 0, 0, 0, 303418672915,
    388227499795, 456678541075, 517986402835, 580195619875, 654737822755, 714376578835, 0, 0, 0, 0, 388210722580, 456661763860,
    517986398740, 580195619620, 654737822500, 714359801620, 0, 0, 0, 0, 0, 457824092965, 517986333205, 580163113765,
    654735255205, 714091366165, 0, 0, 0, 0, 0, 0, 517985284630, 580162065190, 654735254950, 709796398870,
    0, 0, 0, 0, 0, 0, 0, 591201055255, 0, 714377079175, 0, 0,
    0, 0, 0, 0, 0, 0, 663123861880, 714383499640, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 714377140105, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 10288863345, 14583765105, 18877683825, 23155873905, 27182405745, 32374080289, 36950065953,
    0, 44362274929, 0, 0, 14053639954, 18080171794, 22391916306, 26670106386, 32374080274, 36950065938, 40921093170, 44362729234,
    0, 0, 0, 18877089555, 23155279635, 27181811475, 32374080019, 36950065683, 40921093155, 44361680659, 0, 0,
    0, 0, 23138502420, 27165034260, 32374075924, 36950061588, 40921092900, 44344903444, 0, 0, 0, 0,
    0, 26896598805, 32374141461, 36949996053, 40921088805, 44613338901, 0, 0, 0, 0, 0, 0,
    32374075926, 36948947478, 40921023270, 44344903446, 0, 0, 0, 0, 0, 0, 0, 36948947479,
    41445241367, 44648968727, 0, 0, 0, 0, 0, 0, 0, 0, 41427345784, 44648567448,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 44362241929, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 643470385, 911905825, 1180341025,
    1416270625, 1683657505, 2023379745, 2309309217, 2590327585, 2790560545, 0, 0, 911905810, 1180341010, 1416270610, 1683657490,
    2023379730, 2309309202, 2590327570, 2790560530, 0, 0, 0, 1180340755, 1416270355, 1683657235, 2023379475, 2309308947,
    2590327315, 2790560275, 0, 0, 0, 0, 1399493140, 1666880020, 2023379476, 2309304852, 2590323220, 2790494740,
    0, 0, 0, 0, 0, 1788097045, 2022978069, 2309370389, 2590257685, 2789446165, 0, 0,
    0, 0, 0, 0, 2022978070, 2309304854, 2589209110, 2772668950, 0, 0, 0, 0,
    0, 0, 0, 2309304855, 2589209111, 2773037591, 0, 0, 0, 0, 0, 0,
    0, 0, 2589139320, 2772636312, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 2790535465, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩

private def seed0_32 : Seed :=
  ⟨⟨[1, 2, 2, 8, 8, 8], 41⟩, [(1,2), (2,2), (3,2), (4,2), (5,2), (6,1), (8,1), (9,3)], #[
    0, 164606154865, 233308854385, 301492508785, 370210936945, 434635446385, 517986403105, 0, 663123863665, 0, 0, 0,
    233348630290, 301548013330, 370250712850, 434675222290, 517986403090, 0, 663123887890, 728115860530, 0, 0, 0, 301279577875,
    369982277395, 434406786835, 517986402835, 0, 663123822355, 728115860515, 0, 0, 0, 0, 357130929940, 425833629460,
    517986398740, 0, 663122773780, 728115860260, 0, 0, 0, 0, 0, 425816852245, 517986333205, 0,
    663105996565, 728115856165, 0, 0, 0, 0, 0, 0, 517985284630, 0, 662837561110, 728115790630,
    0, 0, 0, 0, 0, 0, 0, 591201055255, 653746913815, 728053924375, 0, 0,
    0, 0, 0, 0, 0, 0, 663123861880, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 714377140105, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 10899313713, 15194280993, 18885477153, 23163667233, 27190199073, 32374080289, 36950065953,
    40859182113, 45503370273, 0, 0, 15194280978, 18885477138, 23163667218, 27190199058, 32374080274, 36950065938, 40859182098, 45503370258,
    0, 0, 0, 18885476883, 23163666963, 27190198803, 32374080019, 36950065683, 40842712083, 45502321683, 0, 0,
    0, 0, 23263195668, 27289727508, 32374075924, 36950061588, 40859488788, 45503369748, 0, 0, 0, 0,
    0, 27021292053, 32374010389, 36949996053, 40859484693, 45503365653, 0, 0, 0, 0, 0, 0,
    32374010390, 36948947478, 40858436118, 45503300118, 0, 0, 0, 0, 0, 0, 0, 36948947479,
    41445241367, 45503300119, 0, 0, 0, 0, 0, 0, 0, 0, 41445241128, 44648571256,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 44648567433, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 681202737, 949638177, 1168737057,
    1420395297, 1688830753, 2023375649, 2309309217, 2590327585, 2843956257, 0, 0, 949638162, 1168737042, 1420395282, 1688830738,
    2023375634, 2309309202, 2590327570, 2843956242, 0, 0, 0, 1168736787, 1420395027, 1688830483, 2023375379, 2309308947,
    2590327315, 2843890707, 0, 0, 0, 0, 1519923732, 1788359188, 2023379476, 2309304852, 2590323220, 2843955732,
    0, 0, 0, 0, 0, 1788359189, 2023375381, 2309239317, 2590257685, 2843951637, 0, 0,
    0, 0, 0, 0, 2023375382, 2309239318, 2589209110, 2843951638, 0, 0, 0, 0,
    0, 0, 0, 2309239319, 2589209111, 2790535703, 0, 0, 0, 0, 0, 0,
    0, 0, 2589208872, 2790535464, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 2772636297, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩

private def seed0_33 : Seed :=
  ⟨⟨[1, 2, 4, 8, 8, 8], 41⟩, [(1,1), (2,1), (3,1), (4,1), (5,1), (6,1), (7,2), (8,1), (9,1)], #[
    0, 164606154865, 233308854385, 301492508785, 370210936945, 434635446385, 517986403105, 0, 663123863665, 714376190065, 0, 0,
    233348630290, 301548013330, 370250712850, 434675222290, 517986403090, 580195232050, 654737515570, 714377627410, 0, 0, 0, 301279577875,
    369982277395, 434406786835, 517986402835, 580195076755, 663123822355, 728115860515, 0, 0, 0, 0, 357130929940, 425833629460,
    517986398740, 580195619620, 663122773780, 714344072980, 0, 0, 0, 0, 0, 425816852245, 517986333205, 580194571045,
    663105996565, 714075637525, 0, 0, 0, 0, 0, 0, 517985284630, 580177793830, 662837561110, 709780670230,
    0, 0, 0, 0, 0, 0, 0, 591201055255, 653483393815, 714377626135, 0, 0,
    0, 0, 0, 0, 0, 0, 663123861880, 726760956280, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 714376507705, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 10899313713, 14584289313, 18846750753, 23140669473, 27167201313, 32374080289, 36950065953,
    40842712113, 44648601633, 0, 0, 14305298194, 18080171794, 22358361874, 26653329170, 32374080274, 36950065938, 40921048114, 44362729234,
    0, 0, 0, 18885476883, 23163666963, 27190198803, 32374080019, 36950065683, 40842712083, 45502321683, 0, 0,
    0, 0, 22391915028, 26670105108, 32374075924, 36950061588, 40842711828, 44647940628, 0, 0, 0, 0,
    0, 26653327893, 32374010389, 36949996053, 40842707733, 44631163413, 0, 0, 0, 0, 0, 0,
    32374010390, 36948947478, 40841659158, 44362727958, 0, 0, 0, 0, 0, 0, 0, 36948947479,
    41445241367, 45422559767, 0, 0, 0, 0, 0, 0, 0, 0, 41445241128, 44648502168,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 44361609529, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 681202737, 967201825, 1180341025,
    1447727905, 1699386145, 2023375649, 2309309217, 2590327585, 2838909985, 0, 0, 967201810, 1180341010, 1447727890, 1699386130,
    2023375634, 2309309202, 2590327570, 2838909970, 0, 0, 0, 1168736787, 1420395027, 1688830483, 2023375379, 2309308947,
    2590327315, 2843890707, 0, 0, 0, 0, 1453928980, 1705587220, 2023379476, 2309304852, 2590323220, 2838909460,
    0, 0, 0, 0, 0, 1688810005, 2023375381, 2309239317, 2590257685, 2838905365, 0, 0,
    0, 0, 0, 0, 2023375382, 2309239318, 2589209110, 2838839830, 0, 0, 0, 0,
    0, 0, 0, 2309239319, 2589209111, 2790535703, 0, 0, 0, 0, 0, 0,
    0, 0, 2589208872, 2772571032, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 2790531385, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩

private def seed0_34 : Seed :=
  ⟨⟨[1, 4, 4, 8, 8, 8], 41⟩, [(1,1), (2,1), (3,1), (4,1), (5,1), (7,2), (8,2), (9,1)], #[
    0, 165981427825, 233442547825, 303419267185, 372121966705, 436546476145, 517986403105, 0, 0, 714377173105, 0, 0,
    233348630290, 301548013330, 370250712850, 434675222290, 517986403090, 580195232050, 654737515570, 714377627410, 0, 0, 0, 303418672915,
    372121372435, 436545881875, 517986402835, 580195232035, 654737515555, 714376578835, 0, 0, 0, 0, 388210722580, 456661763860,
    517986398740, 580195619620, 654737822500, 714359801620, 0, 0, 0, 0, 0, 456393328405, 517986333205, 580194571045,
    654737818405, 714091366165, 0, 0, 0, 0, 0, 0, 517985284630, 580177793830, 654736769830, 709796398870,
    0, 0, 0, 0, 0, 0, 0, 591201055255, 0, 714377079175, 0, 0,
    0, 0, 0, 0, 0, 0, 663123861880, 726760956280, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 714377140105, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 10288863345, 14399215729, 19951425649, 24229615729, 28524583025, 32374080289, 36950065953,
    0, 44362274929, 0, 0, 14305298194, 18080171794, 22358361874, 26653329170, 32374080274, 36950065938, 40921048114, 44362729234,
    0, 0, 0, 19950831379, 24229021459, 28523988755, 32374080019, 36950065683, 40921048099, 44361680659, 0, 0,
    0, 0, 23138502420, 27165034260, 32374075924, 36950061588, 40921092900, 44344903444, 0, 0, 0, 0,
    0, 26896598805, 32374010389, 36949996053, 40921088805, 44076467989, 0, 0, 0, 0, 0, 0,
    32374010390, 36948947478, 40921023270, 44076467990, 0, 0, 0, 0, 0, 0, 0, 36948947479,
    41445241367, 45422559767, 0, 0, 0, 0, 0, 0, 0, 0, 41427345784, 44648567448,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 44362241929, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 698766385, 967201825, 1180341025,
    1447727905, 1699386145, 2023375649, 2309309217, 2590327585, 2838909985, 0, 0, 967201810, 1180341010, 1447727890, 1699386130,
    2023375634, 2309309202, 2590327570, 2838909970, 0, 0, 0, 1180340755, 1447727635, 1699385875, 2023375379, 2309308947,
    2590327315, 2837861395, 0, 0, 0, 0, 1399493140, 1666880020, 2023379476, 2309304852, 2590323220, 2790494740,
    0, 0, 0, 0, 0, 1665831445, 2023375381, 2309239317, 2590257685, 2789446165, 0, 0,
    0, 0, 0, 0, 2023375382, 2309239318, 2589209110, 2772668950, 0, 0, 0, 0,
    0, 0, 0, 2309239319, 2589209111, 2790535703, 0, 0, 0, 0, 0, 0,
    0, 0, 2588090744, 2772636312, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 2790535465, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩

private def seed0_35 : Seed :=
  ⟨⟨[1, 2, 8, 8, 8, 8], 41⟩, [(1,2), (2,2), (3,2), (4,2), (5,2), (6,1), (8,1), (9,3)], #[
    0, 164621883505, 233308854385, 302027282545, 370478323825, 434902833265, 517986403105, 0, 663123863665, 0, 0, 0,
    233348630290, 302051329810, 370502371090, 434926880530, 517986403090, 0, 654737515570, 728115860530, 0, 0, 0, 301279577875,
    369982277395, 434406786835, 517986402835, 0, 663123822355, 728115860515, 0, 0, 0, 0, 369965500180, 434390009620,
    517986398740, 0, 663122773780, 728115860260, 0, 0, 0, 0, 0, 430095042325, 517986333205, 0,
    663105996565, 728115856165, 0, 0, 0, 0, 0, 0, 517985284630, 0, 662837561110, 728115790630,
    0, 0, 0, 0, 0, 0, 0, 591201055255, 653483393815, 728037147415, 0, 0,
    0, 0, 0, 0, 0, 0, 663123861880, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 714377140105, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 10899313713, 14584289313, 18878208033, 23156398113, 27182929953, 32374080289, 36950065953,
    40842712113, 45502321713, 0, 0, 14305298194, 18583488274, 22610020114, 26904987410, 32374080274, 36950065938, 40921048114, 45507236914,
    0, 0, 0, 18885476883, 23163666963, 27190198803, 32374080019, 36950065683, 40842712083, 45502321683, 0, 0,
    0, 0, 23146889748, 27173421588, 32374075924, 36950061588, 40842711828, 45502321428, 0, 0, 0, 0,
    0, 26904986133, 32374010389, 36949996053, 40842707733, 45502317333, 0, 0, 0, 0, 0, 0,
    32374010390, 36948947478, 40841659158, 45502251798, 0, 0, 0, 0, 0, 0, 0, 36948947479,
    41445241367, 45502251799, 0, 0, 0, 0, 0, 0, 0, 0, 41445241128, 44648571256,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 44648567433, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 681202737, 894081057, 1161467937,
    1413126177, 1681561633, 2023375649, 2309309217, 2590327585, 2843890737, 0, 0, 883525394, 1135183634, 1403619090, 1672054546,
    2023375634, 2309309202, 2590327570, 2844202034, 0, 0, 0, 1168736787, 1420395027, 1688830483, 2023375379, 2309308947,
    2590327315, 2843890707, 0, 0, 0, 0, 1403617812, 1672053268, 2023371284, 2309304852, 2590323220, 2843890452,
    0, 0, 0, 0, 0, 1672053269, 2023371285, 2309239317, 2590257685, 2843886357, 0, 0,
    0, 0, 0, 0, 2023371286, 2309239318, 2589209110, 2843886358, 0, 0, 0, 0,
    0, 0, 0, 2309239319, 2589209111, 2790535703, 0, 0, 0, 0, 0, 0,
    0, 0, 2589208872, 2790535464, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 2772636297, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩

private def seed0_36 : Seed :=
  ⟨⟨[1, 4, 8, 8, 8, 8], 41⟩, [(1,1), (2,1), (3,1), (4,1), (5,1), (7,2), (8,2), (9,1)], #[
    0, 164621883505, 233442547825, 302160975985, 370612017265, 435036526705, 517986403105, 0, 0, 714377173105, 0, 0,
    233348630290, 302051329810, 370502371090, 434926880530, 517986403090, 580195203730, 654737515570, 728115860530, 0, 0, 0, 303418672915,
    372121372435, 436545881875, 517986402835, 580195232035, 654737515555, 714376578835, 0, 0, 0, 0, 372104595220, 436529104660,
    517986398740, 580195166500, 654737515300, 714359801620, 0, 0, 0, 0, 0, 432234137365, 517986333205, 580194117925,
    654737449765, 714091366165, 0, 0, 0, 0, 0, 0, 517985284630, 580177340710, 654736401190, 709796398870,
    0, 0, 0, 0, 0, 0, 0, 591201055255, 0, 714377079175, 0, 0,
    0, 0, 0, 0, 0, 0, 663123861880, 726492524920, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 714377140105, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 10003060849, 14399215729, 18693134449, 22719666289, 27014633585, 32374080289, 36950065953,
    0, 44362274929, 0, 0, 14305298194, 18583488274, 22610020114, 26904987410, 32374080274, 36950065938, 40921048114, 45507236914,
    0, 0, 0, 19950831379, 24229021459, 28523988755, 32374080019, 36950065683, 40921048099, 44361680659, 0, 0,
    0, 0, 24212244244, 28507211540, 32374075924, 36950061588, 40921047844, 44344903444, 0, 0, 0, 0,
    0, 28507211541, 32374010389, 36949996053, 40920982309, 44076467989, 0, 0, 0, 0, 0, 0,
    32374010390, 36948947478, 40920982310, 44076467990, 0, 0, 0, 0, 0, 0, 0, 36948947479,
    41445241367, 45405782807, 0, 0, 0, 0, 0, 0, 0, 0, 41427345784, 44648567448,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 44362241929, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 698766385, 911517985, 1179887905,
    1447274785, 1698933025, 2023375649, 2309309217, 2590327585, 2837861425, 0, 0, 883525394, 1135183634, 1403619090, 1672054546,
    2023375634, 2309309202, 2590327570, 2844202034, 0, 0, 0, 1180340755, 1447727635, 1699385875, 2023375379, 2309308947,
    2590327315, 2837861395, 0, 0, 0, 0, 1446679060, 1698337300, 2023371284, 2309304852, 2590323220, 2837861140,
    0, 0, 0, 0, 0, 1681560085, 2023371285, 2309239317, 2590257685, 2837857045, 0, 0,
    0, 0, 0, 0, 2023371286, 2309239318, 2589209110, 2837791510, 0, 0, 0, 0,
    0, 0, 0, 2309239319, 2589209111, 2790535703, 0, 0, 0, 0, 0, 0,
    0, 0, 2588090744, 2772636312, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 2790535465, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩

private def seed0_37 : Seed :=
  ⟨⟨[1, 8, 8, 8, 8, 8], 41⟩, [(1,2), (2,2), (3,2), (4,2), (5,2), (8,2), (9,3)], #[
    0, 164621883505, 233340311665, 302043011185, 370494052465, 434918561905, 517986403105, 0, 0, 0, 0, 0,
    233348630290, 302051329810, 370502371090, 434926880530, 517986403090, 0, 654737515570, 728115860530, 0, 0, 0, 302034552595,
    370485593875, 434910103315, 517986402835, 0, 654737515555, 728115860515, 0, 0, 0, 0, 370217158420, 434641667860,
    517986398740, 0, 654737515300, 728115860260, 0, 0, 0, 0, 0, 430346700565, 517986333205, 0,
    654737449765, 728115856165, 0, 0, 0, 0, 0, 0, 517985284630, 0, 654736401190, 728115790630,
    0, 0, 0, 0, 0, 0, 0, 591201055255, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 663123861880, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 714377140105, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 10003060849, 14296979569, 18575169649, 22601701489, 26896668785, 32374080289, 36950065953,
    0, 0, 0, 0, 14305298194, 18583488274, 22610020114, 26904987410, 32374080274, 36950065938, 40921048114, 45507236914,
    0, 0, 0, 18566711059, 22593242899, 26888210195, 32374080019, 36950065683, 40921048099, 45507236899, 0, 0,
    0, 0, 22324807444, 26619774740, 32374075924, 36950061588, 40921047844, 45507236644, 0, 0, 0, 0,
    0, 26619774741, 32374010389, 36949996053, 40920982309, 45507232549, 0, 0, 0, 0, 0, 0,
    32374010390, 36948947478, 40920982310, 45507232550, 0, 0, 0, 0, 0, 0, 0, 36948947479,
    41445241367, 0, 0, 0, 0, 0, 0, 0, 0, 0, 41427345784, 44648571256,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 44362241929, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 607819889, 875206769, 1126865009,
    1395300465, 1663735921, 2023375649, 2309309217, 2590327585, 0, 0, 0, 883525394, 1135183634, 1403619090, 1672054546,
    2023375634, 2309309202, 2590327570, 2844202034, 0, 0, 0, 1118406419, 1386841875, 1655277331, 2023375379, 2309308947,
    2590327315, 2844202019, 0, 0, 0, 0, 1386841876, 1655277332, 2023371284, 2309304852, 2590323220, 2844201764,
    0, 0, 0, 0, 0, 1655277333, 2023371285, 2309239317, 2590257685, 2844201765, 0, 0,
    0, 0, 0, 0, 2023371286, 2309239318, 2589209110, 2844201766, 0, 0, 0, 0,
    0, 0, 0, 2309239319, 2589209111, 2790535703, 0, 0, 0, 0, 0, 0,
    0, 0, 2588090744, 2772640120, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 2754746249, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩

private def seed0_38 : Seed :=
  ⟨⟨[0, 0, 0, 15, 15, 15], 41⟩, [], #[
    0, 166052975665, 234772452385, 320385471265, 389104943905, 457824355105, 517986403105, 591203222305, 663177478945, 728121033505, 0, 0,
    234772452370, 320385471250, 389104943890, 457824355090, 517986403090, 591203222290, 663177478930, 728121033490, 0, 0, 0, 320385470995,
    389104943635, 457824354835, 517986402835, 591203222035, 663177478675, 728121033235, 0, 0, 0, 0, 389104939540, 457824350740,
    517986398740, 591203217940, 663177474580, 728121029140, 0, 0, 0, 0, 0, 457824285205, 517986333205, 591203152405,
    663177409045, 728120963605, 0, 0, 0, 0, 0, 0, 517985284630, 591186375190, 662908973590, 728119915030,
    0, 0, 0, 0, 0, 0, 0, 578366415175, 654618861895, 715268497735, 0, 0,
    0, 0, 0, 0, 0, 0, 663158464840, 727582974280, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 715234943305, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 10360411185, 14655378465, 19737760545, 24032723745, 28327625505, 32369885985, 36950065953,
    40926266145, 45506446113, 0, 0, 14655378450, 19737760530, 24032723730, 28327625490, 32369885970, 36950065938, 40926266130, 45506446098,
    0, 0, 0, 19737760275, 24032723475, 28327625235, 32369885715, 36950065683, 40926265875, 45506445843, 0, 0,
    0, 0, 24032719380, 28327621140, 32369881620, 36950061588, 40926261780, 45506441748, 0, 0, 0, 0,
    0, 28327555605, 32369816085, 36949996053, 40926196245, 45506376213, 0, 0, 0, 0, 0, 0,
    32368767510, 36948947478, 40925147670, 45505327638, 0, 0, 0, 0, 0, 0, 0, 36126794055,
    40438538567, 44716728647, 0, 0, 0, 0, 0, 0, 0, 0, 40438538568, 44716728648,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 44683174217, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 646403121, 914838561, 1215714081,
    1484145441, 1752515361, 2019902241, 2305114913, 2590327585, 2841985825, 0, 0, 914838546, 1215714066, 1484145426, 1752515346,
    2019902226, 2305114898, 2590327570, 2841985810, 0, 0, 0, 1215713811, 1484145171, 1752515091, 2019901971, 2305114643,
    2590327315, 2841985555, 0, 0, 0, 0, 1484141076, 1752510996, 2019897876, 2305110548, 2590323220, 2841981460,
    0, 0, 0, 0, 0, 1752445461, 2019832341, 2305045013, 2590257685, 2841915925, 0, 0,
    0, 0, 0, 0, 2018783766, 2303996438, 2589209110, 2840867350, 0, 0, 0, 0,
    0, 0, 0, 2303926599, 2589139271, 2840797511, 0, 0, 0, 0, 0, 0,
    0, 0, 2589139272, 2840797512, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 2790465865, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩

def seeds0 : Array Seed := #[
  seed0_0, seed0_1, seed0_2, seed0_3, seed0_4, seed0_5, seed0_6, seed0_7, seed0_8, seed0_9,
  seed0_10, seed0_11, seed0_12, seed0_13, seed0_14, seed0_15, seed0_16, seed0_17, seed0_18, seed0_19,
  seed0_20, seed0_21, seed0_22, seed0_23, seed0_24, seed0_25, seed0_26, seed0_27, seed0_28, seed0_29,
  seed0_30, seed0_31, seed0_32, seed0_33, seed0_34, seed0_35, seed0_36, seed0_37, seed0_38]

private def seed1_0 : Seed :=
  ⟨⟨[8, 8, 0, 0, 1, 4], 25⟩, [(1,3), (2,2), (3,2), (5,3), (6,1), (8,1), (9,2)], #[
    0, 0, 234486055585, 303205528225, 375967199905, 453242008225, 503642163745, 0, 645374904865, 697555178545, 0, 0,
    234486055330, 303205527970, 375967199650, 453242007970, 503642163730, 0, 645374904850, 693260211250, 0, 0, 0, 303205526035,
    375967197715, 453242006035, 503695581715, 0, 645410628115, 697555178515, 0, 0, 0, 0, 375967132180, 453241940500,
    503427146260, 0, 645142192660, 697555178260, 0, 0, 0, 0, 0, 0, 517917059605, 0,
    645371373685, 696910256245, 0, 0, 0, 0, 0, 0, 503637452950, 0, 654802364950, 696910182550,
    0, 0, 0, 0, 0, 0, 0, 590091559255, 655559504215, 724075487575, 0, 0,
    0, 0, 0, 0, 0, 0, 645371925880, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 723521839465, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 11418358833, 14655378465, 18950345505, 23497949985, 28327625505, 32369885985, 36881838753,
    40925283105, 45254787873, 0, 0, 14655378450, 18950345490, 23497949970, 28327625490, 32369885970, 36881838498, 40925283090, 45254787858,
    0, 0, 0, 18632712723, 22659244563, 26935337491, 31517614611, 36881836563, 40357110291, 45254787603, 0, 0,
    0, 0, 22390809108, 26666902036, 31517614612, 36881771028, 40357110292, 45254783508, 0, 0, 0, 0,
    0, 28330574613, 32369816085, 36880722453, 40972469013, 45254717973, 0, 0, 0, 0, 0, 0,
    32382468886, 36327074326, 40925147670, 45220114966, 0, 0, 0, 0, 0, 0, 0, 36880720215,
    40972333399, 45254648151, 0, 0, 0, 0, 0, 0, 0, 0, 40353604008, 43574826648,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 45220045161, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 713511985, 915961121, 1184396577,
    1468621601, 1770476321, 2023113505, 2305114913, 2557821729, 2826257185, 0, 0, 915961106, 1184396562, 1468621586, 1770476306,
    2023113490, 2305114898, 2557821714, 2826257170, 0, 0, 0, 1184408083, 1452843539, 1702404627, 2023113235, 2305114643,
    2557821459, 2826256915, 0, 0, 0, 0, 1452843540, 1702404628, 2023109140, 2305110548, 2557817364, 2826252820,
    0, 0, 0, 0, 0, 1770660629, 2023109141, 2305045013, 2560770837, 2828415509, 0, 0,
    0, 0, 0, 0, 2023899926, 2270442006, 2557817366, 2826252822, 0, 0, 0, 0,
    0, 0, 0, 2304975191, 2520981847, 2828411223, 0, 0, 0, 0, 0, 0,
    0, 0, 2520981928, 2722305688, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 2826248553, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩

private def seed1_1 : Seed :=
  ⟨⟨[8, 0, 8, 0, 1, 4], 25⟩, [(1,2), (2,3), (3,2), (5,3), (6,1), (8,1), (9,2)], #[
    0, 165766579105, 0, 303205524385, 375967196065, 453242004385, 503695581985, 0, 645410628385, 701850145825, 0, 0,
    249487193410, 303205530130, 375967201810, 453242010130, 503695581970, 0, 645410628370, 701850145810, 0, 0, 0, 303205523875,
    375967195555, 453242003875, 503625386515, 0, 645358127635, 693260211235, 0, 0, 0, 0, 375967070740, 453241879060,
    504281838100, 0, 645713768980, 701850145300, 0, 0, 0, 0, 0, 0, 517916998165, 0,
    645371373685, 701188446325, 0, 0, 0, 0, 0, 0, 503637452950, 0, 654802303510, 701188372630,
    0, 0, 0, 0, 0, 0, 0, 590090576215, 655576277335, 724075487575, 0, 0,
    0, 0, 0, 0, 0, 0, 645356197240, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 723521839465, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 10360411185, 15713326113, 18632712993, 22659244833, 26935337761, 31517614881, 36881834913,
    40357110561, 45254787873, 0, 0, 15713326098, 18632712978, 22659244818, 26935337746, 31517614866, 36881840658, 40357110546, 45254787858,
    0, 0, 0, 18950345235, 23497949715, 28327625235, 32369885715, 36881834403, 40925282835, 45254787603, 0, 0,
    0, 0, 23245500948, 27238478356, 32369881620, 36881709588, 40925278740, 45254783508, 0, 0, 0, 0,
    0, 28330639893, 32369816085, 36880661013, 40973517333, 45254717973, 0, 0, 0, 0, 0, 0,
    32383517206, 36327012886, 40925147670, 45220114966, 0, 0, 0, 0, 0, 0, 0, 36880720215,
    40973377879, 45254648151, 0, 0, 0, 0, 0, 0, 0, 0, 40353604008, 43843196568,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 45220045161, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 647525681, 981947425, 1184408353,
    1452843809, 1702404897, 2023113505, 2305114913, 2557821729, 2826257185, 0, 0, 981947410, 1184408338, 1452843794, 1702404882,
    2023113490, 2305114898, 2557821714, 2826257170, 0, 0, 0, 1184396563, 1468621331, 1770476051, 2023113235, 2305114643,
    2557821459, 2826256915, 0, 0, 0, 0, 1468674580, 1770664468, 2023109140, 2305110548, 2557817364, 2826252820,
    0, 0, 0, 0, 0, 1770664469, 2023109141, 2305045013, 2560836117, 2828415509, 0, 0,
    0, 0, 0, 0, 2023965206, 2270442006, 2557817366, 2826252822, 0, 0, 0, 0,
    0, 0, 0, 2304975191, 2560827735, 2741248343, 0, 0, 0, 0, 0, 0,
    0, 0, 2520981928, 2739017368, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 2740199785, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩

private def seed1_2 : Seed :=
  ⟨⟨[0, 8, 8, 0, 1, 4], 25⟩, [(0,2), (2,3), (3,2), (5,3), (6,1), (8,1), (9,2)], #[
    0, 181304587585, 249755628865, 303205530145, 375967201825, 453242010145, 503695581985, 0, 645410628385, 701850145825, 0, 0,
    0, 303205520290, 375967191970, 453242000290, 503695581970, 0, 645410628370, 701850145810, 0, 0, 0, 303205520035,
    375967191715, 453242000035, 503695581715, 0, 645410628115, 697555178515, 0, 0, 0, 0, 375967162900, 453241971220,
    517918138900, 0, 654804492820, 701850145300, 0, 0, 0, 0, 0, 0, 517917090325, 0,
    645370390645, 701188446325, 0, 0, 0, 0, 0, 0, 503636469910, 0, 654802395670, 701188372630,
    0, 0, 0, 0, 0, 0, 0, 590092050775, 655576277335, 724075487575, 0, 0,
    0, 0, 0, 0, 0, 0, 645379790200, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 723521839465, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 11418358833, 15713326113, 18632712993, 22659244833, 26935337761, 31517614881, 36881840673,
    40357110561, 45254787873, 0, 0, 15713326098, 18632712978, 22659244818, 26935337746, 31517614866, 36881830818, 40357110546, 45254787858,
    0, 0, 0, 18632712723, 22659244563, 26935337491, 31517614611, 36881830563, 40357110291, 45254787603, 0, 0,
    0, 0, 22390809108, 26666902036, 32369779220, 36881801748, 40925110804, 45254783508, 0, 0, 0, 0,
    0, 28330639893, 32369779221, 36880753173, 40973517333, 45254717973, 0, 0, 0, 0, 0, 0,
    32383517206, 36327105046, 40925110806, 45220114966, 0, 0, 0, 0, 0, 0, 0, 36880130391,
    40336236887, 45254648151, 0, 0, 0, 0, 0, 0, 0, 0, 40353600168, 43843196568,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 45220045161, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 713511985, 981947425, 1184408353,
    1452843809, 1702404897, 2023113505, 2305114913, 2557821729, 2826257185, 0, 0, 981947410, 1184408338, 1452843794, 1702404882,
    2023113490, 2305114898, 2557821714, 2826257170, 0, 0, 0, 1184408083, 1452843539, 1702404627, 2023113235, 2305114643,
    2557821459, 2826256915, 0, 0, 0, 0, 1452843540, 1702404628, 1969463828, 2270405140, 2522063380, 2826252820,
    0, 0, 0, 0, 0, 1770664469, 2023109141, 2305008149, 2521014805, 2828415509, 0, 0,
    0, 0, 0, 0, 1967366678, 2270405142, 2557817366, 2826252822, 0, 0, 0, 0,
    0, 0, 0, 2304975191, 2520392023, 2741248343, 0, 0, 0, 0, 0, 0,
    0, 0, 2520978088, 2739017368, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 2740199785, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩

private def seed1_3 : Seed :=
  ⟨⟨[8, 0, 0, 1, 1, 4], 25⟩, [(1,2), (2,2), (4,3), (5,3), (6,2), (8,1), (9,1)], #[
    0, 160863525025, 229581953185, 306337716385, 374788757665, 0, 503637776545, 0, 645639993505, 724076806945, 0, 0,
    229586340370, 306342103570, 374793144850, 453288227890, 503642163730, 0, 645642291730, 724076806930, 0, 0, 0, 306325326355,
    374776367635, 453288227875, 503625386515, 0, 645625514515, 724076806675, 0, 0, 0, 0, 0, 453288076660,
    503356951060, 0, 645089692180, 693260210980, 0, 0, 0, 0, 0, 453288076405, 499061983765, 0,
    645088643605, 693260206885, 0, 0, 0, 0, 0, 0, 503637452950, 0, 655541879590, 692884633750,
    0, 0, 0, 0, 0, 0, 0, 0, 655542792775, 724076536135, 0, 0,
    0, 0, 0, 0, 0, 0, 645709111720, 692953753240, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 723521839465, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 10360411185, 14655378465, 19202986785, 23497949985, 28327625505, 32369885985, 36882039585,
    40925283105, 45254787873, 0, 0, 14655378450, 19202986770, 23497949970, 28327625490, 32369885970, 36882039570, 40925283090, 45254787858,
    0, 0, 0, 19202986515, 23497949715, 28327625235, 32369885715, 36882039315, 40925282835, 45254787603, 0, 0,
    0, 0, 23497945620, 28327621140, 32369881620, 36879603060, 40925278740, 45254783508, 0, 0, 0, 0,
    0, 28327555605, 32369816085, 36879602805, 40924230165, 45254717973, 0, 0, 0, 0, 0, 0,
    32381420326, 37066588966, 40925147670, 45220114966, 0, 0, 0, 0, 0, 0, 0, 36881768775,
    40971350599, 45254648135, 0, 0, 0, 0, 0, 0, 0, 0, 40353604008, 43306395288,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 45218996585, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 647525425, 915960865, 1200186145,
    1468621601, 1770472225, 2023113505, 2305114913, 2557821729, 2826257185, 0, 0, 915960850, 1200186130, 1468621586, 1770472210,
    2023113490, 2305114898, 2557821714, 2826257170, 0, 0, 0, 1200185875, 1468621331, 1770471955, 2023113235, 2305114643,
    2557821459, 2826256915, 0, 0, 0, 0, 1468621332, 1770476052, 2023109140, 2305110548, 2557817364, 2826252820,
    0, 0, 0, 0, 0, 1770471957, 2023109141, 2305045013, 2557751829, 2826187285, 0, 0,
    0, 0, 0, 0, 2023834406, 2270442006, 2557751830, 2826187286, 0, 0, 0, 0,
    0, 0, 0, 2304975175, 2522030407, 2828411207, 0, 0, 0, 0, 0, 0,
    0, 0, 2520981928, 2705532568, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 2826183017, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩

private def seed1_4 : Seed :=
  ⟨⟨[0, 8, 0, 1, 1, 4], 25⟩, [(0,2), (2,2), (4,3), (5,3), (6,2), (8,1), (9,1)], #[
    0, 182693753905, 229586340385, 306342103585, 374793144865, 453289276465, 503642163745, 0, 645642291745, 724076806945, 0, 0,
    229580904610, 306336667810, 374787709090, 0, 503636727970, 0, 645638944930, 724076806930, 0, 0, 0, 306395521555,
    374846562835, 453289276435, 503695581715, 0, 645662286355, 724076806675, 0, 0, 0, 0, 0, 453289121140,
    503427146260, 0, 645142192660, 697555178260, 0, 0, 0, 0, 0, 453289120885, 499132178965, 0,
    645125415445, 697555174165, 0, 0, 0, 0, 0, 0, 503636469910, 0, 655558656790, 697178552470,
    0, 0, 0, 0, 0, 0, 0, 0, 655559569735, 724076536135, 0, 0,
    0, 0, 0, 0, 0, 0, 645709107880, 697248716440, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 723521839465, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 11418358833, 14655378465, 19202986785, 23497949985, 28327625505, 32369885985, 36882039585,
    40925283105, 45254787873, 0, 0, 14655378450, 19202986770, 23497949970, 28327625490, 32369885970, 36882039570, 40925283090, 45254787858,
    0, 0, 0, 18632712723, 22659244563, 27186995731, 31249179155, 36882039315, 40340333075, 45254787603, 0, 0,
    0, 0, 22390809108, 26666902036, 31517614612, 36879603060, 40357110292, 45254783508, 0, 0, 0, 0,
    0, 26650124821, 31249179157, 36879602805, 40340333077, 45254717973, 0, 0, 0, 0, 0, 0,
    32382468886, 37083366166, 40925147670, 45220114966, 0, 0, 0, 0, 0, 0, 0, 36881768775,
    40972398919, 45254648135, 0, 0, 0, 0, 0, 0, 0, 0, 40353600168, 43574826648,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 45218996585, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 713511985, 915960865, 1200186145,
    1468621601, 1770472225, 2023113505, 2305114913, 2557821729, 2826257185, 0, 0, 915960850, 1200186130, 1468621586, 1770472210,
    2023113490, 2305114898, 2557821714, 2826257170, 0, 0, 0, 1184408083, 1452843539, 1685627411, 2023113235, 2305114643,
    2557821459, 2826256915, 0, 0, 0, 0, 1452843540, 1702404628, 2023109140, 2305110548, 2557817364, 2826252820,
    0, 0, 0, 0, 0, 1685627413, 2023109141, 2305045013, 2557751829, 2826187285, 0, 0,
    0, 0, 0, 0, 2023899926, 2270442006, 2557751830, 2826187286, 0, 0, 0, 0,
    0, 0, 0, 2304975175, 2522030407, 2828411207, 0, 0, 0, 0, 0, 0,
    0, 0, 2520978088, 2722305688, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 2826183017, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩

private def seed1_5 : Seed :=
  ⟨⟨[0, 0, 8, 1, 1, 4], 25⟩, [(0,2), (1,2), (4,3), (5,3), (6,2), (8,1), (9,1)], #[
    0, 160866863665, 251413230625, 306395521825, 374846563105, 453290325025, 503695581985, 0, 645662286625, 724076806945, 0, 0,
    251413230610, 306395521810, 374846563090, 453290325010, 503695581970, 0, 645662286610, 724076806930, 0, 0, 0, 306319890595,
    374770931875, 0, 503619950755, 0, 645622167715, 724076806675, 0, 0, 0, 0, 0, 453290104180,
    504281838100, 0, 645713768980, 701850145300, 0, 0, 0, 0, 0, 453290103925, 499986870805, 0,
    645445333525, 701850141205, 0, 0, 0, 0, 0, 0, 503619758230, 0, 655575433750, 701456742550,
    0, 0, 0, 0, 0, 0, 0, 0, 655576342855, 724076536135, 0, 0,
    0, 0, 0, 0, 0, 0, 645709042600, 701543618200, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 723521839465, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 10360411185, 15713326113, 18632712993, 22659244833, 27186996001, 31249179425, 36882039585,
    40340333345, 45254787873, 0, 0, 15713326098, 18632712978, 22659244818, 27186995986, 31249179410, 36882039570, 40340333330, 45254787858,
    0, 0, 0, 19202986515, 23497949715, 28327625235, 32369885715, 36882039315, 40925282835, 45254787603, 0, 0,
    0, 0, 23245500948, 27238478356, 32369881620, 36879603060, 40925278740, 45254783508, 0, 0, 0, 0,
    0, 26970042901, 32369816085, 36879602805, 40924230165, 45254717973, 0, 0, 0, 0, 0, 0,
    32383517206, 37100143126, 40925147670, 45220114966, 0, 0, 0, 0, 0, 0, 0, 36881768775,
    40973443399, 45254648135, 0, 0, 0, 0, 0, 0, 0, 0, 40353534888, 43843196568,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 45218996585, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 647525425, 981947425, 1184408353,
    1452843809, 1685627681, 2023113505, 2305114913, 2557821729, 2826257185, 0, 0, 981947410, 1184408338, 1452843794, 1685627666,
    2023113490, 2305114898, 2557821714, 2826257170, 0, 0, 0, 1200185875, 1468621331, 1770471955, 2023113235, 2305114643,
    2557821459, 2826256915, 0, 0, 0, 0, 1468674580, 1770664468, 2023109140, 2305110548, 2557817364, 2826252820,
    0, 0, 0, 0, 0, 1770664469, 2023109141, 2305045013, 2557751829, 2826187285, 0, 0,
    0, 0, 0, 0, 2023965206, 2270442006, 2557751830, 2826187286, 0, 0, 0, 0,
    0, 0, 0, 2304975175, 2560827719, 2741313863, 0, 0, 0, 0, 0, 0,
    0, 0, 2520912808, 2739017368, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 2740199785, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩

private def seed1_6 : Seed :=
  ⟨⟨[8, 0, 0, 8, 1, 4], 25⟩, [(1,2), (2,2), (3,3), (5,3), (6,1), (8,1), (9,2)], #[
    0, 165766575265, 234486047905, 0, 375967130785, 453241939105, 504281842465, 0, 645713773345, 706145112865, 0, 0,
    234486057490, 318206670130, 375967140370, 453241948690, 504281842450, 0, 645713773330, 706145112850, 0, 0, 0, 318206670115,
    375967074835, 453241883155, 504281842195, 0, 645713773075, 706145112595, 0, 0, 0, 0, 375967130020, 453241938340,
    503356951060, 0, 645089692180, 693260210980, 0, 0, 0, 0, 0, 0, 517915953685, 0,
    645371373685, 705214978165, 0, 0, 0, 0, 0, 0, 503637452950, 0, 654801259030, 705214904470,
    0, 0, 0, 0, 0, 0, 0, 590073864535, 655592989015, 724075487575, 0, 0,
    0, 0, 0, 0, 0, 0, 645088810360, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 723521839465, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 10360411185, 14337745953, 20008293153, 23245505313, 27238482721, 32369885985, 36881769633,
    40925283105, 45254787873, 0, 0, 14337745938, 20008293138, 23245505298, 27238482706, 32369885970, 36881779218, 40925283090, 45254787858,
    0, 0, 0, 20008292883, 23245505043, 27238482451, 32369885715, 36881713683, 40925282835, 45254787603, 0, 0,
    0, 0, 23497945620, 28327621140, 32369881620, 36881768868, 40925278740, 45254783508, 0, 0, 0, 0,
    0, 28330701333, 32369816085, 36879616533, 40974561813, 45254717973, 0, 0, 0, 0, 0, 0,
    32384561686, 36325968406, 40925147670, 45220114966, 0, 0, 0, 0, 0, 0, 0, 36880720215,
    40974360919, 45254648151, 0, 0, 0, 0, 0, 0, 0, 0, 40353604008, 44110583448,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 45220045161, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 647537713, 915973153, 1250382625,
    1468678945, 1770668833, 2023113505, 2305114913, 2557821729, 2826257185, 0, 0, 915973138, 1250382610, 1468678930, 1770668818,
    2023113490, 2305114898, 2557821714, 2826257170, 0, 0, 0, 1250382355, 1468678675, 1770668563, 2023113235, 2305114643,
    2557821459, 2826256915, 0, 0, 0, 0, 1468621332, 1770476052, 2023109140, 2305110548, 2557817364, 2826252820,
    0, 0, 0, 0, 0, 1770668565, 2024026645, 2305045013, 2560897557, 2828415509, 0, 0,
    0, 0, 0, 0, 2024026646, 2270442006, 2560897558, 2826252822, 0, 0, 0, 0,
    0, 0, 0, 2319655255, 2520981847, 2757960023, 0, 0, 0, 0, 0, 0,
    0, 0, 2520981928, 2754746008, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 2756911465, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩

private def seed1_7 : Seed :=
  ⟨⟨[0, 8, 0, 8, 1, 4], 25⟩, [(0,2), (2,2), (3,3), (5,3), (6,1), (8,1), (9,2)], #[
    0, 181573023025, 234486057505, 318475105585, 375967140385, 453241948705, 504281842465, 0, 645713773345, 706145112865, 0, 0,
    234486043810, 0, 375967126690, 453241935010, 504281842450, 0, 645713773330, 706145112850, 0, 0, 0, 318475105555,
    375967228435, 453242036755, 517918204435, 0, 654804558355, 706145112595, 0, 0, 0, 0, 375967126180, 453241934500,
    503427146260, 0, 645142192660, 697555178260, 0, 0, 0, 0, 0, 0, 517916107285, 0,
    645370390645, 705214978165, 0, 0, 0, 0, 0, 0, 503636469910, 0, 654801412630, 705214904470,
    0, 0, 0, 0, 0, 0, 0, 590076322135, 655592989015, 724075487575, 0, 0,
    0, 0, 0, 0, 0, 0, 645128131960, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 723521839465, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 11418358833, 14337745953, 20008293153, 23245505313, 27238482721, 32369885985, 36881779233,
    40925283105, 45254787873, 0, 0, 14337745938, 20008293138, 23245505298, 27238482706, 32369885970, 36881765538, 40925283090, 45254787858,
    0, 0, 0, 18632712723, 22659244563, 26935337491, 32369844755, 36881867283, 40925176339, 45254787603, 0, 0,
    0, 0, 22390809108, 26666902036, 31517614612, 36881765028, 40357110292, 45254783508, 0, 0, 0, 0,
    0, 28330701333, 32369844757, 36879770133, 40974561813, 45254717973, 0, 0, 0, 0, 0, 0,
    32384561686, 36326122006, 40925176342, 45220114966, 0, 0, 0, 0, 0, 0, 0, 36881178967,
    40320508247, 45254648151, 0, 0, 0, 0, 0, 0, 0, 0, 40353600168, 44110583448,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 45220045161, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 713511985, 915973153, 1250382625,
    1468678945, 1770668833, 2023113505, 2305114913, 2557821729, 2826257185, 0, 0, 915973138, 1250382610, 1468678930, 1770668818,
    2023113490, 2305114898, 2557821714, 2826257170, 0, 0, 0, 1184408083, 1452843539, 1702404627, 1969529363, 2270470675,
    2522128915, 2826256915, 0, 0, 0, 0, 1452843540, 1702404628, 2023109140, 2305110548, 2557817364, 2826252820,
    0, 0, 0, 0, 0, 1770668565, 2024026645, 2305073685, 2520031765, 2828415509, 0, 0,
    0, 0, 0, 0, 1966383638, 2270470678, 2560897558, 2826252822, 0, 0, 0, 0,
    0, 0, 0, 2319655255, 2521440599, 2757960023, 0, 0, 0, 0, 0, 0,
    0, 0, 2520978088, 2754746008, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 2756911465, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩

private def seed1_8 : Seed :=
  ⟨⟨[0, 0, 8, 8, 1, 4], 25⟩, [(0,2), (1,2), (3,3), (5,3), (6,1), (8,1), (9,2)], #[
    0, 165766580785, 250292499745, 318743541025, 375967228705, 453242037025, 517918204705, 0, 654804558625, 706145112865, 0, 0,
    250292499730, 318743541010, 375967228690, 453242037010, 517918204690, 0, 654804558610, 706145112850, 0, 0, 0, 0,
    375967061155, 453241869475, 504281842195, 0, 645713773075, 706145112595, 0, 0, 0, 0, 375967060900, 453241869220,
    504281838100, 0, 645713768980, 701850145300, 0, 0, 0, 0, 0, 0, 517917520405, 0,
    645353678965, 705214978165, 0, 0, 0, 0, 0, 0, 503619758230, 0, 654802825750, 705214904470,
    0, 0, 0, 0, 0, 0, 0, 590098932055, 655592989015, 724075487575, 0, 0,
    0, 0, 0, 0, 0, 0, 645489890680, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 723521839465, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 10360411185, 14337745953, 18632712993, 22659244833, 26935337761, 32369845025, 36881867553,
    40925176609, 45254787873, 0, 0, 14337745938, 18632712978, 22659244818, 26935337746, 32369845010, 36881867538, 40925176594, 45254787858,
    0, 0, 0, 20008292883, 23245505043, 27238482451, 32369885715, 36881700003, 40925282835, 45254787603, 0, 0,
    0, 0, 23245500948, 27238478356, 32369881620, 36881699748, 40925278740, 45254783508, 0, 0, 0, 0,
    0, 28330701333, 32369816085, 36881183253, 40974561813, 45254717973, 0, 0, 0, 0, 0, 0,
    32384561686, 36327535126, 40925147670, 45220114966, 0, 0, 0, 0, 0, 0, 0, 36880720215,
    40343118167, 45254648151, 0, 0, 0, 0, 0, 0, 0, 0, 40353534888, 44110583448,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 45220045161, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 647537713, 915973153, 1184408353,
    1452843809, 1702404897, 1969529633, 2270470945, 2522129185, 2826257185, 0, 0, 915973138, 1184408338, 1452843794, 1702404882,
    1969529618, 2270470930, 2522129170, 2826257170, 0, 0, 0, 1250382355, 1468678675, 1770668563, 2023113235, 2305114643,
    2557821459, 2826256915, 0, 0, 0, 0, 1468674580, 1770664468, 2023109140, 2305110548, 2557817364, 2826252820,
    0, 0, 0, 0, 0, 1770664469, 2024026645, 2305045013, 2521444885, 2828415509, 0, 0,
    0, 0, 0, 0, 1967796758, 2270442006, 2560897558, 2826252822, 0, 0, 0, 0,
    0, 0, 0, 2319655255, 2560827735, 2757960023, 0, 0, 0, 0, 0, 0,
    0, 0, 2520912808, 2754746008, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 2756911465, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩

private def seed1_9 : Seed :=
  ⟨⟨[0, 0, 0, 9, 1, 4], 25⟩, [(0,3), (1,3), (2,3), (5,4), (6,2), (8,1), (9,1)], #[
    0, 165769671985, 234489148705, 0, 374912672545, 453291496225, 504281842465, 0, 645713773345, 724076806945, 0, 0,
    234489148690, 0, 374912672530, 453291496210, 504281842450, 0, 645713773330, 724076806930, 0, 0, 0, 0,
    374912672275, 453291495955, 504281842195, 0, 645713773075, 724076806675, 0, 0, 0, 0, 0, 0,
    503351515300, 0, 645085362340, 724074370420, 0, 0, 0, 0, 0, 0, 501044621845, 0,
    645085309045, 706397745685, 0, 0, 0, 0, 0, 0, 503351388310, 0, 655594172950, 705214904470,
    0, 0, 0, 0, 0, 0, 0, 0, 655592989015, 724076536135, 0, 0,
    0, 0, 0, 0, 0, 0, 645085361320, 706340853400, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 723521839465, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 10360411185, 14655378465, 20008293153, 23245505313, 27238482721, 32369885985, 36882039585,
    40925283105, 45254787873, 0, 0, 14655378450, 20008293138, 23245505298, 27238482706, 32369885970, 36882039570, 40925283090, 45254787858,
    0, 0, 0, 20008292883, 23245505043, 27238482451, 32369885715, 36882039315, 40925282835, 45254787603, 0, 0,
    0, 0, 23497945620, 28327621140, 32369881620, 36879603060, 40925278740, 45254783508, 0, 0, 0, 0,
    0, 28330701333, 32369816085, 36879602805, 40974561813, 45254717973, 0, 0, 0, 0, 0, 0,
    32384561686, 37118882326, 40925147670, 45220114966, 0, 0, 0, 0, 0, 0, 0, 36881768775,
    40974360919, 45254648135, 0, 0, 0, 0, 0, 0, 0, 0, 40352486568, 44110583448,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 45218996585, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 647525425, 915960865, 1250382625,
    1468678945, 1770668833, 2023113505, 2305114913, 2557821729, 2826257185, 0, 0, 915960850, 1250382610, 1468678930, 1770668818,
    2023113490, 2305114898, 2557821714, 2826257170, 0, 0, 0, 1250382355, 1468678675, 1770668563, 2023113235, 2305114643,
    2557821459, 2826256915, 0, 0, 0, 0, 1468621332, 1770476052, 2023109140, 2305110548, 2557817364, 2826252820,
    0, 0, 0, 0, 0, 1770668565, 2024026645, 2305045013, 2560897557, 2826187285, 0, 0,
    0, 0, 0, 0, 2024026646, 2270442006, 2560897558, 2826187286, 0, 0, 0, 0,
    0, 0, 0, 2304975175, 2522030407, 2828411207, 0, 0, 0, 0, 0, 0,
    0, 0, 2519864488, 2754746008, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 2756911465, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩

private def seed1_10 : Seed :=
  ⟨⟨[8, 0, 0, 1, 4, 4], 25⟩, [(1,2), (2,2), (3,3), (5,3), (6,1), (8,2), (9,1)], #[
    0, 165712001185, 234430429345, 0, 383915423905, 452366465185, 499879614625, 0, 645639993505, 723507565345, 0, 0,
    234432727570, 307259413810, 383917722130, 452368763410, 499883018770, 0, 645642291730, 723507565330, 0, 0, 0, 307259413795,
    383900944915, 452351986195, 499866241555, 0, 645625514515, 723507565075, 0, 0, 0, 0, 383915239540, 452366280820,
    518104109860, 0, 645639809140, 693153142900, 0, 0, 0, 0, 0, 0, 499061983765, 0,
    645088643605, 693260206885, 0, 0, 0, 0, 0, 0, 499060935190, 0, 640793676310, 692991771430,
    0, 0, 0, 0, 0, 0, 0, 593084363335, 655542792775, 724076536135, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 693256791160, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 723507159385, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 10294424625, 14589391905, 19202986785, 23245308705, 27271840545, 32369885985, 36312797985,
    40924238625, 45254787873, 0, 0, 14589391890, 19202986770, 23245308690, 27271840530, 32369885970, 36312797970, 40924238610, 45254787858,
    0, 0, 0, 19202986515, 23245308435, 27271840275, 32369885715, 36312797715, 40924238355, 45254787603, 0, 0,
    0, 0, 22320613908, 26614532628, 32369881620, 37067772708, 40971424548, 45254783508, 0, 0, 0, 0,
    0, 28327555605, 32369816085, 36309178005, 40924230165, 45254717973, 0, 0, 0, 0, 0, 0,
    32368767510, 36309177750, 40924164630, 45253669398, 0, 0, 0, 0, 0, 0, 0, 36881768775,
    40971350599, 45253599559, 0, 0, 0, 0, 0, 0, 0, 0, 40353604008, 43323172248,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 45218996569, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 630748209, 899183649, 1200182049,
    1502036769, 1770472225, 2023047969, 2305114913, 2557760289, 2828354337, 0, 0, 899183634, 1200182034, 1502036754, 1770472210,
    2023047954, 2305114898, 2557760274, 2828354322, 0, 0, 0, 1200181779, 1502036499, 1770471955, 2023047699, 2305114643,
    2557760019, 2828354067, 0, 0, 0, 0, 1382648340, 1650035220, 2023043604, 2305110548, 2560709412, 2828349972,
    0, 0, 0, 0, 0, 1770471957, 2023109141, 2305045013, 2557751829, 2826187285, 0, 0,
    0, 0, 0, 0, 2023043606, 2303996438, 2557751830, 2826187286, 0, 0, 0, 0,
    0, 0, 0, 2303926599, 2522030407, 2828345671, 0, 0, 0, 0, 0, 0,
    0, 0, 2504204712, 2705532312, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 2826183001, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩

private def seed1_11 : Seed :=
  ⟨⟨[0, 8, 0, 1, 4, 4], 25⟩, [(0,2), (2,2), (3,3), (5,3), (6,1), (8,2), (9,1)], #[
    0, 182658176305, 234432727585, 307260462385, 383917722145, 452368763425, 499883018785, 0, 645642291745, 723507565345, 0, 0,
    234429380770, 0, 383914375330, 452365416610, 499878566050, 0, 645638944930, 723507565330, 0, 0, 0, 307260462355,
    383937716755, 452388758035, 499920708115, 0, 645662286355, 723507565075, 0, 0, 0, 0, 383914256500, 452365297780,
    518120887060, 0, 645638826100, 697447061620, 0, 0, 0, 0, 0, 0, 499132178965, 0,
    645125415445, 697555174165, 0, 0, 0, 0, 0, 0, 499115401750, 0, 640830448150, 697286738710,
    0, 0, 0, 0, 0, 0, 0, 593352798535, 655559569735, 724076536135, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 697551754360, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 723507159385, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 11418358833, 14589391905, 19202986785, 23245308705, 27271840545, 32369885985, 36312797985,
    40924238625, 45254787873, 0, 0, 14589391890, 19202986770, 23245308690, 27271840530, 32369885970, 36312797970, 40924238610, 45254787858,
    0, 0, 0, 18884370963, 22659244563, 26937434643, 31232401939, 36312797715, 40071897619, 45254787603, 0, 0,
    0, 0, 22390809108, 26668999188, 32369881620, 37084549908, 40972473108, 45254783508, 0, 0, 0, 0,
    0, 26650124821, 31249179157, 36309178005, 40340333077, 45254717973, 0, 0, 0, 0, 0, 0,
    31232401942, 36309177750, 40071897622, 45253669398, 0, 0, 0, 0, 0, 0, 0, 36881768775,
    40972398919, 45253599559, 0, 0, 0, 0, 0, 0, 0, 0, 40353600168, 43591603608,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 45218996569, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 713643057, 899183649, 1200182049,
    1502036769, 1770472225, 2023047969, 2305114913, 2557760289, 2828354337, 0, 0, 899183634, 1200182034, 1502036754, 1770472210,
    2023047954, 2305114898, 2557760274, 2828354322, 0, 0, 0, 1167630867, 1452843539, 1704501779, 2023047699, 2305114643,
    2557760019, 2828354067, 0, 0, 0, 0, 1452843540, 1704501780, 2023043604, 2305110548, 2560774932, 2828349972,
    0, 0, 0, 0, 0, 1685627413, 2023109141, 2305045013, 2557751829, 2826187285, 0, 0,
    0, 0, 0, 0, 2023043606, 2303996438, 2557751830, 2826187286, 0, 0, 0, 0,
    0, 0, 0, 2303926599, 2522030407, 2828345671, 0, 0, 0, 0, 0, 0,
    0, 0, 2504200872, 2722305432, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 2826183001, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩

private def seed1_12 : Seed :=
  ⟨⟨[0, 0, 8, 1, 4, 4], 25⟩, [(0,2), (1,2), (3,3), (5,3), (6,1), (8,2), (9,1)], #[
    0, 165713250865, 251377653025, 307261510945, 383937717025, 452388758305, 499920708385, 0, 645662286625, 723507565345, 0, 0,
    251377653010, 307261510930, 383937717010, 452388758290, 499920708370, 0, 645662286610, 723507565330, 0, 0, 0, 0,
    383897598115, 452348639395, 499861788835, 0, 645622167715, 723507565075, 0, 0, 0, 0, 383897544820, 452348586100,
    518137664020, 0, 645622114420, 701725251700, 0, 0, 0, 0, 0, 0, 499986870805, 0,
    645445333525, 701850141205, 0, 0, 0, 0, 0, 0, 499718435350, 0, 641150366230, 701581705750,
    0, 0, 0, 0, 0, 0, 0, 593621229895, 655576342855, 724076536135, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 701846656120, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 723507159385, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 10294424625, 15713326113, 18884371233, 22659244833, 26937434913, 31232402209, 36312797985,
    40071897889, 45254787873, 0, 0, 15713326098, 18884371218, 22659244818, 26937434898, 31232402194, 36312797970, 40071897874, 45254787858,
    0, 0, 0, 19202986515, 23245308435, 27271840275, 32369885715, 36312797715, 40924238355, 45254787603, 0, 0,
    0, 0, 23245500948, 27272032788, 32369881620, 37101326868, 40973521428, 45254783508, 0, 0, 0, 0,
    0, 26970042901, 32369816085, 36309178005, 40924230165, 45254717973, 0, 0, 0, 0, 0, 0,
    32368767510, 36309177750, 40924164630, 45253669398, 0, 0, 0, 0, 0, 0, 0, 36881768775,
    40973443399, 45253599559, 0, 0, 0, 0, 0, 0, 0, 0, 40353534888, 43859973528,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 45218996569, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 630748209, 982078497, 1167631137,
    1452843809, 1704502049, 2023047969, 2305114913, 2557760289, 2828354337, 0, 0, 982078482, 1167631122, 1452843794, 1704502034,
    2023047954, 2305114898, 2557760274, 2828354322, 0, 0, 0, 1200181779, 1502036499, 1770471955, 2023047699, 2305114643,
    2557760019, 2828354067, 0, 0, 0, 0, 1502229012, 1770664468, 2023043604, 2305110548, 2560840212, 2828349972,
    0, 0, 0, 0, 0, 1770664469, 2023109141, 2305045013, 2557751829, 2826187285, 0, 0,
    0, 0, 0, 0, 2023043606, 2303996438, 2557751830, 2826187286, 0, 0, 0, 0,
    0, 0, 0, 2303926599, 2560827719, 2828345671, 0, 0, 0, 0, 0, 0,
    0, 0, 2504135592, 2739017112, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 2741248345, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩

private def seed1_13 : Seed :=
  ⟨⟨[8, 0, 0, 0, 9, 4], 25⟩, [(1,3), (2,3), (3,3), (5,4), (6,1), (8,1), (9,2)], #[
    0, 155534783905, 223985825185, 288410334625, 0, 0, 505339593505, 0, 645371623585, 710692717345, 0, 0,
    225108777490, 289533286930, 0, 453242393650, 505339593490, 0, 645374904850, 710692717330, 0, 0, 0, 285238319635,
    0, 453242393635, 505339593235, 0, 645358127635, 710692717075, 0, 0, 0, 0, 0, 453242393380,
    505339589140, 0, 645089692180, 710692712980, 0, 0, 0, 0, 0, 0, 517917057445, 0,
    645371373685, 692616337525, 0, 0, 0, 0, 0, 0, 503637452950, 0, 654808531750, 692616263830,
    0, 0, 0, 0, 0, 0, 0, 590091524695, 655542727255, 724075487575, 0, 0,
    0, 0, 0, 0, 0, 0, 645371372920, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 723521839465, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 10360411185, 14655575073, 18950542113, 24303256353, 28330771233, 32369885985, 36880721313,
    40975614753, 45254787873, 0, 0, 14655575058, 18950542098, 24303256338, 28330771218, 32369885970, 36880734738, 40975614738, 45254787858,
    0, 0, 0, 18950541843, 24303256083, 28330770963, 32369885715, 36880669203, 40975614483, 45254787603, 0, 0,
    0, 0, 24303251988, 28330766868, 32369881620, 36879620628, 40975610388, 45254783508, 0, 0, 0, 0,
    0, 28330509093, 32369816085, 36880720293, 40971420453, 45254717973, 0, 0, 0, 0, 0, 0,
    32385544726, 36333241126, 40975479318, 45220114966, 0, 0, 0, 0, 0, 0, 0, 36880720215,
    40971285079, 45254648151, 0, 0, 0, 0, 0, 0, 0, 0, 40353604008, 44362241688,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 45220045161, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 647525681, 915961121, 1184396577,
    1518953249, 1770672929, 2024096545, 2305114913, 2560967457, 2826257185, 0, 0, 915961106, 1184396562, 1518953234, 1770672914,
    2024096530, 2305114898, 2560967442, 2826257170, 0, 0, 0, 1184396563, 1518952979, 1770672659, 2024096275, 2305114643,
    2560967187, 2826256915, 0, 0, 0, 0, 1518952980, 1770672660, 2024092180, 2305110548, 2560963092, 2826252820,
    0, 0, 0, 0, 0, 1770656549, 2023109141, 2305045013, 2560705317, 2828415509, 0, 0,
    0, 0, 0, 0, 2024092182, 2320773654, 2560963094, 2826252822, 0, 0, 0, 0,
    0, 0, 0, 2304975191, 2520981847, 2828411223, 0, 0, 0, 0, 0, 0,
    0, 0, 2520981928, 2771523224, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 2772640105, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩

private def seed1_14 : Seed :=
  ⟨⟨[0, 8, 0, 0, 9, 4], 25⟩, [(0,3), (2,3), (3,3), (5,4), (6,1), (8,1), (9,2)], #[
    0, 181857248305, 225108777505, 289533286945, 0, 453242397745, 505339593505, 0, 645374904865, 710692717345, 0, 0,
    223717389730, 288141899170, 0, 0, 505339593490, 0, 645370575010, 710692717330, 0, 0, 0, 303205556755,
    0, 453242397715, 517917221395, 0, 645410628115, 710692717075, 0, 0, 0, 0, 0, 453242397460,
    517916172820, 0, 645142192660, 710692712980, 0, 0, 0, 0, 0, 0, 517917053605, 0,
    645370390645, 696910256245, 0, 0, 0, 0, 0, 0, 503636469910, 0, 654808597270, 696910182550,
    0, 0, 0, 0, 0, 0, 0, 590091463255, 655559504215, 724075487575, 0, 0,
    0, 0, 0, 0, 0, 0, 645370389880, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 723521839465, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 11418358833, 14655575073, 18950542113, 24303256353, 28330771233, 32369885985, 36880734753,
    40975614753, 45254787873, 0, 0, 14655575058, 18950542098, 24303256338, 28330771218, 32369885970, 36880717218, 40975614738, 45254787858,
    0, 0, 0, 18632712723, 22659244563, 28327649811, 32369910291, 36880884243, 40357110291, 45254787603, 0, 0,
    0, 0, 22390809108, 28327649812, 32369910292, 36879835668, 40357110292, 45254783508, 0, 0, 0, 0,
    0, 28330574613, 32369816085, 36880716453, 40972469013, 45254717973, 0, 0, 0, 0, 0, 0,
    32385544726, 36333306646, 40975479318, 45220114966, 0, 0, 0, 0, 0, 0, 0, 36880720215,
    40972333399, 45254648151, 0, 0, 0, 0, 0, 0, 0, 0, 40353600168, 44362241688,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 45220045161, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 713511985, 915961121, 1184396577,
    1518953249, 1770672929, 2024096545, 2305114913, 2560967457, 2826257185, 0, 0, 915961106, 1184396562, 1518953234, 1770672914,
    2024096530, 2305114898, 2560967442, 2826257170, 0, 0, 0, 1184408083, 1452843539, 1702404627, 2024096275, 2305139219,
    2521145875, 2826256915, 0, 0, 0, 0, 1452843540, 1702404628, 2024092180, 2305139220, 2520097300, 2826252820,
    0, 0, 0, 0, 0, 1770660629, 2023109141, 2305045013, 2560770837, 2828415509, 0, 0,
    0, 0, 0, 0, 2024092182, 2320773654, 2557846038, 2826252822, 0, 0, 0, 0,
    0, 0, 0, 2304975191, 2520981847, 2828411223, 0, 0, 0, 0, 0, 0,
    0, 0, 2520978088, 2771523224, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 2772640105, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩

private def seed1_15 : Seed :=
  ⟨⟨[0, 0, 8, 0, 9, 4], 25⟩, [(0,3), (1,3), (3,3), (5,4), (6,1), (8,1), (9,2)], #[
    0, 156389300785, 250576725025, 303205557025, 0, 453242401825, 517917221665, 0, 645410628385, 710692717345, 0, 0,
    250576725010, 303205557010, 0, 453242401810, 517917221650, 0, 645410628370, 710692717330, 0, 0, 0, 283846931875,
    0, 0, 505339593235, 0, 645353797795, 710692717075, 0, 0, 0, 0, 0, 453242401300,
    517918568980, 0, 645713768980, 710692712980, 0, 0, 0, 0, 0, 0, 517916988325, 0,
    645353678965, 701188446325, 0, 0, 0, 0, 0, 0, 503619758230, 0, 654808662550, 701188372630,
    0, 0, 0, 0, 0, 0, 0, 590090418775, 655576277335, 724075487575, 0, 0,
    0, 0, 0, 0, 0, 0, 645353678200, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 723521839465, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 10360411185, 14655575073, 18632712993, 22659244833, 28327650081, 32369910561, 36880884513,
    40357110561, 45254787873, 0, 0, 14655575058, 18632712978, 22659244818, 28327650066, 32369910546, 36880884498, 40357110546, 45254787858,
    0, 0, 0, 18950541843, 24303256083, 28330770963, 32369885715, 36880651683, 40975614483, 45254787603, 0, 0,
    0, 0, 23245500948, 27238478356, 32369881620, 36882231828, 40925540884, 45254783508, 0, 0, 0, 0,
    0, 28330639893, 32369816085, 36880651173, 40973517333, 45254717973, 0, 0, 0, 0, 0, 0,
    32385544726, 36333371926, 40925540886, 45220114966, 0, 0, 0, 0, 0, 0, 0, 36880720215,
    40973377879, 45254648151, 0, 0, 0, 0, 0, 0, 0, 0, 40353534888, 44362241688,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 45220045161, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 647525681, 981947425, 1184408353,
    1452843809, 1702404897, 2024096545, 2305139489, 2521146145, 2826257185, 0, 0, 981947410, 1184408338, 1452843794, 1702404882,
    2024096530, 2305139474, 2521146130, 2826257170, 0, 0, 0, 1184396563, 1518952979, 1770672659, 2024096275, 2305114643,
    2560967187, 2826256915, 0, 0, 0, 0, 1468674580, 1770664468, 2024092180, 2270835220, 2522493460, 2826252820,
    0, 0, 0, 0, 0, 1770664469, 2023109141, 2305045013, 2560836117, 2828415509, 0, 0,
    0, 0, 0, 0, 2024092182, 2270835222, 2560963094, 2826252822, 0, 0, 0, 0,
    0, 0, 0, 2304975191, 2560827735, 2741248343, 0, 0, 0, 0, 0, 0,
    0, 0, 2520912808, 2771523224, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 2772640105, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩

private def seed1_16 : Seed :=
  ⟨⟨[0, 0, 0, 1, 9, 4], 25⟩, [(0,3), (1,3), (2,3), (5,4), (6,2), (8,1), (9,1)], #[
    0, 165769737265, 234489213985, 306461631265, 0, 453292540705, 505339593505, 0, 645763908385, 710692717345, 0, 0,
    234489213970, 306461631250, 0, 453292540690, 505339593490, 0, 645763908370, 710692717330, 0, 0, 0, 306461630995,
    0, 453292540435, 505339593235, 0, 645763908115, 710692717075, 0, 0, 0, 0, 0, 0,
    505339589140, 0, 645085374580, 710692712980, 0, 0, 0, 0, 0, 0, 499056548005, 0,
    645085296805, 724074370165, 0, 0, 0, 0, 0, 0, 499056486550, 0, 655610884630, 709509806230,
    0, 0, 0, 0, 0, 0, 0, 0, 655609766215, 724076536135, 0, 0,
    0, 0, 0, 0, 0, 0, 645085296040, 710619043480, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 723521839465, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 10360411185, 14655575073, 18950542113, 24303256353, 28330771233, 32369885985, 36882039585,
    40975614753, 45254787873, 0, 0, 14655575058, 18950542098, 24303256338, 28330771218, 32369885970, 36882039570, 40975614738, 45254787858,
    0, 0, 0, 18950541843, 24303256083, 28330770963, 32369885715, 36882039315, 40975614483, 45254787603, 0, 0,
    0, 0, 24303251988, 28330766868, 32369881620, 36879603060, 40975610388, 45254783508, 0, 0, 0, 0,
    0, 28327555605, 32369816085, 36879602805, 40924230165, 45254717973, 0, 0, 0, 0, 0, 0,
    32385544726, 37135594006, 40975479318, 45220114966, 0, 0, 0, 0, 0, 0, 0, 36881768775,
    40975409479, 45254648135, 0, 0, 0, 0, 0, 0, 0, 0, 40335709608, 44362241688,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 44413690217, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 647525425, 915960865, 1200247585,
    1518813985, 1770472225, 2024096545, 2305114913, 2560967457, 2826257185, 0, 0, 915960850, 1200247570, 1518813970, 1770472210,
    2024096530, 2305114898, 2560967442, 2826257170, 0, 0, 0, 1200247315, 1518813715, 1770471955, 2024096275, 2305114643,
    2560967187, 2826256915, 0, 0, 0, 0, 1518952980, 1770672660, 2024092180, 2305110548, 2560963092, 2826252820,
    0, 0, 0, 0, 0, 1770471957, 2023109141, 2305045013, 2557751829, 2826187285, 0, 0,
    0, 0, 0, 0, 2024092182, 2320773654, 2557751830, 2775855638, 0, 0, 0, 0,
    0, 0, 0, 2320703815, 2522030407, 2774737223, 0, 0, 0, 0, 0, 0,
    0, 0, 2519864744, 2771523224, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 2772640105, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩

private def seed1_17 : Seed :=
  ⟨⟨[0, 0, 0, 8, 9, 4], 25⟩, [(0,3), (1,3), (2,3), (5,4), (6,1), (8,1), (9,2)], #[
    0, 165766603825, 234486080545, 319296201505, 0, 453242405665, 517918573345, 0, 645713773345, 710692717345, 0, 0,
    234486080530, 319296201490, 0, 453242405650, 517918573330, 0, 645713773330, 710692717330, 0, 0, 0, 319296201235,
    0, 453242405395, 517918573075, 0, 645713773075, 710692717075, 0, 0, 0, 0, 0, 0,
    505339589140, 0, 645085362340, 710692712980, 0, 0, 0, 0, 0, 0, 517915940005, 0,
    645085309045, 705214978165, 0, 0, 0, 0, 0, 0, 503351388310, 0, 654808723990, 705214904470,
    0, 0, 0, 0, 0, 0, 0, 590073645655, 655592989015, 724075487575, 0, 0,
    0, 0, 0, 0, 0, 0, 645085308280, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 723521839465, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 10360411185, 14337745953, 18950542113, 23245505313, 27238482721, 32369885985, 36882236193,
    40925545249, 45254787873, 0, 0, 14337745938, 18950542098, 23245505298, 27238482706, 32369885970, 36882236178, 40925545234, 45254787858,
    0, 0, 0, 18950541843, 23245505043, 27238482451, 32369885715, 36882235923, 40925544979, 45254787603, 0, 0,
    0, 0, 24303251988, 28330766868, 32369881620, 36879603108, 40975610388, 45254783508, 0, 0, 0, 0,
    0, 28330701333, 32369816085, 36879602853, 40974561813, 45254717973, 0, 0, 0, 0, 0, 0,
    32385544726, 36333433366, 40975479318, 45220114966, 0, 0, 0, 0, 0, 0, 0, 36880720215,
    40974360919, 45254648151, 0, 0, 0, 0, 0, 0, 0, 0, 40352486568, 44362241688,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 45220045161, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 647537713, 915973153, 1250382625,
    1468678945, 1770668833, 2024096545, 2270839585, 2522497825, 2826257185, 0, 0, 915973138, 1250382610, 1468678930, 1770668818,
    2024096530, 2270839570, 2522497810, 2826257170, 0, 0, 0, 1250382355, 1468678675, 1770668563, 2024096275, 2270839315,
    2522497555, 2826256915, 0, 0, 0, 0, 1518952980, 1770672660, 2024092180, 2305110548, 2560963092, 2826252820,
    0, 0, 0, 0, 0, 1770668565, 2024026645, 2305045013, 2560897557, 2828415509, 0, 0,
    0, 0, 0, 0, 1973694998, 2320773654, 2560897558, 2826252822, 0, 0, 0, 0,
    0, 0, 0, 2319655255, 2520981847, 2757960023, 0, 0, 0, 0, 0, 0,
    0, 0, 2519864488, 2754746008, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 2772640105, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩

private def seed1_18 : Seed :=
  ⟨⟨[0, 0, 0, 1, 12, 4], 25⟩, [(0,3), (1,3), (2,3), (5,4), (6,1), (8,2), (9,1)], #[
    0, 165719602225, 234439078945, 307263791905, 0, 452490380065, 518174163745, 0, 645763908385, 710440076065, 0, 0,
    234439078930, 307263791890, 0, 452490380050, 518174163730, 0, 645763908370, 710440076050, 0, 0, 0, 307263791635,
    0, 452490379795, 518174163475, 0, 645763908115, 710440075795, 0, 0, 0, 0, 0, 0,
    518174159380, 0, 645085374580, 709509945460, 0, 0, 0, 0, 0, 0, 499056548005, 0,
    645085296805, 723503945365, 0, 0, 0, 0, 0, 0, 499056486550, 0, 642776314390, 711227355670,
    0, 0, 0, 0, 0, 0, 0, 594205155655, 655609766215, 724076536135, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 711189468280, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 723507159385, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 10360607793, 14655575073, 18950542113, 24303256353, 28330771233, 32369885985, 37137826593,
    40975614753, 45254787873, 0, 0, 14655575058, 18950542098, 24303256338, 28330771218, 32369885970, 37137826578, 40975614738, 45254787858,
    0, 0, 0, 18950541843, 24303256083, 28330770963, 32369885715, 37137826323, 40975614483, 45254787603, 0, 0,
    0, 0, 24303251988, 28330766868, 32369881620, 37137822228, 40975610388, 45254783508, 0, 0, 0, 0,
    0, 28327555605, 32369816085, 36309178005, 40924230165, 45254717973, 0, 0, 0, 0, 0, 0,
    32368767510, 36309177750, 40975479318, 45253669398, 0, 0, 0, 0, 0, 0, 0, 36881768775,
    40975409479, 45253599559, 0, 0, 0, 0, 0, 0, 0, 0, 40335709608, 44362241688,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 45218996569, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 630748209, 899183649, 1200182049,
    1502036769, 1770472225, 2023047969, 2305114913, 2560967457, 2828354337, 0, 0, 899183634, 1200182034, 1502036754, 1770472210,
    2023047954, 2305114898, 2560967442, 2828354322, 0, 0, 0, 1200181779, 1502036499, 1770471955, 2023047699, 2305114643,
    2560967187, 2828354067, 0, 0, 0, 0, 1518952980, 1770672660, 2023043604, 2305110548, 2560963092, 2828349972,
    0, 0, 0, 0, 0, 1770471957, 2023109141, 2305045013, 2557751829, 2826187285, 0, 0,
    0, 0, 0, 0, 2023043606, 2303996438, 2557751830, 2826187286, 0, 0, 0, 0,
    0, 0, 0, 2303926599, 2522030407, 2774737223, 0, 0, 0, 0, 0, 0,
    0, 0, 2519864744, 2771523224, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 2826183001, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩

private def seed1_19 : Seed :=
  ⟨⟨[8, 0, 0, 0, 1, 5], 25⟩, [(1,3), (2,3), (3,3), (4,4), (6,2), (8,1), (9,1)], #[
    0, 155515787425, 223966828705, 288391338145, 0, 0, 503637776545, 0, 645371623585, 724078773025, 0, 0,
    224804833810, 289229343250, 375432811570, 0, 503642163730, 0, 645374904850, 724078773010, 0, 0, 0, 284934375955,
    375432811555, 0, 503625386515, 0, 645358127635, 724078772755, 0, 0, 0, 0, 375432811300, 0,
    503356951060, 0, 645089692180, 724078768660, 0, 0, 0, 0, 0, 0, 509366846245, 0,
    646268928805, 692616337525, 0, 0, 0, 0, 0, 0, 503637452950, 0, 655540561270, 692616263830,
    0, 0, 0, 0, 0, 0, 0, 0, 655542727255, 724075487575, 0, 0,
    0, 0, 0, 0, 0, 0, 646212428200, 692616263320, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 723521839465, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 10360411185, 14655378465, 18950345505, 23497949985, 28327625505, 32369885985, 36884005665,
    40926266145, 45254787873, 0, 0, 14655378450, 18950345490, 23497949970, 28327625490, 32369885970, 36884005650, 40926266130, 45254787858,
    0, 0, 0, 18950345235, 23497949715, 28327625235, 32369885715, 36884005395, 40926265875, 45254787603, 0, 0,
    0, 0, 23497945620, 28327621140, 32369881620, 36884001300, 40926261780, 45254783508, 0, 0, 0, 0,
    0, 28330509093, 32369816085, 37065270901, 40926196245, 45254717973, 0, 0, 0, 0, 0, 0,
    32381420326, 37065270646, 40925147670, 45220114966, 0, 0, 0, 0, 0, 0, 0, 36880720215,
    40971285079, 45254648151, 0, 0, 0, 0, 0, 0, 0, 0, 40353604008, 43306395288,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 45220045161, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 647525681, 915961121, 1184396577,
    1468621601, 1770476321, 2023113505, 2305114913, 2524267297, 2826257185, 0, 0, 915961106, 1184396562, 1468621586, 1770476306,
    2023113490, 2305114898, 2524267282, 2826257170, 0, 0, 0, 1184396563, 1468621331, 1770476051, 2023113235, 2305114643,
    2524267027, 2826256915, 0, 0, 0, 0, 1468621332, 1770476052, 2023109140, 2305110548, 2524262932, 2826252820,
    0, 0, 0, 0, 0, 1770656549, 2023109141, 2305045013, 2557882901, 2828415509, 0, 0,
    0, 0, 0, 0, 2023834406, 2270442006, 2557817366, 2826252822, 0, 0, 0, 0,
    0, 0, 0, 2304975191, 2520981847, 2828411223, 0, 0, 0, 0, 0, 0,
    0, 0, 2520981928, 2705532568, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 2826248553, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩

private def seed1_20 : Seed :=
  ⟨⟨[0, 8, 0, 0, 1, 5], 25⟩, [(0,3), (2,3), (3,3), (4,4), (6,2), (8,1), (9,1)], #[
    0, 182693876785, 224804833825, 289229343265, 375432815665, 0, 503642163745, 0, 645374904865, 724078773025, 0, 0,
    223698393250, 288122902690, 0, 0, 503636727970, 0, 645370575010, 724078773010, 0, 0, 0, 298342457875,
    375432815635, 0, 503695581715, 0, 645410628115, 724078772755, 0, 0, 0, 0, 375432815380, 0,
    503427146260, 0, 645142192660, 724078768660, 0, 0, 0, 0, 0, 0, 509366911765, 0,
    646268994325, 696910256245, 0, 0, 0, 0, 0, 0, 503636469910, 0, 655557334390, 696910182550,
    0, 0, 0, 0, 0, 0, 0, 0, 655559504215, 724075487575, 0, 0,
    0, 0, 0, 0, 0, 0, 646212424360, 696910182040, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 723521839465, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 11418358833, 14655378465, 18950345505, 23497949985, 28327625505, 32369885985, 36884005665,
    40926266145, 45254787873, 0, 0, 14655378450, 18950345490, 23497949970, 28327625490, 32369885970, 36884005650, 40926266130, 45254787858,
    0, 0, 0, 18632712723, 22659244563, 26935337491, 31517614611, 36884005395, 40357110291, 45254787603, 0, 0,
    0, 0, 22390809108, 26666902036, 31517614612, 36884001300, 40357110292, 45254783508, 0, 0, 0, 0,
    0, 28330574613, 32369816085, 37082044021, 40926196245, 45254717973, 0, 0, 0, 0, 0, 0,
    32382468886, 37082043766, 40925147670, 45220114966, 0, 0, 0, 0, 0, 0, 0, 36880720215,
    40972333399, 45254648151, 0, 0, 0, 0, 0, 0, 0, 0, 40353600168, 43574826648,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 45220045161, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 713511985, 915961121, 1184396577,
    1468621601, 1770476321, 2023113505, 2305114913, 2524267297, 2826257185, 0, 0, 915961106, 1184396562, 1468621586, 1770476306,
    2023113490, 2305114898, 2524267282, 2826257170, 0, 0, 0, 1184408083, 1452843539, 1702404627, 1989714451, 2305114643,
    2524488211, 2826256915, 0, 0, 0, 0, 1452843540, 1702404628, 1989714452, 2305110548, 2524488212, 2826252820,
    0, 0, 0, 0, 0, 1770660629, 1989714453, 2305045013, 2524488213, 2828415509, 0, 0,
    0, 0, 0, 0, 2023899926, 2270442006, 2557817366, 2826252822, 0, 0, 0, 0,
    0, 0, 0, 2304975191, 2520981847, 2828411223, 0, 0, 0, 0, 0, 0,
    0, 0, 2520978088, 2722305688, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 2826248553, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩

private def seed1_21 : Seed :=
  ⟨⟨[0, 0, 8, 0, 1, 5], 25⟩, [(0,3), (1,3), (3,3), (4,4), (6,2), (8,1), (9,1)], #[
    0, 156085357105, 251413353505, 298342458145, 375432819745, 0, 503695581985, 0, 645410628385, 724078773025, 0, 0,
    251413353490, 298342458130, 375432819730, 0, 503695581970, 0, 645410628370, 724078773010, 0, 0, 0, 283827935395,
    0, 0, 503619950755, 0, 645353797795, 724078772755, 0, 0, 0, 0, 375432819220, 0,
    504281838100, 0, 645713768980, 724078768660, 0, 0, 0, 0, 0, 0, 509366977045, 0,
    646269059605, 701188446325, 0, 0, 0, 0, 0, 0, 503619758230, 0, 655574046070, 701188372630,
    0, 0, 0, 0, 0, 0, 0, 0, 655576277335, 724075487575, 0, 0,
    0, 0, 0, 0, 0, 0, 646212359080, 701188372120, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 723521839465, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 10360411185, 15713326113, 18632712993, 22659244833, 26935337761, 31517614881, 36884005665,
    40357110561, 45254787873, 0, 0, 15713326098, 18632712978, 22659244818, 26935337746, 31517614866, 36884005650, 40357110546, 45254787858,
    0, 0, 0, 18950345235, 23497949715, 28327625235, 32369885715, 36884005395, 40926265875, 45254787603, 0, 0,
    0, 0, 23245500948, 27238478356, 31835435540, 36884001300, 40391815700, 45254783508, 0, 0, 0, 0,
    0, 28330639893, 31835435541, 37098755701, 40391815701, 45254717973, 0, 0, 0, 0, 0, 0,
    32383517206, 37098755446, 40925147670, 45220114966, 0, 0, 0, 0, 0, 0, 0, 36880720215,
    40973377879, 45254648151, 0, 0, 0, 0, 0, 0, 0, 0, 40353534888, 43843196568,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 45220045161, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 647525681, 981947425, 1184408353,
    1452843809, 1702404897, 1989714721, 2305114913, 2524488481, 2826257185, 0, 0, 981947410, 1184408338, 1452843794, 1702404882,
    1989714706, 2305114898, 2524488466, 2826257170, 0, 0, 0, 1184396563, 1468621331, 1770476051, 2023113235, 2305114643,
    2524267027, 2826256915, 0, 0, 0, 0, 1468674580, 1770664468, 2023109140, 2305110548, 2524262932, 2826252820,
    0, 0, 0, 0, 0, 1770664469, 2023109141, 2305045013, 2557882901, 2828415509, 0, 0,
    0, 0, 0, 0, 2023965206, 2270442006, 2557817366, 2826252822, 0, 0, 0, 0,
    0, 0, 0, 2304975191, 2560827735, 2741248343, 0, 0, 0, 0, 0, 0,
    0, 0, 2520912808, 2739017368, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 2740199785, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩

private def seed1_22 : Seed :=
  ⟨⟨[0, 0, 0, 8, 1, 5], 25⟩, [(0,3), (1,3), (2,3), (4,4), (6,2), (8,1), (9,1)], #[
    0, 160903504945, 229622981665, 320132829985, 375432823585, 0, 504281842465, 0, 645713773345, 724078773025, 0, 0,
    229622981650, 320132829970, 375432823570, 0, 504281842450, 0, 645713773330, 724078773010, 0, 0, 0, 320132829715,
    375432823315, 0, 504281842195, 0, 645713773075, 724078772755, 0, 0, 0, 0, 0, 0,
    503351515300, 0, 645085362340, 724078768660, 0, 0, 0, 0, 0, 0, 509367038485, 0,
    646269121045, 705214978165, 0, 0, 0, 0, 0, 0, 503351388310, 0, 655589774710, 705214904470,
    0, 0, 0, 0, 0, 0, 0, 0, 655592989015, 724075487575, 0, 0,
    0, 0, 0, 0, 0, 0, 646211310760, 705214903960, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 723521839465, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 10360411185, 14337745953, 20008293153, 23245505313, 27238482721, 31835439905, 36884005665,
    40391820065, 45254787873, 0, 0, 14337745938, 20008293138, 23245505298, 27238482706, 31835439890, 36884005650, 40391820050, 45254787858,
    0, 0, 0, 20008292883, 23245505043, 27238482451, 31835439635, 36884005395, 40391819795, 45254787603, 0, 0,
    0, 0, 23497945620, 28327621140, 32369881620, 36884001300, 40926261780, 45254783508, 0, 0, 0, 0,
    0, 28330701333, 32369816085, 37114484341, 40926196245, 45254717973, 0, 0, 0, 0, 0, 0,
    32384561686, 37114484086, 40925147670, 45220114966, 0, 0, 0, 0, 0, 0, 0, 36880720215,
    40974360919, 45254648151, 0, 0, 0, 0, 0, 0, 0, 0, 40352486568, 44110583448,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 45220045161, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 647537713, 915973153, 1250382625,
    1468678945, 1770668833, 2023113505, 2305114913, 2524267297, 2826257185, 0, 0, 915973138, 1250382610, 1468678930, 1770668818,
    2023113490, 2305114898, 2524267282, 2826257170, 0, 0, 0, 1250382355, 1468678675, 1770668563, 2023113235, 2305114643,
    2524267027, 2826256915, 0, 0, 0, 0, 1468621332, 1770476052, 2023109140, 2305110548, 2524262932, 2826252820,
    0, 0, 0, 0, 0, 1770668565, 2024026645, 2305045013, 2560897557, 2828415509, 0, 0,
    0, 0, 0, 0, 2024026646, 2270442006, 2560897558, 2826252822, 0, 0, 0, 0,
    0, 0, 0, 2319655255, 2520981847, 2757960023, 0, 0, 0, 0, 0, 0,
    0, 0, 2519864488, 2754746008, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 2756911465, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩

private def seed1_23 : Seed :=
  ⟨⟨[8, 0, 0, 0, 4, 5], 25⟩, [(1,3), (2,3), (3,3), (4,4), (6,1), (8,2), (9,1)], #[
    0, 155517876385, 223968917665, 288393427105, 0, 0, 507932678305, 0, 641076721825, 723543999265, 0, 0,
    224838257170, 289262766610, 383989191730, 0, 507936082450, 0, 641080986130, 723543999250, 0, 0, 0, 284967799315,
    383989191715, 0, 507919305235, 0, 641064208915, 723543998995, 0, 0, 0, 0, 383989191460, 0,
    507650869780, 0, 640795773460, 723543994900, 0, 0, 0, 0, 0, 0, 509366846245, 0,
    646268928805, 692616329365, 0, 0, 0, 0, 0, 0, 518101607830, 0, 641076406390, 692616271990,
    0, 0, 0, 0, 0, 0, 0, 593044330855, 655541678695, 724058710375, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 692616271480, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 723538616665, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 10326987825, 14621955105, 18916922145, 24032723745, 27792851745, 32369885985, 36349231905,
    40926266145, 45254787873, 0, 0, 14621955090, 18916922130, 24032723730, 27792851730, 32369885970, 36349231890, 40926266130, 45254787858,
    0, 0, 0, 18916921875, 24032723475, 27792851475, 32369885715, 36349231635, 40926265875, 45254787603, 0, 0,
    0, 0, 24032719380, 27792847380, 32369881620, 36349227540, 40926261780, 45254783508, 0, 0, 0, 0,
    0, 28330509093, 32369816085, 37065270933, 40926196245, 45254717973, 0, 0, 0, 0, 0, 0,
    32368767510, 37065270678, 40971354918, 45253669398, 0, 0, 0, 0, 0, 0, 0, 36863943015,
    40971285095, 45253599591, 0, 0, 0, 0, 0, 0, 0, 0, 40353604008, 43323172248,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 45221093721, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 645436721, 913872161, 1182307617,
    1502044961, 1737052961, 1989493537, 2305114913, 2557887265, 2828354337, 0, 0, 913872146, 1182307602, 1502044946, 1737052946,
    1989493522, 2305114898, 2557887250, 2828354322, 0, 0, 0, 1182307603, 1502044691, 1737052691, 1989493267, 2305114643,
    2557886995, 2828354067, 0, 0, 0, 0, 1502044692, 1737052692, 1989489172, 2305110548, 2557882900, 2828349972,
    0, 0, 0, 0, 0, 1770656549, 2023109141, 2305045013, 2557882901, 2828415509, 0, 0,
    0, 0, 0, 0, 2023043606, 2303996438, 2560705318, 2828349974, 0, 0, 0, 0,
    0, 0, 0, 2303926631, 2504204647, 2828345703, 0, 0, 0, 0, 0, 0,
    0, 0, 2504204712, 2705532312, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 2826314073, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩

private def seed1_24 : Seed :=
  ⟨⟨[0, 8, 0, 0, 4, 5], 25⟩, [(0,3), (2,3), (3,3), (4,4), (6,1), (8,2), (9,1)], #[
    0, 182660453425, 224838257185, 289262766625, 383989195825, 0, 507936082465, 0, 641080986145, 723543999265, 0, 0,
    223700482210, 288124991650, 0, 0, 507931629730, 0, 641075673250, 723543999250, 0, 0, 0, 298877231635,
    383989195795, 0, 507973771795, 0, 641132438035, 723543998995, 0, 0, 0, 0, 383989195540, 0,
    507705336340, 0, 640864002580, 723543994900, 0, 0, 0, 0, 0, 0, 509366911765, 0,
    646268994325, 696910248085, 0, 0, 0, 0, 0, 0, 518118380950, 0, 641075423350, 696910190710,
    0, 0, 0, 0, 0, 0, 0, 593312700775, 655558455655, 724058710375, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 696910190200, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 723538616665, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 10326987825, 14621955105, 18916922145, 24032723745, 27792851745, 32369885985, 36349231905,
    40926266145, 45254787873, 0, 0, 14621955090, 18916922130, 24032723730, 27792851730, 32369885970, 36349231890, 40926266130, 45254787858,
    0, 0, 0, 18884370963, 22659244563, 26937434643, 31769272851, 36349231635, 40105452051, 45254787603, 0, 0,
    0, 0, 22390809108, 26668999188, 31769272852, 36349227540, 40105452052, 45254783508, 0, 0, 0, 0,
    0, 28330574613, 32369816085, 37082044053, 40926196245, 45254717973, 0, 0, 0, 0, 0, 0,
    32368767510, 37082043798, 40972403478, 45253669398, 0, 0, 0, 0, 0, 0, 0, 36863943015,
    40972333415, 45253599591, 0, 0, 0, 0, 0, 0, 0, 0, 40353600168, 43591603608,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 45221093721, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 713643057, 913872161, 1182307617,
    1502044961, 1737052961, 1989493537, 2305114913, 2557887265, 2828354337, 0, 0, 913872146, 1182307602, 1502044946, 1737052946,
    1989493522, 2305114898, 2557887250, 2828354322, 0, 0, 0, 1167630867, 1452843539, 1704501779, 1989714451, 2305114643,
    2524488211, 2828354067, 0, 0, 0, 0, 1452843540, 1704501780, 1989714452, 2305110548, 2524488212, 2828349972,
    0, 0, 0, 0, 0, 1770660629, 1989714453, 2305045013, 2524488213, 2828415509, 0, 0,
    0, 0, 0, 0, 2023043606, 2303996438, 2560770838, 2828349974, 0, 0, 0, 0,
    0, 0, 0, 2303926631, 2504204647, 2828345703, 0, 0, 0, 0, 0, 0,
    0, 0, 2504200872, 2722305432, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 2826314073, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩

private def seed1_25 : Seed :=
  ⟨⟨[0, 0, 8, 0, 4, 5], 25⟩, [(0,3), (1,3), (3,3), (4,4), (6,1), (8,2), (9,1)], #[
    0, 156118780465, 251379930145, 298877231905, 383989199905, 0, 507973772065, 0, 641132438305, 723543999265, 0, 0,
    251379930130, 298877231890, 383989199890, 0, 507973772050, 0, 641132438290, 723543999250, 0, 0, 0, 283830024355,
    0, 0, 507914852515, 0, 641058896035, 723543998995, 0, 0, 0, 0, 383989199380, 0,
    508308369940, 0, 641687237140, 723543994900, 0, 0, 0, 0, 0, 0, 509366977045, 0,
    646269059605, 701188438165, 0, 0, 0, 0, 0, 0, 518135092630, 0, 641058711670, 701188380790,
    0, 0, 0, 0, 0, 0, 0, 593580087655, 655575228775, 724058710375, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 701188380280, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 723538616665, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 10326987825, 14621955105, 18884371233, 22659244833, 26937434913, 31769273121, 36349231905,
    40105452321, 45254787873, 0, 0, 14621955090, 18884371218, 22659244818, 26937434898, 31769273106, 36349231890, 40105452306, 45254787858,
    0, 0, 0, 18916921875, 24032723475, 27792851475, 32369885715, 36349231635, 40926265875, 45254787603, 0, 0,
    0, 0, 23245500948, 27272032788, 31835435540, 36349227540, 40391815700, 45254783508, 0, 0, 0, 0,
    0, 28330639893, 31835435541, 37098755733, 40391815701, 45254717973, 0, 0, 0, 0, 0, 0,
    32368767510, 37098755478, 40973451798, 45253669398, 0, 0, 0, 0, 0, 0, 0, 36863943015,
    40973377895, 45253599591, 0, 0, 0, 0, 0, 0, 0, 0, 40353534888, 43859973528,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 45221093721, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 645436721, 982078497, 1167631137,
    1452843809, 1704502049, 1989714721, 2305114913, 2524488481, 2828354337, 0, 0, 982078482, 1167631122, 1452843794, 1704502034,
    1989714706, 2305114898, 2524488466, 2828354322, 0, 0, 0, 1182307603, 1502044691, 1737052691, 1989493267, 2305114643,
    2557886995, 2828354067, 0, 0, 0, 0, 1502229012, 1770664468, 1989489172, 2305110548, 2557882900, 2828349972,
    0, 0, 0, 0, 0, 1770664469, 2023109141, 2305045013, 2557882901, 2828415509, 0, 0,
    0, 0, 0, 0, 2023043606, 2303996438, 2560836118, 2828349974, 0, 0, 0, 0,
    0, 0, 0, 2303926631, 2560827751, 2740199783, 0, 0, 0, 0, 0, 0,
    0, 0, 2504135592, 2739017112, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 2741248345, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩

private def seed1_26 : Seed :=
  ⟨⟨[0, 0, 0, 8, 4, 5], 25⟩, [(0,3), (1,3), (2,3), (4,4), (6,1), (8,2), (9,1)], #[
    0, 161438278705, 230157755425, 320099406625, 383989203745, 0, 508308374305, 0, 641687241505, 723543999265, 0, 0,
    230157755410, 320099406610, 383989203730, 0, 508308374290, 0, 641687241490, 723543999250, 0, 0, 0, 320099406355,
    383989203475, 0, 508308374035, 0, 641687241235, 723543998995, 0, 0, 0, 0, 0, 0,
    507646417060, 0, 640790460580, 723543994900, 0, 0, 0, 0, 0, 0, 509367038485, 0,
    646269121045, 705214970005, 0, 0, 0, 0, 0, 0, 518150821270, 0, 640790341750, 705214912630,
    0, 0, 0, 0, 0, 0, 0, 593831745895, 655591940455, 724058710375, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 705214912120, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 723538616665, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 10326987825, 14589404193, 18916922145, 23245505313, 27272037153, 31835439905, 36349231905,
    40391820065, 45254787873, 0, 0, 14589404178, 18916922130, 23245505298, 27272037138, 31835439890, 36349231890, 40391820050, 45254787858,
    0, 0, 0, 18916921875, 23245505043, 27272036883, 31835439635, 36349231635, 40391819795, 45254787603, 0, 0,
    0, 0, 24032719380, 27792847380, 32369881620, 36349227540, 40926261780, 45254783508, 0, 0, 0, 0,
    0, 28330701333, 32369816085, 37114484373, 40926196245, 45254717973, 0, 0, 0, 0, 0, 0,
    32368767510, 37114484118, 40974496278, 45253669398, 0, 0, 0, 0, 0, 0, 0, 36863943015,
    40974360935, 45253599591, 0, 0, 0, 0, 0, 0, 0, 0, 40352486568, 44127360408,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 45221093721, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 630760497, 899195937, 1250513697,
    1502233377, 1770668833, 1989493537, 2305114913, 2557887265, 2828354337, 0, 0, 899195922, 1250513682, 1502233362, 1770668818,
    1989493522, 2305114898, 2557887250, 2828354322, 0, 0, 0, 1250513427, 1502233107, 1770668563, 1989493267, 2305114643,
    2557886995, 2828354067, 0, 0, 0, 0, 1502044692, 1737052692, 1989489172, 2305110548, 2557882900, 2828349972,
    0, 0, 0, 0, 0, 1770668565, 2024026645, 2305045013, 2560897557, 2828415509, 0, 0,
    0, 0, 0, 0, 2024026646, 2303996438, 2560897558, 2828349974, 0, 0, 0, 0,
    0, 0, 0, 2319655271, 2504204647, 2756911463, 0, 0, 0, 0, 0, 0,
    0, 0, 2503087272, 2754745752, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 2757960025, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩

private def seed1_27 : Seed :=
  ⟨⟨[8, 0, 0, 0, 1, 12], 25⟩, [(1,3), (2,3), (3,3), (4,4), (6,1), (8,1), (9,2)], #[
    0, 155515917985, 223966959265, 288391468705, 0, 0, 503637776545, 0, 647071351585, 715522392865, 0, 0,
    224806922770, 289231432210, 375967585330, 0, 503642163730, 0, 647071351570, 715522392850, 0, 0, 0, 284936464915,
    375967585315, 0, 503625386515, 0, 647071351315, 715522392595, 0, 0, 0, 0, 375967585060, 0,
    503356951060, 0, 647071347220, 715522388500, 0, 0, 0, 0, 0, 0, 517923226405, 0,
    645371373685, 692616337525, 0, 0, 0, 0, 0, 0, 503637452950, 0, 654802362790, 692616263830,
    0, 0, 0, 0, 0, 0, 0, 590190228055, 655624446295, 724075487575, 0, 0,
    0, 0, 0, 0, 0, 0, 646950626680, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 723521839465, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 10360411185, 14655378465, 18950345505, 23497949985, 28327625505, 32369885985, 36327073441,
    40976597793, 45254787873, 0, 0, 14655378450, 18950345490, 23497949970, 28327625490, 32369885970, 36327090706, 40976597778, 45254787858,
    0, 0, 0, 18950345235, 23497949715, 28327625235, 32369885715, 36327025171, 40976597523, 45254787603, 0, 0,
    0, 0, 23497945620, 28327621140, 32369881620, 36325976596, 40976593428, 45254783508, 0, 0, 0, 0,
    0, 28330509093, 32369816085, 36886889253, 40976527893, 45254717973, 0, 0, 0, 0, 0, 0,
    32381420326, 36327072166, 40925147670, 45220114966, 0, 0, 0, 0, 0, 0, 0, 36880720215,
    40976458071, 45254648151, 0, 0, 0, 0, 0, 0, 0, 0, 40353604008, 43306395288,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 45220045161, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 647525681, 915961121, 1184396577,
    1468621601, 1770476321, 2023113505, 2305114913, 2557821729, 2826257185, 0, 0, 915961106, 1184396562, 1468621586, 1770476306,
    2023113490, 2305114898, 2557821714, 2826257170, 0, 0, 0, 1184396563, 1468621331, 1770476051, 2023113235, 2305114643,
    2557821459, 2826256915, 0, 0, 0, 0, 1468621332, 1770476052, 2023109140, 2305110548, 2557817364, 2826252820,
    0, 0, 0, 0, 0, 1770656549, 2023109141, 2305045013, 2561028629, 2828415509, 0, 0,
    0, 0, 0, 0, 2023834406, 2270442006, 2557817366, 2826252822, 0, 0, 0, 0,
    0, 0, 0, 2304975191, 2520981847, 2789417303, 0, 0, 0, 0, 0, 0,
    0, 0, 2520981928, 2705532568, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 2826248553, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩

private def seed1_28 : Seed :=
  ⟨⟨[0, 8, 0, 0, 1, 12], 25⟩, [(0,3), (2,3), (3,3), (4,4), (6,1), (8,1), (9,2)], #[
    0, 182159103025, 224806922785, 289231432225, 375967589425, 0, 503642163745, 0, 647071351585, 715522392865, 0, 0,
    223698523810, 288123033250, 0, 0, 503636727970, 0, 647071351570, 715522392850, 0, 0, 0, 298375881235,
    375967589395, 0, 503695581715, 0, 654802592275, 715522392595, 0, 0, 0, 0, 375967589140, 0,
    503427146260, 0, 654801543700, 715522388500, 0, 0, 0, 0, 0, 0, 517923291925, 0,
    645370390645, 696910256245, 0, 0, 0, 0, 0, 0, 503636469910, 0, 654802358950, 696910182550,
    0, 0, 0, 0, 0, 0, 0, 590191276375, 655624446295, 724075487575, 0, 0,
    0, 0, 0, 0, 0, 0, 646967399800, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 723521839465, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 11418358833, 14655378465, 18950345505, 23497949985, 28327625505, 32369885985, 36327090721,
    40976597793, 45254787873, 0, 0, 14655378450, 18950345490, 23497949970, 28327625490, 32369885970, 36327069346, 40976597778, 45254787858,
    0, 0, 0, 18632712723, 23497974291, 26935337491, 31517614611, 36327301651, 40925307411, 45254787603, 0, 0,
    0, 0, 23497974292, 26666902036, 31517614612, 36326253076, 40925307412, 45254783508, 0, 0, 0, 0,
    0, 28330574613, 32369816085, 36886954773, 40976527893, 45254717973, 0, 0, 0, 0, 0, 0,
    32382468886, 36327068326, 40925147670, 45220114966, 0, 0, 0, 0, 0, 0, 0, 36880720215,
    40976458071, 45254648151, 0, 0, 0, 0, 0, 0, 0, 0, 40353600168, 43574826648,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 45220045161, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 713511985, 915961121, 1184396577,
    1468621601, 1770476321, 2023113505, 2305114913, 2557821729, 2826257185, 0, 0, 915961106, 1184396562, 1468621586, 1770476306,
    2023113490, 2305114898, 2557821714, 2826257170, 0, 0, 0, 1184408083, 1452843539, 1702404627, 2023137811, 2270601747,
    2557821459, 2826256915, 0, 0, 0, 0, 1452843540, 1702404628, 2023137812, 2270601748, 2557817364, 2826252820,
    0, 0, 0, 0, 0, 1770660629, 2023137813, 2305045013, 2561028629, 2828415509, 0, 0,
    0, 0, 0, 0, 2023899926, 2270442006, 2557817366, 2826252822, 0, 0, 0, 0,
    0, 0, 0, 2305433943, 2520981847, 2789417303, 0, 0, 0, 0, 0, 0,
    0, 0, 2520978088, 2722305688, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 2826248553, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩

private def seed1_29 : Seed :=
  ⟨⟨[0, 0, 8, 0, 1, 12], 25⟩, [(0,3), (1,3), (3,3), (4,4), (6,1), (8,1), (9,2)], #[
    0, 156087446065, 250878579745, 298375881505, 375967593505, 0, 503695581985, 0, 654802592545, 715522392865, 0, 0,
    250878579730, 298375881490, 375967593490, 0, 503695581970, 0, 654802592530, 715522392850, 0, 0, 0, 283828065955,
    0, 0, 503619950755, 0, 647071351315, 715522392595, 0, 0, 0, 0, 375967592980, 0,
    504281838100, 0, 654804922900, 715522388500, 0, 0, 0, 0, 0, 0, 517923357205, 0,
    645353678965, 701188446325, 0, 0, 0, 0, 0, 0, 503619758230, 0, 654802293670, 701188372630,
    0, 0, 0, 0, 0, 0, 0, 590192320855, 655624446295, 724075487575, 0, 0,
    0, 0, 0, 0, 0, 0, 646984111480, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 723521839465, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 10360411185, 15713326113, 18632712993, 23497974561, 26935337761, 31517614881, 36327301921,
    40925307681, 45254787873, 0, 0, 15713326098, 18632712978, 23497974546, 26935337746, 31517614866, 36327301906, 40925307666, 45254787858,
    0, 0, 0, 18950345235, 23497949715, 28327625235, 32369885715, 36327003811, 40976597523, 45254787603, 0, 0,
    0, 0, 23245500948, 27238478356, 32370209300, 36329632276, 40976593428, 45254783508, 0, 0, 0, 0,
    0, 28330639893, 32370209301, 36887020053, 40976527893, 45254717973, 0, 0, 0, 0, 0, 0,
    32383517206, 36327003046, 40925147670, 45220114966, 0, 0, 0, 0, 0, 0, 0, 36887011671,
    40976458071, 45254648151, 0, 0, 0, 0, 0, 0, 0, 0, 40353534888, 43843196568,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 45220045161, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 647525681, 981947425, 1184408353,
    1452843809, 1702404897, 2023138081, 2270602017, 2557821729, 2826257185, 0, 0, 981947410, 1184408338, 1452843794, 1702404882,
    2023138066, 2270602002, 2557821714, 2826257170, 0, 0, 0, 1184396563, 1468621331, 1770476051, 2023113235, 2305114643,
    2557821459, 2826256915, 0, 0, 0, 0, 1468674580, 1770664468, 1969893908, 2305438228, 2557817364, 2826252820,
    0, 0, 0, 0, 0, 1770664469, 2023109141, 2305438229, 2561028629, 2828415509, 0, 0,
    0, 0, 0, 0, 2023965206, 2270442006, 2557817366, 2826252822, 0, 0, 0, 0,
    0, 0, 0, 2304975191, 2527273303, 2789417303, 0, 0, 0, 0, 0, 0,
    0, 0, 2520912808, 2739017368, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 2740199785, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩

private def seed1_30 : Seed :=
  ⟨⟨[0, 0, 0, 8, 1, 12], 25⟩, [(0,3), (1,3), (2,3), (4,4), (6,1), (8,1), (9,2)], #[
    0, 160936928305, 229656405025, 319598056225, 375967597345, 0, 504281842465, 0, 654804927265, 715522392865, 0, 0,
    229656405010, 319598056210, 375967597330, 0, 504281842450, 0, 654804927250, 715522392850, 0, 0, 0, 319598055955,
    375967597075, 0, 504281842195, 0, 654804926995, 715522392595, 0, 0, 0, 0, 0, 0,
    503351515300, 0, 647071347220, 715522388500, 0, 0, 0, 0, 0, 0, 517923418645, 0,
    645085309045, 705214978165, 0, 0, 0, 0, 0, 0, 503351388310, 0, 654801245350, 705214904470,
    0, 0, 0, 0, 0, 0, 0, 590193303895, 655624446295, 724075487575, 0, 0,
    0, 0, 0, 0, 0, 0, 646999840120, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 723521839465, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 10360411185, 14337745953, 20008293153, 23245505313, 27238482721, 32370213665, 36329636641,
    40976597793, 45254787873, 0, 0, 14337745938, 20008293138, 23245505298, 27238482706, 32370213650, 36329636626, 40976597778, 45254787858,
    0, 0, 0, 20008292883, 23245505043, 27238482451, 32370213395, 36329636371, 40976597523, 45254787603, 0, 0,
    0, 0, 23497945620, 28327621140, 32369881620, 36325955236, 40976593428, 45254783508, 0, 0, 0, 0,
    0, 28330701333, 32369816085, 36887081493, 40976527893, 45254717973, 0, 0, 0, 0, 0, 0,
    32384561686, 36325954726, 40925147670, 45220114966, 0, 0, 0, 0, 0, 0, 0, 36880720215,
    40437490007, 45254648151, 0, 0, 0, 0, 0, 0, 0, 0, 40352486568, 44110583448,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 45220045161, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 647537713, 915973153, 1250382625,
    1468678945, 1770668833, 1969898273, 2305442593, 2557821729, 2826257185, 0, 0, 915973138, 1250382610, 1468678930, 1770668818,
    1969898258, 2305442578, 2557821714, 2826257170, 0, 0, 0, 1250382355, 1468678675, 1770668563, 1969898003, 2305442323,
    2557821459, 2826256915, 0, 0, 0, 0, 1468621332, 1770476052, 2023109140, 2305110548, 2557817364, 2826252820,
    0, 0, 0, 0, 0, 1770668565, 2024026645, 2305045013, 2527343125, 2828415509, 0, 0,
    0, 0, 0, 0, 2024026646, 2270442006, 2560897558, 2826252822, 0, 0, 0, 0,
    0, 0, 0, 2319655255, 2520981847, 2789417303, 0, 0, 0, 0, 0, 0,
    0, 0, 2519864488, 2754746008, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 2756911465, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩

private def seed1_31 : Seed :=
  ⟨⟨[0, 0, 0, 1, 4, 12], 25⟩, [(0,3), (1,3), (2,3), (4,4), (6,1), (8,2), (9,1)], #[
    0, 161441412145, 230160888865, 307264836385, 384039338785, 0, 518190875425, 0, 641737376545, 714466607905, 0, 0,
    230160888850, 307264836370, 384039338770, 0, 518190875410, 0, 641737376530, 714466607890, 0, 0, 0, 307264836115,
    384039338515, 0, 518190875155, 0, 641737376275, 714466607635, 0, 0, 0, 0, 0, 0,
    518190871060, 0, 640790472820, 713804847220, 0, 0, 0, 0, 0, 0, 499056552085, 0,
    647071281685, 715522322965, 0, 0, 0, 0, 0, 0, 499056482470, 0, 640790329510, 723503945110,
    0, 0, 0, 0, 0, 0, 0, 594472542535, 655625494855, 724076536135, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 715467658360, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 723507159385, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 10377319473, 14672286753, 18967253793, 24035869473, 28598158113, 32369885985, 37154538273,
    40976597793, 45254787873, 0, 0, 14672286738, 18967253778, 24035869458, 28598158098, 32369885970, 37154538258, 40976597778, 45254787858,
    0, 0, 0, 18967253523, 24035869203, 28598157843, 32369885715, 37154538003, 40976597523, 45254787603, 0, 0,
    0, 0, 24035865108, 28598153748, 32369881620, 37154533908, 40976593428, 45254783508, 0, 0, 0, 0,
    0, 28327555605, 32369816085, 36309178005, 40976527893, 45254717973, 0, 0, 0, 0, 0, 0,
    32368767510, 36309177750, 40924164630, 45253669398, 0, 0, 0, 0, 0, 0, 0, 36881768775,
    40976458055, 44716728647, 0, 0, 0, 0, 0, 0, 0, 0, 40067274408, 44630676888,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 45218996569, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 630748209, 899183649, 1200182049,
    1502036769, 1770472225, 2023047969, 2305114913, 2561032993, 2794799905, 0, 0, 899183634, 1200182034, 1502036754, 1770472210,
    2023047954, 2305114898, 2561032978, 2794799890, 0, 0, 0, 1200181779, 1502036499, 1770471955, 2023047699, 2305114643,
    2561032723, 2794799635, 0, 0, 0, 0, 1502241300, 1787384340, 2023043604, 2305110548, 2561028628, 2794795540,
    0, 0, 0, 0, 0, 1770471957, 2023109141, 2305045013, 2557751829, 2826187285, 0, 0,
    0, 0, 0, 0, 2023043606, 2303996438, 2557751830, 2826187286, 0, 0, 0, 0,
    0, 0, 0, 2303926599, 2522030407, 2790465863, 0, 0, 0, 0, 0, 0,
    0, 0, 2503087784, 2788300184, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 2789417305, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩

private def seed1_32 : Seed :=
  ⟨⟨[8, 8, 0, 1, 2, 4], 25⟩, [(1,3), (2,2), (4,2), (5,3), (6,1), (8,1), (9,2)], #[
    0, 0, 229403738785, 307247788705, 371924939425, 453241025185, 499615631905, 0, 645642291745, 697237533745, 0, 0,
    229403738530, 307247788450, 371924939170, 453241024930, 499615631890, 0, 645642291730, 692942566450, 0, 0, 0, 307247786515,
    371924937235, 453241022995, 499669049875, 0, 645662286355, 697237533715, 0, 0, 0, 0, 357188409460, 0,
    517918108180, 0, 645639809140, 697178691700, 0, 0, 0, 0, 0, 453240891925, 499132178965, 0,
    645125415445, 697555174165, 0, 0, 0, 0, 0, 0, 499610921110, 0, 654786636310, 697178552470,
    0, 0, 0, 0, 0, 0, 0, 590108336455, 645143339335, 724076536135, 0, 0,
    0, 0, 0, 0, 0, 0, 645640361080, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 723506110825, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 11418358833, 14337733665, 19202986785, 23245308705, 28327564065, 32369885985, 36881838753,
    40358069025, 45254787873, 0, 0, 14337733650, 19202986770, 23245308690, 28327564050, 32369885970, 36881838498, 40358069010, 45254787858,
    0, 0, 0, 18632712723, 22659244563, 27186995731, 31249179155, 36881836563, 40338235923, 45254787603, 0, 0,
    0, 0, 22390809108, 28330578708, 32369881620, 36881771028, 40321458708, 45254783508, 0, 0, 0, 0,
    0, 26650124821, 31249179157, 36880722453, 40340333077, 45254717973, 0, 0, 0, 0, 0, 0,
    31194653206, 36311345686, 40924164630, 45219131926, 0, 0, 0, 0, 0, 0, 0, 36881768775,
    40358256967, 45254648135, 0, 0, 0, 0, 0, 0, 0, 0, 40353604008, 43574826648,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 45185442153, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 647517233, 915952673, 1184387873,
    1486242593, 1770341153, 2023113505, 2305114913, 2555790113, 2828419873, 0, 0, 915952658, 1184387858, 1486242578, 1770341138,
    2023113490, 2305114898, 2555790098, 2828419858, 0, 0, 0, 1184408083, 1452843539, 1683530259, 1951965715, 2305114643,
    2522391059, 2828419603, 0, 0, 0, 0, 1452843540, 1666753044, 2023109140, 2305110548, 2522391060, 2828415508,
    0, 0, 0, 0, 0, 1685627413, 2023109141, 2305045013, 2557751829, 2826187285, 0, 0,
    0, 0, 0, 0, 1951965718, 2269458966, 2555654678, 2824090134, 0, 0, 0, 0,
    0, 0, 0, 2304975175, 2522030407, 2824020295, 0, 0, 0, 0, 0, 0,
    0, 0, 2520981928, 2722305688, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 2824020329, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩

private def seed1_33 : Seed :=
  ⟨⟨[8, 0, 1, 1, 2, 4], 25⟩, [(1,2), (3,3), (4,2), (5,3), (6,2), (8,1), (9,1)], #[
    0, 160108550305, 237383358625, 305834399905, 362709162145, 0, 499611244705, 0, 645439576225, 724076622625, 0, 0,
    237387745810, 305838787090, 362713549330, 453288216370, 499615631890, 0, 645439785490, 724076622610, 0, 0, 0, 0,
    353957975155, 453288207475, 499598854675, 0, 645625514515, 692942566435, 0, 0, 0, 0, 353957974900, 453288207220,
    495303887380, 0, 645624465940, 692942566180, 0, 0, 0, 0, 0, 453288162085, 499061983765, 0,
    645356030485, 724075754005, 0, 0, 0, 0, 0, 0, 499610921110, 0, 655541695270, 692684216470,
    0, 0, 0, 0, 0, 0, 0, 0, 645358199095, 724076601655, 0, 0,
    0, 0, 0, 0, 0, 0, 645661925800, 692906567320, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 723506110825, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 10042766385, 14908019745, 19202986785, 23245308705, 28327564065, 32369885985, 36881855265,
    40358069025, 45254787873, 0, 0, 14908019730, 19202986770, 23245308690, 28327564050, 32369885970, 36881855250, 40358069010, 45254787858,
    0, 0, 0, 19202986515, 23245308435, 28327563795, 32369885715, 36881699955, 40358068755, 45254787603, 0, 0,
    0, 0, 23245304340, 28327498260, 32369881620, 36881699700, 40358064660, 45254783508, 0, 0, 0, 0,
    0, 28327555605, 32369816085, 36880986645, 40924230165, 45254717973, 0, 0, 0, 0, 0, 0,
    31191304726, 37066404646, 40924164630, 45219131926, 0, 0, 0, 0, 0, 0, 0, 36881834295,
    40892637495, 45254713655, 0, 0, 0, 0, 0, 0, 0, 0, 40353604008, 43306395288,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 45185442153, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 647517233, 915952673, 1184387873,
    1486242593, 1770341153, 2023113505, 2305114913, 2555790113, 2828419873, 0, 0, 915952658, 1184387858, 1486242578, 1770341138,
    2023113490, 2305114898, 2555790098, 2828419858, 0, 0, 0, 1184387603, 1486242323, 1770340883, 2023113235, 2305114643,
    2555789843, 2828419603, 0, 0, 0, 0, 1486238228, 1770336788, 2023109140, 2305110548, 2555785748, 2828415508,
    0, 0, 0, 0, 0, 1770467861, 2023109141, 2305045013, 2557751829, 2826187285, 0, 0,
    0, 0, 0, 0, 2018783766, 2269458966, 2555654678, 2824090134, 0, 0, 0, 0,
    0, 0, 0, 2305040695, 2522095927, 2824085815, 0, 0, 0, 0, 0, 0,
    0, 0, 2520981928, 2705532568, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 2824020329, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩

private def seed1_34 : Seed :=
  ⟨⟨[0, 8, 1, 1, 2, 4], 25⟩, [(0,2), (3,3), (4,2), (5,3), (6,2), (8,1), (9,1)], #[
    0, 182693742385, 237387745825, 305838787105, 362713549345, 453289264945, 499615631905, 0, 645439785505, 724076622625, 0, 0,
    237382310050, 305833351330, 362708113570, 0, 499610196130, 0, 645439510690, 724076622610, 0, 0, 0, 0,
    371927946355, 453289251955, 499669049875, 0, 645662286355, 697237533715, 0, 0, 0, 0, 371927946100, 453289251700,
    495374082580, 0, 645645509140, 697237533460, 0, 0, 0, 0, 0, 453289210645, 499132178965, 0,
    645377073685, 724075754005, 0, 0, 0, 0, 0, 0, 499609938070, 0, 655558472470, 696979118230,
    0, 0, 0, 0, 0, 0, 0, 0, 645411774775, 724076601655, 0, 0,
    0, 0, 0, 0, 0, 0, 645661921960, 697201530520, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 723506110825, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 11418358833, 14908019745, 19202986785, 23245308705, 28327564065, 32369885985, 36881855265,
    40358069025, 45254787873, 0, 0, 14908019730, 19202986770, 23245308690, 28327564050, 32369885970, 36881855250, 40358069010, 45254787858,
    0, 0, 0, 18632712723, 22659244563, 27186995731, 31249179155, 36881699955, 40338235923, 45254787603, 0, 0,
    0, 0, 22390809108, 27170218516, 30980743700, 36881699700, 40321458708, 45254783508, 0, 0, 0, 0,
    0, 26901783061, 30980743701, 36880986645, 40323555861, 45254717973, 0, 0, 0, 0, 0, 0,
    31194653206, 37083181846, 40924164630, 45219131926, 0, 0, 0, 0, 0, 0, 0, 36881834295,
    40358256951, 45254713655, 0, 0, 0, 0, 0, 0, 0, 0, 40353600168, 43574826648,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 45185442153, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 647517233, 915952673, 1184387873,
    1486242593, 1770341153, 2023113505, 2305114913, 2555790113, 2828419873, 0, 0, 915952658, 1184387858, 1486242578, 1770341138,
    2023113490, 2305114898, 2555790098, 2828419858, 0, 0, 0, 1184408083, 1452843539, 1683530259, 1951965715, 2305114643,
    2522391059, 2828419603, 0, 0, 0, 0, 1452843540, 1666753044, 1935188500, 2305110548, 2522391060, 2828415508,
    0, 0, 0, 0, 0, 1668850197, 2023109141, 2305045013, 2557751829, 2826187285, 0, 0,
    0, 0, 0, 0, 1935188502, 2269458966, 2555654678, 2824090134, 0, 0, 0, 0,
    0, 0, 0, 2305040695, 2522095927, 2824085815, 0, 0, 0, 0, 0, 0,
    0, 0, 2520978088, 2722305688, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 2824020329, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩

private def seed1_35 : Seed :=
  ⟨⟨[8, 0, 8, 1, 2, 4], 25⟩, [(1,2), (2,3), (4,2), (5,3), (6,1), (8,1), (9,2)], #[
    0, 160684262305, 0, 307247784865, 371924935585, 453241021345, 499669050145, 0, 645662286625, 701532501025, 0, 0,
    249467340610, 307247790610, 371924941330, 453241027090, 499669050130, 0, 645662286610, 701532501010, 0, 0, 0, 307247784355,
    371924935075, 453241020835, 499598854675, 0, 645625514515, 692942566435, 0, 0, 0, 0, 353161877620, 0,
    517918046740, 0, 645639809140, 701456881780, 0, 0, 0, 0, 0, 453240830485, 499986870805, 0,
    645445333525, 701850141205, 0, 0, 0, 0, 0, 0, 499610921110, 0, 654786574870, 701456742550,
    0, 0, 0, 0, 0, 0, 0, 590107353415, 645732180295, 724076536135, 0, 0,
    0, 0, 0, 0, 0, 0, 645624632440, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 723506110825, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 10042766385, 15713326113, 18632712993, 22659244833, 27186996001, 31249179425, 36881834913,
    40338236193, 45254787873, 0, 0, 15713326098, 18632712978, 22659244818, 27186995986, 31249179410, 36881840658, 40338236178, 45254787858,
    0, 0, 0, 19202986515, 23245308435, 28327563795, 32369885715, 36881834403, 40358068755, 45254787603, 0, 0,
    0, 0, 23245500948, 28330643988, 32369881620, 36881709588, 40358261268, 45254783508, 0, 0, 0, 0,
    0, 26970042901, 32369816085, 36880661013, 40924230165, 45254717973, 0, 0, 0, 0, 0, 0,
    31231455766, 36311284246, 40924164630, 45219131926, 0, 0, 0, 0, 0, 0, 0, 36881768775,
    40892571975, 45254648135, 0, 0, 0, 0, 0, 0, 0, 0, 40353604008, 43843196568,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 45185442153, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 647517233, 915952673, 1184408353,
    1452843809, 1683530529, 1951965985, 2305114913, 2522391329, 2828419873, 0, 0, 915952658, 1184408338, 1452843794, 1683530514,
    1951965970, 2305114898, 2522391314, 2828419858, 0, 0, 0, 1184387603, 1486242323, 1770340883, 2023113235, 2305114643,
    2555789843, 2828419603, 0, 0, 0, 0, 1486238228, 1770664468, 2023109140, 2305110548, 2555785748, 2828415508,
    0, 0, 0, 0, 0, 1770664469, 2023109141, 2305045013, 2557751829, 2826187285, 0, 0,
    0, 0, 0, 0, 2018783766, 2269458966, 2555654678, 2824090134, 0, 0, 0, 0,
    0, 0, 0, 2304975175, 2560827719, 2824020295, 0, 0, 0, 0, 0, 0,
    0, 0, 2520981928, 2739017368, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 2824020329, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩

private def seed1_36 : Seed :=
  ⟨⟨[0, 8, 8, 1, 2, 4], 25⟩, [(0,2), (2,3), (4,2), (5,3), (6,1), (8,1), (9,2)], #[
    0, 181284734785, 249735776065, 307247790625, 371924941345, 453241027105, 499669050145, 0, 645662286625, 701532501025, 0, 0,
    0, 307247780770, 371924931490, 453241017250, 499669050130, 0, 645662286610, 701532501010, 0, 0, 0, 307247780515,
    371924931235, 453241016995, 499669049875, 0, 645662286355, 697237533715, 0, 0, 0, 0, 359201675380, 0,
    517918138900, 0, 645638826100, 701456881780, 0, 0, 0, 0, 0, 453240922645, 517917090325, 0,
    654787715605, 701850141205, 0, 0, 0, 0, 0, 0, 499609938070, 0, 654786667030, 701456742550,
    0, 0, 0, 0, 0, 0, 0, 590108827975, 654281679175, 724076536135, 0, 0,
    0, 0, 0, 0, 0, 0, 645648225400, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 723506110825, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 11418358833, 15713326113, 18632712993, 22659244833, 27186996001, 31249179425, 36881840673,
    40338236193, 45254787873, 0, 0, 15713326098, 18632712978, 22659244818, 27186995986, 31249179410, 36881830818, 40338236178, 45254787858,
    0, 0, 0, 18632712723, 22659244563, 27186995731, 31249179155, 36881830563, 40338235923, 45254787603, 0, 0,
    0, 0, 23779844628, 28325421588, 32369779220, 36881801748, 40892604948, 45254783508, 0, 0, 0, 0,
    0, 26650124821, 32369779221, 36880753173, 40924062229, 45254717973, 0, 0, 0, 0, 0, 0,
    32300573206, 36311376406, 40890507798, 45219131926, 0, 0, 0, 0, 0, 0, 0, 36880130375,
    40353014087, 45254648135, 0, 0, 0, 0, 0, 0, 0, 0, 40353600168, 43843196568,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 45185442153, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 647517233, 915952673, 1184408353,
    1452843809, 1683530529, 1951965985, 2305114913, 2522391329, 2828419873, 0, 0, 915952658, 1184408338, 1452843794, 1683530514,
    1951965970, 2305114898, 2522391314, 2828419858, 0, 0, 0, 1184408083, 1452843539, 1683530259, 1951965715, 2305114643,
    2522391059, 2828419603, 0, 0, 0, 0, 1452843540, 1666753044, 2018746900, 2305008148, 2522063380, 2828415508,
    0, 0, 0, 0, 0, 1685627413, 1952686613, 2269356565, 2521014805, 2826187285, 0, 0,
    0, 0, 0, 0, 1951638038, 2235802134, 2555617814, 2824090134, 0, 0, 0, 0,
    0, 0, 0, 2235179335, 2520392007, 2824020295, 0, 0, 0, 0, 0, 0,
    0, 0, 2520978088, 2739017368, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 2824020329, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩

private def seed1_37 : Seed :=
  ⟨⟨[0, 0, 9, 1, 2, 4], 25⟩, [(0,3), (1,3), (4,3), (5,4), (6,2), (8,1), (9,1)], #[
    0, 160684455745, 0, 305924760865, 371928036385, 453290444065, 499669050145, 0, 645662286625, 724076622625, 0, 0,
    0, 305924760850, 371928036370, 453290444050, 499669050130, 0, 645662286610, 724076622610, 0, 0, 0, 0,
    0, 0, 499593418915, 0, 645622167715, 724076467315, 0, 0, 0, 0, 352566420340, 0,
    496749662740, 0, 644804551540, 702102786580, 0, 0, 0, 0, 0, 453290443285, 499986870805, 0,
    645445333525, 724075754005, 0, 0, 0, 0, 0, 0, 499593226390, 0, 655577338390, 702028011670,
    0, 0, 0, 0, 0, 0, 0, 0, 645353802295, 724076601655, 0, 0,
    0, 0, 0, 0, 0, 0, 645622166440, 702031206040, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 723506110825, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 10042766385, 15713326113, 19202986785, 23245308705, 28327564065, 32369885985, 36881855265,
    40358069025, 45254787873, 0, 0, 15713326098, 19202986770, 23245308690, 28327564050, 32369885970, 36881855250, 40358069010, 45254787858,
    0, 0, 0, 19202986515, 23245308435, 28327563795, 32369885715, 36881699955, 40358068755, 45254787603, 0, 0,
    0, 0, 23245500948, 28330643988, 32369881620, 36881699700, 40358261268, 45254783508, 0, 0, 0, 0,
    0, 26970042901, 32369816085, 36880986645, 40924230165, 45254717973, 0, 0, 0, 0, 0, 0,
    31231455766, 37102047766, 40924164630, 45219131926, 0, 0, 0, 0, 0, 0, 0, 36881834295,
    40892637495, 45254713655, 0, 0, 0, 0, 0, 0, 0, 0, 40353534888, 43843196568,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 45185442153, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 647517233, 915952673, 1184387873,
    1486242593, 1770341153, 2023113505, 2305114913, 2555790113, 2828419873, 0, 0, 915952658, 1184387858, 1486242578, 1770341138,
    2023113490, 2305114898, 2555790098, 2828419858, 0, 0, 0, 1184387603, 1486242323, 1770340883, 2023113235, 2305114643,
    2555789843, 2828419603, 0, 0, 0, 0, 1486238228, 1770664468, 2023109140, 2305110548, 2555785748, 2828415508,
    0, 0, 0, 0, 0, 1770664469, 2023109141, 2305045013, 2557751829, 2826187285, 0, 0,
    0, 0, 0, 0, 2018783766, 2269458966, 2555654678, 2824090134, 0, 0, 0, 0,
    0, 0, 0, 2305040695, 2522095927, 2824085815, 0, 0, 0, 0, 0, 0,
    0, 0, 2520912808, 2739017368, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 2824020329, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩

private def seed1_38 : Seed :=
  ⟨⟨[8, 0, 0, 9, 2, 4], 25⟩, [(1,3), (2,3), (4,3), (5,4), (6,1), (8,1), (9,2)], #[
    0, 159829750945, 228280792225, 0, 357129811105, 0, 501044630305, 0, 645089752225, 706397754145, 0, 0,
    229403740690, 0, 358252759570, 453241345330, 501044630290, 0, 645143153170, 706397754130, 0, 0, 0, 0,
    353957792275, 453241345315, 501044630035, 0, 644874717715, 706397753875, 0, 0, 0, 0, 0, 0,
    517918106020, 0, 645639809140, 692884772980, 0, 0, 0, 0, 0, 453241344805, 501044621845, 0,
    645088643605, 706397745685, 0, 0, 0, 0, 0, 0, 499610921110, 0, 654791758630, 692884633750,
    0, 0, 0, 0, 0, 0, 0, 590108301895, 645089763655, 724076536135, 0, 0,
    0, 0, 0, 0, 0, 0, 645639808120, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 723506110825, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 10042766385, 14337733665, 20008293153, 23245505313, 28330709793, 32369885985, 36881769633,
    40358265633, 45254787873, 0, 0, 14337733650, 20008293138, 23245505298, 28330709778, 32369885970, 36881779218, 40358265618, 45254787858,
    0, 0, 0, 20008292883, 23245505043, 28330709523, 32369885715, 36881713683, 40358265363, 45254787603, 0, 0,
    0, 0, 22320613908, 28330513188, 32369881620, 36881768868, 40318110228, 45254783508, 0, 0, 0, 0,
    0, 28330701333, 32369816085, 36879616533, 40974561813, 45254717973, 0, 0, 0, 0, 0, 0,
    32384561686, 36316468006, 40974496278, 45219131926, 0, 0, 0, 0, 0, 0, 0, 36881768775,
    40892571975, 45254648135, 0, 0, 0, 0, 0, 0, 0, 0, 40353604008, 44110583448,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 45185442153, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 647517233, 915952673, 1184387873,
    1486242593, 1770668833, 2023113505, 2305114913, 2555790113, 2828419873, 0, 0, 915952658, 1184387858, 1486242578, 1770668818,
    2023113490, 2305114898, 2555790098, 2828419858, 0, 0, 0, 1184387603, 1486242323, 1770668563, 2023113235, 2305114643,
    2555789843, 2828419603, 0, 0, 0, 0, 1486238228, 1770336788, 2023109140, 2305110548, 2555785748, 2828415508,
    0, 0, 0, 0, 0, 1770668565, 2024026645, 2305045013, 2560897557, 2826187285, 0, 0,
    0, 0, 0, 0, 2024026646, 2319790614, 2560897558, 2824090134, 0, 0, 0, 0,
    0, 0, 0, 2304975175, 2522030407, 2824020295, 0, 0, 0, 0, 0, 0,
    0, 0, 2520981928, 2754746008, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 2756911465, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩

private def seed1_39 : Seed :=
  ⟨⟨[0, 8, 0, 9, 2, 4], 25⟩, [(0,3), (2,3), (4,3), (5,4), (6,1), (8,1), (9,2)], #[
    0, 181588813105, 229403740705, 0, 358252759585, 453241349425, 501044630305, 0, 645143153185, 706397754145, 0, 0,
    228012356770, 0, 356861375650, 0, 501044630290, 0, 645072975010, 706397754130, 0, 0, 0, 0,
    371924967955, 453241349395, 517918204435, 0, 645729133075, 706397753875, 0, 0, 0, 0, 0, 0,
    517918102180, 0, 645638826100, 697178691700, 0, 0, 0, 0, 0, 453241348885, 517916107285, 0,
    645125415445, 706397745685, 0, 0, 0, 0, 0, 0, 499609938070, 0, 654791824150, 697178552470,
    0, 0, 0, 0, 0, 0, 0, 590108240455, 645143339335, 724076536135, 0, 0,
    0, 0, 0, 0, 0, 0, 645638825080, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 723506110825, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 11418358833, 14337733665, 20008293153, 23245505313, 28330709793, 32369885985, 36881779233,
    40358265633, 45254787873, 0, 0, 14337733650, 20008293138, 23245505298, 28330709778, 32369885970, 36881765538, 40358265618, 45254787858,
    0, 0, 0, 18632712723, 23779910163, 28325487123, 32369844755, 36881867283, 40892670483, 45254787603, 0, 0,
    0, 0, 22390809108, 28330578708, 32369881620, 36881765028, 40321458708, 45254783508, 0, 0, 0, 0,
    0, 28327584277, 32369844757, 36879770133, 40340333077, 45254717973, 0, 0, 0, 0, 0, 0,
    32299590166, 36316533526, 40889524758, 45219131926, 0, 0, 0, 0, 0, 0, 0, 36881768775,
    40358256967, 45254648135, 0, 0, 0, 0, 0, 0, 0, 0, 40353600168, 44110583448,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 45185442153, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 647517233, 915952673, 1184387873,
    1486242593, 1770668833, 2023113505, 2305114913, 2555790113, 2828419873, 0, 0, 915952658, 1184387858, 1486242578, 1770668818,
    2023113490, 2305114898, 2555790098, 2828419858, 0, 0, 0, 1184408083, 1484038675, 1683530259, 2018812435, 2305073683,
    2522128915, 2828419603, 0, 0, 0, 0, 1452843540, 1666753044, 2023109140, 2305110548, 2522391060, 2828415508,
    0, 0, 0, 0, 0, 1685627413, 2024026645, 2305073685, 2520031765, 2826187285, 0, 0,
    0, 0, 0, 0, 2018812438, 2234819094, 2555683350, 2824090134, 0, 0, 0, 0,
    0, 0, 0, 2304975175, 2522030407, 2824020295, 0, 0, 0, 0, 0, 0,
    0, 0, 2520978088, 2754746008, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 2756911465, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩

private def seed1_40 : Seed :=
  ⟨⟨[0, 0, 1, 9, 2, 4], 25⟩, [(0,3), (1,3), (4,3), (5,4), (6,2), (8,1), (9,1)], #[
    0, 160684459825, 237473719585, 0, 371928101665, 453291488545, 501044630305, 0, 645732266785, 706397754145, 0, 0,
    237473719570, 0, 371928101650, 453291488530, 501044630290, 0, 645732266770, 706397754130, 0, 0, 0, 0,
    352566420595, 0, 501044630035, 0, 644804551795, 706397753875, 0, 0, 0, 0, 0, 0,
    495298451620, 0, 645622102180, 724076467060, 0, 0, 0, 0, 0, 453291487765, 501044621845, 0,
    645495468565, 706397745685, 0, 0, 0, 0, 0, 0, 495298324630, 0, 655594050070, 706306201750,
    0, 0, 0, 0, 0, 0, 0, 0, 645732245815, 724076601655, 0, 0,
    0, 0, 0, 0, 0, 0, 645622101160, 706309396120, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 723506110825, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 10042766385, 14908019745, 20008293153, 23245505313, 28330709793, 32369885985, 36881855265,
    40358265633, 45254787873, 0, 0, 14908019730, 20008293138, 23245505298, 28330709778, 32369885970, 36881855250, 40358265618, 45254787858,
    0, 0, 0, 20008292883, 23245505043, 28330709523, 32369885715, 36881699955, 40358265363, 45254787603, 0, 0,
    0, 0, 23245304340, 28327498260, 32369881620, 36881699700, 40358064660, 45254783508, 0, 0, 0, 0,
    0, 28330701333, 32369816085, 36880986645, 40974561813, 45254717973, 0, 0, 0, 0, 0, 0,
    32384561686, 37118759446, 40974496278, 45219131926, 0, 0, 0, 0, 0, 0, 0, 36881834295,
    40892637495, 45254713655, 0, 0, 0, 0, 0, 0, 0, 0, 40352486568, 44110583448,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 45185442153, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 647517233, 915952673, 1184387873,
    1486242593, 1770668833, 2023113505, 2305114913, 2555790113, 2828419873, 0, 0, 915952658, 1184387858, 1486242578, 1770668818,
    2023113490, 2305114898, 2555790098, 2828419858, 0, 0, 0, 1184387603, 1486242323, 1770668563, 2023113235, 2305114643,
    2555789843, 2828419603, 0, 0, 0, 0, 1486238228, 1770336788, 2023109140, 2305110548, 2555785748, 2828415508,
    0, 0, 0, 0, 0, 1770467861, 2024026645, 2305045013, 2560897557, 2826187285, 0, 0,
    0, 0, 0, 0, 2024026646, 2319790614, 2560897558, 2824090134, 0, 0, 0, 0,
    0, 0, 0, 2305040695, 2560893239, 2824085815, 0, 0, 0, 0, 0, 0,
    0, 0, 2519864488, 2754746008, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 2756911465, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩

private def seed1_41 : Seed :=
  ⟨⟨[0, 0, 8, 9, 2, 4], 25⟩, [(0,3), (1,3), (4,3), (5,4), (6,1), (8,1), (9,2)], #[
    0, 160684263985, 250308289825, 0, 371924968225, 453241353505, 517918204705, 0, 645729133345, 706397754145, 0, 0,
    250308289810, 0, 371924968210, 453241353490, 517918204690, 0, 645729133330, 706397754130, 0, 0, 0, 0,
    352566408355, 0, 501044630035, 0, 644804539555, 706397753875, 0, 0, 0, 0, 0, 0,
    517918036900, 0, 645622114420, 701456881780, 0, 0, 0, 0, 0, 453241352725, 517917520405, 0,
    645445333525, 706397745685, 0, 0, 0, 0, 0, 0, 499593226390, 0, 654791889430, 701456742550,
    0, 0, 0, 0, 0, 0, 0, 590107195975, 645732180295, 724076536135, 0, 0,
    0, 0, 0, 0, 0, 0, 645622113400, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 723506110825, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 10042766385, 15713326113, 18632712993, 23779910433, 28325487393, 32369845025, 36881867553,
    40892670753, 45254787873, 0, 0, 15713326098, 18632712978, 23779910418, 28325487378, 32369845010, 36881867538, 40892670738, 45254787858,
    0, 0, 0, 20008292883, 23245505043, 28330709523, 32369885715, 36881700003, 40358265363, 45254787603, 0, 0,
    0, 0, 23245500948, 28330643988, 32369881620, 36881699748, 40358261268, 45254783508, 0, 0, 0, 0,
    0, 26970042901, 32369816085, 36881183253, 40924492309, 45254717973, 0, 0, 0, 0, 0, 0,
    32301003286, 36316598806, 40890937878, 45219131926, 0, 0, 0, 0, 0, 0, 0, 36881768775,
    40892571975, 45254648135, 0, 0, 0, 0, 0, 0, 0, 0, 40353534888, 44110583448,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 45185442153, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 647517233, 915952673, 1184408353,
    1484038945, 1683530529, 2018812705, 2305073953, 2522129185, 2828419873, 0, 0, 915952658, 1184408338, 1484038930, 1683530514,
    2018812690, 2305073938, 2522129170, 2828419858, 0, 0, 0, 1184387603, 1486242323, 1770668563, 2023113235, 2305114643,
    2555789843, 2828419603, 0, 0, 0, 0, 1486238228, 1770664468, 2023109140, 2305110548, 2555785748, 2828415508,
    0, 0, 0, 0, 0, 1770664469, 2024026645, 2269786645, 2521444885, 2826187285, 0, 0,
    0, 0, 0, 0, 2024026646, 2236232214, 2560897558, 2824090134, 0, 0, 0, 0,
    0, 0, 0, 2304975175, 2560827719, 2824020295, 0, 0, 0, 0, 0, 0,
    0, 0, 2520912808, 2754746008, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 2756911465, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩

private def seed1_42 : Seed :=
  ⟨⟨[8, 0, 1, 2, 4, 4], 25⟩, [(1,2), (2,3), (3,2), (5,3), (6,1), (8,2), (9,1)], #[
    0, 165712984225, 0, 303149840545, 383932135585, 452383176865, 495601424545, 0, 645656705185, 723490788385, 0, 0,
    238539937090, 303151155730, 383933450770, 452384492050, 495604828690, 0, 645658020370, 723490788370, 0, 0, 0, 303149721715,
    383932016755, 452383058035, 518104110115, 0, 645656586355, 693169920115, 0, 0, 0, 0, 383899896340, 452350937620,
    495571274260, 0, 645624465940, 723490787860, 0, 0, 0, 0, 0, 0, 495035451925, 0,
    645356030485, 692674130725, 0, 0, 0, 0, 0, 0, 495034403350, 0, 641061063190, 692657353510,
    0, 0, 0, 0, 0, 0, 0, 593084367415, 645625585975, 724076601655, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 693256856440, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 723490447705, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 10273523505, 14908019745, 18884358945, 22659232545, 26937422625, 32369885985, 36296021025,
    40353952545, 45254787873, 0, 0, 14908019730, 18884358930, 22659232530, 26937422610, 32369885970, 36296021010, 40353952530, 45254787858,
    0, 0, 0, 18829904403, 22589049363, 26882968083, 32369885715, 37067772963, 40351599123, 45254787603, 0, 0,
    0, 0, 23245304340, 27271836180, 32369881620, 36296020500, 40923189780, 45254783508, 0, 0, 0, 0,
    0, 28327494165, 32369816085, 36293449365, 40341287445, 45254717973, 0, 0, 0, 0, 0, 0,
    32368767510, 36293449110, 40072851990, 45253669398, 0, 0, 0, 0, 0, 0, 0, 36881834295,
    40875925815, 45253665079, 0, 0, 0, 0, 0, 0, 0, 0, 40353604008, 43323172248,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 45170762073, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 643400753, 931746849, 1217811233,
    1452819233, 1704477473, 2023047969, 2305114913, 2554745633, 2828354337, 0, 0, 931746834, 1217811218, 1452819218, 1704477458,
    2023047954, 2305114898, 2554745618, 2828354322, 0, 0, 0, 1217810963, 1452818963, 1704477203, 2023047699, 2305114643,
    2554745363, 2828354067, 0, 0, 0, 0, 1502032404, 1770467860, 2023043604, 2305110548, 2557694484, 2828349972,
    0, 0, 0, 0, 0, 1770271253, 2023109141, 2305045013, 2554737173, 2828415509, 0, 0,
    0, 0, 0, 0, 2023043606, 2303996438, 2554671638, 2828349974, 0, 0, 0, 0,
    0, 0, 0, 2303992119, 2522095927, 2828345655, 0, 0, 0, 0, 0, 0,
    0, 0, 2504204712, 2705532312, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 2822971737, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩

private def seed1_43 : Seed :=
  ⟨⟨[0, 8, 1, 2, 4, 4], 25⟩, [(0,2), (2,3), (3,2), (5,3), (6,1), (8,2), (9,1)], #[
    0, 182657127745, 238540985665, 303151155745, 383933450785, 452384492065, 495604828705, 0, 645658020385, 723490788385, 0, 0,
    0, 303148791970, 383931087010, 452382128290, 495600375970, 0, 645655656610, 723490788370, 0, 0, 0, 303148738675,
    383931033715, 452382074995, 518120887315, 0, 645655603315, 697463838835, 0, 0, 0, 0, 383920939540, 452371980820,
    495625740820, 0, 645645509140, 723490787860, 0, 0, 0, 0, 0, 0, 495105647125, 0,
    645377073685, 696969098005, 0, 0, 0, 0, 0, 0, 495088869910, 0, 641082106390, 696952320790,
    0, 0, 0, 0, 0, 0, 0, 593352802615, 645663433015, 724076601655, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 697551819640, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 723490447705, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 11418358833, 14908019745, 18884358945, 22659232545, 26937422625, 32369885985, 36296021025,
    40353952545, 45254787873, 0, 0, 14908019730, 18884358930, 22659232530, 26937422610, 32369885970, 36296021010, 40353952530, 45254787858,
    0, 0, 0, 18884370963, 22659244563, 26937434643, 32369885715, 37084550163, 40353964563, 45254787603, 0, 0,
    0, 0, 22390809108, 26668999188, 30963966484, 36296020500, 40055120404, 45254783508, 0, 0, 0, 0,
    0, 26901783061, 30980743701, 36293449365, 40320410133, 45254717973, 0, 0, 0, 0, 0, 0,
    30963966486, 36293449110, 40051974678, 45253669398, 0, 0, 0, 0, 0, 0, 0, 36881834295,
    40073044279, 45253665079, 0, 0, 0, 0, 0, 0, 0, 0, 40353600168, 43591603608,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 45170762073, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 713643057, 931746849, 1217811233,
    1452819233, 1704477473, 2023047969, 2305114913, 2554745633, 2828354337, 0, 0, 931746834, 1217811218, 1452819218, 1704477458,
    2023047954, 2305114898, 2554745618, 2828354322, 0, 0, 0, 1167630867, 1452843539, 1704501779, 2023047699, 2305114643,
    2504565267, 2828354067, 0, 0, 0, 0, 1452843540, 1704501780, 2023043604, 2305110548, 2557694484, 2828349972,
    0, 0, 0, 0, 0, 1665704469, 1934139925, 2305045013, 2521342485, 2828415509, 0, 0,
    0, 0, 0, 0, 1934139926, 2303996438, 2504565270, 2828349974, 0, 0, 0, 0,
    0, 0, 0, 2303992119, 2522095927, 2828345655, 0, 0, 0, 0, 0, 0,
    0, 0, 2504200872, 2722305432, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 2822971737, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩

private def seed1_44 : Seed :=
  ⟨⟨[8, 0, 1, 4, 4, 4], 25⟩, [(1,2), (2,3), (3,2), (4,2), (5,2), (6,1), (8,2), (9,1)], #[
    0, 164706351265, 0, 303149840545, 371852540065, 436277049505, 495618136225, 0, 645656705185, 723490542625, 0, 0,
    238539937090, 303151155730, 371853855250, 436278364690, 495620557330, 0, 645658020370, 723490542610, 0, 0, 0, 303149721715,
    371852421235, 436276930675, 518103864355, 0, 645656586355, 693186631795, 0, 0, 0, 0, 383899896340, 452350937620,
    495571274260, 0, 645624465940, 723490787860, 0, 0, 0, 0, 0, 452082502165, 495570225685, 0,
    645356030485, 723490783765, 0, 0, 0, 0, 0, 0, 495301790230, 0, 641061063190, 723489735190,
    0, 0, 0, 0, 0, 0, 0, 593080435255, 655542796855, 724076601655, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 693193941880, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 723490513225, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 10289252145, 14908019745, 18884358945, 23162549025, 27189080865, 32369885985, 36295775265,
    40923190305, 45254787873, 0, 0, 14908019730, 18884358930, 23162549010, 27189080850, 32369885970, 36295775250, 40923190290, 45254787858,
    0, 0, 0, 18829904403, 23123823123, 27150354963, 32369885715, 37067527203, 40971424803, 45254787603, 0, 0,
    0, 0, 23245304340, 27271836180, 32369881620, 36296020500, 40923189780, 45254783508, 0, 0, 0, 0,
    0, 27003400725, 32369816085, 36296016405, 40923185685, 45254717973, 0, 0, 0, 0, 0, 0,
    32368767510, 36294967830, 40923120150, 45253669398, 0, 0, 0, 0, 0, 0, 0, 36881834295,
    40971354679, 45253665079, 0, 0, 0, 0, 0, 0, 0, 0, 40353604008, 43324220568,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 45218079049, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 625575729, 931746849, 1167618849,
    1419277089, 1687712545, 2023047969, 2305114913, 2557695009, 2828354337, 0, 0, 931746834, 1167618834, 1419277074, 1687712530,
    2023047954, 2305114898, 2557694994, 2828354322, 0, 0, 0, 1113164307, 1380551187, 1648986643, 2023047699, 2305114643,
    2560709667, 2828354067, 0, 0, 0, 0, 1502032404, 1770467860, 2023043604, 2305110548, 2557694484, 2828349972,
    0, 0, 0, 0, 0, 1770467861, 2022978069, 2305045013, 2557690389, 2828284437, 0, 0,
    0, 0, 0, 0, 2022978070, 2303996438, 2557690390, 2828284438, 0, 0, 0, 0,
    0, 0, 0, 2303992119, 2522095927, 2828280119, 0, 0, 0, 0, 0, 0,
    0, 0, 2504204712, 2706580632, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 2826117449, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩

private def seed1_45 : Seed :=
  ⟨⟨[0, 8, 1, 4, 4, 4], 25⟩, [(0,2), (2,3), (3,2), (4,2), (5,2), (6,1), (8,2), (9,1)], #[
    0, 182657127745, 238540985665, 303151155745, 371853855265, 436278364705, 495620557345, 0, 645658020385, 723490542625, 0, 0,
    0, 303148791970, 371851491490, 436276000930, 495617087650, 0, 645655656610, 723490542610, 0, 0, 0, 303148738675,
    371851438195, 436275947635, 518120641555, 0, 645655603315, 697480550515, 0, 0, 0, 0, 383920939540, 452371980820,
    495625740820, 0, 645645509140, 723490787860, 0, 0, 0, 0, 0, 452103545365, 495608963605, 0,
    645377073685, 723490783765, 0, 0, 0, 0, 0, 0, 495340528150, 0, 641082106390, 723489735190,
    0, 0, 0, 0, 0, 0, 0, 593348870455, 655559573815, 724076601655, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 697488905080, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 723490513225, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 11418358833, 14908019745, 18884358945, 23162549025, 27189080865, 32369885985, 36295775265,
    40923190305, 45254787873, 0, 0, 14908019730, 18884358930, 23162549010, 27189080850, 32369885970, 36295775250, 40923190290, 45254787858,
    0, 0, 0, 18884370963, 23162561043, 27189092883, 32369885715, 37084304403, 40972473363, 45254787603, 0, 0,
    0, 0, 22390809108, 26668999188, 30963966484, 36296020500, 40055120404, 45254783508, 0, 0, 0, 0,
    0, 26652221973, 30947189269, 36296016405, 39786684949, 45254717973, 0, 0, 0, 0, 0, 0,
    30947189270, 36294967830, 39786684950, 45253669398, 0, 0, 0, 0, 0, 0, 0, 36881834295,
    40972402999, 45253665079, 0, 0, 0, 0, 0, 0, 0, 0, 40353600168, 43592651928,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 45218079049, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 713643057, 931746849, 1167618849,
    1419277089, 1687712545, 2023047969, 2305114913, 2557695009, 2828354337, 0, 0, 931746834, 1167618834, 1419277074, 1687712530,
    2023047954, 2305114898, 2557694994, 2828354322, 0, 0, 0, 1167630867, 1419289107, 1687724563, 2023047699, 2305114643,
    2560775187, 2828354067, 0, 0, 0, 0, 1452843540, 1704501780, 2023043604, 2305110548, 2557694484, 2828349972,
    0, 0, 0, 0, 0, 1687724565, 2022978069, 2305045013, 2557690389, 2828284437, 0, 0,
    0, 0, 0, 0, 2022978070, 2303996438, 2557690390, 2828284438, 0, 0, 0, 0,
    0, 0, 0, 2303992119, 2522095927, 2828280119, 0, 0, 0, 0, 0, 0,
    0, 0, 2504200872, 2723353752, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 2826117449, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩

private def seed1_46 : Seed :=
  ⟨⟨[0, 0, 1, 9, 4, 4], 25⟩, [(0,1), (1,1), (4,1), (5,1), (6,1), (7,3), (8,1), (9,1)], #[
    0, 164710991665, 238543082785, 320096081185, 371928101665, 436352611105, 518154441505, 593900246305, 645665420065, 723507565345, 0, 0,
    238543082770, 320096081170, 371928101650, 436352611090, 518154441490, 593900246290, 645665420050, 723507565330, 0, 0, 0, 0,
    352566420595, 421269120115, 518154441235, 0, 645622179955, 723507565075, 0, 0, 0, 0, 383897532580, 452348573860,
    495566821540, 0, 645622102180, 723490787860, 0, 0, 0, 0, 0, 453291487765, 501044621845, 593899951765,
    645495468565, 706397745685, 0, 0, 0, 0, 0, 0, 501044556310, 593899951510, 641200501270, 706397680150,
    0, 0, 0, 0, 0, 0, 0, 593889665335, 655593120055, 724076601655, 0, 0,
    0, 0, 0, 0, 0, 0, 645622101160, 706310444440, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 723507159385, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 10294424625, 14908019745, 20008293153, 23245505313, 27272037153, 32369885985, 37118104353,
    40974570273, 45254787873, 0, 0, 14908019730, 20008293138, 23245505298, 27272037138, 32369885970, 37118104338, 40974570258, 45254787858,
    0, 0, 0, 20008292883, 23245505043, 27272036883, 32369885715, 37118104083, 40974570003, 45254787603, 0, 0,
    0, 0, 23245304340, 27271836180, 32369881620, 36296020500, 40923189780, 45254783508, 0, 0, 0, 0,
    0, 28330701333, 32369816085, 36880986645, 40974561813, 45254717973, 0, 0, 0, 0, 0, 0,
    32368767510, 36864209430, 40974496278, 45253669398, 0, 0, 0, 0, 0, 0, 0, 36881834295,
    40974491959, 45253665079, 0, 0, 0, 0, 0, 0, 0, 0, 40352486568, 44127360408,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 45218996569, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 630748209, 931746849, 1250513697,
    1502233377, 1770668833, 2023047969, 2305114913, 2560906017, 2828354337, 0, 0, 931746834, 1250513682, 1502233362, 1770668818,
    2023047954, 2305114898, 2560906002, 2828354322, 0, 0, 0, 1250513427, 1502233107, 1770668563, 2023047699, 2305114643,
    2560905747, 2828354067, 0, 0, 0, 0, 1502032404, 1770467860, 2023043604, 2305110548, 2557694484, 2828349972,
    0, 0, 0, 0, 0, 1770467861, 2024026645, 2305045013, 2560897557, 2826187285, 0, 0,
    0, 0, 0, 0, 2024026646, 2303996438, 2560897558, 2826187286, 0, 0, 0, 0,
    0, 0, 0, 2303992119, 2560893239, 2828345655, 0, 0, 0, 0, 0, 0,
    0, 0, 2503087272, 2754745752, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 2757960025, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩

private def seed1_47 : Seed :=
  ⟨⟨[0, 0, 1, 10, 4, 4], 25⟩, [(0,2), (1,2), (3,3), (5,3), (6,1), (8,2), (9,1)], #[
    0, 165713446705, 238543082785, 320096081185, 383940850465, 452391891745, 518154441505, 0, 645665420065, 706079126305, 0, 0,
    238543082770, 320096081170, 383940850450, 452391891730, 518154441490, 0, 645665420050, 706079126290, 0, 0, 0, 0,
    383897610355, 452348651635, 518154441235, 0, 645622179955, 706020218995, 0, 0, 0, 0, 383897532580, 452348573860,
    495566821540, 0, 645622102180, 723490787860, 0, 0, 0, 0, 0, 0, 495691907605, 0,
    645495468565, 706145104405, 0, 0, 0, 0, 0, 0, 495423472150, 0, 641200501270, 705876668950,
    0, 0, 0, 0, 0, 0, 0, 593889665335, 655593120055, 724076601655, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 706141623160, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 723490447705, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 10294436913, 14908019745, 20008293153, 23245505313, 27272037153, 32369885985, 37118104353,
    40974570273, 45254787873, 0, 0, 14908019730, 20008293138, 23245505298, 27272037138, 32369885970, 37118104338, 40974570258, 45254787858,
    0, 0, 0, 20008292883, 23245505043, 27272036883, 32369885715, 37118104083, 40974570003, 45254787603, 0, 0,
    0, 0, 23245304340, 27271836180, 32369881620, 36296020500, 40923189780, 45254783508, 0, 0, 0, 0,
    0, 28330701333, 32369816085, 37114484373, 40974561813, 45254717973, 0, 0, 0, 0, 0, 0,
    32368767510, 37114484118, 40974496278, 45253669398, 0, 0, 0, 0, 0, 0, 0, 36881834295,
    40974491959, 45253665079, 0, 0, 0, 0, 0, 0, 0, 0, 40352486568, 44127360408,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 45170762073, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 643400753, 931746849, 1250513697,
    1502233377, 1770668833, 2023047969, 2305114913, 2560906017, 2828354337, 0, 0, 931746834, 1250513682, 1502233362, 1770668818,
    2023047954, 2305114898, 2560906002, 2828354322, 0, 0, 0, 1250513427, 1502233107, 1770668563, 2023047699, 2305114643,
    2560905747, 2828354067, 0, 0, 0, 0, 1502032404, 1770467860, 2023043604, 2305110548, 2557694484, 2828349972,
    0, 0, 0, 0, 0, 1770271253, 2024026645, 2305045013, 2560897557, 2828415509, 0, 0,
    0, 0, 0, 0, 2024026646, 2303996438, 2560897558, 2828349974, 0, 0, 0, 0,
    0, 0, 0, 2303992119, 2560893239, 2828345655, 0, 0, 0, 0, 0, 0,
    0, 0, 2503087272, 2754745752, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 2822971737, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩

private def seed1_48 : Seed :=
  ⟨⟨[0, 0, 1, 12, 4, 4], 25⟩, [(0,2), (1,2), (3,3), (4,2), (5,2), (6,1), (8,2), (9,1)], #[
    0, 164706813745, 238543082785, 320096081185, 371861254945, 436285764385, 518154441505, 0, 645665420065, 706079126305, 0, 0,
    238543082770, 320096081170, 371861254930, 436285764370, 518154441490, 0, 645665420050, 706079126290, 0, 0, 0, 0,
    383897610355, 452348651635, 518154441235, 0, 645622179955, 706020218995, 0, 0, 0, 0, 383897532580, 452348573860,
    495566821540, 0, 645622102180, 723490787860, 0, 0, 0, 0, 0, 452221940245, 518157382165, 0,
    645495468565, 706145104405, 0, 0, 0, 0, 0, 0, 518157316630, 0, 641200501270, 705876668950,
    0, 0, 0, 0, 0, 0, 0, 593889665335, 655593120055, 724076601655, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 706141623160, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 723490513225, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 10294436913, 14908019745, 20008293153, 23245505313, 27272037153, 32369885985, 37118104353,
    40974570273, 45254787873, 0, 0, 14908019730, 20008293138, 23245505298, 27272037138, 32369885970, 37118104338, 40974570258, 45254787858,
    0, 0, 0, 20008292883, 23245505043, 27272036883, 32369885715, 37118104083, 40974570003, 45254787603, 0, 0,
    0, 0, 23245304340, 27271836180, 32369881620, 36296020500, 40923189780, 45254783508, 0, 0, 0, 0,
    0, 28330701333, 32369816085, 37121045013, 40974561813, 45254717973, 0, 0, 0, 0, 0, 0,
    32368767510, 37120979478, 40974496278, 45253669398, 0, 0, 0, 0, 0, 0, 0, 36881834295,
    40974491959, 45253665079, 0, 0, 0, 0, 0, 0, 0, 0, 40352486568, 44127360408,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 45218079049, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 630760497, 931746849, 1250513697,
    1502233377, 1770668833, 2023047969, 2305114913, 2560906017, 2828354337, 0, 0, 931746834, 1250513682, 1502233362, 1770668818,
    2023047954, 2305114898, 2560906002, 2828354322, 0, 0, 0, 1250513427, 1502233107, 1770668563, 2023047699, 2305114643,
    2560905747, 2828354067, 0, 0, 0, 0, 1502032404, 1770467860, 2023043604, 2305110548, 2557694484, 2828349972,
    0, 0, 0, 0, 0, 1770467861, 2022978069, 2305045013, 2560897557, 2828284437, 0, 0,
    0, 0, 0, 0, 2022978070, 2303996438, 2560897558, 2828284438, 0, 0, 0, 0,
    0, 0, 0, 2303992119, 2560893239, 2828280119, 0, 0, 0, 0, 0, 0,
    0, 0, 2503087272, 2754745752, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 2826117449, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩

private def seed1_49 : Seed :=
  ⟨⟨[8, 0, 0, 1, 10, 4], 25⟩, [(1,2), (2,2), (4,3), (5,3), (6,1), (8,1), (9,2)], #[
    0, 165766509985, 234485982625, 307247654305, 0, 453240890785, 499986879265, 0, 645763908385, 710440076065, 0, 0,
    234485996050, 307247667730, 386926146610, 453240904210, 499986879250, 0, 645763908370, 710440076050, 0, 0, 0, 307247602195,
    386926146595, 453240838675, 499986878995, 0, 645763908115, 710440075795, 0, 0, 0, 0, 386868353140, 0,
    517915957780, 0, 645639809140, 709509945460, 0, 0, 0, 0, 0, 453240889765, 499061983765, 0,
    645088643605, 693260206885, 0, 0, 0, 0, 0, 0, 499610921110, 0, 654784485910, 709509806230,
    0, 0, 0, 0, 0, 0, 0, 590073930055, 655609766215, 724076536135, 0, 0,
    0, 0, 0, 0, 0, 0, 645089858680, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 710938927465, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 10360607793, 14655575073, 18950542113, 24303256353, 28330771233, 32369885985, 36880721313,
    40975614753, 45254787873, 0, 0, 14655575058, 18950542098, 24303256338, 28330771218, 32369885970, 36880734738, 40975614738, 45254787858,
    0, 0, 0, 18950541843, 24303256083, 28330770963, 32369885715, 36880669203, 40975614483, 45254787603, 0, 0,
    0, 0, 24303251988, 28330766868, 32369881620, 36879620628, 40975610388, 45254783508, 0, 0, 0, 0,
    0, 28327555605, 32369816085, 36880720293, 40924230165, 45254717973, 0, 0, 0, 0, 0, 0,
    32385544726, 36309195286, 40975479318, 44433682966, 0, 0, 0, 0, 0, 0, 0, 36881768775,
    40975409479, 45254648135, 0, 0, 0, 0, 0, 0, 0, 0, 40353604008, 44362241688,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 45185442153, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 647517233, 915952673, 1200247585,
    1486242593, 1770341153, 2024096545, 2305114913, 2560967457, 2828419873, 0, 0, 915952658, 1200247570, 1486242578, 1770341138,
    2024096530, 2305114898, 2560967442, 2828419858, 0, 0, 0, 1200247315, 1486242323, 1770340883, 2024096275, 2305114643,
    2560967187, 2828419603, 0, 0, 0, 0, 1486238228, 1770336788, 2024092180, 2305110548, 2560963092, 2828415508,
    0, 0, 0, 0, 0, 1770471957, 2023109141, 2305045013, 2557751829, 2826187285, 0, 0,
    0, 0, 0, 0, 2018783766, 2320773654, 2555654678, 2824090134, 0, 0, 0, 0,
    0, 0, 0, 2320703815, 2522030407, 2824020295, 0, 0, 0, 0, 0, 0,
    0, 0, 2520981928, 2771523224, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 2772640105, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩

private def seed1_50 : Seed :=
  ⟨⟨[0, 8, 0, 1, 10, 4], 25⟩, [(0,2), (2,2), (4,3), (5,3), (6,1), (8,1), (9,2)], #[
    0, 181841458225, 234485996065, 307247667745, 387194582065, 453240904225, 499986879265, 0, 645763908385, 710440076065, 0, 0,
    234485978530, 307247650210, 0, 453240886690, 499986879250, 0, 645763908370, 710440076050, 0, 0, 0, 307247817235,
    387194582035, 453241053715, 517917221395, 0, 654787846675, 710440075795, 0, 0, 0, 0, 387135740020, 0,
    517916172820, 0, 645638826100, 709509945460, 0, 0, 0, 0, 0, 453240885925, 499132178965, 0,
    645125415445, 697555174165, 0, 0, 0, 0, 0, 0, 499609938070, 0, 654784700950, 709509806230,
    0, 0, 0, 0, 0, 0, 0, 590077370695, 645143339335, 724076536135, 0, 0,
    0, 0, 0, 0, 0, 0, 645144908920, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 710938927465, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 11418358833, 14655575073, 18950542113, 24303256353, 28330771233, 32369885985, 36880734753,
    40975614753, 45254787873, 0, 0, 14655575058, 18950542098, 24303256338, 28330771218, 32369885970, 36880717218, 40975614738, 45254787858,
    0, 0, 0, 18950234643, 22659244563, 26969743891, 32369910291, 36880884243, 40924193299, 45254787603, 0, 0,
    0, 0, 22390809108, 28330766868, 32369910292, 36879835668, 40321458708, 45254783508, 0, 0, 0, 0,
    0, 26650124821, 31249179157, 36880716453, 40340333077, 45254717973, 0, 0, 0, 0, 0, 0,
    31194653206, 36309410326, 40924193302, 44433682966, 0, 0, 0, 0, 0, 0, 0, 36882227527,
    40321556807, 45254648135, 0, 0, 0, 0, 0, 0, 0, 0, 40353600168, 44362241688,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 45185442153, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 647517233, 915952673, 1200247585,
    1486242593, 1770341153, 2024096545, 2305114913, 2560967457, 2828419873, 0, 0, 915952658, 1200247570, 1486242578, 1770341138,
    2024096530, 2305114898, 2560967442, 2828419858, 0, 0, 0, 1199940115, 1452843539, 1770365459, 1952817683, 2269487635,
    2521145875, 2828419603, 0, 0, 0, 0, 1452843540, 1770365460, 2024092180, 2305139220, 2520097300, 2828415508,
    0, 0, 0, 0, 0, 1685627413, 2023109141, 2305045013, 2557751829, 2826187285, 0, 0,
    0, 0, 0, 0, 1949671958, 2269487638, 2555654678, 2824090134, 0, 0, 0, 0,
    0, 0, 0, 2320703815, 2522489159, 2824020295, 0, 0, 0, 0, 0, 0,
    0, 0, 2520978088, 2771523224, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 2772640105, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩

private def seed1_51 : Seed :=
  ⟨⟨[0, 0, 1, 1, 10, 4], 25⟩, [(0,2), (1,2), (3,3), (5,3), (6,2), (8,1), (9,1)], #[
    0, 165769725745, 237407610145, 305858651425, 388852118305, 453292356385, 499986879265, 0, 645763908385, 710440076065, 0, 0,
    237407610130, 305858651410, 388852118290, 453292356370, 499986879250, 0, 645763908370, 710440076050, 0, 0, 0, 0,
    388851962995, 453292201075, 499986878995, 0, 645763908115, 710440075795, 0, 0, 0, 0, 388851962740, 453292200820,
    495691911700, 0, 645763904020, 710440071700, 0, 0, 0, 0, 0, 0, 499056548005, 0,
    645353666725, 724075754005, 0, 0, 0, 0, 0, 0, 499056486550, 0, 655607935510, 709778176150,
    0, 0, 0, 0, 0, 0, 0, 0, 655609831735, 724076601655, 0, 0,
    0, 0, 0, 0, 0, 0, 645439559080, 709864068760, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 710938927465, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 10360607793, 14655575073, 18950542113, 24303256353, 28330771233, 32369885985, 36881855265,
    40975614753, 45254787873, 0, 0, 14655575058, 18950542098, 24303256338, 28330771218, 32369885970, 36881855250, 40975614738, 45254787858,
    0, 0, 0, 18950541843, 24303256083, 28330770963, 32369885715, 36881699955, 40975614483, 45254787603, 0, 0,
    0, 0, 24303251988, 28330766868, 32369881620, 36881699700, 40975610388, 45254783508, 0, 0, 0, 0,
    0, 28327555605, 32369816085, 36880986645, 40924230165, 45254717973, 0, 0, 0, 0, 0, 0,
    32385544726, 37132644886, 40975479318, 44433682966, 0, 0, 0, 0, 0, 0, 0, 36881834295,
    40975474999, 45254713655, 0, 0, 0, 0, 0, 0, 0, 0, 40335709608, 44362241688,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 45185442153, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 647517233, 931812385, 1200247585,
    1486242593, 1770341153, 2024096545, 2305114913, 2560967457, 2828419873, 0, 0, 931812370, 1200247570, 1486242578, 1770341138,
    2024096530, 2305114898, 2560967442, 2828419858, 0, 0, 0, 1200247315, 1486242323, 1770340883, 2024096275, 2305114643,
    2560967187, 2828419603, 0, 0, 0, 0, 1486238228, 1770336788, 2024092180, 2305110548, 2560963092, 2828415508,
    0, 0, 0, 0, 0, 1770467861, 2023109141, 2305045013, 2557751829, 2826187285, 0, 0,
    0, 0, 0, 0, 2018783766, 2320773654, 2555654678, 2824090134, 0, 0, 0, 0,
    0, 0, 0, 2320769335, 2522095927, 2824085815, 0, 0, 0, 0, 0, 0,
    0, 0, 2519864744, 2771523224, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 2772640105, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩

private def seed1_52 : Seed :=
  ⟨⟨[0, 0, 8, 1, 10, 4], 25⟩, [(0,2), (1,2), (4,3), (5,3), (6,1), (8,1), (9,2)], #[
    0, 165766519345, 250560934945, 307247817505, 387463017505, 453241053985, 517917221665, 0, 654787846945, 710440076065, 0, 0,
    250560934930, 307247817490, 387463017490, 453241053970, 517917221650, 0, 654787846930, 710440076050, 0, 0, 0, 307247584675,
    0, 453240821155, 499986878995, 0, 645763908115, 710440075795, 0, 0, 0, 0, 387387398260, 0,
    517918568980, 0, 645622114420, 709509945460, 0, 0, 0, 0, 0, 453240820645, 499986870805, 0,
    645445333525, 701850141205, 0, 0, 0, 0, 0, 0, 499593226390, 0, 654787097110, 709509806230,
    0, 0, 0, 0, 0, 0, 0, 590115709255, 645732180295, 724076536135, 0, 0,
    0, 0, 0, 0, 0, 0, 645758325880, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 710938927465, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 10360607793, 14655575073, 18950234913, 22659244833, 26969744161, 32369910561, 36880884513,
    40924193569, 45254787873, 0, 0, 14655575058, 18950234898, 22659244818, 26969744146, 32369910546, 36880884498, 40924193554, 45254787858,
    0, 0, 0, 18950541843, 24303256083, 28330770963, 32369885715, 36880651683, 40975614483, 45254787603, 0, 0,
    0, 0, 23245500948, 28325851668, 32369881620, 36882231828, 40358261268, 45254783508, 0, 0, 0, 0,
    0, 26970042901, 32369816085, 36880651173, 40924230165, 45254717973, 0, 0, 0, 0, 0, 0,
    31231455766, 36311806486, 40975479318, 44433682966, 0, 0, 0, 0, 0, 0, 0, 36881768775,
    40359895367, 45254648135, 0, 0, 0, 0, 0, 0, 0, 0, 40353534888, 44362241688,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 45185442153, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 647517233, 915952673, 1199940385,
    1452843809, 1770365729, 1952817953, 2269487905, 2521146145, 2828419873, 0, 0, 915952658, 1199940370, 1452843794, 1770365714,
    1952817938, 2269487890, 2521146130, 2828419858, 0, 0, 0, 1200247315, 1486242323, 1770340883, 2024096275, 2305114643,
    2560967187, 2828419603, 0, 0, 0, 0, 1486238228, 1770664468, 2019176980, 2305110548, 2522493460, 2828415508,
    0, 0, 0, 0, 0, 1770664469, 2023109141, 2305045013, 2557751829, 2826187285, 0, 0,
    0, 0, 0, 0, 1952068118, 2320773654, 2556047894, 2824090134, 0, 0, 0, 0,
    0, 0, 0, 2242060615, 2560827719, 2824020295, 0, 0, 0, 0, 0, 0,
    0, 0, 2520912808, 2771523224, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 2772640105, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩

private def seed1_53 : Seed :=
  ⟨⟨[0, 0, 0, 9, 10, 4], 25⟩, [(0,3), (1,3), (2,3), (5,4), (6,1), (8,1), (9,2)], #[
    0, 165766538545, 234486015265, 0, 387747242785, 453241361185, 517918573345, 0, 645763908385, 710440076065, 0, 0,
    234486015250, 0, 387747242770, 453241361170, 517918573330, 0, 645763908370, 710440076050, 0, 0, 0, 0,
    387747242515, 453241360915, 517918573075, 0, 645763908115, 710440075795, 0, 0, 0, 0, 0, 0,
    517915940260, 0, 645085374580, 709509945460, 0, 0, 0, 0, 0, 0, 501044621845, 0,
    645085296805, 706397745685, 0, 0, 0, 0, 0, 0, 499056486550, 0, 654792012310, 709509806230,
    0, 0, 0, 0, 0, 0, 0, 590073649735, 655609766215, 724076536135, 0, 0,
    0, 0, 0, 0, 0, 0, 645085373560, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 710938927465, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 10360607793, 14655575073, 18950542113, 23245505313, 28325856033, 32369885985, 36882236193,
    40358265633, 45254787873, 0, 0, 14655575058, 18950542098, 23245505298, 28325856018, 32369885970, 36882236178, 40358265618, 45254787858,
    0, 0, 0, 18950541843, 23245505043, 28325855763, 32369885715, 36882235923, 40358265363, 45254787603, 0, 0,
    0, 0, 24303251988, 28330766868, 32369881620, 36879603108, 40975610388, 45254783508, 0, 0, 0, 0,
    0, 28330701333, 32369816085, 36879602853, 40974561813, 45254717973, 0, 0, 0, 0, 0, 0,
    32306901526, 36316721686, 40896836118, 44433682966, 0, 0, 0, 0, 0, 0, 0, 36881768775,
    40975409479, 45254648135, 0, 0, 0, 0, 0, 0, 0, 0, 40352486568, 44362241688,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 45185442153, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 647517233, 915952673, 1200247585,
    1486242593, 1770668833, 2019181345, 2305114913, 2522497825, 2828419873, 0, 0, 915952658, 1200247570, 1486242578, 1770668818,
    2019181330, 2305114898, 2522497810, 2828419858, 0, 0, 0, 1200247315, 1486242323, 1770668563, 2019181075, 2305114643,
    2522497555, 2828419603, 0, 0, 0, 0, 1486238228, 1770336788, 2024092180, 2305110548, 2560963092, 2828415508,
    0, 0, 0, 0, 0, 1770668565, 2024026645, 2305045013, 2560897557, 2826187285, 0, 0,
    0, 0, 0, 0, 2024026646, 2242130454, 2560897558, 2824090134, 0, 0, 0, 0,
    0, 0, 0, 2320703815, 2522030407, 2824020295, 0, 0, 0, 0, 0, 0,
    0, 0, 2519864488, 2754746008, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 2772640105, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩

private def seed1_54 : Seed :=
  ⟨⟨[0, 0, 1, 2, 12, 4], 25⟩, [(0,3), (1,3), (3,3), (5,4), (6,1), (8,2), (9,1)], #[
    0, 156386363185, 238544315425, 303158555425, 0, 452490376225, 518174163745, 0, 645413761825, 709853999905, 0, 0,
    238544315410, 303158555410, 0, 452490376210, 518174163730, 0, 645413761810, 709853999890, 0, 0, 0, 283846748275,
    0, 0, 518174163475, 0, 645353810035, 709778380915, 0, 0, 0, 0, 0, 452490375700,
    518174159380, 0, 645763904020, 710440071700, 0, 0, 0, 0, 0, 0, 495030016165, 0,
    645353666725, 723488216725, 0, 0, 0, 0, 0, 0, 494479648150, 0, 642776252950, 711227294230,
    0, 0, 0, 0, 0, 0, 0, 594205221175, 655609831735, 724076601655, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 711190516600, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 723490447705, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 10360607793, 14655575073, 18950542113, 24303256353, 28330771233, 32369885985, 37137826593,
    40975614753, 45254787873, 0, 0, 14655575058, 18950542098, 24303256338, 28330771218, 32369885970, 37137826578, 40975614738, 45254787858,
    0, 0, 0, 18950541843, 24303256083, 28330770963, 32369885715, 37137826323, 40975614483, 45254787603, 0, 0,
    0, 0, 24303251988, 28330766868, 32369881620, 37137822228, 40975610388, 45254783508, 0, 0, 0, 0,
    0, 28327494165, 32369816085, 36293449365, 40341287445, 45254717973, 0, 0, 0, 0, 0, 0,
    32368767510, 36293449110, 40975479318, 45253669398, 0, 0, 0, 0, 0, 0, 0, 36881834295,
    40975474999, 45253665079, 0, 0, 0, 0, 0, 0, 0, 0, 40335709608, 44362241688,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 45170762073, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 643400753, 931746849, 1217811233,
    1452819233, 1704477473, 2023047969, 2305114913, 2560967457, 2828354337, 0, 0, 931746834, 1217811218, 1452819218, 1704477458,
    2023047954, 2305114898, 2560967442, 2828354322, 0, 0, 0, 1217810963, 1452818963, 1704477203, 2023047699, 2305114643,
    2560967187, 2828354067, 0, 0, 0, 0, 1502032404, 1770467860, 2023043604, 2305110548, 2560963092, 2828349972,
    0, 0, 0, 0, 0, 1770271253, 2023109141, 2305045013, 2554737173, 2828415509, 0, 0,
    0, 0, 0, 0, 2023043606, 2303996438, 2560963094, 2828349974, 0, 0, 0, 0,
    0, 0, 0, 2303992119, 2522095927, 2774802743, 0, 0, 0, 0, 0, 0,
    0, 0, 2519864744, 2771523224, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 2822971737, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩

private def seed1_55 : Seed :=
  ⟨⟨[0, 0, 1, 4, 12, 4], 25⟩, [(0,2), (1,2), (3,2), (4,3), (5,2), (6,1), (8,2), (9,1)], #[
    0, 164439426865, 238544131105, 303158555425, 388815557665, 432007574305, 518171214625, 0, 645413761825, 710357316385, 0, 0,
    238544131090, 303158555410, 388815557650, 432007574290, 518171214610, 0, 645413761810, 710357316370, 0, 0, 0, 315178199155,
    0, 452080281715, 518171214355, 0, 645353810035, 710315120755, 0, 0, 0, 0, 388815263380, 452490375700,
    518174159380, 0, 645763904020, 710440071700, 0, 0, 0, 0, 0, 452080138405, 495566756005, 0,
    645353666725, 723490783765, 0, 0, 0, 0, 0, 0, 518174028310, 0, 637173969430, 709903200790,
    0, 0, 0, 0, 0, 0, 0, 594158035255, 655609831735, 724076601655, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 710435541880, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 723490513225, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 10295481393, 14909019169, 18950542113, 24303256353, 27288748833, 32385876769, 37134877473,
    40975614753, 45254787873, 0, 0, 14909019154, 18950542098, 24303256338, 27288748818, 32385876754, 37134877458, 40975614738, 45254787858,
    0, 0, 0, 18950541843, 24303256083, 27288748563, 32385876499, 37134877203, 40975614483, 45254787603, 0, 0,
    0, 0, 24303251988, 28330766868, 32369881620, 37137822228, 40975610388, 45254783508, 0, 0, 0, 0,
    0, 27003400725, 32369816085, 36296016405, 40923185685, 45254717973, 0, 0, 0, 0, 0, 0,
    32368767510, 37137691158, 40975479318, 45253669398, 0, 0, 0, 0, 0, 0, 0, 37137686839,
    40975474999, 44402221367, 0, 0, 0, 0, 0, 0, 0, 0, 40335709608, 44395795608,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 45218079049, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 631804977, 900240417, 1233802017,
    1518945057, 1770672929, 2023047969, 2321105697, 2560967457, 2775139105, 0, 0, 900240402, 1233802002, 1518945042, 1770672914,
    2023047954, 2321105682, 2560967442, 2775139090, 0, 0, 0, 1233801747, 1518944787, 1770672659, 2023047699, 2321105427,
    2560967187, 2775138835, 0, 0, 0, 0, 1502032404, 1770467860, 2023043604, 2305110548, 2560963092, 2828349972,
    0, 0, 0, 0, 0, 1770467861, 2022978069, 2305045013, 2557690389, 2828284437, 0, 0,
    0, 0, 0, 0, 2022978070, 2303996438, 2560963094, 2777952790, 0, 0, 0, 0,
    0, 0, 0, 2303992119, 2522095927, 2777948471, 0, 0, 0, 0, 0, 0,
    0, 0, 2486310312, 2771522712, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 2774737225, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩

private def seed1_56 : Seed :=
  ⟨⟨[8, 0, 0, 1, 2, 5], 25⟩, [(1,3), (2,3), (3,4), (4,3), (6,2), (8,1), (9,1)], #[
    0, 159793977505, 228245018785, 0, 357094037665, 0, 499611244705, 0, 646194550945, 724078711585, 0, 0,
    228831365650, 306713335090, 357680384530, 0, 499615631890, 0, 646194760210, 724078711570, 0, 0, 0, 306713335075,
    353385417235, 0, 499598854675, 0, 646193711635, 724078711315, 0, 0, 0, 0, 357046982260, 0,
    509366850340, 0, 646268932900, 692334401140, 0, 0, 0, 0, 0, 0, 499061983765, 0,
    645088643605, 724078703125, 0, 0, 0, 0, 0, 0, 499610921110, 0, 655541609590, 692884633750,
    0, 0, 0, 0, 0, 0, 0, 0, 645089763655, 724076536135, 0, 0,
    0, 0, 0, 0, 0, 0, 646196699560, 692884633240, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 723506110825, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 10076189745, 14371157025, 19202986785, 23780082465, 28327564065, 32369885985, 36883944225,
    40926266145, 45254787873, 0, 0, 14371157010, 19202986770, 23780082450, 28327564050, 32369885970, 36883944210, 40926266130, 45254787858,
    0, 0, 0, 19202986515, 23780082195, 28327563795, 32369885715, 36883943955, 40926265875, 45254787603, 0, 0,
    0, 0, 22320613908, 28330513188, 32369881620, 37066319476, 40926261780, 45254783508, 0, 0, 0, 0,
    0, 28327555605, 32369816085, 36883935765, 40926196245, 45254717973, 0, 0, 0, 0, 0, 0,
    31191304726, 37066318966, 40924164630, 45219131926, 0, 0, 0, 0, 0, 0, 0, 36881768775,
    40892571975, 45254648135, 0, 0, 0, 0, 0, 0, 0, 0, 40353604008, 43306395288,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 45185442153, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 647517233, 915952673, 1184387873,
    1486242593, 1770341153, 2023113505, 2305114913, 2555790113, 2828419873, 0, 0, 915952658, 1184387858, 1486242578, 1770341138,
    2023113490, 2305114898, 2555790098, 2828419858, 0, 0, 0, 1184387603, 1486242323, 1770340883, 2023113235, 2305114643,
    2555789843, 2828419603, 0, 0, 0, 0, 1486238228, 1770336788, 2023109140, 2305110548, 2555785748, 2828415508,
    0, 0, 0, 0, 0, 1770471957, 2023109141, 2305045013, 2524197397, 2826187285, 0, 0,
    0, 0, 0, 0, 2018783766, 2269458966, 2555654678, 2824090134, 0, 0, 0, 0,
    0, 0, 0, 2304975175, 2522030407, 2824020295, 0, 0, 0, 0, 0, 0,
    0, 0, 2520981928, 2705532568, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 2824020329, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩

private def seed1_57 : Seed :=
  ⟨⟨[0, 8, 0, 1, 2, 5], 25⟩, [(0,3), (2,3), (3,4), (4,3), (6,2), (8,1), (9,1)], #[
    0, 182693872945, 228831365665, 306713339185, 357680384545, 0, 499615631905, 0, 646194760225, 724078711585, 0, 0,
    227976583330, 0, 356825602210, 0, 499610196130, 0, 646194485410, 724078711570, 0, 0, 0, 306713339155,
    362766967315, 0, 499669049875, 0, 646197060115, 724078711315, 0, 0, 0, 0, 356795324020, 0,
    509366915860, 0, 646268998420, 696612591220, 0, 0, 0, 0, 0, 0, 499132178965, 0,
    645125415445, 724078703125, 0, 0, 0, 0, 0, 0, 499609938070, 0, 655558382710, 697178552470,
    0, 0, 0, 0, 0, 0, 0, 0, 645143339335, 724076536135, 0, 0,
    0, 0, 0, 0, 0, 0, 646196695720, 697178551960, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 723506110825, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 11418358833, 14371157025, 19202986785, 23780082465, 28327564065, 32369885985, 36883944225,
    40926266145, 45254787873, 0, 0, 14371157010, 19202986770, 23780082450, 28327564050, 32369885970, 36883944210, 40926266130, 45254787858,
    0, 0, 0, 18632712723, 22659244563, 27721769491, 31249179155, 36883943955, 40338235923, 45254787603, 0, 0,
    0, 0, 22390809108, 28330578708, 31731524116, 37083092596, 40321458708, 45254783508, 0, 0, 0, 0,
    0, 26650124821, 31249179157, 36883935765, 40340333077, 45254717973, 0, 0, 0, 0, 0, 0,
    31194653206, 37083092086, 40924164630, 45219131926, 0, 0, 0, 0, 0, 0, 0, 36881768775,
    40358256967, 45254648135, 0, 0, 0, 0, 0, 0, 0, 0, 40353600168, 43574826648,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 45185442153, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 647517233, 915952673, 1184387873,
    1486242593, 1770341153, 2023113505, 2305114913, 2555790113, 2828419873, 0, 0, 915952658, 1184387858, 1486242578, 1770341138,
    2023113490, 2305114898, 2555790098, 2828419858, 0, 0, 0, 1184408083, 1452843539, 1683530259, 1989714451, 2305114643,
    2522391059, 2828419603, 0, 0, 0, 0, 1452843540, 1666753044, 1989714452, 2305110548, 2522391060, 2828415508,
    0, 0, 0, 0, 0, 1685627413, 1989714453, 2305045013, 2524488213, 2826187285, 0, 0,
    0, 0, 0, 0, 1951965718, 2269458966, 2555654678, 2824090134, 0, 0, 0, 0,
    0, 0, 0, 2304975175, 2522030407, 2824020295, 0, 0, 0, 0, 0, 0,
    0, 0, 2520978088, 2722305688, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 2824020329, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩

private def seed1_58 : Seed :=
  ⟨⟨[0, 0, 8, 1, 2, 5], 25⟩, [(0,3), (1,3), (3,4), (4,3), (6,2), (8,1), (9,1)], #[
    0, 160111888945, 251413349665, 306713343265, 362766967585, 0, 499669050145, 0, 646197060385, 724078711585, 0, 0,
    251413349650, 306713343250, 362766967570, 0, 499669050130, 0, 646197060370, 724078711570, 0, 0, 0, 0,
    352530634915, 0, 499593418915, 0, 646193436835, 724078711315, 0, 0, 0, 0, 352517133940, 0,
    509366981140, 0, 646269063700, 700639123060, 0, 0, 0, 0, 0, 0, 499986870805, 0,
    645445333525, 724078703125, 0, 0, 0, 0, 0, 0, 499593226390, 0, 655575094390, 701456742550,
    0, 0, 0, 0, 0, 0, 0, 0, 645732180295, 724076536135, 0, 0,
    0, 0, 0, 0, 0, 0, 646196630440, 701456742040, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 723506110825, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 10076189745, 15713326113, 18632712993, 22659244833, 27721769761, 31249179425, 36883944225,
    40338236193, 45254787873, 0, 0, 15713326098, 18632712978, 22659244818, 27721769746, 31249179410, 36883944210, 40338236178, 45254787858,
    0, 0, 0, 19202986515, 23780082195, 28327563795, 32369885715, 36883943955, 40926265875, 45254787603, 0, 0,
    0, 0, 23245500948, 28330643988, 31835435540, 37099804276, 40358261268, 45254783508, 0, 0, 0, 0,
    0, 26970042901, 31835435541, 36883935765, 40391815701, 45254717973, 0, 0, 0, 0, 0, 0,
    31231455766, 37099803766, 40924164630, 45219131926, 0, 0, 0, 0, 0, 0, 0, 36881768775,
    40892571975, 45254648135, 0, 0, 0, 0, 0, 0, 0, 0, 40353534888, 43843196568,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 45185442153, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 647517233, 915952673, 1184408353,
    1452843809, 1683530529, 1989714721, 2305114913, 2522391329, 2828419873, 0, 0, 915952658, 1184408338, 1452843794, 1683530514,
    1989714706, 2305114898, 2522391314, 2828419858, 0, 0, 0, 1184387603, 1486242323, 1770340883, 2023113235, 2305114643,
    2555789843, 2828419603, 0, 0, 0, 0, 1486238228, 1770664468, 2023109140, 2305110548, 2555785748, 2828415508,
    0, 0, 0, 0, 0, 1770664469, 2023109141, 2305045013, 2524197397, 2826187285, 0, 0,
    0, 0, 0, 0, 2018783766, 2269458966, 2555654678, 2824090134, 0, 0, 0, 0,
    0, 0, 0, 2304975175, 2560827719, 2824020295, 0, 0, 0, 0, 0, 0,
    0, 0, 2520912808, 2739017368, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 2824020329, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩

private def seed1_59 : Seed :=
  ⟨⟨[0, 0, 0, 1, 10, 5], 25⟩, [(0,3), (1,3), (2,3), (4,4), (6,2), (8,1), (9,1)], #[
    0, 161742222385, 230461699105, 306713350945, 388852302625, 0, 509367108385, 0, 646269190945, 710974849825, 0, 0,
    230461699090, 306713350930, 388852302610, 0, 509367108370, 0, 646269190930, 710974849810, 0, 0, 0, 306713350675,
    388852302355, 0, 509367108115, 0, 646269190675, 710974849555, 0, 0, 0, 0, 0, 0,
    509367104020, 0, 646269186580, 709509945460, 0, 0, 0, 0, 0, 0, 499056548005, 0,
    645085296805, 724078703125, 0, 0, 0, 0, 0, 0, 499056486550, 0, 655606551670, 709509806230,
    0, 0, 0, 0, 0, 0, 0, 0, 655609766215, 724076536135, 0, 0,
    0, 0, 0, 0, 0, 0, 646194533800, 709509805720, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 710938927465, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 10360607793, 14655575073, 18950542113, 24303256353, 28330771233, 32369885985, 37134746401,
    40926266145, 45254787873, 0, 0, 14655575058, 18950542098, 24303256338, 28330771218, 32369885970, 37134746386, 40926266130, 45254787858,
    0, 0, 0, 18950541843, 24303256083, 28330770963, 32369885715, 37134746131, 40926265875, 45254787603, 0, 0,
    0, 0, 24303251988, 28330766868, 32369881620, 37131261556, 40926261780, 45254783508, 0, 0, 0, 0,
    0, 28327555605, 32369816085, 36883935765, 40926196245, 45254717973, 0, 0, 0, 0, 0, 0,
    32385544726, 37131261046, 40975479318, 44433682966, 0, 0, 0, 0, 0, 0, 0, 36881768775,
    40975409479, 45254648135, 0, 0, 0, 0, 0, 0, 0, 0, 40335709608, 44362241688,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 45185442153, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 647517233, 915952673, 1200247585,
    1486242593, 1770341153, 2024096545, 2305114913, 2560967457, 2828419873, 0, 0, 915952658, 1200247570, 1486242578, 1770341138,
    2024096530, 2305114898, 2560967442, 2828419858, 0, 0, 0, 1200247315, 1486242323, 1770340883, 2024096275, 2305114643,
    2560967187, 2828419603, 0, 0, 0, 0, 1486238228, 1770336788, 2024092180, 2305110548, 2560963092, 2828415508,
    0, 0, 0, 0, 0, 1770471957, 2023109141, 2305045013, 2524197397, 2826187285, 0, 0,
    0, 0, 0, 0, 2018783766, 2320773654, 2555654678, 2824090134, 0, 0, 0, 0,
    0, 0, 0, 2320703815, 2522030407, 2824020295, 0, 0, 0, 0, 0, 0,
    0, 0, 2519864744, 2771523224, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 2772640105, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩

private def seed1_60 : Seed :=
  ⟨⟨[0, 0, 0, 4, 12, 5], 25⟩, [(0,2), (1,2), (2,2), (5,4), (6,1), (8,2), (9,1)], #[
    0, 165232874545, 233952351265, 315269731105, 388818879265, 444702737185, 518171214625, 0, 646269190945, 723540067105, 0, 0,
    233952351250, 315269731090, 388818879250, 444702737170, 518171214610, 0, 646269190930, 723540067090, 0, 0, 0, 315269730835,
    388818878995, 444702736915, 518171214355, 0, 646269190675, 723540066835, 0, 0, 0, 0, 0, 0,
    509367104020, 0, 646269186580, 723543994900, 0, 0, 0, 0, 0, 0, 507646351525, 0,
    636495493285, 723543929365, 0, 0, 0, 0, 0, 0, 518174028310, 0, 636495439990, 709509814390,
    0, 0, 0, 0, 0, 0, 0, 594203058535, 655607669095, 724058710375, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 711155914360, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 723539665225, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 10295481393, 14590448673, 18916922145, 23211885345, 27288748833, 32385876769, 36345299745,
    40926266145, 45221495585, 0, 0, 14590448658, 18916922130, 23211885330, 27288748818, 32385876754, 36345299730, 40926266130, 45221495570,
    0, 0, 0, 18916921875, 23211885075, 27288748563, 32385876499, 36345299475, 40926265875, 45221495315, 0, 0,
    0, 0, 24303251988, 27792847380, 32369881620, 36349227540, 40926261780, 45254783508, 0, 0, 0, 0,
    0, 27792781845, 32369816085, 36349162005, 40926196245, 45254717973, 0, 0, 0, 0, 0, 0,
    32368767510, 37137691158, 40975479318, 45253669398, 0, 0, 0, 0, 0, 0, 0, 36863943015,
    40975409511, 44447244647, 0, 0, 0, 0, 0, 0, 0, 0, 40335709608, 44395795608,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 45221093705, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 631804977, 900240417, 1233802017,
    1518945057, 1737048865, 1985561377, 2321105697, 2560967457, 2775139105, 0, 0, 900240402, 1233802002, 1518945042, 1737048850,
    1985561362, 2321105682, 2560967442, 2775139090, 0, 0, 0, 1233801747, 1518944787, 1737048595, 1985561107, 2321105427,
    2560967187, 2775138835, 0, 0, 0, 0, 1518952980, 1737052692, 1989489172, 2305110548, 2560963092, 2828349972,
    0, 0, 0, 0, 0, 1737048597, 1989423637, 2305045013, 2557882901, 2828284437, 0, 0,
    0, 0, 0, 0, 2022978070, 2303996438, 2560963094, 2777952790, 0, 0, 0, 0,
    0, 0, 0, 2302878055, 2504204647, 2772640103, 0, 0, 0, 0, 0, 0,
    0, 0, 2486310312, 2771522712, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 2774737225, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩

private def seed1_61 : Seed :=
  ⟨⟨[8, 0, 0, 0, 5, 6], 25⟩, [(1,3), (2,3), (3,3), (5,4), (6,1), (8,2), (9,1)], #[
    0, 155534588065, 223985629345, 288410138785, 0, 0, 503637776545, 0, 645371623585, 723527287585, 0, 0,
    225105644050, 289530153490, 0, 452440233010, 503642163730, 0, 645374904850, 723527287570, 0, 0, 0, 285235186195,
    0, 452440232995, 503625386515, 0, 645358127635, 723527287315, 0, 0, 0, 0, 0, 452440232740,
    503356951060, 0, 645089692180, 723527283220, 0, 0, 0, 0, 0, 0, 518101608085, 0,
    645371373685, 692616337525, 0, 0, 0, 0, 0, 0, 505071878950, 0, 641973961510, 692616263830,
    0, 0, 0, 0, 0, 0, 0, 593044334935, 646561673815, 724075487575, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 692616336760, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 692616333145, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 10360411185, 14655378465, 18950345505, 23497949985, 28327625505, 32322700065, 36332520225,
    40407221025, 45207601953, 0, 0, 14655378450, 18950345490, 23497949970, 28327625490, 32322700050, 36332520210, 40407221010, 45207601938,
    0, 0, 0, 18950345235, 23497949715, 28327625235, 32322699795, 36332519955, 40407220755, 45207601683, 0, 0,
    0, 0, 23497945620, 28327621140, 32322695700, 36332515860, 40407216660, 45207597588, 0, 0, 0, 0,
    0, 28330509093, 32369816085, 37065270933, 40410104613, 45254717973, 0, 0, 0, 0, 0, 0,
    32368767510, 37065270678, 40925147670, 45253669398, 0, 0, 0, 0, 0, 0, 0, 36880720215,
    40907252055, 45202219351, 0, 0, 0, 0, 0, 0, 0, 0, 40353604008, 43323172248,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 45202219353, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 646534193, 914969633, 1183404833,
    1501971233, 1754612513, 2023047969, 2257928993, 2556773153, 2828354337, 0, 0, 914969618, 1183404818, 1501971218, 1754612498,
    2023047954, 2257928978, 2556773138, 2828354322, 0, 0, 0, 1183404563, 1501970963, 1754612243, 2023047699, 2257928723,
    2556772883, 2828354067, 0, 0, 0, 0, 1501966868, 1754608148, 2023043604, 2257924628, 2556768788, 2828349972,
    0, 0, 0, 0, 0, 1770656549, 2019832341, 2305045013, 2556703253, 2825138709, 0, 0,
    0, 0, 0, 0, 2023043606, 2303996438, 2557817366, 2828349974, 0, 0, 0, 0,
    0, 0, 0, 2252546391, 2520981847, 2825068887, 0, 0, 0, 0, 0, 0,
    0, 0, 2504204712, 2705532312, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 2825068889, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩

private def seed1_62 : Seed :=
  ⟨⟨[0, 8, 0, 0, 5, 6], 25⟩, [(0,3), (2,3), (3,3), (5,4), (6,1), (8,2), (9,1)], #[
    0, 182659408945, 225105644065, 289530153505, 0, 452440237105, 503642163745, 0, 645374904865, 723527287585, 0, 0,
    223717193890, 288141703330, 0, 0, 503636727970, 0, 645370575010, 723527287570, 0, 0, 0, 303155421715,
    0, 452440237075, 503695581715, 0, 645410628115, 723527287315, 0, 0, 0, 0, 0, 452440236820,
    503427146260, 0, 645142192660, 723527283220, 0, 0, 0, 0, 0, 0, 518118381205, 0,
    645370390645, 696910256245, 0, 0, 0, 0, 0, 0, 505071944470, 0, 641974027030, 696910182550,
    0, 0, 0, 0, 0, 0, 0, 593312704855, 646562722135, 724075487575, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 696910255480, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 696910251865, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 11415409713, 14655378465, 18950345505, 23497949985, 28327625505, 32322700065, 36332520225,
    40407221025, 45207601953, 0, 0, 14655378450, 18950345490, 23497949970, 28327625490, 32322700050, 36332520210, 40407221010, 45207601938,
    0, 0, 0, 18884370963, 22659244563, 26937434643, 31517614611, 36332519955, 40070849043, 45207601683, 0, 0,
    0, 0, 22390809108, 26668999188, 31517614612, 36332515860, 40054071828, 45207597588, 0, 0, 0, 0,
    0, 28330574613, 32369816085, 37082044053, 40410170133, 45254717973, 0, 0, 0, 0, 0, 0,
    32368767510, 37082043798, 40925147670, 45253669398, 0, 0, 0, 0, 0, 0, 0, 36880720215,
    40907252055, 45202219351, 0, 0, 0, 0, 0, 0, 0, 0, 40353600168, 43591603608,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 45202219353, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 713643057, 914969633, 1183404833,
    1501971233, 1754612513, 2023047969, 2257928993, 2556773153, 2828354337, 0, 0, 914969618, 1183404818, 1501971218, 1754612498,
    2023047954, 2257928978, 2556773138, 2828354322, 0, 0, 0, 1167630867, 1452843539, 1704501779, 1972937235, 2257928723,
    2506662419, 2828354067, 0, 0, 0, 0, 1452843540, 1704501780, 1972937236, 2257924628, 2506662420, 2828349972,
    0, 0, 0, 0, 0, 1770660629, 2019832341, 2305045013, 2556703253, 2825138709, 0, 0,
    0, 0, 0, 0, 1972937238, 2303996438, 2507710998, 2828349974, 0, 0, 0, 0,
    0, 0, 0, 2252546391, 2525634903, 2825068887, 0, 0, 0, 0, 0, 0,
    0, 0, 2504200872, 2722305432, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 2825068889, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩

private def seed1_63 : Seed :=
  ⟨⟨[0, 0, 8, 0, 5, 6], 25⟩, [(0,3), (1,3), (3,3), (5,4), (6,1), (8,2), (9,1)], #[
    0, 156386167345, 251378885665, 303155421985, 0, 452440241185, 503695581985, 0, 645410628385, 723527287585, 0, 0,
    251378885650, 303155421970, 0, 452440241170, 503695581970, 0, 645410628370, 723527287570, 0, 0, 0, 283846736035,
    0, 0, 503619950755, 0, 645353797795, 723527287315, 0, 0, 0, 0, 0, 452440240660,
    504281838100, 0, 645713768980, 723527283220, 0, 0, 0, 0, 0, 0, 518135092885, 0,
    645353678965, 701188446325, 0, 0, 0, 0, 0, 0, 505072009750, 0, 641974092310, 701188372630,
    0, 0, 0, 0, 0, 0, 0, 593580091735, 646563766615, 724075487575, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 701188445560, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 701188441945, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 10360411185, 15710376993, 18884371233, 22659244833, 26937434913, 31517614881, 36332520225,
    40070849313, 45207601953, 0, 0, 15710376978, 18884371218, 22659244818, 26937434898, 31517614866, 36332520210, 40070849298, 45207601938,
    0, 0, 0, 18950345235, 23497949715, 28327625235, 32322699795, 36332519955, 40407220755, 45207601683, 0, 0,
    0, 0, 23245500948, 27272032788, 31567000084, 36332515860, 40106603028, 45207597588, 0, 0, 0, 0,
    0, 28330639893, 32369816085, 37098755733, 40410235413, 45254717973, 0, 0, 0, 0, 0, 0,
    31567000086, 37098755478, 40123380246, 45253669398, 0, 0, 0, 0, 0, 0, 0, 36880720215,
    40410227031, 45202219351, 0, 0, 0, 0, 0, 0, 0, 0, 40353534888, 43859973528,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 45202219353, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 646534193, 982078497, 1167631137,
    1452843809, 1704502049, 1972937505, 2257928993, 2506662689, 2828354337, 0, 0, 982078482, 1167631122, 1452843794, 1704502034,
    1972937490, 2257928978, 2506662674, 2828354322, 0, 0, 0, 1183404563, 1501970963, 1754612243, 2023047699, 2257928723,
    2556772883, 2828354067, 0, 0, 0, 0, 1502229012, 1770664468, 2023043604, 2257924628, 2525639188, 2828349972,
    0, 0, 0, 0, 0, 1770664469, 2019832341, 2305045013, 2525639189, 2825138709, 0, 0,
    0, 0, 0, 0, 2023043606, 2303996438, 2557817366, 2828349974, 0, 0, 0, 0,
    0, 0, 0, 2252546391, 2560827735, 2825068887, 0, 0, 0, 0, 0, 0,
    0, 0, 2504135592, 2739017112, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 2825068889, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩

private def seed1_64 : Seed :=
  ⟨⟨[0, 0, 0, 8, 5, 6], 25⟩, [(0,3), (1,3), (2,3), (5,4), (6,1), (8,2), (9,1)], #[
    0, 165716468785, 234435945505, 320098362145, 0, 452440245025, 504281842465, 0, 645713773345, 723527287585, 0, 0,
    234435945490, 320098362130, 0, 452440245010, 504281842450, 0, 645713773330, 723527287570, 0, 0, 0, 320098361875,
    0, 452440244755, 504281842195, 0, 645713773075, 723527287315, 0, 0, 0, 0, 0, 0,
    503351515300, 0, 645085362340, 723527283220, 0, 0, 0, 0, 0, 0, 518150821525, 0,
    645085309045, 705214978165, 0, 0, 0, 0, 0, 0, 505072071190, 0, 641974153750, 705214904470,
    0, 0, 0, 0, 0, 0, 0, 593831749975, 646564749655, 724075487575, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 705214977400, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 705214973785, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 10360411185, 14589404193, 20005344033, 23245505313, 27272037153, 31567004449, 36332520225,
    40106607393, 45207601953, 0, 0, 14589404178, 20005344018, 23245505298, 27272037138, 31567004434, 36332520210, 40106607378, 45207601938,
    0, 0, 0, 20005343763, 23245505043, 27272036883, 31567004179, 36332519955, 40106607123, 45207601683, 0, 0,
    0, 0, 23497945620, 28327621140, 32322695700, 36332515860, 40407216660, 45207597588, 0, 0, 0, 0,
    0, 28330701333, 32369816085, 37114484373, 40410296853, 45254717973, 0, 0, 0, 0, 0, 0,
    32368767510, 37114484118, 40925147670, 45253669398, 0, 0, 0, 0, 0, 0, 0, 36880720215,
    40974360919, 45202219351, 0, 0, 0, 0, 0, 0, 0, 0, 40352486568, 44127360408,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 45202219353, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 646534193, 899195937, 1250513697,
    1502233377, 1770668833, 2023047969, 2257928993, 2525643553, 2828354337, 0, 0, 899195922, 1250513682, 1502233362, 1770668818,
    2023047954, 2257928978, 2525643538, 2828354322, 0, 0, 0, 1250513427, 1502233107, 1770668563, 2023047699, 2257928723,
    2525643283, 2828354067, 0, 0, 0, 0, 1501966868, 1754608148, 2023043604, 2257924628, 2556768788, 2828349972,
    0, 0, 0, 0, 0, 1755591189, 2024026645, 2305045013, 2560897557, 2825138709, 0, 0,
    0, 0, 0, 0, 2024026646, 2303996438, 2560897558, 2828349974, 0, 0, 0, 0,
    0, 0, 0, 2319655255, 2520981847, 2757960023, 0, 0, 0, 0, 0, 0,
    0, 0, 2503087272, 2754745752, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 2757960025, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩

private def seed1_65 : Seed :=
  ⟨⟨[8, 0, 0, 1, 2, 12], 25⟩, [(1,3), (2,3), (3,4), (4,3), (6,1), (8,1), (9,2)], #[
    0, 159794108065, 228245149345, 0, 357094168225, 0, 499060872865, 0, 647071290145, 715522331425, 0, 0,
    228833454610, 307248108850, 357682473490, 0, 499114404370, 0, 647071290130, 715522331410, 0, 0, 0, 307248108835,
    353387506195, 0, 498845968915, 0, 647071289875, 715522331155, 0, 0, 0, 0, 357046851700, 0,
    517923230500, 0, 645639809140, 692884772980, 0, 0, 0, 0, 0, 0, 499061983765, 0,
    647071281685, 715522322965, 0, 0, 0, 0, 0, 0, 499610921110, 0, 654786634150, 692884633750,
    0, 0, 0, 0, 0, 0, 0, 590190293575, 655625494855, 724076536135, 0, 0,
    0, 0, 0, 0, 0, 0, 646951675000, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 723506110825, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 10042766385, 14337733665, 19202986785, 23245308705, 28327564065, 32369885985, 36311344801,
    40976597793, 45254787873, 0, 0, 14337733650, 19202986770, 23245308690, 28327564050, 32369885970, 36311362066, 40976597778, 45254787858,
    0, 0, 0, 19202986515, 23245308435, 28327563795, 32369885715, 36311296531, 40976597523, 45254787603, 0, 0,
    0, 0, 22320613908, 28330513188, 32369881620, 36886893348, 40976593428, 45254783508, 0, 0, 0, 0,
    0, 28327555605, 32369816085, 36309199381, 40976527893, 45254717973, 0, 0, 0, 0, 0, 0,
    31191304726, 36311343526, 40924164630, 45219131926, 0, 0, 0, 0, 0, 0, 0, 36881768775,
    40976458055, 45254648135, 0, 0, 0, 0, 0, 0, 0, 0, 40353604008, 43306395288,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 45185442153, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 647517233, 915952673, 1184387873,
    1486242593, 1770341153, 2023113505, 2305114913, 2561032993, 2828419873, 0, 0, 915952658, 1184387858, 1486242578, 1770341138,
    2023113490, 2305114898, 2561032978, 2828419858, 0, 0, 0, 1184387603, 1486242323, 1770340883, 2023113235, 2305114643,
    2561032723, 2828419603, 0, 0, 0, 0, 1486238228, 1770336788, 2023109140, 2305110548, 2561028628, 2828415508,
    0, 0, 0, 0, 0, 1770471957, 2023109141, 2305045013, 2557751829, 2826187285, 0, 0,
    0, 0, 0, 0, 2018783766, 2269458966, 2555654678, 2824090134, 0, 0, 0, 0,
    0, 0, 0, 2304975175, 2522030407, 2790465863, 0, 0, 0, 0, 0, 0,
    0, 0, 2520981928, 2705532568, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 2824020329, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩

private def seed1_66 : Seed :=
  ⟨⟨[0, 8, 0, 1, 2, 12], 25⟩, [(0,3), (2,3), (3,4), (4,3), (6,1), (8,1), (9,2)], #[
    0, 182159099185, 228833454625, 307248112945, 357682473505, 0, 499114404385, 0, 647071290145, 715522331425, 0, 0,
    227976713890, 0, 356825732770, 0, 499044095650, 0, 647071290130, 715522331410, 0, 0, 0, 307248112915,
    362800390675, 0, 499702473235, 0, 654786863635, 715522331155, 0, 0, 0, 0, 356795193460, 0,
    517923296020, 0, 645638826100, 697178691700, 0, 0, 0, 0, 0, 0, 499132178965, 0,
    654784766485, 715522322965, 0, 0, 0, 0, 0, 0, 499609938070, 0, 654786630310, 697178552470,
    0, 0, 0, 0, 0, 0, 0, 590191341895, 654234493255, 724076536135, 0, 0,
    0, 0, 0, 0, 0, 0, 646968448120, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 723506110825, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 11418358833, 14337733665, 19202986785, 23245308705, 28327564065, 32369885985, 36311362081,
    40976597793, 45254787873, 0, 0, 14337733650, 19202986770, 23245308690, 28327564050, 32369885970, 36311340706, 40976597778, 45254787858,
    0, 0, 0, 18666136083, 23744389651, 27186995731, 32300769811, 36311573011, 40890704403, 45254787603, 0, 0,
    0, 0, 22390809108, 28330578708, 32299721236, 36886958868, 40889655828, 45254783508, 0, 0, 0, 0,
    0, 26650124821, 31249179157, 36309475861, 40924258837, 45254717973, 0, 0, 0, 0, 0, 0,
    31194653206, 36311339686, 40924164630, 45219131926, 0, 0, 0, 0, 0, 0, 0, 35759202631,
    40893030727, 45254648135, 0, 0, 0, 0, 0, 0, 0, 0, 40353600168, 43574826648,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 45185442153, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 647517233, 915952673, 1184387873,
    1486242593, 1770341153, 2023113505, 2305114913, 2561032993, 2828419873, 0, 0, 915952658, 1184387858, 1486242578, 1770341138,
    2023113490, 2305114898, 2561032978, 2828419858, 0, 0, 0, 1184408083, 1486266899, 1683530259, 2023137811, 2235998739,
    2555814419, 2828419603, 0, 0, 0, 0, 1486266900, 1666753044, 2023137812, 2234950164, 2555814420, 2828415508,
    0, 0, 0, 0, 0, 1685627413, 2023137813, 2269553173, 2557751829, 2826187285, 0, 0,
    0, 0, 0, 0, 1951965718, 2269458966, 2555654678, 2824090134, 0, 0, 0, 0,
    0, 0, 0, 2305433927, 2522030407, 2790465863, 0, 0, 0, 0, 0, 0,
    0, 0, 2520978088, 2722305688, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 2824020329, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩

private def seed1_67 : Seed :=
  ⟨⟨[0, 0, 8, 1, 2, 12], 25⟩, [(0,3), (1,3), (3,4), (4,3), (6,1), (8,1), (9,2)], #[
    0, 160113977905, 250878575905, 307248117025, 362800390945, 0, 499702473505, 0, 654786863905, 715522331425, 0, 0,
    250878575890, 307248117010, 362800390930, 0, 499702473490, 0, 654786863890, 715522331410, 0, 0, 0, 0,
    352530765475, 0, 498775660195, 0, 647071289875, 715522331155, 0, 0, 0, 0, 352517003380, 0,
    517923361300, 0, 645622114420, 701456881780, 0, 0, 0, 0, 0, 0, 499986870805, 0,
    654788145685, 715522322965, 0, 0, 0, 0, 0, 0, 499593226390, 0, 654786565030, 701456742550,
    0, 0, 0, 0, 0, 0, 0, 590192386375, 654288560455, 724076536135, 0, 0,
    0, 0, 0, 0, 0, 0, 646985159800, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 723506110825, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 10042766385, 15713326113, 18666136353, 23744389921, 27186996001, 32300770081, 36311573281,
    40890704673, 45254787873, 0, 0, 15713326098, 18666136338, 23744389906, 27186995986, 32300770066, 36311573266, 40890704658, 45254787858,
    0, 0, 0, 19202986515, 23245308435, 28327563795, 32369885715, 36311275171, 40976597523, 45254787603, 0, 0,
    0, 0, 23780274708, 28330643988, 32370209300, 36887024148, 40893035028, 45254783508, 0, 0, 0, 0,
    0, 26970042901, 32370209301, 36312855061, 40976527893, 45254717973, 0, 0, 0, 0, 0, 0,
    31231455766, 36311274406, 40924164630, 45219131926, 0, 0, 0, 0, 0, 0, 0, 36887011655,
    40976458055, 45254648135, 0, 0, 0, 0, 0, 0, 0, 0, 40353534888, 43843196568,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 45185442153, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 647517233, 915952673, 1184408353,
    1486267169, 1683530529, 2023138081, 2235999009, 2555814689, 2828419873, 0, 0, 915952658, 1184408338, 1486267154, 1683530514,
    2023138066, 2235998994, 2555814674, 2828419858, 0, 0, 0, 1184387603, 1486242323, 1770340883, 2023113235, 2305114643,
    2561032723, 2828419603, 0, 0, 0, 0, 1486238228, 1770664468, 2023109140, 2305438228, 2561028628, 2828415508,
    0, 0, 0, 0, 0, 1770664469, 1953116693, 2305438229, 2557751829, 2826187285, 0, 0,
    0, 0, 0, 0, 2018783766, 2269458966, 2555654678, 2824090134, 0, 0, 0, 0,
    0, 0, 0, 2304975175, 2527273287, 2790465863, 0, 0, 0, 0, 0, 0,
    0, 0, 2520912808, 2739017368, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 2824020329, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩

private def seed1_68 : Seed :=
  ⟨⟨[0, 0, 1, 2, 4, 12], 25⟩, [(0,3), (1,3), (3,3), (4,4), (6,1), (8,2), (9,1)], #[
    0, 156118976305, 238545359905, 298880365345, 384039334945, 0, 518190875425, 0, 641135571745, 714132189985, 0, 0,
    238545359890, 298880365330, 384039334930, 0, 518190875410, 0, 641135571730, 714132189970, 0, 0, 0, 283830036595,
    0, 0, 518190875155, 0, 641058908275, 714073282675, 0, 0, 0, 0, 384039334420, 0,
    518190871060, 0, 641737372180, 714466603540, 0, 0, 0, 0, 0, 0, 494479648405, 0,
    647071220245, 715522261525, 0, 0, 0, 0, 0, 0, 495029950630, 0, 641058699430, 723488216470,
    0, 0, 0, 0, 0, 0, 0, 594472608055, 655625560375, 724076601655, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 715468706680, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 714180075865, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 10377319473, 14672286753, 19502027553, 24035869473, 28598158113, 32369885985, 37154538273,
    40976597793, 45254787873, 0, 0, 14672286738, 19502027538, 24035869458, 28598158098, 32369885970, 37154538258, 40976597778, 45254787858,
    0, 0, 0, 19502027283, 24035869203, 28598157843, 32369885715, 37154538003, 40976597523, 45254787603, 0, 0,
    0, 0, 24035865108, 28598153748, 32369881620, 37154533908, 40976593428, 45254783508, 0, 0, 0, 0,
    0, 28327494165, 32369816085, 36293449365, 40976527893, 45254717973, 0, 0, 0, 0, 0, 0,
    32368767510, 36293449110, 40072851990, 45253669398, 0, 0, 0, 0, 0, 0, 0, 36881834295,
    40976523575, 44716794167, 0, 0, 0, 0, 0, 0, 0, 0, 40067274408, 44630676888,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 45170762073, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 643400753, 931746849, 1217811233,
    1452819233, 1704477473, 2023047969, 2305114913, 2561032993, 2794799905, 0, 0, 931746834, 1217811218, 1452819218, 1704477458,
    2023047954, 2305114898, 2561032978, 2794799890, 0, 0, 0, 1217810963, 1452818963, 1704477203, 2023047699, 2305114643,
    2561032723, 2794799635, 0, 0, 0, 0, 1502032404, 1770467860, 2023043604, 2305110548, 2561028628, 2794795540,
    0, 0, 0, 0, 0, 1770271253, 2023109141, 2305045013, 2561028629, 2828415509, 0, 0,
    0, 0, 0, 0, 2023043606, 2303996438, 2554671638, 2828349974, 0, 0, 0, 0,
    0, 0, 0, 2303992119, 2522095927, 2790531383, 0, 0, 0, 0, 0, 0,
    0, 0, 2503087784, 2788300184, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 2789417305, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩

private def seed1_69 : Seed :=
  ⟨⟨[0, 0, 1, 4, 4, 12], 25⟩, [(0,2), (1,2), (3,2), (4,2), (5,3), (6,1), (8,2), (9,1)], #[
    0, 160145508145, 238545114145, 298880365345, 363304874785, 457534968865, 518186943265, 0, 641135571745, 714383848225, 0, 0,
    238545114130, 298880365330, 363304874770, 457534968850, 518186943250, 0, 641135571730, 714383848210, 0, 0, 0, 314909829235,
    383360870515, 0, 518186942995, 0, 641058908275, 714341652595, 0, 0, 0, 0, 384039334420, 457534739860,
    518190871060, 0, 641737372180, 714466603540, 0, 0, 0, 0, 0, 457534739605, 518190805525, 0,
    637442404885, 714198168085, 0, 0, 0, 0, 0, 0, 495298320550, 0, 641058699430, 723489735190,
    0, 0, 0, 0, 0, 0, 0, 594409693495, 655625560375, 724076601655, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 714462073720, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 723490513225, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 10043823153, 14909084705, 18967253793, 23262216993, 28598158113, 32386925345, 37150606113,
    40976597793, 45254787873, 0, 0, 14909084690, 18967253778, 23262216978, 28598158098, 32386925330, 37150606098, 40976597778, 45254787858,
    0, 0, 0, 18967253523, 23262216723, 28598157843, 32386925075, 37150605843, 40976597523, 45254787603, 0, 0,
    0, 0, 24035865108, 28598153748, 32369881620, 37154533908, 40976593428, 45254783508, 0, 0, 0, 0,
    0, 28598088213, 32369816085, 37154468373, 40976527893, 45254717973, 0, 0, 0, 0, 0, 0,
    32368767510, 36294967830, 40923120150, 45253669398, 0, 0, 0, 0, 0, 0, 0, 37154464055,
    40976523575, 44653879607, 0, 0, 0, 0, 0, 0, 0, 0, 40067274408, 44647453848,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 45218079049, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 648582193, 917017633, 1233806113,
    1502241569, 1787380513, 2023047969, 2322154273, 2561032993, 2790867745, 0, 0, 917017618, 1233806098, 1502241554, 1787380498,
    2023047954, 2322154258, 2561032978, 2790867730, 0, 0, 0, 1233805843, 1502241299, 1787380243, 2023047699, 2322154003,
    2561032723, 2790867475, 0, 0, 0, 0, 1502032404, 1770467860, 2023043604, 2305110548, 2561028628, 2794795540,
    0, 0, 0, 0, 0, 1770467861, 2022978069, 2305045013, 2561028629, 2794730005, 0, 0,
    0, 0, 0, 0, 2022978070, 2303996438, 2557690390, 2828284438, 0, 0, 0, 0,
    0, 0, 0, 2303992119, 2522095927, 2794725687, 0, 0, 0, 0, 0, 0,
    0, 0, 2486310568, 2788299928, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 2790465865, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩

private def seed1_70 : Seed :=
  ⟨⟨[0, 0, 0, 1, 10, 12], 25⟩, [(0,3), (1,3), (2,3), (4,4), (6,1), (8,1), (9,2)], #[
    0, 161708799025, 230428275745, 307248124705, 388317528865, 0, 517923488545, 0, 645763908385, 710440076065, 0, 0,
    230428275730, 307248124690, 388317528850, 0, 517923488530, 0, 645763908370, 710440076050, 0, 0, 0, 307248124435,
    388317528595, 0, 517923488275, 0, 645763908115, 710440075795, 0, 0, 0, 0, 0, 0,
    517923484180, 0, 645085374580, 709509945460, 0, 0, 0, 0, 0, 0, 499056548005, 0,
    647071281685, 715522322965, 0, 0, 0, 0, 0, 0, 499056486550, 0, 654784468390, 709509806230,
    0, 0, 0, 0, 0, 0, 0, 590194352455, 655625494855, 724076536135, 0, 0,
    0, 0, 0, 0, 0, 0, 647016617080, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 710938927465, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 10360607793, 14655575073, 18950542113, 24303256353, 28330771233, 32369885985, 36887151393,
    40976597793, 45254787873, 0, 0, 14655575058, 18950542098, 24303256338, 28330771218, 32369885970, 36887151378, 40976597778, 45254787858,
    0, 0, 0, 18950541843, 24303256083, 28330770963, 32369885715, 36887151123, 40976597523, 45254787603, 0, 0,
    0, 0, 24303251988, 28330766868, 32369881620, 36887147028, 40976593428, 45254783508, 0, 0, 0, 0,
    0, 28327555605, 32369816085, 36309178021, 40976527893, 45254717973, 0, 0, 0, 0, 0, 0,
    32385544726, 36309177766, 40975479318, 44433682966, 0, 0, 0, 0, 0, 0, 0, 36881768775,
    40438538567, 45254648135, 0, 0, 0, 0, 0, 0, 0, 0, 40335709608, 44362241688,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 45185442153, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 647517233, 915952673, 1200247585,
    1486242593, 1770341153, 2024096545, 2305114913, 2527413025, 2828419873, 0, 0, 915952658, 1200247570, 1486242578, 1770341138,
    2024096530, 2305114898, 2527413010, 2828419858, 0, 0, 0, 1200247315, 1486242323, 1770340883, 2024096275, 2305114643,
    2527412755, 2828419603, 0, 0, 0, 0, 1486238228, 1770336788, 2024092180, 2305110548, 2527408660, 2828415508,
    0, 0, 0, 0, 0, 1770471957, 2023109141, 2305045013, 2557751829, 2826187285, 0, 0,
    0, 0, 0, 0, 2018783766, 2320773654, 2555654678, 2824090134, 0, 0, 0, 0,
    0, 0, 0, 2320703815, 2522030407, 2790465863, 0, 0, 0, 0, 0, 0,
    0, 0, 2519864744, 2771523224, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 2772640105, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩

private def seed1_71 : Seed :=
  ⟨⟨[8, 1, 1, 2, 2, 4], 25⟩, [(2,3), (3,2), (4,2), (5,3), (6,2), (8,1), (9,1)], #[
    0, 168397543585, 236848584865, 297278019745, 361702529185, 0, 495333054625, 0, 645645093025, 724076607265, 0, 0,
    0, 298123400050, 362547909490, 453288215410, 495337441810, 0, 645658020370, 692905936690, 0, 0, 0, 298123399795,
    362547909235, 453288215155, 491042474515, 0, 645656971795, 692905936675, 0, 0, 0, 0, 358401804820, 453288212260,
    495303887380, 0, 645170301460, 724076556820, 0, 0, 0, 0, 0, 453288146725, 495035451925, 0,
    645170235925, 724075508245, 0, 0, 0, 0, 0, 0, 495332731030, 0, 655541679910, 692889733270,
    0, 0, 0, 0, 0, 0, 0, 0, 645642363175, 724076605735, 0, 0,
    0, 0, 0, 0, 0, 0, 645657993640, 692902635160, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 723489399145, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 10613052465, 14908019745, 18632700705, 22659232545, 28327498785, 32369885985, 36881839905,
    40353952545, 45254787873, 0, 0, 14908019730, 18632700690, 22659232530, 28327498770, 32369885970, 36881830770, 40353952530, 45254787858,
    0, 0, 0, 18632700435, 22659232275, 28327433235, 32369885715, 36881830515, 40353952275, 45254787603, 0, 0,
    0, 0, 23245304340, 28327498260, 32369881620, 36881789460, 40358064660, 45254783508, 0, 0, 0, 0,
    0, 28327494165, 32369816085, 36880740885, 40341287445, 45254717973, 0, 0, 0, 0, 0, 0,
    30956358166, 37066389286, 40923120150, 45218087446, 0, 0, 0, 0, 0, 0, 0, 36881838375,
    40892641575, 45254717735, 0, 0, 0, 0, 0, 0, 0, 0, 40352817480, 43324240456,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 45185442153, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 647517233, 915952673, 1217811233,
    1486242593, 1770341153, 2023113505, 2305114913, 2555790113, 2828419873, 0, 0, 915952658, 1217811218, 1486242578, 1770341138,
    2023113490, 2305114898, 2555790098, 2828419858, 0, 0, 0, 1217810963, 1486242323, 1770340883, 2023113235, 2305114643,
    2555789843, 2828419603, 0, 0, 0, 0, 1486238228, 1770336788, 2023109140, 2305110548, 2555785748, 2828415508,
    0, 0, 0, 0, 0, 1770271253, 2023109141, 2305045013, 2554737173, 2828415509, 0, 0,
    0, 0, 0, 0, 2018783766, 2268414486, 2555654678, 2824090134, 0, 0, 0, 0,
    0, 0, 0, 2305044775, 2522100007, 2824089895, 0, 0, 0, 0, 0, 0,
    0, 0, 2522030408, 2707763784, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 2822971753, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩

private def seed1_72 : Seed :=
  ⟨⟨[8, 8, 1, 2, 2, 4], 25⟩, [(1,3), (3,2), (4,2), (5,3), (6,1), (8,1), (9,2)], #[
    0, 0, 238528316065, 298123211425, 362547720865, 453239980705, 495337441825, 0, 645658020385, 697200903985, 0, 0,
    238528315810, 298123211170, 362547720610, 453239980450, 495337441810, 0, 645658020370, 692905936690, 0, 0, 0, 297058867315,
    361483376755, 0, 517918173715, 0, 645656586355, 697195468915, 0, 0, 0, 0, 371924871700, 453239974420,
    495374082580, 0, 645645509140, 697237533460, 0, 0, 0, 0, 0, 453239908885, 495105647125, 0,
    645377073685, 696969098005, 0, 0, 0, 0, 0, 0, 495332731030, 0, 654769924630, 697195264150,
    0, 0, 0, 0, 0, 0, 0, 590109385015, 645663433015, 724076601655, 0, 0,
    0, 0, 0, 0, 0, 0, 645657138040, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 723489399145, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 11418358833, 14908019745, 18632700705, 22659232545, 28327498785, 32369885985, 36881838753,
    40353952545, 45254787873, 0, 0, 14908019730, 18632700690, 22659232530, 28327498770, 32369885970, 36881838498, 40353952530, 45254787858,
    0, 0, 0, 18632712723, 22659244563, 28330578963, 32369885715, 36881836563, 40353964563, 45254787603, 0, 0,
    0, 0, 22390809108, 27170218516, 30980743700, 36881771028, 40321458708, 45254783508, 0, 0, 0, 0,
    0, 26901783061, 30980743701, 36880722453, 40320410133, 45254717973, 0, 0, 0, 0, 0, 0,
    30958723606, 36294634006, 40923120150, 45218087446, 0, 0, 0, 0, 0, 0, 0, 36881834295,
    40341479735, 45254713655, 0, 0, 0, 0, 0, 0, 0, 0, 40352522568, 43592717176,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 45185442153, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 647517233, 915952673, 1217811233,
    1486242593, 1770341153, 2023113505, 2305114913, 2555790113, 2828419873, 0, 0, 915952658, 1217811218, 1486242578, 1770341138,
    2023113490, 2305114898, 2555790098, 2828419858, 0, 0, 0, 1184408083, 1452843539, 1699258899, 2023113235, 2305114643,
    2521342483, 2828419603, 0, 0, 0, 0, 1452843540, 1666753044, 1935188500, 2305110548, 2522391060, 2828415508,
    0, 0, 0, 0, 0, 1665704469, 1934139925, 2305045013, 2521342485, 2828415509, 0, 0,
    0, 0, 0, 0, 1934139926, 2268414486, 2555654678, 2824090134, 0, 0, 0, 0,
    0, 0, 0, 2305040695, 2522095927, 2824085815, 0, 0, 0, 0, 0, 0,
    0, 0, 2522030408, 2724540744, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 2822971753, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩

private def seed1_73 : Seed :=
  ⟨⟨[0, 9, 1, 2, 2, 4], 25⟩, [(0,3), (3,3), (4,3), (5,4), (6,2), (8,1), (9,1)], #[
    0, 0, 236936848705, 298123405105, 362547914545, 453289391425, 495337441825, 0, 645658020385, 724076607265, 0, 0,
    0, 0, 0, 0, 495332006050, 0, 645655656610, 724076598130, 0, 0, 0, 296731845235,
    361156354675, 0, 492454695955, 0, 645608809075, 697807819795, 0, 0, 0, 0, 371927970580, 453289391380,
    495374082580, 0, 645645509140, 724076556820, 0, 0, 0, 0, 0, 453289391125, 495105647125, 0,
    645377073685, 724075508245, 0, 0, 0, 0, 0, 0, 495331747990, 0, 655560496150, 697719408790,
    0, 0, 0, 0, 0, 0, 0, 0, 645638949415, 724076605735, 0, 0,
    0, 0, 0, 0, 0, 0, 645655655080, 697719592600, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 723489399145, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 11418358833, 14908019745, 18632700705, 22659232545, 28327498785, 32369885985, 36881839905,
    40353952545, 45254787873, 0, 0, 14908019730, 18632700690, 22659232530, 28327498770, 32369885970, 36881830770, 40353952530, 45254787858,
    0, 0, 0, 18632700435, 22659232275, 28330578963, 32369885715, 36881830515, 40353952275, 45254787603, 0, 0,
    0, 0, 23245304340, 28327498260, 32369881620, 36881789460, 40358064660, 45254783508, 0, 0, 0, 0,
    0, 28327494165, 32369816085, 36880740885, 40341287445, 45254717973, 0, 0, 0, 0, 0, 0,
    30958723606, 37085205526, 40923120150, 45218087446, 0, 0, 0, 0, 0, 0, 0, 36881838375,
    40892641575, 45254717735, 0, 0, 0, 0, 0, 0, 0, 0, 40352817480, 43607544136,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 45185442153, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 647517233, 915952673, 1217811233,
    1486242593, 1770341153, 2023113505, 2305114913, 2555790113, 2828419873, 0, 0, 915952658, 1217811218, 1486242578, 1770341138,
    2023113490, 2305114898, 2555790098, 2828419858, 0, 0, 0, 1217810963, 1486242323, 1770340883, 2023113235, 2305114643,
    2555789843, 2828419603, 0, 0, 0, 0, 1486238228, 1770336788, 2023109140, 2305110548, 2555785748, 2828415508,
    0, 0, 0, 0, 0, 1770271253, 2023109141, 2305045013, 2554737173, 2828415509, 0, 0,
    0, 0, 0, 0, 2018783766, 2268414486, 2555654678, 2824090134, 0, 0, 0, 0,
    0, 0, 0, 2305044775, 2522100007, 2824089895, 0, 0, 0, 0, 0, 0,
    0, 0, 2522030408, 2724540744, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 2822971753, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩

private def seed1_74 : Seed :=
  ⟨⟨[8, 0, 9, 2, 2, 4], 25⟩, [(1,3), (3,3), (4,3), (5,4), (6,1), (8,1), (9,2)], #[
    0, 160098186145, 0, 297000268705, 361424778145, 0, 496749663265, 0, 645625574305, 702102787105, 0, 0,
    0, 298123213330, 362547722770, 453240296770, 496749663250, 0, 645663242770, 702102787090, 0, 0, 0, 0,
    0, 0, 517918171555, 0, 645656586355, 692901550195, 0, 0, 0, 0, 353957788180, 453240296740,
    496749662740, 0, 644874713620, 702102786580, 0, 0, 0, 0, 0, 453240296485, 496749658645, 0,
    644857936405, 702102782485, 0, 0, 0, 0, 0, 0, 495332731030, 0, 654774981670, 692901345430,
    0, 0, 0, 0, 0, 0, 0, 590109350455, 645625585975, 724076601655, 0, 0,
    0, 0, 0, 0, 0, 0, 645656585080, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 723489399145, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 10006136625, 15713326113, 18632700705, 22659232545, 28330644513, 32369885985, 36881834913,
    40353952545, 45254787873, 0, 0, 15713326098, 18632700690, 22659232530, 28330644498, 32369885970, 36881840658, 40353952530, 45254787858,
    0, 0, 0, 18562517523, 22589049363, 28330513443, 32369885715, 36881834403, 40351599123, 45254787603, 0, 0,
    0, 0, 23245500948, 28330643988, 32369881620, 36881709588, 40358261268, 45254783508, 0, 0, 0, 0,
    0, 28330639893, 32369816085, 36880661013, 40341484053, 45254717973, 0, 0, 0, 0, 0, 0,
    32383517206, 36299691046, 40973451798, 45218087446, 0, 0, 0, 0, 0, 0, 0, 36881834295,
    40892637495, 45254713655, 0, 0, 0, 0, 0, 0, 0, 0, 40351539528, 43324285816,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 45185442153, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 647517233, 915952673, 1217811233,
    1486242593, 1770341153, 2023113505, 2305114913, 2555790113, 2828419873, 0, 0, 915952658, 1217811218, 1486242578, 1770341138,
    2023113490, 2305114898, 2555790098, 2828419858, 0, 0, 0, 1217810963, 1486242323, 1770340883, 2023113235, 2305114643,
    2555789843, 2828419603, 0, 0, 0, 0, 1486238228, 1770664468, 2023109140, 2305110548, 2555785748, 2828415508,
    0, 0, 0, 0, 0, 1770664469, 2023109141, 2305045013, 2554737173, 2828415509, 0, 0,
    0, 0, 0, 0, 2018783766, 2318746134, 2555654678, 2824090134, 0, 0, 0, 0,
    0, 0, 0, 2305040695, 2522095927, 2824085815, 0, 0, 0, 0, 0, 0,
    0, 0, 2522030408, 2741313864, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 2822971753, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩

private def seed1_75 : Seed :=
  ⟨⟨[0, 1, 9, 2, 2, 4], 25⟩, [(0,3), (3,3), (4,3), (5,4), (6,2), (8,1), (9,1)], #[
    0, 168485807425, 0, 298123409185, 362547918625, 453290435905, 496749663265, 0, 645663438625, 702102787105, 0, 0,
    0, 296731845490, 361156354930, 0, 496749663250, 0, 645608809330, 702102787090, 0, 0, 0, 0,
    0, 0, 491037038755, 0, 645655591075, 724076597875, 0, 0, 0, 0, 371928035860, 453290435860,
    496749662740, 0, 645732200980, 702102786580, 0, 0, 0, 0, 0, 453290435605, 496749658645, 0,
    645463765525, 702102782485, 0, 0, 0, 0, 0, 0, 491036846230, 0, 655577207830, 701997598870,
    0, 0, 0, 0, 0, 0, 0, 0, 645663437095, 724076605735, 0, 0,
    0, 0, 0, 0, 0, 0, 645655589800, 701997782680, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 723489399145, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 10613052465, 15713326113, 18632700705, 22659232545, 28330644513, 32369885985, 36881839905,
    40353952545, 45254787873, 0, 0, 15713326098, 18632700690, 22659232530, 28330644498, 32369885970, 36881830770, 40353952530, 45254787858,
    0, 0, 0, 18632700435, 22659232275, 28327433235, 32369885715, 36881830515, 40353952275, 45254787603, 0, 0,
    0, 0, 23245500948, 28330643988, 32369881620, 36881789460, 40358261268, 45254783508, 0, 0, 0, 0,
    0, 28330639893, 32369816085, 36880740885, 40341484053, 45254717973, 0, 0, 0, 0, 0, 0,
    32383517206, 37101917206, 40973451798, 45218087446, 0, 0, 0, 0, 0, 0, 0, 36881838375,
    40341483815, 45254717735, 0, 0, 0, 0, 0, 0, 0, 0, 40352817480, 43874931016,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 45185442153, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 647517233, 915952673, 1217811233,
    1486242593, 1770341153, 2023113505, 2305114913, 2555790113, 2828419873, 0, 0, 915952658, 1217811218, 1486242578, 1770341138,
    2023113490, 2305114898, 2555790098, 2828419858, 0, 0, 0, 1217810963, 1486242323, 1770340883, 2023113235, 2305114643,
    2555789843, 2828419603, 0, 0, 0, 0, 1486238228, 1770664468, 2023109140, 2305110548, 2555785748, 2828415508,
    0, 0, 0, 0, 0, 1770664469, 2023109141, 2305045013, 2554737173, 2828415509, 0, 0,
    0, 0, 0, 0, 2018783766, 2318746134, 2555654678, 2824090134, 0, 0, 0, 0,
    0, 0, 0, 2305044775, 2522100007, 2824089895, 0, 0, 0, 0, 0, 0,
    0, 0, 2522030408, 2741313864, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 2822971753, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩

private def seed1_76 : Seed :=
  ⟨⟨[0, 8, 9, 2, 2, 4], 25⟩, [(0,3), (3,3), (4,3), (5,4), (6,1), (8,1), (9,2)], #[
    0, 181320377665, 0, 298123213345, 362547722785, 453240300865, 496749663265, 0, 645663242785, 702102787105, 0, 0,
    0, 296731833250, 361156342690, 0, 496749663250, 0, 645608797090, 702102787090, 0, 0, 0, 0,
    0, 0, 517918167715, 0, 645655603315, 697195468915, 0, 0, 0, 0, 371924902420, 453240300820,
    517918138900, 0, 645729067540, 702102786580, 0, 0, 0, 0, 0, 453240300565, 517917090325, 0,
    645460632085, 702102782485, 0, 0, 0, 0, 0, 0, 495331747990, 0, 654775047190, 697195264150,
    0, 0, 0, 0, 0, 0, 0, 590109289015, 645663433015, 724076601655, 0, 0,
    0, 0, 0, 0, 0, 0, 645655602040, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 723489399145, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 11418358833, 15713326113, 18632700705, 22659232545, 28330644513, 32369885985, 36881840673,
    40353952545, 45254787873, 0, 0, 15713326098, 18632700690, 22659232530, 28330644498, 32369885970, 36881830818, 40353952530, 45254787858,
    0, 0, 0, 18632712723, 22659244563, 28330578963, 32369885715, 36881830563, 40353964563, 45254787603, 0, 0,
    0, 0, 23779844628, 28325421588, 32369779220, 36881801748, 40892604948, 45254783508, 0, 0, 0, 0,
    0, 28324373013, 32369779221, 36880753173, 40875827733, 45254717973, 0, 0, 0, 0, 0, 0,
    32300573206, 36299756566, 40890507798, 45218087446, 0, 0, 0, 0, 0, 0, 0, 36881834295,
    40341479735, 45254713655, 0, 0, 0, 0, 0, 0, 0, 0, 40353014088, 43592717176,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 45185442153, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 647517233, 915952673, 1217811233,
    1486242593, 1770341153, 2023113505, 2305114913, 2555790113, 2828419873, 0, 0, 915952658, 1217811218, 1486242578, 1770341138,
    2023113490, 2305114898, 2555790098, 2828419858, 0, 0, 0, 1184408083, 1452843539, 1699258899, 2023113235, 2305114643,
    2521342483, 2828419603, 0, 0, 0, 0, 1483973140, 1666753044, 2018746900, 2305008148, 2522063380, 2828415508,
    0, 0, 0, 0, 0, 1665704469, 2017698325, 2305008149, 2521014805, 2828415509, 0, 0,
    0, 0, 0, 0, 2017698326, 2235802134, 2554569238, 2824090134, 0, 0, 0, 0,
    0, 0, 0, 2305040695, 2522095927, 2824085815, 0, 0, 0, 0, 0, 0,
    0, 0, 2520392008, 2741313864, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 2822971753, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩

private def seed1_77 : Seed :=
  ⟨⟨[8, 0, 1, 10, 2, 4], 25⟩, [(1,2), (3,3), (4,2), (5,3), (6,1), (8,1), (9,2)], #[
    0, 160684258465, 238528308385, 0, 371924870305, 453239973025, 495374083105, 0, 645665420065, 705827468065, 0, 0,
    238528317970, 318186817330, 371924879890, 453239982610, 495374083090, 0, 645665420050, 705827468050, 0, 0, 0, 318182430835,
    353430313075, 0, 517918050835, 0, 645656586355, 705751849075, 0, 0, 0, 0, 371924869540, 453239972260,
    495303887380, 0, 645624465940, 692942566180, 0, 0, 0, 0, 0, 453239786005, 495691907605, 0,
    645495468565, 706145104405, 0, 0, 0, 0, 0, 0, 495332731030, 0, 654769801750, 705751644310,
    0, 0, 0, 0, 0, 0, 0, 590107418935, 645732245815, 724076601655, 0, 0,
    0, 0, 0, 0, 0, 0, 645625680760, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 705858576745, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 10042778673, 14908019745, 20008293153, 23245505313, 28330709793, 32369885985, 36881769633,
    40358265633, 45254787873, 0, 0, 14908019730, 20008293138, 23245505298, 28330709778, 32369885970, 36881779218, 40358265618, 45254787858,
    0, 0, 0, 20008292883, 23245505043, 28330709523, 32369885715, 36881713683, 40358265363, 45254787603, 0, 0,
    0, 0, 23245304340, 28327498260, 32369881620, 36881768868, 40358064660, 45254783508, 0, 0, 0, 0,
    0, 28330701333, 32369816085, 36879616533, 40974561813, 45254717973, 0, 0, 0, 0, 0, 0,
    32384561686, 36294511126, 40974496278, 44116161046, 0, 0, 0, 0, 0, 0, 0, 36881834295,
    40892637495, 45254713655, 0, 0, 0, 0, 0, 0, 0, 0, 40352488008, 44129457016,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 45185442153, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 647517233, 915952673, 1217811233,
    1486242593, 1770668833, 2023113505, 2305114913, 2555790113, 2828419873, 0, 0, 915952658, 1217811218, 1486242578, 1770668818,
    2023113490, 2305114898, 2555790098, 2828419858, 0, 0, 0, 1217810963, 1486242323, 1770668563, 2023113235, 2305114643,
    2555789843, 2828419603, 0, 0, 0, 0, 1486238228, 1770336788, 2023109140, 2305110548, 2555785748, 2828415508,
    0, 0, 0, 0, 0, 1770271253, 2024026645, 2305045013, 2560897557, 2828415509, 0, 0,
    0, 0, 0, 0, 2024026646, 2319790614, 2560897558, 2824090134, 0, 0, 0, 0,
    0, 0, 0, 2305040695, 2560893239, 2824085815, 0, 0, 0, 0, 0, 0,
    0, 0, 2522030408, 2707763784, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 2822971753, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩

private def seed1_78 : Seed :=
  ⟨⟨[0, 1, 1, 10, 2, 4], 25⟩, [(0,2), (2,3), (4,2), (5,3), (6,2), (8,1), (9,1)], #[
    0, 168399833665, 236850874945, 320132691745, 371928086305, 453291357985, 495374083105, 0, 645665420065, 705827468065, 0, 0,
    0, 320132682610, 371928077170, 453291348850, 495374083090, 0, 645665420050, 705827468050, 0, 0, 0, 320132682355,
    371928076915, 453291348595, 491079115795, 0, 645665419795, 705827467795, 0, 0, 0, 0, 358396369060, 0,
    495298451620, 0, 645170026660, 724076556820, 0, 0, 0, 0, 0, 453291242005, 495691907605, 0,
    645495468565, 706145104405, 0, 0, 0, 0, 0, 0, 495298324630, 0, 655591961110, 705299568790,
    0, 0, 0, 0, 0, 0, 0, 0, 645732249895, 724076605735, 0, 0,
    0, 0, 0, 0, 0, 0, 645645079720, 705774622360, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 705858576745, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 10613052465, 14908019745, 20008293153, 23245505313, 28330709793, 32369885985, 36881839905,
    40358265633, 45254787873, 0, 0, 14908019730, 20008293138, 23245505298, 28330709778, 32369885970, 36881830770, 40358265618, 45254787858,
    0, 0, 0, 20008292883, 23245505043, 28330709523, 32369885715, 36881830515, 40358265363, 45254787603, 0, 0,
    0, 0, 23245304340, 28327498260, 32369881620, 36881789460, 40358064660, 45254783508, 0, 0, 0, 0,
    0, 28330701333, 32369816085, 36880740885, 40974561813, 45254717973, 0, 0, 0, 0, 0, 0,
    32384561686, 37116670486, 40974496278, 44116161046, 0, 0, 0, 0, 0, 0, 0, 36881838375,
    40892641575, 45254717735, 0, 0, 0, 0, 0, 0, 0, 0, 40352817480, 44127691096,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 45185442153, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 647517233, 915952673, 1217811233,
    1486242593, 1770668833, 2023113505, 2305114913, 2555790113, 2828419873, 0, 0, 915952658, 1217811218, 1486242578, 1770668818,
    2023113490, 2305114898, 2555790098, 2828419858, 0, 0, 0, 1217810963, 1486242323, 1770668563, 2023113235, 2305114643,
    2555789843, 2828419603, 0, 0, 0, 0, 1486238228, 1770336788, 2023109140, 2305110548, 2555785748, 2828415508,
    0, 0, 0, 0, 0, 1770271253, 2024026645, 2305045013, 2560897557, 2828415509, 0, 0,
    0, 0, 0, 0, 2024026646, 2319790614, 2560897558, 2824090134, 0, 0, 0, 0,
    0, 0, 0, 2305044775, 2560897319, 2824089895, 0, 0, 0, 0, 0, 0,
    0, 0, 2522030408, 2757960024, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 2822971753, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩

private def seed1_79 : Seed :=
  ⟨⟨[0, 8, 1, 10, 2, 4], 25⟩, [(0,2), (3,3), (4,2), (5,3), (6,1), (8,1), (9,2)], #[
    0, 181553170225, 238528317985, 318455252785, 371924879905, 453239982625, 495374083105, 0, 645665420065, 705827468065, 0, 0,
    238528304290, 0, 371924866210, 453239968930, 495374083090, 0, 645665420050, 705827468050, 0, 0, 0, 318449817715,
    363496642675, 0, 517918204435, 0, 645655603315, 705751849075, 0, 0, 0, 0, 371924865700, 453239968420,
    495374082580, 0, 645645509140, 697237533460, 0, 0, 0, 0, 0, 453239939605, 517916107285, 0,
    654771003925, 706145104405, 0, 0, 0, 0, 0, 0, 495331747990, 0, 654769955350, 705751644310,
    0, 0, 0, 0, 0, 0, 0, 590109876535, 654282727735, 724076601655, 0, 0,
    0, 0, 0, 0, 0, 0, 645665002360, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 705858576745, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 11418358833, 14908019745, 20008293153, 23245505313, 28330709793, 32369885985, 36881779233,
    40358265633, 45254787873, 0, 0, 14908019730, 20008293138, 23245505298, 28330709778, 32369885970, 36881765538, 40358265618, 45254787858,
    0, 0, 0, 18632712723, 23779910163, 28325487123, 32369844755, 36881867283, 40892670483, 45254787603, 0, 0,
    0, 0, 22390809108, 27170218516, 30980743700, 36881765028, 40321458708, 45254783508, 0, 0, 0, 0,
    0, 26701242901, 32369844757, 36879770133, 40923079189, 45254717973, 0, 0, 0, 0, 0, 0,
    32299590166, 36294664726, 40889524758, 44116161046, 0, 0, 0, 0, 0, 0, 0, 36881178935,
    40354062647, 45254713655, 0, 0, 0, 0, 0, 0, 0, 0, 40352426568, 44129457016,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 45185442153, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 647517233, 915952673, 1217811233,
    1486242593, 1770668833, 2023113505, 2305114913, 2555790113, 2828419873, 0, 0, 915952658, 1217811218, 1486242578, 1770668818,
    2023113490, 2305114898, 2555790098, 2828419858, 0, 0, 0, 1184408083, 1452843539, 1770299923, 2018812435, 2305073683,
    2522128915, 2828419603, 0, 0, 0, 0, 1452843540, 1666753044, 1935188500, 2305110548, 2522391060, 2828415508,
    0, 0, 0, 0, 0, 1770299925, 1935974933, 2268373525, 2520031765, 2828415509, 0, 0,
    0, 0, 0, 0, 1934926358, 2234819094, 2555683350, 2824090134, 0, 0, 0, 0,
    0, 0, 0, 2236227895, 2521440567, 2824085815, 0, 0, 0, 0, 0, 0,
    0, 0, 2522030408, 2724540744, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 2822971753, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩

private def seed1_80 : Seed :=
  ⟨⟨[0, 0, 9, 10, 2, 4], 25⟩, [(0,3), (1,3), (4,3), (5,4), (6,1), (8,1), (9,2)], #[
    0, 160684259905, 0, 318759331105, 371924902945, 453240309025, 517918204705, 0, 645665420065, 705827468065, 0, 0,
    0, 318759331090, 371924902930, 453240309010, 517918204690, 0, 645665420050, 705827468050, 0, 0, 0, 0,
    0, 0, 517918037155, 0, 645622179955, 705751849075, 0, 0, 0, 0, 352566408100, 0,
    496749662740, 0, 644804539300, 702102786580, 0, 0, 0, 0, 0, 453240308245, 517917520405, 0,
    645495468565, 706145104405, 0, 0, 0, 0, 0, 0, 495298324630, 0, 654775177750, 705751644310,
    0, 0, 0, 0, 0, 0, 0, 590107200055, 645732245815, 724076601655, 0, 0,
    0, 0, 0, 0, 0, 0, 645622178680, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 705858576745, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 10042778673, 15713326113, 20008293153, 23245505313, 28330709793, 32369885985, 36881867553,
    40358265633, 45254787873, 0, 0, 15713326098, 20008293138, 23245505298, 28330709778, 32369885970, 36881867538, 40358265618, 45254787858,
    0, 0, 0, 20008292883, 23245505043, 28330709523, 32369885715, 36881700003, 40358265363, 45254787603, 0, 0,
    0, 0, 23245500948, 28330643988, 32369881620, 36881699748, 40358261268, 45254783508, 0, 0, 0, 0,
    0, 28324803093, 32369816085, 36881183253, 40341484053, 45254717973, 0, 0, 0, 0, 0, 0,
    32301003286, 36299887126, 40890937878, 44116161046, 0, 0, 0, 0, 0, 0, 0, 36881834295,
    40892637495, 45254713655, 0, 0, 0, 0, 0, 0, 0, 0, 40351382088, 44129457016,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 45185442153, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 647517233, 915952673, 1217811233,
    1486242593, 1770668833, 2023113505, 2305114913, 2555790113, 2828419873, 0, 0, 915952658, 1217811218, 1486242578, 1770668818,
    2023113490, 2305114898, 2555790098, 2828419858, 0, 0, 0, 1217810963, 1486242323, 1770668563, 2023113235, 2305114643,
    2555789843, 2828419603, 0, 0, 0, 0, 1486238228, 1770664468, 2023109140, 2305110548, 2555785748, 2828415508,
    0, 0, 0, 0, 0, 1770664469, 2018128405, 2305045013, 2521444885, 2828415509, 0, 0,
    0, 0, 0, 0, 2018128406, 2236232214, 2554999318, 2824090134, 0, 0, 0, 0,
    0, 0, 0, 2305040695, 2560893239, 2824085815, 0, 0, 0, 0, 0, 0,
    0, 0, 2522030408, 2741313864, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 2822971753, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩

private def seed1_81 : Seed :=
  ⟨⟨[8, 0, 1, 2, 3, 4], 25⟩, [(1,2), (3,2), (4,3), (5,3), (6,2), (8,1), (9,1)], #[
    0, 156082018465, 237635016865, 298284652705, 374537099425, 0, 503637776545, 0, 645708007585, 724075639585, 0, 0,
    237639404050, 298289039890, 374541486610, 453288154930, 503642163730, 0, 645708155410, 724075639570, 0, 0, 0, 285238498675,
    0, 453288142195, 503625386515, 0, 645358127635, 693260211235, 0, 0, 0, 0, 374507932180, 453288227620,
    503356951060, 0, 644840000020, 724076802580, 0, 0, 0, 0, 0, 453288141685, 495035451925, 0,
    645356030485, 692674130725, 0, 0, 0, 0, 0, 0, 503637452950, 0, 655540712230, 692952647830,
    0, 0, 0, 0, 0, 0, 0, 0, 645625585975, 724076601655, 0, 0,
    0, 0, 0, 0, 0, 0, 645410267560, 692654909080, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 723521839465, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 10360411185, 14908019745, 18950345505, 23497949985, 28327625505, 32369885985, 36880872225,
    40925283105, 45254787873, 0, 0, 14908019730, 18950345490, 23497949970, 28327625490, 32369885970, 36880872210, 40925283090, 45254787858,
    0, 0, 0, 18950345235, 23497949715, 28327625235, 32369885715, 36880651635, 40925282835, 45254787603, 0, 0,
    0, 0, 23497945620, 28327621140, 32369881620, 36882035220, 40925278740, 45254783508, 0, 0, 0, 0,
    0, 28327494165, 32369816085, 36880651125, 40341287445, 45254717973, 0, 0, 0, 0, 0, 0,
    31459674646, 37065421606, 40925147670, 45220114966, 0, 0, 0, 0, 0, 0, 0, 36881834295,
    40892637495, 45254713655, 0, 0, 0, 0, 0, 0, 0, 0, 40356749640, 43324486216,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 45185442153, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 647517233, 915952673, 1217811233,
    1486242593, 1770341153, 2023113505, 2305114913, 2557821729, 2826257185, 0, 0, 915952658, 1217811218, 1486242578, 1770341138,
    2023113490, 2305114898, 2557821714, 2826257170, 0, 0, 0, 1217810963, 1486242323, 1770340883, 2023113235, 2305114643,
    2557821459, 2826256915, 0, 0, 0, 0, 1486238228, 1770336788, 2023109140, 2305110548, 2557817364, 2826252820,
    0, 0, 0, 0, 0, 1770271253, 2023109141, 2305045013, 2554737173, 2828415509, 0, 0,
    0, 0, 0, 0, 2018783766, 2270442006, 2555654678, 2824090134, 0, 0, 0, 0,
    0, 0, 0, 2305040695, 2522095927, 2824085815, 0, 0, 0, 0, 0, 0,
    0, 0, 2522030408, 2707763784, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 2822971753, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩

private def seed1_82 : Seed :=
  ⟨⟨[0, 8, 1, 2, 3, 4], 25⟩, [(0,2), (3,2), (4,3), (5,3), (6,2), (8,1), (9,1)], #[
    0, 182693680945, 237639404065, 298289039905, 374541486625, 453289203505, 503642163745, 0, 645708155425, 724075639585, 0, 0,
    237633968290, 298283604130, 374536050850, 0, 503636727970, 0, 645707942050, 724075639570, 0, 0, 0, 303208469875,
    0, 453289186675, 503695581715, 0, 645410628115, 697555178515, 0, 0, 0, 0, 374578127380, 453289276180,
    503427146260, 0, 645173649940, 724076802580, 0, 0, 0, 0, 0, 453289186165, 495105647125, 0,
    645377073685, 696969098005, 0, 0, 0, 0, 0, 0, 503636469910, 0, 655557489430, 697247549590,
    0, 0, 0, 0, 0, 0, 0, 0, 645663433015, 724076601655, 0, 0,
    0, 0, 0, 0, 0, 0, 645410263720, 696949872280, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 723521839465, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 11418358833, 14908019745, 18950345505, 23497949985, 28327625505, 32369885985, 36880872225,
    40925283105, 45254787873, 0, 0, 14908019730, 18950345490, 23497949970, 28327625490, 32369885970, 36880872210, 40925283090, 45254787858,
    0, 0, 0, 18632712723, 22659244563, 26935337491, 31517614611, 36880651635, 40353964563, 45254787603, 0, 0,
    0, 0, 22390809108, 26698359316, 30980743700, 36882035220, 40321458708, 45254783508, 0, 0, 0, 0,
    0, 26901783061, 30980743701, 36880651125, 40320410133, 45254717973, 0, 0, 0, 0, 0, 0,
    31462040086, 37082198806, 40925147670, 45220114966, 0, 0, 0, 0, 0, 0, 0, 36881834295,
    40341479735, 45254713655, 0, 0, 0, 0, 0, 0, 0, 0, 40356749640, 43592921416,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 45185442153, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 713511985, 915952673, 1217811233,
    1486242593, 1770341153, 2023113505, 2305114913, 2557821729, 2826257185, 0, 0, 915952658, 1217811218, 1486242578, 1770341138,
    2023113490, 2305114898, 2557821714, 2826257170, 0, 0, 0, 1184408083, 1452843539, 1699258899, 1967694355, 2305114643,
    2521342483, 2826256915, 0, 0, 0, 0, 1452843540, 1666753044, 1935188500, 2305110548, 2522391060, 2826252820,
    0, 0, 0, 0, 0, 1665704469, 1934139925, 2305045013, 2521342485, 2828415509, 0, 0,
    0, 0, 0, 0, 1934139926, 2270442006, 2555654678, 2824090134, 0, 0, 0, 0,
    0, 0, 0, 2305040695, 2522095927, 2824085815, 0, 0, 0, 0, 0, 0,
    0, 0, 2522030408, 2724540744, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 2822971753, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩

private def seed1_83 : Seed :=
  ⟨⟨[0, 0, 9, 2, 3, 4], 25⟩, [(0,3), (1,3), (3,3), (5,4), (6,2), (8,1), (9,1)], #[
    0, 165769606465, 0, 303208559905, 374644237345, 453290447905, 503695581985, 0, 645410628385, 724075639585, 0, 0,
    0, 303208559890, 374644237330, 453290447890, 503695581970, 0, 645410628370, 724075639570, 0, 0, 0, 0,
    0, 0, 503619950755, 0, 645353797795, 724075418995, 0, 0, 0, 0, 374644236820, 453290447380,
    504281838100, 0, 645713768980, 724076802580, 0, 0, 0, 0, 0, 0, 496749658645, 0,
    644803502965, 702102782485, 0, 0, 0, 0, 0, 0, 503619758230, 0, 655577399830, 702044784790,
    0, 0, 0, 0, 0, 0, 0, 0, 645622172215, 724076601655, 0, 0,
    0, 0, 0, 0, 0, 0, 645353796520, 702046934680, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 723521839465, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 10360411185, 15713326113, 18950345505, 23497949985, 28327625505, 32369885985, 36880872225,
    40925283105, 45254787873, 0, 0, 15713326098, 18950345490, 23497949970, 28327625490, 32369885970, 36880872210, 40925283090, 45254787858,
    0, 0, 0, 18950345235, 23497949715, 28327625235, 32369885715, 36880651635, 40925282835, 45254787603, 0, 0,
    0, 0, 23245500948, 27238478356, 32369881620, 36882035220, 40358261268, 45254783508, 0, 0, 0, 0,
    0, 28330639893, 32369816085, 36880651125, 40341484053, 45254717973, 0, 0, 0, 0, 0, 0,
    31483114006, 37102109206, 40925147670, 45220114966, 0, 0, 0, 0, 0, 0, 0, 36881834295,
    40892637495, 45254713655, 0, 0, 0, 0, 0, 0, 0, 0, 40356749640, 43878064456,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 45185442153, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 647517233, 981947425, 1217811233,
    1486242593, 1770341153, 2023113505, 2305114913, 2557821729, 2826257185, 0, 0, 981947410, 1217811218, 1486242578, 1770341138,
    2023113490, 2305114898, 2557821714, 2826257170, 0, 0, 0, 1217810963, 1486242323, 1770340883, 2023113235, 2305114643,
    2557821459, 2826256915, 0, 0, 0, 0, 1468674580, 1770664468, 1971991060, 2305110548, 2557817364, 2826252820,
    0, 0, 0, 0, 0, 1770664469, 2023109141, 2305045013, 2554737173, 2828415509, 0, 0,
    0, 0, 0, 0, 1971991062, 2270442006, 2555654678, 2824090134, 0, 0, 0, 0,
    0, 0, 0, 2305040695, 2522095927, 2824085815, 0, 0, 0, 0, 0, 0,
    0, 0, 2522030408, 2741313864, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 2822971753, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩

private def seed1_84 : Seed :=
  ⟨⟨[0, 0, 1, 10, 3, 4], 25⟩, [(0,2), (1,2), (4,3), (5,3), (6,2), (8,1), (9,1)], #[
    0, 165769664305, 237676045345, 320132707105, 374578127905, 453291373345, 504281842465, 0, 645713773345, 706145112865, 0, 0,
    237676045330, 320132707090, 374578127890, 453291373330, 504281842450, 0, 645713773330, 706145112850, 0, 0, 0, 320132486515,
    0, 453291152755, 504281842195, 0, 645713773075, 706145112595, 0, 0, 0, 0, 374502496420, 0,
    503351515300, 0, 644802369700, 724076802580, 0, 0, 0, 0, 0, 453291152245, 495691907605, 0,
    645495468565, 706145104405, 0, 0, 0, 0, 0, 0, 503351388310, 0, 655592206870, 704931911830,
    0, 0, 0, 0, 0, 0, 0, 0, 645732245815, 724076601655, 0, 0,
    0, 0, 0, 0, 0, 0, 645707994280, 705837536920, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 723521839465, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 10360411185, 14908019745, 20008293153, 23245505313, 27238482721, 32369885985, 36880872225,
    40358265633, 45254787873, 0, 0, 14908019730, 20008293138, 23245505298, 27238482706, 32369885970, 36880872210, 40358265618, 45254787858,
    0, 0, 0, 20008292883, 23245505043, 27238482451, 32369885715, 36880651635, 40358265363, 45254787603, 0, 0,
    0, 0, 23497945620, 28327621140, 32369881620, 36882035220, 40925278740, 45254783508, 0, 0, 0, 0,
    0, 28330701333, 32369816085, 36880651125, 40974561813, 45254717973, 0, 0, 0, 0, 0, 0,
    31551926806, 37116916246, 40925147670, 45220114966, 0, 0, 0, 0, 0, 0, 0, 36881834295,
    40892637495, 45254713655, 0, 0, 0, 0, 0, 0, 0, 0, 40356749640, 44126254936,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 45185442153, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 647517233, 915952673, 1217811233,
    1468678945, 1770668833, 1971995425, 2305114913, 2557821729, 2826257185, 0, 0, 915952658, 1217811218, 1468678930, 1770668818,
    1971995410, 2305114898, 2557821714, 2826257170, 0, 0, 0, 1217810963, 1468678675, 1770668563, 1971995155, 2305114643,
    2557821459, 2826256915, 0, 0, 0, 0, 1486238228, 1770336788, 2023109140, 2305110548, 2557817364, 2826252820,
    0, 0, 0, 0, 0, 1770271253, 2024026645, 2305045013, 2560897557, 2828415509, 0, 0,
    0, 0, 0, 0, 2024026646, 2270442006, 2560897558, 2824090134, 0, 0, 0, 0,
    0, 0, 0, 2305040695, 2560893239, 2824085815, 0, 0, 0, 0, 0, 0,
    0, 0, 2522030408, 2757960024, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 2822971753, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩

private def seed1_85 : Seed :=
  ⟨⟨[8, 1, 2, 2, 4, 4], 25⟩, [(1,3), (2,2), (3,2), (5,3), (6,1), (8,2), (9,1)], #[
    0, 0, 234432395425, 303150823585, 383933118625, 452384159905, 491307505825, 0, 645657688225, 723474011185, 0, 0,
    234432342130, 303150770290, 383933065330, 452384106610, 518104110130, 0, 645657634930, 693170968690, 0, 0, 0, 303150107155,
    383932402195, 452383443475, 491309861395, 0, 645656971795, 723474011155, 0, 0, 0, 0, 383915624980, 452366666260,
    491293084180, 0, 645640194580, 723474010900, 0, 0, 0, 0, 0, 0, 490757261845, 0,
    645371759125, 692620724005, 0, 0, 0, 0, 0, 0, 490756213270, 0, 641076791830, 692619675430,
    0, 0, 0, 0, 0, 0, 0, 593084367655, 645658091815, 724076605735, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 693256860280, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 723473674585, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 10613052465, 14568490785, 18846680865, 22605825825, 26899744545, 32369885985, 36279243825,
    40353629985, 45254787873, 0, 0, 14568491538, 18846681618, 22605826578, 26899745298, 32369885970, 37067772978, 40353630738, 45254787858,
    0, 0, 0, 18884358675, 22659232275, 26937422355, 32369885715, 36279243795, 40353952275, 45254787603, 0, 0,
    0, 0, 22390796820, 26668986900, 32369881620, 36279243540, 40352903700, 45254783508, 0, 0, 0, 0,
    0, 28327428885, 32369816085, 36276737685, 40336126485, 45254717973, 0, 0, 0, 0, 0, 0,
    32368767510, 36276737430, 40067691030, 45253669398, 0, 0, 0, 0, 0, 0, 0, 36881838375,
    40875929895, 45253669159, 0, 0, 0, 0, 0, 0, 0, 0, 40353600120, 43328553528,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 45170762073, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 663311409, 949376033, 1217811233,
    1452819233, 1704477473, 2023047969, 2305114913, 2554745633, 2828354337, 0, 0, 949376018, 1217811218, 1452819218, 1704477458,
    2023047954, 2305114898, 2554745618, 2828354322, 0, 0, 0, 1217810963, 1452818963, 1704477203, 2023047699, 2305114643,
    2554745363, 2828354067, 0, 0, 0, 0, 1452814868, 1704473108, 2023043604, 2305110548, 2553696788, 2828349972,
    0, 0, 0, 0, 0, 1770271253, 2023109141, 2305045013, 2554737173, 2828415509, 0, 0,
    0, 0, 0, 0, 2023043606, 2303996438, 2554671638, 2828349974, 0, 0, 0, 0,
    0, 0, 0, 2303996199, 2522100007, 2828349735, 0, 0, 0, 0, 0, 0,
    0, 0, 2522095928, 2707767864, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 2822971737, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩

private def seed1_86 : Seed :=
  ⟨⟨[0, 1, 9, 2, 4, 4], 25⟩, [(0,1), (3,1), (4,1), (5,1), (6,1), (7,3), (8,1), (9,1)], #[
    0, 169822557505, 251375555905, 302149941025, 362547918625, 430998959905, 518137664545, 593630762305, 645663438625, 723490788385, 0, 0,
    0, 301010035570, 361156354930, 429859054450, 518137664530, 0, 645608809330, 723490788370, 0, 0, 0, 303148726435,
    383931021475, 452382062755, 491305408675, 0, 645655591075, 723474011155, 0, 0, 0, 0, 371928035860, 436352545300,
    518137664020, 593630762260, 645648642580, 723490787860, 0, 0, 0, 0, 0, 453290435605, 496749658645, 593630598805,
    645463765525, 702102782485, 0, 0, 0, 0, 0, 0, 496749593110, 593630598550, 641168798230, 702102716950,
    0, 0, 0, 0, 0, 0, 0, 593621238055, 645663437095, 724076605735, 0, 0,
    0, 0, 0, 0, 0, 0, 645655589800, 701998831000, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 723490447705, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 10613052465, 15713326113, 18884358945, 22659232545, 26937422625, 32369885985, 37101327393,
    40353952545, 45254787873, 0, 0, 15713326098, 18884358930, 22659232530, 26937422610, 32369885970, 37101327378, 40353952530, 45254787858,
    0, 0, 0, 18884358675, 22659232275, 26937422355, 32369885715, 36279243795, 40353952275, 45254787603, 0, 0,
    0, 0, 23245500948, 27272032788, 32369881620, 37101326868, 40973521428, 45254783508, 0, 0, 0, 0,
    0, 28330639893, 32369816085, 36880740885, 40341484053, 45254717973, 0, 0, 0, 0, 0, 0,
    32368767510, 36863963670, 40073048598, 45253669398, 0, 0, 0, 0, 0, 0, 0, 36881838375,
    40073048359, 45253669159, 0, 0, 0, 0, 0, 0, 0, 0, 40353534888, 43859973528,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 45170762073, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 663311409, 982078497, 1217811233,
    1452819233, 1704477473, 2023047969, 2305114913, 2554745633, 2828354337, 0, 0, 982078482, 1217811218, 1452819218, 1704477458,
    2023047954, 2305114898, 2554745618, 2828354322, 0, 0, 0, 1217810963, 1452818963, 1704477203, 2023047699, 2305114643,
    2554745363, 2828354067, 0, 0, 0, 0, 1502229012, 1770664468, 2023043604, 2305110548, 2560840212, 2828349972,
    0, 0, 0, 0, 0, 1770664469, 2023109141, 2305045013, 2554737173, 2828415509, 0, 0,
    0, 0, 0, 0, 2023043606, 2303996438, 2554671638, 2828349974, 0, 0, 0, 0,
    0, 0, 0, 2303996199, 2522100007, 2828349735, 0, 0, 0, 0, 0, 0,
    0, 0, 2504135592, 2739017112, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 2822971737, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩

private def seed1_87 : Seed :=
  ⟨⟨[0, 1, 10, 2, 4, 4], 25⟩, [(0,2), (2,3), (3,2), (5,3), (6,1), (8,2), (9,1)], #[
    0, 169822557505, 251375555905, 303151351585, 383933646625, 452384687905, 518137664545, 0, 645658216225, 701763258145, 0, 0,
    0, 303148804210, 383931099250, 452382140530, 518137664530, 0, 645655668850, 701758806130, 0, 0, 0, 303148726435,
    383931021475, 452382062755, 491305408675, 0, 645655591075, 723474011155, 0, 0, 0, 0, 383924072980, 452375114260,
    518137664020, 0, 645648642580, 701784158740, 0, 0, 0, 0, 0, 0, 490810680085, 0,
    645380207125, 701264065045, 0, 0, 0, 0, 0, 0, 490793902870, 0, 641085239830, 701247287830,
    0, 0, 0, 0, 0, 0, 0, 593621238055, 645663437095, 724076605735, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 701846786680, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 701766246745, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 10613052465, 15713326113, 18884371233, 22659244833, 26937434913, 32369885985, 37101327393,
    40353964833, 45254787873, 0, 0, 15713326098, 18884371218, 22659244818, 26937434898, 32369885970, 37101327378, 40353964818, 45254787858,
    0, 0, 0, 18884358675, 22659232275, 26937422355, 32369885715, 36279243795, 40353952275, 45254787603, 0, 0,
    0, 0, 23245500948, 27272032788, 32369881620, 37101326868, 40973521428, 45254783508, 0, 0, 0, 0,
    0, 28330639893, 32369816085, 37098755733, 40341484053, 45254717973, 0, 0, 0, 0, 0, 0,
    32368767510, 37098755478, 40073048598, 45253669398, 0, 0, 0, 0, 0, 0, 0, 36881838375,
    40875929895, 45253669159, 0, 0, 0, 0, 0, 0, 0, 0, 40353600120, 43865416008,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 45170762073, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 663311409, 982078497, 1217811233,
    1452819233, 1704477473, 2023047969, 2305114913, 2554745633, 2828354337, 0, 0, 982078482, 1217811218, 1452819218, 1704477458,
    2023047954, 2305114898, 2554745618, 2828354322, 0, 0, 0, 1217810963, 1452818963, 1704477203, 2023047699, 2305114643,
    2554745363, 2828354067, 0, 0, 0, 0, 1502229012, 1770664468, 2023043604, 2305110548, 2560840212, 2828349972,
    0, 0, 0, 0, 0, 1770664469, 2023109141, 2305045013, 2554737173, 2828415509, 0, 0,
    0, 0, 0, 0, 2023043606, 2303996438, 2554671638, 2828349974, 0, 0, 0, 0,
    0, 0, 0, 2303996199, 2522100007, 2828349735, 0, 0, 0, 0, 0, 0,
    0, 0, 2522095928, 2741313864, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 2822971737, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩

private def seed1_88 : Seed :=
  ⟨⟨[8, 1, 2, 4, 4, 4], 25⟩, [(1,3), (2,2), (3,2), (4,2), (5,2), (6,1), (8,2), (9,1)], #[
    0, 0, 233425762465, 303150823585, 371853523105, 436278032545, 491324217505, 0, 645657688225, 723473765425, 0, 0,
    233425709170, 303150770290, 371853469810, 436277979250, 518103864370, 0, 645657634930, 693187680370, 0, 0, 0, 303150107155,
    371852806675, 436277316115, 491325590035, 0, 645656971795, 723473765395, 0, 0, 0, 0, 383915624980, 452366666260,
    491293084180, 0, 645640194580, 723474010900, 0, 0, 0, 0, 0, 452098230805, 491292035605, 0,
    645371759125, 723474006805, 0, 0, 0, 0, 0, 0, 491023600150, 0, 641076791830, 723472958230,
    0, 0, 0, 0, 0, 0, 0, 593080435495, 645658091815, 724076605735, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 693193945720, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 723473740105, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 10613052465, 14584219425, 18846680865, 23140599585, 27167131425, 32369885985, 36278998065,
    40353629985, 45254787873, 0, 0, 14584220178, 18846681618, 23140600338, 27167132178, 32369885970, 37067527218, 40353630738, 45254787858,
    0, 0, 0, 18884358675, 23162548755, 27189080595, 32369885715, 36278998035, 40922141715, 45254787603, 0, 0,
    0, 0, 22390796820, 26668986900, 32369881620, 36279243540, 40352903700, 45254783508, 0, 0, 0, 0,
    0, 26652209685, 32369816085, 36279239445, 40336126485, 45254717973, 0, 0, 0, 0, 0, 0,
    32368767510, 36278190870, 40067691030, 45253669398, 0, 0, 0, 0, 0, 0, 0, 36881838375,
    40859156775, 45253669159, 0, 0, 0, 0, 0, 0, 0, 0, 40353604008, 43324220568,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 45154115913, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 663311409, 949376033, 1180271393,
    1447658273, 1699316513, 2023047969, 2305114913, 2553697313, 2828354337, 0, 0, 949376018, 1180271378, 1447658258, 1699316498,
    2023047954, 2305114898, 2553697298, 2828354322, 0, 0, 0, 1167618579, 1419276819, 1687712275, 2023047699, 2305114643,
    2557629459, 2828354067, 0, 0, 0, 0, 1452814868, 1704473108, 2023043604, 2305110548, 2553696788, 2828349972,
    0, 0, 0, 0, 0, 1687695893, 2022978069, 2305045013, 2553692693, 2828284437, 0, 0,
    0, 0, 0, 0, 2022978070, 2303996438, 2553627158, 2828284438, 0, 0, 0, 0,
    0, 0, 0, 2303996199, 2522100007, 2828284199, 0, 0, 0, 0, 0, 0,
    0, 0, 2504204712, 2706580632, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 2822054217, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩

private def seed1_89 : Seed :=
  ⟨⟨[8, 1, 4, 4, 4, 4], 25⟩, [(1,3), (2,2), (3,2), (4,2), (5,2), (6,1), (8,2), (9,1)], #[
    0, 0, 233425762465, 302144190625, 370595231905, 435019741345, 491325200545, 0, 645657688225, 723473765425, 0, 0,
    233425709170, 302144137330, 370595178610, 435019688050, 518103864370, 0, 645657634930, 693188663410, 0, 0, 0, 303150107155,
    371852806675, 436277316115, 491325590035, 0, 645656971795, 723473765395, 0, 0, 0, 0, 371836029460, 436260538900,
    491324541460, 0, 645640194580, 723473765140, 0, 0, 0, 0, 0, 431965571605, 491307764245, 0,
    645371759125, 723473699605, 0, 0, 0, 0, 0, 0, 491039328790, 0, 641076791830, 723472651030,
    0, 0, 0, 0, 0, 0, 0, 593080435495, 655542797095, 724076605735, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 693193945720, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 723473744185, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 10613052465, 14584219425, 18878138145, 23156328225, 27182860065, 32369885985, 36278998065,
    40922141745, 45254787873, 0, 0, 14584220178, 18878138898, 23156328978, 27182860818, 32369885970, 37067527218, 40971424818, 45254787858,
    0, 0, 0, 18884358675, 23162548755, 27189080595, 32369885715, 36278998035, 40922141715, 45254787603, 0, 0,
    0, 0, 23145771540, 27172303380, 32369881620, 36278997780, 40922141460, 45254783508, 0, 0, 0, 0,
    0, 26903867925, 32369816085, 36278932245, 40922137365, 45254717973, 0, 0, 0, 0, 0, 0,
    32368767510, 36277883670, 40922071830, 45253669398, 0, 0, 0, 0, 0, 0, 0, 36881838375,
    40971354919, 45253669159, 0, 0, 0, 0, 0, 0, 0, 0, 40353604008, 43324285848,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 45217038649, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 663311409, 894011169, 1161398049,
    1413056289, 1681491745, 2023047969, 2305114913, 2557629489, 2828354337, 0, 0, 894011922, 1161398802, 1413057042, 1681492498,
    2023047954, 2305114898, 2560709682, 2828354322, 0, 0, 0, 1167618579, 1419276819, 1687712275, 2023047699, 2305114643,
    2557629459, 2828354067, 0, 0, 0, 0, 1402499604, 1670935060, 2023043604, 2305110548, 2557629204, 2828349972,
    0, 0, 0, 0, 0, 1670935061, 2022978069, 2305045013, 2557625109, 2828284437, 0, 0,
    0, 0, 0, 0, 2022978070, 2303996438, 2557625110, 2828284438, 0, 0, 0, 0,
    0, 0, 0, 2303996199, 2522100007, 2828284199, 0, 0, 0, 0, 0, 0,
    0, 0, 2504204712, 2706645912, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 2826060089, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩

private def seed1_90 : Seed :=
  ⟨⟨[0, 1, 9, 4, 4, 4], 25⟩, [(0,1), (3,1), (4,1), (5,1), (6,1), (7,3), (8,1), (9,1)], #[
    0, 169822557505, 251375555905, 302149941025, 370600982305, 435025491745, 518137418785, 593630762305, 645658216225, 723490542625, 0, 0,
    0, 301010035570, 369712735090, 434137244530, 518137418770, 0, 645655668850, 723490542610, 0, 0, 0, 303148726435,
    371851425955, 436275935395, 491322120355, 0, 645655591075, 723473765395, 0, 0, 0, 0, 371928035860, 436352545300,
    518137664020, 593630762260, 645648642580, 723490787860, 0, 0, 0, 0, 0, 432057578005, 518137659925, 593630762005,
    645380207125, 723490783765, 0, 0, 0, 0, 0, 0, 518136611350, 593630696470, 641085239830, 723489735190,
    0, 0, 0, 0, 0, 0, 0, 593617305895, 655576351015, 724076605735, 0, 0,
    0, 0, 0, 0, 0, 0, 645655589800, 701998896280, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 723490513225, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 10613052465, 15713326113, 18884358945, 23162549025, 27189080865, 32369885985, 37101081633,
    40973521953, 45254787873, 0, 0, 15713326098, 18884358930, 23162549010, 27189080850, 32369885970, 37101081618, 40973521938, 45254787858,
    0, 0, 0, 18884358675, 23162548755, 27189080595, 32369885715, 36278998035, 40922141715, 45254787603, 0, 0,
    0, 0, 23245500948, 27272032788, 32369881620, 37101326868, 40973521428, 45254783508, 0, 0, 0, 0,
    0, 27003597333, 32369816085, 37101322773, 40973517333, 45254717973, 0, 0, 0, 0, 0, 0,
    32368767510, 37100274198, 40973451798, 45253669398, 0, 0, 0, 0, 0, 0, 0, 36881838375,
    40973451559, 45253669159, 0, 0, 0, 0, 0, 0, 0, 0, 40353534888, 43861021848,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 45218079049, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 663311409, 982078497, 1167618849,
    1419277089, 1687712545, 2023047969, 2305114913, 2560840737, 2828354337, 0, 0, 982078482, 1167618834, 1419277074, 1687712530,
    2023047954, 2305114898, 2560840722, 2828354322, 0, 0, 0, 1167618579, 1419276819, 1687712275, 2023047699, 2305114643,
    2557629459, 2828354067, 0, 0, 0, 0, 1502229012, 1770664468, 2023043604, 2305110548, 2560840212, 2828349972,
    0, 0, 0, 0, 0, 1770664469, 2022978069, 2305045013, 2560836117, 2828284437, 0, 0,
    0, 0, 0, 0, 2022978070, 2303996438, 2560836118, 2828284438, 0, 0, 0, 0,
    0, 0, 0, 2303996199, 2522100007, 2828284199, 0, 0, 0, 0, 0, 0,
    0, 0, 2504135592, 2740065432, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 2826117449, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩

private def seed1_91 : Seed :=
  ⟨⟨[0, 1, 10, 4, 4, 4], 25⟩, [(0,2), (2,3), (3,2), (4,2), (5,2), (6,1), (8,2), (9,1)], #[
    0, 169822557505, 251375555905, 303151351585, 371854051105, 436278560545, 518137418785, 0, 645658216225, 701778986785, 0, 0,
    0, 303148804210, 371851503730, 436276013170, 518137418770, 0, 645655668850, 701775517810, 0, 0, 0, 303148726435,
    371851425955, 436275935395, 491322120355, 0, 645655591075, 723473765395, 0, 0, 0, 0, 383924072980, 452375114260,
    518137664020, 0, 645648642580, 701784158740, 0, 0, 0, 0, 0, 452106678805, 518137659925, 0,
    645380207125, 701767381525, 0, 0, 0, 0, 0, 0, 518136611350, 0, 641085239830, 701498946070,
    0, 0, 0, 0, 0, 0, 0, 593617305895, 655576351015, 724076605735, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 701783872120, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 723473740105, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 10613052465, 15713326113, 18884371233, 23162561313, 27189093153, 32369885985, 37101081633,
    40973521953, 45254787873, 0, 0, 15713326098, 18884371218, 23162561298, 27189093138, 32369885970, 37101081618, 40973521938, 45254787858,
    0, 0, 0, 18884358675, 23162548755, 27189080595, 32369885715, 36278998035, 40922141715, 45254787603, 0, 0,
    0, 0, 23245500948, 27272032788, 32369881620, 37101326868, 40973521428, 45254783508, 0, 0, 0, 0,
    0, 27003597333, 32369816085, 37101322773, 40973517333, 45254717973, 0, 0, 0, 0, 0, 0,
    32368767510, 37100274198, 40973451798, 45253669398, 0, 0, 0, 0, 0, 0, 0, 36881838375,
    40973451559, 45253669159, 0, 0, 0, 0, 0, 0, 0, 0, 40353534888, 43861021848,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 45154115913, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 663311409, 982078497, 1180271393,
    1447658273, 1699316513, 2023047969, 2305114913, 2560840737, 2828354337, 0, 0, 982078482, 1180271378, 1447658258, 1699316498,
    2023047954, 2305114898, 2560840722, 2828354322, 0, 0, 0, 1167618579, 1419276819, 1687712275, 2023047699, 2305114643,
    2557629459, 2828354067, 0, 0, 0, 0, 1502229012, 1770664468, 2023043604, 2305110548, 2560840212, 2828349972,
    0, 0, 0, 0, 0, 1770664469, 2022978069, 2305045013, 2560836117, 2828284437, 0, 0,
    0, 0, 0, 0, 2022978070, 2303996438, 2560836118, 2828284438, 0, 0, 0, 0,
    0, 0, 0, 2303996199, 2522100007, 2828284199, 0, 0, 0, 0, 0, 0,
    0, 0, 2504135592, 2740065432, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 2822054217, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩

private def seed1_92 : Seed :=
  ⟨⟨[0, 1, 12, 4, 4, 4], 25⟩, [(0,2), (2,3), (3,2), (4,2), (5,2), (6,1), (8,2), (9,1)], #[
    0, 169822557505, 251375555905, 302144718625, 370595759905, 435020269345, 518137418785, 0, 645658216225, 701778986785, 0, 0,
    0, 303148804210, 371851503730, 436276013170, 518137418770, 0, 645655668850, 701775517810, 0, 0, 0, 303148726435,
    371851425955, 436275935395, 491322120355, 0, 645655591075, 723473765395, 0, 0, 0, 0, 371844477460, 436268986900,
    518137664020, 0, 645648642580, 701784158740, 0, 0, 0, 0, 0, 431974019605, 518137659925, 0,
    645380207125, 701767381525, 0, 0, 0, 0, 0, 0, 518136611350, 0, 641085239830, 701498946070,
    0, 0, 0, 0, 0, 0, 0, 593617305895, 655576351015, 724076605735, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 701783872120, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 723473744185, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 10613052465, 15713326113, 18884371233, 23162561313, 27189093153, 32369885985, 37101081633,
    40973521953, 45254787873, 0, 0, 15713326098, 18884371218, 23162561298, 27189093138, 32369885970, 37101081618, 40973521938, 45254787858,
    0, 0, 0, 18884358675, 23162548755, 27189080595, 32369885715, 36278998035, 40922141715, 45254787603, 0, 0,
    0, 0, 23245500948, 27272032788, 32369881620, 37101326868, 40973521428, 45254783508, 0, 0, 0, 0,
    0, 27003597333, 32369816085, 37101322773, 40973517333, 45254717973, 0, 0, 0, 0, 0, 0,
    32368767510, 37100274198, 40973451798, 45253669398, 0, 0, 0, 0, 0, 0, 0, 36881838375,
    40973451559, 45253669159, 0, 0, 0, 0, 0, 0, 0, 0, 40353534888, 43861021848,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 45217038649, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 663311409, 982078497, 1167631137,
    1419289377, 1687724833, 2023047969, 2305114913, 2560840737, 2828354337, 0, 0, 982078482, 1167631122, 1419289362, 1687724818,
    2023047954, 2305114898, 2560840722, 2828354322, 0, 0, 0, 1167618579, 1419276819, 1687712275, 2023047699, 2305114643,
    2557629459, 2828354067, 0, 0, 0, 0, 1502229012, 1770664468, 2023043604, 2305110548, 2560840212, 2828349972,
    0, 0, 0, 0, 0, 1770664469, 2022978069, 2305045013, 2560836117, 2828284437, 0, 0,
    0, 0, 0, 0, 2022978070, 2303996438, 2560836118, 2828284438, 0, 0, 0, 0,
    0, 0, 0, 2303996199, 2522100007, 2828284199, 0, 0, 0, 0, 0, 0,
    0, 0, 2504135592, 2740065432, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 2826060089, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩

private def seed1_93 : Seed :=
  ⟨⟨[0, 1, 2, 10, 4, 4], 25⟩, [(0,2), (2,2), (3,3), (5,3), (6,1), (8,2), (9,1)], #[
    0, 169823606065, 234432923425, 320095032625, 383917917985, 452368959265, 518154441505, 0, 645642487585, 706041448225, 0, 0,
    234429393010, 0, 383914387570, 452365428850, 518154441490, 0, 645638957170, 706036996210, 0, 0, 0, 320095032595,
    383940850195, 452391891475, 518154441235, 0, 645665419795, 706079126035, 0, 0, 0, 0, 383914244260, 452365285540,
    491288631460, 0, 645638813860, 723474010900, 0, 0, 0, 0, 0, 0, 491396940565, 0,
    645128548885, 705290596885, 0, 0, 0, 0, 0, 0, 491128505110, 0, 640833581590, 705273819670,
    0, 0, 0, 0, 0, 0, 0, 593889669415, 655593124135, 724076605735, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 706141688440, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 706044436825, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 10613052465, 14589404193, 20008293153, 23245505313, 27272037153, 32369885985, 37118104353,
    40974570273, 45254787873, 0, 0, 14589404178, 20008293138, 23245505298, 27272037138, 32369885970, 37118104338, 40974570258, 45254787858,
    0, 0, 0, 20008292883, 23245505043, 27272036883, 32369885715, 37118104083, 40974570003, 45254787603, 0, 0,
    0, 0, 22390796820, 26668986900, 32369881620, 36279243540, 40352903700, 45254783508, 0, 0, 0, 0,
    0, 28330701333, 32369816085, 37114484373, 40974561813, 45254717973, 0, 0, 0, 0, 0, 0,
    32368767510, 37114484118, 40974496278, 45253669398, 0, 0, 0, 0, 0, 0, 0, 36881838375,
    40974496039, 45253669159, 0, 0, 0, 0, 0, 0, 0, 0, 40353600120, 44133851448,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 45170762073, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 663311409, 949376033, 1250513697,
    1502233377, 1770668833, 2023047969, 2305114913, 2560906017, 2828354337, 0, 0, 949376018, 1250513682, 1502233362, 1770668818,
    2023047954, 2305114898, 2560906002, 2828354322, 0, 0, 0, 1250513427, 1502233107, 1770668563, 2023047699, 2305114643,
    2560905747, 2828354067, 0, 0, 0, 0, 1452814868, 1704473108, 2023043604, 2305110548, 2553696788, 2828349972,
    0, 0, 0, 0, 0, 1770271253, 2024026645, 2305045013, 2560897557, 2828415509, 0, 0,
    0, 0, 0, 0, 2024026646, 2303996438, 2560897558, 2828349974, 0, 0, 0, 0,
    0, 0, 0, 2303996199, 2560897319, 2828349735, 0, 0, 0, 0, 0, 0,
    0, 0, 2522095928, 2758091064, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 2822971737, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩

private def seed1_94 : Seed :=
  ⟨⟨[0, 1, 2, 12, 4, 4], 25⟩, [(0,2), (2,2), (3,3), (4,2), (5,2), (6,1), (8,2), (9,1)], #[
    0, 169823606065, 233426290465, 320095032625, 358248777505, 426699818785, 518154441505, 0, 645642487585, 706041448225, 0, 0,
    234429393010, 0, 383914387570, 452365428850, 518154441490, 0, 645638957170, 706036996210, 0, 0, 0, 320095032595,
    371861254675, 436285764115, 518154441235, 0, 645665419795, 706079126035, 0, 0, 0, 0, 383914244260, 452365285540,
    491288631460, 0, 645638813860, 723474010900, 0, 0, 0, 0, 0, 452221936405, 518157382165, 0,
    645128548885, 705290596885, 0, 0, 0, 0, 0, 0, 518157316630, 0, 640833581590, 705273819670,
    0, 0, 0, 0, 0, 0, 0, 593889669415, 655593124135, 724076605735, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 706141688440, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 723473740105, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 10613052465, 14589404193, 20008293153, 23245505313, 27272037153, 32369885985, 37118104353,
    40974570273, 45254787873, 0, 0, 14589404178, 20008293138, 23245505298, 27272037138, 32369885970, 37118104338, 40974570258, 45254787858,
    0, 0, 0, 20008292883, 23245505043, 27272036883, 32369885715, 37118104083, 40974570003, 45254787603, 0, 0,
    0, 0, 22390796820, 26668986900, 32369881620, 36279243540, 40352903700, 45254783508, 0, 0, 0, 0,
    0, 28330701333, 32369816085, 37121045013, 40974561813, 45254717973, 0, 0, 0, 0, 0, 0,
    32368767510, 37120979478, 40974496278, 45253669398, 0, 0, 0, 0, 0, 0, 0, 36881838375,
    40974496039, 45253669159, 0, 0, 0, 0, 0, 0, 0, 0, 40352486568, 44127360408,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 45154115913, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 663311409, 949376033, 1250513697,
    1502233377, 1770668833, 2023047969, 2305114913, 2560906017, 2828354337, 0, 0, 949376018, 1250513682, 1502233362, 1770668818,
    2023047954, 2305114898, 2560906002, 2828354322, 0, 0, 0, 1250513427, 1502233107, 1770668563, 2023047699, 2305114643,
    2560905747, 2828354067, 0, 0, 0, 0, 1452814868, 1704473108, 2023043604, 2305110548, 2553696788, 2828349972,
    0, 0, 0, 0, 0, 1687695893, 2022978069, 2305045013, 2560897557, 2828284437, 0, 0,
    0, 0, 0, 0, 2022978070, 2303996438, 2560897558, 2828284438, 0, 0, 0, 0,
    0, 0, 0, 2303996199, 2560897319, 2828284199, 0, 0, 0, 0, 0, 0,
    0, 0, 2503087272, 2754745752, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 2822054217, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩

private def seed1_95 : Seed :=
  ⟨⟨[0, 1, 4, 12, 4, 4], 25⟩, [(0,2), (2,2), (3,3), (4,2), (5,2), (6,1), (8,2), (9,1)], #[
    0, 169823606065, 233426290465, 320095032625, 370328373025, 434752882465, 518154195745, 0, 645642487585, 706072905505, 0, 0,
    234429393010, 0, 371834792050, 436259301490, 518154195730, 0, 645638957170, 706070419570, 0, 0, 0, 320095032595,
    371861254675, 436285764115, 518154441235, 0, 645665419795, 706079126035, 0, 0, 0, 0, 371834648740, 436259158180,
    491322054820, 0, 645638813860, 723473765140, 0, 0, 0, 0, 0, 427695829525, 518154433045, 0,
    645128548885, 706045571605, 0, 0, 0, 0, 0, 0, 518153384470, 0, 640833581590, 705777136150,
    0, 0, 0, 0, 0, 0, 0, 593885737255, 655593124135, 724076605735, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 706078773880, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 723473744185, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 10613052465, 14589404193, 20008293153, 23163605793, 27190137633, 32384586529, 37117858593,
    40974570273, 45254787873, 0, 0, 14589404178, 20008293138, 23163605778, 27190137618, 32384586514, 37117858578, 40974570258, 45254787858,
    0, 0, 0, 20008292883, 23245505043, 27272036883, 32369885715, 37118104083, 40974570003, 45254787603, 0, 0,
    0, 0, 23145771540, 27172303380, 32369881620, 36278997780, 40922141460, 45254783508, 0, 0, 0, 0,
    0, 27020309013, 32384823829, 37118095893, 40974561813, 45254717973, 0, 0, 0, 0, 0, 0,
    32384823830, 37117047318, 40974496278, 45253669398, 0, 0, 0, 0, 0, 0, 0, 37117047079,
    40974496039, 44129923367, 0, 0, 0, 0, 0, 0, 0, 0, 40352486568, 44129457048,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 45217038649, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 663311409, 899195937, 1250513697,
    1420333857, 1688769313, 2024051489, 2319815457, 2560906017, 2758120225, 0, 0, 899195922, 1250513682, 1420333842, 1688769298,
    2024051474, 2319815442, 2560906002, 2758120210, 0, 0, 0, 1250513427, 1502233107, 1770668563, 2023047699, 2305114643,
    2560905747, 2828354067, 0, 0, 0, 0, 1402499604, 1670935060, 2023043604, 2305110548, 2557629204, 2828349972,
    0, 0, 0, 0, 0, 1770668565, 2022978069, 2320052757, 2560897557, 2758357525, 0, 0,
    0, 0, 0, 0, 2022978070, 2320052758, 2560897558, 2757308950, 0, 0, 0, 0,
    0, 0, 0, 2320052519, 2560897319, 2757308711, 0, 0, 0, 0, 0, 0,
    0, 0, 2503087272, 2756842392, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 2758091065, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩

private def seed1_96 : Seed :=
  ⟨⟨[8, 0, 1, 2, 10, 4], 25⟩, [(1,2), (3,2), (4,3), (5,3), (6,1), (8,1), (9,2)], #[
    0, 156389291425, 238528243105, 303205393825, 0, 453239907745, 495691912225, 0, 645413761825, 709853999905, 0, 0,
    238528256530, 303205407250, 386889516850, 453239921170, 495691912210, 0, 645413761810, 709853999890, 0, 0, 0, 284979271795,
    386885130355, 0, 517917006355, 0, 645656586355, 709778380915, 0, 0, 0, 0, 386926146340, 453239790100,
    495691911700, 0, 645763904020, 710440071700, 0, 0, 0, 0, 0, 453239906725, 495035451925, 0,
    645356030485, 692674130725, 0, 0, 0, 0, 0, 0, 495332731030, 0, 654768757270, 709778176150,
    0, 0, 0, 0, 0, 0, 0, 590090707255, 655609831735, 724076601655, 0, 0,
    0, 0, 0, 0, 0, 0, 645358293880, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 709885108585, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 10360607793, 14655575073, 18950542113, 24303256353, 28330771233, 32369885985, 36880721313,
    40975614753, 45254787873, 0, 0, 14655575058, 18950542098, 24303256338, 28330771218, 32369885970, 36880734738, 40975614738, 45254787858,
    0, 0, 0, 18950541843, 24303256083, 28330770963, 32369885715, 36880669203, 40975614483, 45254787603, 0, 0,
    0, 0, 24303251988, 28330766868, 32369881620, 36879620628, 40975610388, 45254783508, 0, 0, 0, 0,
    0, 28327494165, 32369816085, 36880720293, 40341287445, 45254717973, 0, 0, 0, 0, 0, 0,
    32385544726, 36293466646, 40975479318, 44367819286, 0, 0, 0, 0, 0, 0, 0, 36881834295,
    40975474999, 45254713655, 0, 0, 0, 0, 0, 0, 0, 0, 40318116168, 44396843896,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 45185442153, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 647517233, 931812385, 1217811233,
    1486242593, 1770341153, 2024096545, 2305114913, 2560967457, 2828419873, 0, 0, 931812370, 1217811218, 1486242578, 1770341138,
    2024096530, 2305114898, 2560967442, 2828419858, 0, 0, 0, 1217810963, 1486242323, 1770340883, 2024096275, 2305114643,
    2560967187, 2828419603, 0, 0, 0, 0, 1486238228, 1770336788, 2024092180, 2305110548, 2560963092, 2828415508,
    0, 0, 0, 0, 0, 1770271253, 2023109141, 2305045013, 2554737173, 2828415509, 0, 0,
    0, 0, 0, 0, 2018783766, 2320773654, 2555654678, 2824090134, 0, 0, 0, 0,
    0, 0, 0, 2320769335, 2522095927, 2824085815, 0, 0, 0, 0, 0, 0,
    0, 0, 2522030408, 2774737224, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 2772640105, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩

private def seed1_97 : Seed :=
  ⟨⟨[0, 1, 1, 2, 10, 4], 25⟩, [(0,2), (2,3), (3,2), (5,3), (6,2), (8,1), (9,1)], #[
    0, 168419697985, 236870739265, 303208675105, 388852102945, 453292341025, 495691912225, 0, 645413761825, 709853999905, 0, 0,
    0, 303208665970, 388852093810, 453292331890, 495691912210, 0, 645413761810, 709853999890, 0, 0, 0, 303208665715,
    388852093555, 453292331635, 491396944915, 0, 645413761555, 709853999635, 0, 0, 0, 0, 388852052500, 453292290580,
    495691911700, 0, 645763904020, 710440071700, 0, 0, 0, 0, 0, 0, 495030016165, 0,
    645170022565, 724075508245, 0, 0, 0, 0, 0, 0, 495029954710, 0, 655607689750, 709594531990,
    0, 0, 0, 0, 0, 0, 0, 0, 655609835815, 724076605735, 0, 0,
    0, 0, 0, 0, 0, 0, 645376644520, 709801154200, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 709885108585, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 10613052465, 14655575073, 18950542113, 24303256353, 28330771233, 32369885985, 36881839905,
    40975614753, 45254787873, 0, 0, 14655575058, 18950542098, 24303256338, 28330771218, 32369885970, 36881830770, 40975614738, 45254787858,
    0, 0, 0, 18950541843, 24303256083, 28330770963, 32369885715, 36881830515, 40975614483, 45254787603, 0, 0,
    0, 0, 24303251988, 28330766868, 32369881620, 36881789460, 40975610388, 45254783508, 0, 0, 0, 0,
    0, 28327494165, 32369816085, 36880740885, 40341287445, 45254717973, 0, 0, 0, 0, 0, 0,
    32385544726, 37132399126, 40975479318, 44367819286, 0, 0, 0, 0, 0, 0, 0, 36881838375,
    40975479079, 45254717735, 0, 0, 0, 0, 0, 0, 0, 0, 40352817480, 44396126536,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 45185442153, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 663376945, 931812385, 1217811233,
    1486242593, 1770341153, 2024096545, 2305114913, 2560967457, 2828419873, 0, 0, 931812370, 1217811218, 1486242578, 1770341138,
    2024096530, 2305114898, 2560967442, 2828419858, 0, 0, 0, 1217810963, 1486242323, 1770340883, 2024096275, 2305114643,
    2560967187, 2828419603, 0, 0, 0, 0, 1486238228, 1770336788, 2024092180, 2305110548, 2560963092, 2828415508,
    0, 0, 0, 0, 0, 1770271253, 2023109141, 2305045013, 2554737173, 2828415509, 0, 0,
    0, 0, 0, 0, 2018783766, 2320773654, 2555654678, 2824090134, 0, 0, 0, 0,
    0, 0, 0, 2320773415, 2522100007, 2824089895, 0, 0, 0, 0, 0, 0,
    0, 0, 2522030408, 2774737224, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 2772640105, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩

private def seed1_98 : Seed :=
  ⟨⟨[0, 8, 1, 2, 10, 4], 25⟩, [(0,2), (3,2), (4,3), (5,3), (6,1), (8,1), (9,2)], #[
    0, 181804828465, 238528256545, 303205407265, 387157952305, 453239921185, 495691912225, 0, 645413761825, 709853999905, 0, 0,
    238528239010, 303205389730, 0, 453239903650, 495691912210, 0, 645413761810, 709853999890, 0, 0, 0, 299072133235,
    387152517235, 0, 517917221395, 0, 645655603315, 709778380915, 0, 0, 0, 0, 387194581780, 453240005140,
    517916172820, 0, 654771069460, 710440071700, 0, 0, 0, 0, 0, 453239902885, 495105647125, 0,
    645377073685, 696969098005, 0, 0, 0, 0, 0, 0, 495331747990, 0, 654768972310, 709778176150,
    0, 0, 0, 0, 0, 0, 0, 590094147895, 654015340855, 724076601655, 0, 0,
    0, 0, 0, 0, 0, 0, 645413344120, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 709885108585, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 11418358833, 14655575073, 18950542113, 24303256353, 28330771233, 32369885985, 36880734753,
    40975614753, 45254787873, 0, 0, 14655575058, 18950542098, 24303256338, 28330771218, 32369885970, 36880717218, 40975614738, 45254787858,
    0, 0, 0, 19485008403, 22659244563, 28324504083, 32369910291, 36880884243, 40875958803, 45254787603, 0, 0,
    0, 0, 22390809108, 26701308436, 32369910292, 36879835668, 40923144724, 45254783508, 0, 0, 0, 0,
    0, 26901783061, 30980743701, 36880716453, 40320410133, 45254717973, 0, 0, 0, 0, 0, 0,
    32282878486, 36293681686, 40872813078, 44367819286, 0, 0, 0, 0, 0, 0, 0, 36882227511,
    40338334007, 45254713655, 0, 0, 0, 0, 0, 0, 0, 0, 40321556808, 44396843896,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 45185442153, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 647517233, 931812385, 1217811233,
    1486242593, 1770341153, 2024096545, 2305114913, 2560967457, 2828419873, 0, 0, 931812370, 1217811218, 1486242578, 1770341138,
    2024096530, 2305114898, 2560967442, 2828419858, 0, 0, 0, 1184408083, 1452843539, 1770365459, 2017829395, 2305139219,
    2521145875, 2828419603, 0, 0, 0, 0, 1452843540, 1770365460, 1936040468, 2268439060, 2520097300, 2828415508,
    0, 0, 0, 0, 0, 1665704469, 1934139925, 2305045013, 2521342485, 2828415509, 0, 0,
    0, 0, 0, 0, 1933943318, 2218107414, 2554700310, 2824090134, 0, 0, 0, 0,
    0, 0, 0, 2220499255, 2522489143, 2824085815, 0, 0, 0, 0, 0, 0,
    0, 0, 2522489160, 2774737224, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 2772640105, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩

private def seed1_99 : Seed :=
  ⟨⟨[0, 0, 9, 2, 10, 4], 25⟩, [(0,3), (1,3), (3,3), (5,4), (6,1), (8,1), (9,2)], #[
    0, 165766473025, 0, 303205426465, 387478807585, 453240312865, 517917221665, 0, 645413761825, 709853999905, 0, 0,
    0, 303205426450, 387478807570, 453240312850, 517917221650, 0, 645413761810, 709853999890, 0, 0, 0, 0,
    0, 0, 517916988835, 0, 645353810035, 709778380915, 0, 0, 0, 0, 387478807060, 453240312340,
    517918568980, 0, 645763904020, 710440071700, 0, 0, 0, 0, 0, 0, 496749658645, 0,
    644803490725, 702102782485, 0, 0, 0, 0, 0, 0, 495029954710, 0, 654775239190, 709778176150,
    0, 0, 0, 0, 0, 0, 0, 590090426935, 655609831735, 724076601655, 0, 0,
    0, 0, 0, 0, 0, 0, 645353808760, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 709885108585, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 10360607793, 14655575073, 18950542113, 24303256353, 28330771233, 32369885985, 36880884513,
    40975614753, 45254787873, 0, 0, 14655575058, 18950542098, 24303256338, 28330771218, 32369885970, 36880884498, 40975614738, 45254787858,
    0, 0, 0, 18950541843, 24303256083, 28330770963, 32369885715, 36880651683, 40975614483, 45254787603, 0, 0,
    0, 0, 23245500948, 28325851668, 32369881620, 36882231828, 40358261268, 45254783508, 0, 0, 0, 0,
    0, 28330639893, 32369816085, 36880651173, 40341484053, 45254717973, 0, 0, 0, 0, 0, 0,
    32285274646, 36299948566, 40875209238, 44367819286, 0, 0, 0, 0, 0, 0, 0, 36881834295,
    40975474999, 45254713655, 0, 0, 0, 0, 0, 0, 0, 0, 40359895368, 44396843896,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 45185442153, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 647517233, 931812385, 1217811233,
    1486242593, 1770341153, 2024096545, 2305114913, 2560967457, 2828419873, 0, 0, 931812370, 1217811218, 1486242578, 1770341138,
    2024096530, 2305114898, 2560967442, 2828419858, 0, 0, 0, 1217810963, 1486242323, 1770340883, 2024096275, 2305114643,
    2560967187, 2828419603, 0, 0, 0, 0, 1486238228, 1770664468, 2019176980, 2305110548, 2522493460, 2828415508,
    0, 0, 0, 0, 0, 1770664469, 2023109141, 2305045013, 2554737173, 2828415509, 0, 0,
    0, 0, 0, 0, 2019176982, 2220503574, 2556047894, 2824090134, 0, 0, 0, 0,
    0, 0, 0, 2320769335, 2522095927, 2824085815, 0, 0, 0, 0, 0, 0,
    0, 0, 2522030408, 2774737224, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 2772640105, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩

private def seed1_100 : Seed :=
  ⟨⟨[0, 0, 1, 10, 10, 4], 25⟩, [(0,2), (1,2), (4,3), (5,3), (6,1), (8,1), (9,2)], #[
    0, 161672169265, 238528341025, 319280411425, 387731452705, 453240005665, 517918573345, 0, 645665420065, 709853999905, 0, 0,
    238528341010, 319280411410, 387731452690, 453240005650, 517918573330, 0, 645665420050, 709853999890, 0, 0, 0, 319204792435,
    387655833715, 0, 517918573075, 0, 645622179955, 709778380915, 0, 0, 0, 0, 0, 453239772580,
    495691911700, 0, 645763904020, 710440071700, 0, 0, 0, 0, 0, 453239772325, 495691907605, 0,
    645495468565, 706145104405, 0, 0, 0, 0, 0, 0, 495298324630, 0, 654770323990, 709778176150,
    0, 0, 0, 0, 0, 0, 0, 590115774775, 645732245815, 724076601655, 0, 0,
    0, 0, 0, 0, 0, 0, 645759374200, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 709885108585, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 10360607793, 14655575073, 18950542113, 23245505313, 28325856033, 32369885985, 36882236193,
    40358265633, 45254787873, 0, 0, 14655575058, 18950542098, 23245505298, 28325856018, 32369885970, 36882236178, 40358265618, 45254787858,
    0, 0, 0, 18950541843, 23245505043, 28325855763, 32369885715, 36882235923, 40358265363, 45254787603, 0, 0,
    0, 0, 24303251988, 28330766868, 32369881620, 36879603108, 40975610388, 45254783508, 0, 0, 0, 0,
    0, 28330701333, 32369816085, 36879602853, 40974561813, 45254717973, 0, 0, 0, 0, 0, 0,
    32306901526, 36295033366, 40896836118, 44367819286, 0, 0, 0, 0, 0, 0, 0, 36881834295,
    40359960887, 45254713655, 0, 0, 0, 0, 0, 0, 0, 0, 40317835848, 44396843896,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 45185442153, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 647517233, 931812385, 1217811233,
    1486242593, 1770668833, 2019181345, 2305114913, 2522497825, 2828419873, 0, 0, 931812370, 1217811218, 1486242578, 1770668818,
    2019181330, 2305114898, 2522497810, 2828419858, 0, 0, 0, 1217810963, 1486242323, 1770668563, 2019181075, 2305114643,
    2522497555, 2828419603, 0, 0, 0, 0, 1486238228, 1770336788, 2024092180, 2305110548, 2560963092, 2828415508,
    0, 0, 0, 0, 0, 1770271253, 2024026645, 2305045013, 2560897557, 2828415509, 0, 0,
    0, 0, 0, 0, 2024026646, 2242130454, 2560897558, 2824090134, 0, 0, 0, 0,
    0, 0, 0, 2242126135, 2560893239, 2824085815, 0, 0, 0, 0, 0, 0,
    0, 0, 2522030408, 2774737224, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 2772640105, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩

private def seed1_101 : Seed :=
  ⟨⟨[0, 0, 1, 2, 11, 4], 25⟩, [(0,3), (1,3), (3,3), (5,4), (6,2), (8,1), (9,1)], #[
    0, 156389496625, 237742154785, 303208690465, 0, 453292536865, 505339593505, 0, 645463896865, 710692717345, 0, 0,
    237742154770, 303208690450, 0, 453292536850, 505339593490, 0, 645463896850, 710692717330, 0, 0, 0, 283846944115,
    0, 0, 505339593235, 0, 644803503475, 710692717075, 0, 0, 0, 0, 0, 453292536340,
    505339589140, 0, 645763904020, 710692712980, 0, 0, 0, 0, 0, 0, 495030016165, 0,
    645353666725, 724075418485, 0, 0, 0, 0, 0, 0, 495029954710, 0, 655610823190, 710601164950,
    0, 0, 0, 0, 0, 0, 0, 0, 655609831735, 724076601655, 0, 0,
    0, 0, 0, 0, 0, 0, 645353665960, 710603314840, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 723521839465, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 10360411185, 14908019745, 18950345505, 24303256353, 28330771233, 32369885985, 36880872225,
    40975614753, 45254787873, 0, 0, 14908019730, 18950345490, 24303256338, 28330771218, 32369885970, 36880872210, 40975614738, 45254787858,
    0, 0, 0, 18950345235, 24303256083, 28330770963, 32369885715, 36880651635, 40975614483, 45254787603, 0, 0,
    0, 0, 24303251988, 28330766868, 32369881620, 36882035220, 40975610388, 45254783508, 0, 0, 0, 0,
    0, 28327494165, 32369816085, 36880651125, 40341287445, 45254717973, 0, 0, 0, 0, 0, 0,
    32385544726, 37135532566, 40975479318, 45220114966, 0, 0, 0, 0, 0, 0, 0, 36881834295,
    40975474999, 45254713655, 0, 0, 0, 0, 0, 0, 0, 0, 40356749640, 44412838216,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 45185442153, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 647517233, 915952673, 1217811233,
    1486242593, 1770341153, 2024096545, 2305114913, 2560967457, 2826257185, 0, 0, 915952658, 1217811218, 1486242578, 1770341138,
    2024096530, 2305114898, 2560967442, 2826257170, 0, 0, 0, 1217810963, 1486242323, 1770340883, 2024096275, 2305114643,
    2560967187, 2826256915, 0, 0, 0, 0, 1486238228, 1770336788, 2024092180, 2305110548, 2560963092, 2826252820,
    0, 0, 0, 0, 0, 1770271253, 2023109141, 2305045013, 2554737173, 2828415509, 0, 0,
    0, 0, 0, 0, 2018783766, 2320773654, 2555654678, 2824090134, 0, 0, 0, 0,
    0, 0, 0, 2320769335, 2522095927, 2824085815, 0, 0, 0, 0, 0, 0,
    0, 0, 2522030408, 2774737224, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 2772640105, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩

private def seed1_102 : Seed :=
  ⟨⟨[0, 1, 2, 2, 12, 4], 25⟩, [(0,3), (2,3), (3,3), (5,4), (6,1), (8,2), (9,1)], #[
    0, 169824838705, 225105839905, 289530349345, 0, 452490372145, 518174163745, 0, 645375100705, 709800593185, 0, 0,
    223717206130, 288141715570, 0, 0, 518174163730, 0, 645370587250, 709795158130, 0, 0, 0, 303158555155,
    0, 452490372115, 518174163475, 0, 645413761555, 709853999635, 0, 0, 0, 0, 0, 452490371860,
    518174159380, 0, 645145326100, 709585564180, 0, 0, 0, 0, 0, 0, 490751826085, 0,
    645370378405, 723471505045, 0, 0, 0, 0, 0, 0, 490720503190, 0, 642776187670, 711227228950,
    0, 0, 0, 0, 0, 0, 0, 594205225255, 655609835815, 724076605735, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 711190581880, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 723473674585, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 10613052465, 14655575073, 18950542113, 24303256353, 28330771233, 32369885985, 37137826593,
    40975614753, 45254787873, 0, 0, 14655575058, 18950542098, 24303256338, 28330771218, 32369885970, 37137826578, 40975614738, 45254787858,
    0, 0, 0, 18950541843, 24303256083, 28330770963, 32369885715, 37137826323, 40975614483, 45254787603, 0, 0,
    0, 0, 24303251988, 28330766868, 32369881620, 37137822228, 40975610388, 45254783508, 0, 0, 0, 0,
    0, 28327428885, 32369816085, 36276737685, 40336126485, 45254717973, 0, 0, 0, 0, 0, 0,
    32368767510, 36276737430, 40975479318, 45253669398, 0, 0, 0, 0, 0, 0, 0, 36881838375,
    40975479079, 45253669159, 0, 0, 0, 0, 0, 0, 0, 0, 40353600120, 44449407288,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 45170762073, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 663311409, 949376033, 1217811233,
    1452819233, 1704477473, 2023047969, 2305114913, 2560967457, 2828354337, 0, 0, 949376018, 1217811218, 1452819218, 1704477458,
    2023047954, 2305114898, 2560967442, 2828354322, 0, 0, 0, 1217810963, 1452818963, 1704477203, 2023047699, 2305114643,
    2560967187, 2828354067, 0, 0, 0, 0, 1452814868, 1704473108, 2023043604, 2305110548, 2560963092, 2828349972,
    0, 0, 0, 0, 0, 1770271253, 2023109141, 2305045013, 2554737173, 2828415509, 0, 0,
    0, 0, 0, 0, 2023043606, 2303996438, 2560963094, 2828349974, 0, 0, 0, 0,
    0, 0, 0, 2303996199, 2522100007, 2774806823, 0, 0, 0, 0, 0, 0,
    0, 0, 2522095928, 2774802744, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 2822971737, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩

private def seed1_103 : Seed :=
  ⟨⟨[0, 1, 2, 4, 12, 4], 25⟩, [(0,2), (2,2), (3,2), (4,3), (5,2), (6,1), (8,2), (9,1)], #[
    0, 169824654385, 233158903585, 289530349345, 388814509105, 426432431905, 518171214625, 0, 645375100705, 710335366945, 0, 0,
    234412681330, 315194976370, 0, 452097058930, 518171214610, 0, 645370587250, 710331897970, 0, 0, 0, 303158555155,
    388814509075, 432007574035, 518171214355, 0, 645413761555, 710357316115, 0, 0, 0, 0, 388814280340, 452490371860,
    518174159380, 0, 645145326100, 709585564180, 0, 0, 0, 0, 0, 452096850085, 491288565925, 0,
    645370378405, 723474006805, 0, 0, 0, 0, 0, 0, 518174028310, 0, 636555391510, 709552009750,
    0, 0, 0, 0, 0, 0, 0, 594158039335, 655609835815, 724076605735, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 710435607160, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 710339404105, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 10614051889, 15205831713, 18950542113, 24303256353, 27288748833, 32385876769, 37134877473,
    40975614753, 45254787873, 0, 0, 15205831698, 18950542098, 24303256338, 27288748818, 32385876754, 37134877458, 40975614738, 45254787858,
    0, 0, 0, 18950541843, 24303256083, 27288748563, 32385876499, 37134877203, 40975614483, 45254787603, 0, 0,
    0, 0, 24303251988, 28330766868, 32369881620, 37137822228, 40975610388, 45254783508, 0, 0, 0, 0,
    0, 26652209685, 32369816085, 36279239445, 40336126485, 45254717973, 0, 0, 0, 0, 0, 0,
    32368767510, 37137691158, 40975479318, 45253669398, 0, 0, 0, 0, 0, 0, 0, 37137690919,
    40975479079, 44402225447, 0, 0, 0, 0, 0, 0, 0, 0, 40335709608, 44395795608,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 45154115913, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 631804977, 950375457, 1233802017,
    1518945057, 1770672929, 2023047969, 2321105697, 2560967457, 2775139105, 0, 0, 950375442, 1233802002, 1518945042, 1770672914,
    2023047954, 2321105682, 2560967442, 2775139090, 0, 0, 0, 1233801747, 1518944787, 1770672659, 2023047699, 2321105427,
    2560967187, 2775138835, 0, 0, 0, 0, 1452814868, 1704473108, 2023043604, 2305110548, 2560963092, 2828349972,
    0, 0, 0, 0, 0, 1687695893, 2022978069, 2305045013, 2553692693, 2828284437, 0, 0,
    0, 0, 0, 0, 2022978070, 2303996438, 2560963094, 2777952790, 0, 0, 0, 0,
    0, 0, 0, 2303996199, 2522100007, 2777952551, 0, 0, 0, 0, 0, 0,
    0, 0, 2486310312, 2771522712, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 2774737225, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩

private def seed1_104 : Seed :=
  ⟨⟨[0, 1, 4, 4, 12, 4], 25⟩, [(0,2), (2,2), (3,2), (4,3), (5,2), (6,1), (8,2), (9,1)], #[
    0, 169824654385, 233158903585, 301609944865, 388814509105, 430458963745, 518170907425, 0, 645375100705, 710351095585, 0, 0,
    234412681330, 303115380850, 0, 431964399730, 518170907410, 0, 645370587250, 710348609650, 0, 0, 0, 303158555155,
    388814509075, 432007574035, 518171214355, 0, 645413761555, 710357316115, 0, 0, 0, 0, 388814508820, 427712606740,
    518171210260, 0, 645145326100, 710340538900, 0, 0, 0, 0, 0, 431964190885, 491305277605, 0,
    645370378405, 723473699605, 0, 0, 0, 0, 0, 0, 518169113110, 0, 636555391510, 709803667990,
    0, 0, 0, 0, 0, 0, 0, 594153124135, 655609835815, 724076605735, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 710356963960, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 723473744185, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 10614051889, 14590448673, 18885415713, 24303256353, 26938479393, 32385569569, 37134570273,
    40975614753, 45254787873, 0, 0, 14590448658, 18885415698, 24303256338, 26938479378, 32385569554, 37134570258, 40975614738, 45254787858,
    0, 0, 0, 18950541843, 24303256083, 27288748563, 32385876499, 37134877203, 40975614483, 45254787603, 0, 0,
    0, 0, 24303251988, 27288744468, 32385872404, 37134873108, 40975610388, 45254783508, 0, 0, 0, 0,
    0, 26903867925, 32369816085, 36278932245, 40922137365, 45254717973, 0, 0, 0, 0, 0, 0,
    32385872406, 37132775958, 40975479318, 45253669398, 0, 0, 0, 0, 0, 0, 0, 37132775719,
    40975479079, 44397310247, 0, 0, 0, 0, 0, 0, 0, 0, 40335709608, 44396843928,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 45217038649, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 631804977, 900240417, 1168675617,
    1518945057, 1705546529, 2024117025, 2320798497, 2560967457, 2774831905, 0, 0, 900240402, 1168675602, 1518945042, 1705546514,
    2024117010, 2320798482, 2560967442, 2774831890, 0, 0, 0, 1233801747, 1518944787, 1770672659, 2023047699, 2321105427,
    2560967187, 2775138835, 0, 0, 0, 0, 1518940692, 1770672660, 2023043604, 2321101332, 2560963092, 2775134740,
    0, 0, 0, 0, 0, 1670935061, 2022978069, 2305045013, 2557625109, 2828284437, 0, 0,
    0, 0, 0, 0, 2022978070, 2321101334, 2560963094, 2773037590, 0, 0, 0, 0,
    0, 0, 0, 2321101095, 2522100007, 2773037351, 0, 0, 0, 0, 0, 0,
    0, 0, 2486310312, 2772571032, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 2774802745, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩

private def seed1_105 : Seed :=
  ⟨⟨[8, 0, 1, 2, 2, 5], 25⟩, [(1,3), (2,4), (3,3), (4,3), (6,2), (8,1), (9,1)], #[
    0, 160045635745, 0, 296947718305, 361372227745, 0, 495333054625, 0, 646179866785, 724078646305, 0, 0,
    237993858370, 297282406930, 361706916370, 0, 495337441810, 0, 646180014610, 724078646290, 0, 0, 0, 296917440115,
    361341949555, 0, 509366850595, 0, 646268933155, 692870223475, 0, 0, 0, 0, 353116981780, 0,
    495303887380, 0, 646176934420, 724078645780, 0, 0, 0, 0, 0, 0, 495035451925, 0,
    646176868885, 724078641685, 0, 0, 0, 0, 0, 0, 495332731030, 0, 655541674870, 692901345430,
    0, 0, 0, 0, 0, 0, 0, 0, 645625585975, 724076601655, 0, 0,
    0, 0, 0, 0, 0, 0, 646179987880, 692901344920, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 723489399145, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 10008225585, 14908019745, 18666124065, 22692655905, 28327498785, 32369885985, 36883878945,
    40926266145, 45254787873, 0, 0, 14908019730, 18666124050, 22692655890, 28327498770, 32369885970, 36883878930, 40926266130, 45254787858,
    0, 0, 0, 18562517523, 22589049363, 28330513443, 32369885715, 37066385011, 40926265875, 45254787603, 0, 0,
    0, 0, 23780078100, 28327498260, 32369881620, 36883878420, 40926261780, 45254783508, 0, 0, 0, 0,
    0, 28327494165, 32369816085, 36883874325, 40926196245, 45254717973, 0, 0, 0, 0, 0, 0,
    30956358166, 37066384246, 40923120150, 45218087446, 0, 0, 0, 0, 0, 0, 0, 36881834295,
    40892637495, 45254713655, 0, 0, 0, 0, 0, 0, 0, 0, 40386240840, 43308757576,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 45185442153, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 647517233, 915952673, 1217811233,
    1486242593, 1770341153, 2023113505, 2305114913, 2555790113, 2828419873, 0, 0, 915952658, 1217811218, 1486242578, 1770341138,
    2023113490, 2305114898, 2555790098, 2828419858, 0, 0, 0, 1217810963, 1486242323, 1770340883, 2023113235, 2305114643,
    2555789843, 2828419603, 0, 0, 0, 0, 1486238228, 1770336788, 2023109140, 2305110548, 2555785748, 2828415508,
    0, 0, 0, 0, 0, 1770271253, 2023109141, 2305045013, 2554737173, 2828415509, 0, 0,
    0, 0, 0, 0, 2018783766, 2268414486, 2555654678, 2824090134, 0, 0, 0, 0,
    0, 0, 0, 2305040695, 2522095927, 2824085815, 0, 0, 0, 0, 0, 0,
    0, 0, 2522030408, 2707763784, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 2822971753, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩

private def seed1_106 : Seed :=
  ⟨⟨[0, 8, 1, 2, 2, 5], 25⟩, [(0,3), (2,4), (3,3), (4,3), (6,2), (8,1), (9,1)], #[
    0, 182693868865, 237993862465, 297282406945, 361706916385, 0, 495337441825, 0, 646180014625, 724078646305, 0, 0,
    0, 296679282850, 361103792290, 0, 495332006050, 0, 646179801250, 724078646290, 0, 0, 0, 296665781875,
    361090291315, 0, 509366916115, 0, 646268998675, 697148413555, 0, 0, 0, 0, 358472000020, 0,
    495374082580, 0, 646180282900, 724078645780, 0, 0, 0, 0, 0, 0, 495105647125, 0,
    646179234325, 724078641685, 0, 0, 0, 0, 0, 0, 495331747990, 0, 655558447990, 697195264150,
    0, 0, 0, 0, 0, 0, 0, 0, 645663433015, 724076601655, 0, 0,
    0, 0, 0, 0, 0, 0, 646179984040, 697195263640, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 723489399145, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 11418358833, 14908019745, 18666124065, 22692655905, 28327498785, 32369885985, 36883878945,
    40926266145, 45254787873, 0, 0, 14908019730, 18666124050, 22692655890, 28327498770, 32369885970, 36883878930, 40926266130, 45254787858,
    0, 0, 0, 18632712723, 22659244563, 28330578963, 31764029971, 37083158131, 40353964563, 45254787603, 0, 0,
    0, 0, 22390809108, 27704992276, 30980743700, 36883878420, 40321458708, 45254783508, 0, 0, 0, 0,
    0, 27703943701, 30980743701, 36883874325, 40320410133, 45254717973, 0, 0, 0, 0, 0, 0,
    30958723606, 37083157366, 40923120150, 45218087446, 0, 0, 0, 0, 0, 0, 0, 36881834295,
    40341479735, 45254713655, 0, 0, 0, 0, 0, 0, 0, 0, 40386240840, 43577192776,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 45185442153, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 647517233, 915952673, 1217811233,
    1486242593, 1770341153, 2023113505, 2305114913, 2555790113, 2828419873, 0, 0, 915952658, 1217811218, 1486242578, 1770341138,
    2023113490, 2305114898, 2555790098, 2828419858, 0, 0, 0, 1184408083, 1452843539, 1699258899, 1989714451, 2305114643,
    2521342483, 2828419603, 0, 0, 0, 0, 1452843540, 1666753044, 1989714452, 2305110548, 2522391060, 2828415508,
    0, 0, 0, 0, 0, 1665704469, 1989714453, 2305045013, 2521342485, 2828415509, 0, 0,
    0, 0, 0, 0, 1934139926, 2268414486, 2555654678, 2824090134, 0, 0, 0, 0,
    0, 0, 0, 2305040695, 2522095927, 2824085815, 0, 0, 0, 0, 0, 0,
    0, 0, 2522030408, 2724540744, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 2822971753, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩

private def seed1_107 : Seed :=
  ⟨⟨[0, 0, 1, 10, 2, 5], 25⟩, [(0,3), (1,3), (3,4), (4,3), (6,2), (8,1), (9,1)], #[
    0, 160164308785, 237993870625, 320132822305, 363605685025, 0, 509367046945, 0, 646269129505, 705860891425, 0, 0,
    237993870610, 320132822290, 363605685010, 0, 509367046930, 0, 646269129490, 705860891410, 0, 0, 0, 0,
    352533911155, 0, 509367046675, 0, 646269129235, 704934090355, 0, 0, 0, 0, 352513857700, 0,
    495298451620, 0, 646176659620, 724078645780, 0, 0, 0, 0, 0, 0, 509367038485, 0,
    646269121045, 706679878165, 0, 0, 0, 0, 0, 0, 495298324630, 0, 655591871350, 705751644310,
    0, 0, 0, 0, 0, 0, 0, 0, 645732245815, 724076601655, 0, 0,
    0, 0, 0, 0, 0, 0, 646179853480, 705751643800, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 705858576745, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 10042778673, 14908019745, 20008293153, 23245505313, 28330709793, 31835439905, 37116867361,
    40358265633, 45254787873, 0, 0, 14908019730, 20008293138, 23245505298, 28330709778, 31835439890, 37116867346, 40358265618, 45254787858,
    0, 0, 0, 20008292883, 23245505043, 28330709523, 31835439635, 37116581491, 40358265363, 45254787603, 0, 0,
    0, 0, 23780078100, 28327498260, 32369881620, 36883878420, 40926261780, 45254783508, 0, 0, 0, 0,
    0, 28330701333, 32369816085, 37117964821, 40926196245, 45254717973, 0, 0, 0, 0, 0, 0,
    32384561686, 37116580726, 40974496278, 44116161046, 0, 0, 0, 0, 0, 0, 0, 36881834295,
    40892637495, 45254713655, 0, 0, 0, 0, 0, 0, 0, 0, 40386240840, 44131623256,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 45185442153, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 647517233, 915952673, 1217811233,
    1486242593, 1770668833, 2023113505, 2305114913, 2555790113, 2828419873, 0, 0, 915952658, 1217811218, 1486242578, 1770668818,
    2023113490, 2305114898, 2555790098, 2828419858, 0, 0, 0, 1217810963, 1486242323, 1770668563, 2023113235, 2305114643,
    2555789843, 2828419603, 0, 0, 0, 0, 1486238228, 1770336788, 2023109140, 2305110548, 2555785748, 2828415508,
    0, 0, 0, 0, 0, 1770271253, 2024026645, 2305045013, 2560897557, 2828415509, 0, 0,
    0, 0, 0, 0, 2024026646, 2319790614, 2560897558, 2824090134, 0, 0, 0, 0,
    0, 0, 0, 2305040695, 2560893239, 2824085815, 0, 0, 0, 0, 0, 0,
    0, 0, 2522030408, 2757960024, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 2822971753, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩

private def seed1_108 : Seed :=
  ⟨⟨[0, 0, 1, 2, 10, 5], 25⟩, [(0,3), (1,3), (3,3), (4,4), (6,2), (8,1), (9,1)], #[
    0, 156137776945, 237993874465, 299181175585, 388852298785, 0, 509367108385, 0, 646269190945, 709887423265, 0, 0,
    237993874450, 299181175570, 388852298770, 0, 509367108370, 0, 646269190930, 709887423250, 0, 0, 0, 283831211635,
    0, 0, 509367108115, 0, 646269190675, 709228009075, 0, 0, 0, 0, 388852298260, 0,
    509367104020, 0, 646269186580, 710974845460, 0, 0, 0, 0, 0, 0, 495030016165, 0,
    646176655525, 724078641685, 0, 0, 0, 0, 0, 0, 495029954710, 0, 655607599990, 709778176150,
    0, 0, 0, 0, 0, 0, 0, 0, 655609831735, 724076601655, 0, 0,
    0, 0, 0, 0, 0, 0, 646178805160, 709778175640, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 709885108585, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 10360607793, 14655575073, 18950542113, 24303256353, 28330771233, 32369885985, 37132596001,
    40926266145, 45254787873, 0, 0, 14655575058, 18950542098, 24303256338, 28330771218, 32369885970, 37132595986, 40926266130, 45254787858,
    0, 0, 0, 18950541843, 24303256083, 28330770963, 32369885715, 37132310131, 40926265875, 45254787603, 0, 0,
    0, 0, 24303251988, 28330766868, 32369881620, 37134742036, 40926261780, 45254783508, 0, 0, 0, 0,
    0, 28327494165, 32369816085, 36883874325, 40926196245, 45254717973, 0, 0, 0, 0, 0, 0,
    32385544726, 37132309366, 40975479318, 44367819286, 0, 0, 0, 0, 0, 0, 0, 36881834295,
    40975474999, 45254713655, 0, 0, 0, 0, 0, 0, 0, 0, 40386240840, 44400058696,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 45185442153, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 647517233, 931812385, 1217811233,
    1486242593, 1770341153, 2024096545, 2305114913, 2560967457, 2828419873, 0, 0, 931812370, 1217811218, 1486242578, 1770341138,
    2024096530, 2305114898, 2560967442, 2828419858, 0, 0, 0, 1217810963, 1486242323, 1770340883, 2024096275, 2305114643,
    2560967187, 2828419603, 0, 0, 0, 0, 1486238228, 1770336788, 2024092180, 2305110548, 2560963092, 2828415508,
    0, 0, 0, 0, 0, 1770271253, 2023109141, 2305045013, 2554737173, 2828415509, 0, 0,
    0, 0, 0, 0, 2018783766, 2320773654, 2555654678, 2824090134, 0, 0, 0, 0,
    0, 0, 0, 2320769335, 2522095927, 2824085815, 0, 0, 0, 0, 0, 0,
    0, 0, 2522030408, 2774737224, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 2772640105, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩

private def seed1_109 : Seed :=
  ⟨⟨[8, 0, 1, 2, 2, 12], 25⟩, [(1,3), (2,4), (3,3), (4,3), (6,1), (8,1), (9,2)], #[
    0, 160045766305, 0, 296947848865, 361372358305, 0, 495301727905, 0, 647071224865, 715522266145, 0, 0,
    238528632130, 297284495890, 361709005330, 0, 495339530770, 0, 647071224850, 715522266130, 0, 0, 0, 296917309555,
    361341818995, 0, 517923230755, 0, 645656586355, 692901550195, 0, 0, 0, 0, 353119070740, 0,
    494551001620, 0, 647071224340, 715522265620, 0, 0, 0, 0, 0, 0, 494534224405, 0,
    647071220245, 715522261525, 0, 0, 0, 0, 0, 0, 495332731030, 0, 654769922470, 692901345430,
    0, 0, 0, 0, 0, 0, 0, 590190297655, 655625560375, 724076601655, 0, 0,
    0, 0, 0, 0, 0, 0, 646951740280, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 723489399145, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 10006136625, 14908019745, 18632700705, 22659232545, 28327498785, 32369885985, 36294633121,
    40976597793, 45254787873, 0, 0, 14908019730, 18632700690, 22659232530, 28327498770, 32369885970, 36294650386, 40976597778, 45254787858,
    0, 0, 0, 17809631763, 22087821843, 28330513443, 32369885715, 36886893603, 40976597523, 45254787603, 0, 0,
    0, 0, 23245304340, 28327498260, 32369881620, 36294519316, 40976593428, 45254783508, 0, 0, 0, 0,
    0, 28327494165, 32369816085, 36293470741, 40976527893, 45254717973, 0, 0, 0, 0, 0, 0,
    30956358166, 36294631846, 40923120150, 45218087446, 0, 0, 0, 0, 0, 0, 0, 36881834295,
    40976523575, 45254713655, 0, 0, 0, 0, 0, 0, 0, 0, 40434479688, 44648502136,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 45185442153, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 647517233, 915952673, 1217811233,
    1486242593, 1770341153, 2023113505, 2305114913, 2561032993, 2828419873, 0, 0, 915952658, 1217811218, 1486242578, 1770341138,
    2023113490, 2305114898, 2561032978, 2828419858, 0, 0, 0, 1217810963, 1486242323, 1770340883, 2023113235, 2305114643,
    2561032723, 2828419603, 0, 0, 0, 0, 1486238228, 1770336788, 2023109140, 2305110548, 2561028628, 2828415508,
    0, 0, 0, 0, 0, 1770271253, 2023109141, 2305045013, 2561028629, 2828415509, 0, 0,
    0, 0, 0, 0, 2018783766, 2268414486, 2555654678, 2824090134, 0, 0, 0, 0,
    0, 0, 0, 2305040695, 2522095927, 2790531383, 0, 0, 0, 0, 0, 0,
    0, 0, 2522030408, 2790465864, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 2822971753, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩

private def seed1_110 : Seed :=
  ⟨⟨[0, 8, 1, 2, 2, 12], 25⟩, [(0,3), (2,4), (3,3), (4,3), (6,1), (8,1), (9,2)], #[
    0, 182159095105, 238528636225, 297284495905, 361709005345, 0, 495339530785, 0, 647071224865, 715522266145, 0, 0,
    0, 296679413410, 361103922850, 0, 495284950690, 0, 647071224850, 715522266130, 0, 0, 0, 296665651315,
    361090160755, 0, 517923296275, 0, 645655603315, 697195468915, 0, 0, 0, 0, 358505423380, 0,
    495407505940, 0, 654770086420, 715522265620, 0, 0, 0, 0, 0, 0, 495139070485, 0,
    654769037845, 715522261525, 0, 0, 0, 0, 0, 0, 495331747990, 0, 654769918630, 697195264150,
    0, 0, 0, 0, 0, 0, 0, 590191345975, 654251270455, 724076601655, 0, 0,
    0, 0, 0, 0, 0, 0, 646968513400, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 723489399145, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 11418358833, 14908019745, 18632700705, 22659232545, 28327498785, 32369885985, 36294650401,
    40976597793, 45254787873, 0, 0, 14908019730, 18632700690, 22659232530, 28327498770, 32369885970, 36294629026, 40976597778, 45254787858,
    0, 0, 0, 18666136083, 22692667923, 28330578963, 32300769811, 36886959123, 40890704403, 45254787603, 0, 0,
    0, 0, 23743341076, 27170218516, 32299721236, 36294795796, 40889655828, 45254783508, 0, 0, 0, 0,
    0, 26901783061, 32282944021, 36293747221, 40872878613, 45254717973, 0, 0, 0, 0, 0, 0,
    30958723606, 36294628006, 40923120150, 45218087446, 0, 0, 0, 0, 0, 0, 0, 35775979831,
    40876253495, 45254713655, 0, 0, 0, 0, 0, 0, 0, 0, 40435528008, 44648502136,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 45185442153, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 647517233, 915952673, 1217811233,
    1486242593, 1770341153, 2023113505, 2305114913, 2561032993, 2828419873, 0, 0, 915952658, 1217811218, 1486242578, 1770341138,
    2023113490, 2305114898, 2561032978, 2828419858, 0, 0, 0, 1217831443, 1486266899, 1699258899, 2023137811, 2235998739,
    2554765843, 2828419603, 0, 0, 0, 0, 1486266900, 1666753044, 2023137812, 2234950164, 2555814420, 2828415508,
    0, 0, 0, 0, 0, 1665704469, 2023137813, 2218172949, 2554765845, 2828415509, 0, 0,
    0, 0, 0, 0, 1934139926, 2268414486, 2555654678, 2824090134, 0, 0, 0, 0,
    0, 0, 0, 2305433911, 2522095927, 2790531383, 0, 0, 0, 0, 0, 0,
    0, 0, 2522030408, 2790465864, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 2822971753, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩

private def seed1_111 : Seed :=
  ⟨⟨[0, 0, 1, 10, 2, 12], 25⟩, [(0,3), (1,3), (3,4), (4,3), (6,1), (8,1), (9,2)], #[
    0, 160162219825, 238528644385, 319598048545, 363572261665, 0, 517923427105, 0, 645665420065, 705827468065, 0, 0,
    238528644370, 319598048530, 363572261650, 0, 517923427090, 0, 645665420050, 705827468050, 0, 0, 0, 0,
    352533780595, 0, 517923426835, 0, 645622179955, 705751849075, 0, 0, 0, 0, 352513988260, 0,
    494480692900, 0, 647071224340, 715522265620, 0, 0, 0, 0, 0, 0, 517923418645, 0,
    645495468565, 706145104405, 0, 0, 0, 0, 0, 0, 495298324630, 0, 654769788070, 705751644310,
    0, 0, 0, 0, 0, 0, 0, 590193434935, 654288625975, 724076601655, 0, 0,
    0, 0, 0, 0, 0, 0, 647001936760, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 705858576745, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 10076202033, 14908019745, 20008293153, 23780279073, 28330709793, 32370213665, 36887089953,
    40893039393, 45254787873, 0, 0, 14908019730, 20008293138, 23780279058, 28330709778, 32370213650, 36887089938, 40893039378, 45254787858,
    0, 0, 0, 20008292883, 23780278803, 28330709523, 32370213395, 36887089683, 40893039123, 45254787603, 0, 0,
    0, 0, 23245304340, 28327498260, 32369881620, 36294497956, 40976593428, 45254783508, 0, 0, 0, 0,
    0, 28330701333, 32369816085, 36887081493, 40976527893, 45254717973, 0, 0, 0, 0, 0, 0,
    32384561686, 36294497446, 40974496278, 44116161046, 0, 0, 0, 0, 0, 0, 0, 36887077175,
    40976523575, 45254713655, 0, 0, 0, 0, 0, 0, 0, 0, 40437490008, 44648502136,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 45185442153, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 647517233, 915952673, 1217811233,
    1486242593, 1770668833, 2023113505, 2305442593, 2561032993, 2828419873, 0, 0, 915952658, 1217811218, 1486242578, 1770668818,
    2023113490, 2305442578, 2561032978, 2828419858, 0, 0, 0, 1217810963, 1486242323, 1770668563, 2023113235, 2305442323,
    2561032723, 2828419603, 0, 0, 0, 0, 1486238228, 1770336788, 2023109140, 2305110548, 2561028628, 2828415508,
    0, 0, 0, 0, 0, 1770271253, 2024026645, 2305045013, 2527343125, 2828415509, 0, 0,
    0, 0, 0, 0, 2024026646, 2319790614, 2560897558, 2824090134, 0, 0, 0, 0,
    0, 0, 0, 2305040695, 2527338807, 2790531383, 0, 0, 0, 0, 0, 0,
    0, 0, 2522030408, 2790465864, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 2822971753, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩

private def seed1_112 : Seed :=
  ⟨⟨[0, 1, 2, 2, 4, 12], 25⟩, [(0,3), (2,3), (3,3), (4,4), (6,1), (8,2), (9,1)], #[
    0, 169825883185, 224838453025, 289262962465, 384039330865, 0, 518190875425, 0, 641081181985, 714094511905, 0, 0,
    223700494450, 288125003890, 0, 0, 518190875410, 0, 641075685490, 714090059890, 0, 0, 0, 298880365075,
    384039330835, 0, 518190875155, 0, 641135571475, 714132189715, 0, 0, 0, 0, 384039330580, 0,
    518190871060, 0, 640867136020, 713863754260, 0, 0, 0, 0, 0, 0, 490720503445, 0,
    647071154965, 715522196245, 0, 0, 0, 0, 0, 0, 490751760550, 0, 641075411110, 723471504790,
    0, 0, 0, 0, 0, 0, 0, 594472612135, 655625564455, 724076605735, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 715468771960, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 714097500505, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 10377319473, 15207060513, 19502027553, 24035869473, 28598158113, 32369885985, 37154538273,
    40976597793, 45254787873, 0, 0, 15207060498, 19502027538, 24035869458, 28598158098, 32369885970, 37154538258, 40976597778, 45254787858,
    0, 0, 0, 19502027283, 24035869203, 28598157843, 32369885715, 37154538003, 40976597523, 45254787603, 0, 0,
    0, 0, 24035865108, 28598153748, 32369881620, 37154533908, 40976593428, 45254783508, 0, 0, 0, 0,
    0, 28327428885, 32369816085, 36276737685, 40976527893, 45254717973, 0, 0, 0, 0, 0, 0,
    32368767510, 36276737430, 40067691030, 45253669398, 0, 0, 0, 0, 0, 0, 0, 36881838375,
    40976527655, 44716798247, 0, 0, 0, 0, 0, 0, 0, 0, 40353600120, 44716794168,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 45170762073, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 663311409, 949376033, 1217811233,
    1452819233, 1704477473, 2023047969, 2305114913, 2561032993, 2794799905, 0, 0, 949376018, 1217811218, 1452819218, 1704477458,
    2023047954, 2305114898, 2561032978, 2794799890, 0, 0, 0, 1217810963, 1452818963, 1704477203, 2023047699, 2305114643,
    2561032723, 2794799635, 0, 0, 0, 0, 1452814868, 1704473108, 2023043604, 2305110548, 2561028628, 2794795540,
    0, 0, 0, 0, 0, 1770271253, 2023109141, 2305045013, 2561028629, 2828415509, 0, 0,
    0, 0, 0, 0, 2023043606, 2303996438, 2554671638, 2828349974, 0, 0, 0, 0,
    0, 0, 0, 2303996199, 2522100007, 2790535463, 0, 0, 0, 0, 0, 0,
    0, 0, 2522095928, 2790531384, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 2789417305, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩

private def seed1_113 : Seed :=
  ⟨⟨[0, 1, 2, 4, 4, 12], 25⟩, [(0,2), (2,2), (3,2), (4,2), (5,3), (6,1), (8,2), (9,1)], #[
    0, 169825637425, 228864984865, 289262962465, 357714003745, 457533920305, 518186943265, 0, 641081181985, 714361898785, 0, 0,
    230117779570, 314926606450, 383377647730, 0, 518186943250, 0, 641075685490, 714358429810, 0, 0, 0, 298880365075,
    363304874515, 457533920275, 518186942995, 0, 641135571475, 714383847955, 0, 0, 0, 0, 384039330580, 457533756820,
    518190871060, 0, 640867136020, 713863754260, 0, 0, 0, 0, 0, 457533756565, 518190805525, 0,
    636572168725, 713846977045, 0, 0, 0, 0, 0, 0, 491020130470, 0, 641075411110, 723472958230,
    0, 0, 0, 0, 0, 0, 0, 594409697575, 655625564455, 724076605735, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 714462139000, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 714365935945, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 10614117425, 15206814753, 18967253793, 23262216993, 28598158113, 32386925345, 37150606113,
    40976597793, 45254787873, 0, 0, 15206814738, 18967253778, 23262216978, 28598158098, 32386925330, 37150606098, 40976597778, 45254787858,
    0, 0, 0, 18967253523, 23262216723, 28598157843, 32386925075, 37150605843, 40976597523, 45254787603, 0, 0,
    0, 0, 24035865108, 28598153748, 32369881620, 37154533908, 40976593428, 45254783508, 0, 0, 0, 0,
    0, 28598088213, 32369816085, 37154468373, 40976527893, 45254717973, 0, 0, 0, 0, 0, 0,
    32368767510, 36278190870, 40067691030, 45253669398, 0, 0, 0, 0, 0, 0, 0, 37154468135,
    40976527655, 44653883687, 0, 0, 0, 0, 0, 0, 0, 0, 40067274408, 44647453848,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 45154115913, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 648582193, 950440993, 1233806113,
    1502241569, 1787380513, 2023047969, 2322154273, 2561032993, 2790867745, 0, 0, 950440978, 1233806098, 1502241554, 1787380498,
    2023047954, 2322154258, 2561032978, 2790867730, 0, 0, 0, 1233805843, 1502241299, 1787380243, 2023047699, 2322154003,
    2561032723, 2790867475, 0, 0, 0, 0, 1452814868, 1704473108, 2023043604, 2305110548, 2561028628, 2794795540,
    0, 0, 0, 0, 0, 1687695893, 2022978069, 2305045013, 2561028629, 2794730005, 0, 0,
    0, 0, 0, 0, 2022978070, 2303996438, 2553627158, 2828284438, 0, 0, 0, 0,
    0, 0, 0, 2303996199, 2522100007, 2794729767, 0, 0, 0, 0, 0, 0,
    0, 0, 2486310568, 2788299928, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 2790465865, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩

private def seed1_114 : Seed :=
  ⟨⟨[0, 1, 4, 4, 4, 12], 25⟩, [(0,2), (2,2), (3,2), (4,2), (5,3), (6,1), (8,2), (9,1)], #[
    0, 169825637425, 228864984865, 297316026145, 361740535585, 457533920305, 518186636065, 0, 641081181985, 714377627425, 0, 0,
    230117779570, 298820479090, 363244988530, 0, 518186636050, 0, 641075685490, 714375141490, 0, 0, 0, 298880365075,
    363304874515, 457533920275, 518186942995, 0, 641135571475, 714383847955, 0, 0, 0, 0, 359009907220, 457533920020,
    518186938900, 0, 640867136020, 714367070740, 0, 0, 0, 0, 0, 457533854485, 518185890325, 0,
    636572168725, 714098635285, 0, 0, 0, 0, 0, 0, 491036842150, 0, 641075411110, 723472651030,
    0, 0, 0, 0, 0, 0, 0, 594404782375, 655625564455, 724076605735, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 714383495800, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 723473744185, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 10614117425, 14338790433, 18633757473, 22660289313, 28598158113, 32386618145, 37150298913,
    40976597793, 45254787873, 0, 0, 14338790418, 18633757458, 22660289298, 28598158098, 32386618130, 37150298898, 40976597778, 45254787858,
    0, 0, 0, 18967253523, 23262216723, 28598157843, 32386925075, 37150605843, 40976597523, 45254787603, 0, 0,
    0, 0, 23262212628, 28598153748, 32386920980, 37150601748, 40976593428, 45254783508, 0, 0, 0, 0,
    0, 28598088213, 32386920981, 37149553173, 40976527893, 45254717973, 0, 0, 0, 0, 0, 0,
    32368767510, 36277883670, 40922071830, 45253669398, 0, 0, 0, 0, 0, 0, 0, 37149552935,
    40976527655, 44648968487, 0, 0, 0, 0, 0, 0, 0, 0, 40067274408, 44648502168,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 45217038649, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 648582193, 917017633, 1185452833,
    1453888289, 1787380513, 2024182561, 2321847073, 2561032993, 2790560545, 0, 0, 917017618, 1185452818, 1453888274, 1787380498,
    2024182546, 2321847058, 2561032978, 2790560530, 0, 0, 0, 1233805843, 1502241299, 1787380243, 2023047699, 2322154003,
    2561032723, 2790867475, 0, 0, 0, 0, 1502241300, 1787376148, 2023043604, 2322149908, 2561028628, 2790863380,
    0, 0, 0, 0, 0, 1787376149, 2022978069, 2322149909, 2561028629, 2789814805, 0, 0,
    0, 0, 0, 0, 2022978070, 2303996438, 2557625110, 2828284438, 0, 0, 0, 0,
    0, 0, 0, 2322149671, 2522100007, 2789814567, 0, 0, 0, 0, 0, 0,
    0, 0, 2486310568, 2789348248, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 2790531385, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩

private def seed1_115 : Seed :=
  ⟨⟨[0, 0, 1, 2, 10, 12], 25⟩, [(0,3), (1,3), (3,3), (4,4), (6,1), (8,1), (9,2)], #[
    0, 156135687985, 238528648225, 299147752225, 388317525025, 0, 517923488545, 0, 645413761825, 709853999905, 0, 0,
    238528648210, 299147752210, 388317525010, 0, 517923488530, 0, 645413761810, 709853999890, 0, 0, 0, 283831081075,
    0, 0, 517923488275, 0, 645353810035, 709778380915, 0, 0, 0, 0, 388317524500, 0,
    517923484180, 0, 645763904020, 710440071700, 0, 0, 0, 0, 0, 0, 494479644325, 0,
    647071220245, 715522261525, 0, 0, 0, 0, 0, 0, 495029954710, 0, 654768739750, 709778176150,
    0, 0, 0, 0, 0, 0, 0, 590194417975, 655625560375, 724076601655, 0, 0,
    0, 0, 0, 0, 0, 0, 647017665400, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 709885108585, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 10360607793, 14655575073, 19485315873, 24303256353, 28330771233, 32369885985, 36887151393,
    40976597793, 45254787873, 0, 0, 14655575058, 19485315858, 24303256338, 28330771218, 32369885970, 36887151378, 40976597778, 45254787858,
    0, 0, 0, 19485315603, 24303256083, 28330770963, 32369885715, 36887151123, 40976597523, 45254787603, 0, 0,
    0, 0, 24303251988, 28330766868, 32369881620, 36887147028, 40976593428, 45254783508, 0, 0, 0, 0,
    0, 28327494165, 32369816085, 36293449381, 40976527893, 45254717973, 0, 0, 0, 0, 0, 0,
    32385544726, 36293449126, 40975479318, 44367819286, 0, 0, 0, 0, 0, 0, 0, 36881834295,
    40438604087, 45254713655, 0, 0, 0, 0, 0, 0, 0, 0, 40438538568, 44648502136,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 45185442153, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 647517233, 931812385, 1217811233,
    1486242593, 1770341153, 2024096545, 2305114913, 2527413025, 2828419873, 0, 0, 931812370, 1217811218, 1486242578, 1770341138,
    2024096530, 2305114898, 2527413010, 2828419858, 0, 0, 0, 1217810963, 1486242323, 1770340883, 2024096275, 2305114643,
    2527412755, 2828419603, 0, 0, 0, 0, 1486238228, 1770336788, 2024092180, 2305110548, 2527408660, 2828415508,
    0, 0, 0, 0, 0, 1770271253, 2023109141, 2305045013, 2561028629, 2828415509, 0, 0,
    0, 0, 0, 0, 2018783766, 2320773654, 2555654678, 2824090134, 0, 0, 0, 0,
    0, 0, 0, 2320769335, 2522095927, 2790531383, 0, 0, 0, 0, 0, 0,
    0, 0, 2522030408, 2790465864, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 2772640105, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩

private def seed1_116 : Seed :=
  ⟨⟨[0, 0, 0, 4, 5, 13], 25⟩, [(0,1), (1,1), (2,1), (6,1), (7,4), (8,1), (9,1)], #[
    0, 166035035185, 234754511905, 315854639905, 375984309025, 457537307425, 518186943265, 594439389985, 655627731745, 723540067105, 0, 0,
    234754511890, 315854639890, 375984309010, 457537307410, 518186943250, 594439389970, 655627731730, 723540067090, 0, 0, 0, 315854639635,
    375984308755, 457537307155, 518186942995, 594439389715, 655627731475, 723540066835, 0, 0, 0, 0, 0, 0,
    518190871060, 0, 655627727380, 723543994900, 0, 0, 0, 0, 0, 0, 518190805525, 0,
    636495505525, 723543929365, 0, 0, 0, 0, 0, 0, 503351384230, 0, 636495427750, 723527152150,
    0, 0, 0, 0, 0, 0, 0, 594471493975, 655624446295, 724075487575, 0, 0,
    0, 0, 0, 0, 0, 0, 636495427240, 714930787480, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 723539665225, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 10043823153, 14338790433, 18967253793, 23262216993, 27238417185, 32386925345, 37150606113,
    40976597793, 44683576097, 0, 0, 14338790418, 18967253778, 23262216978, 27238417170, 32386925330, 37150606098, 40976597778, 44683576082,
    0, 0, 0, 18967253523, 23262216723, 27238416915, 32386925075, 37150605843, 40976597523, 44683575827, 0, 0,
    0, 0, 23497945620, 28598153748, 32369881620, 37154533908, 40976593428, 45254783508, 0, 0, 0, 0,
    0, 28598088213, 32369816085, 37154468373, 40976527893, 45254717973, 0, 0, 0, 0, 0, 0,
    32368767510, 36332384790, 40925147670, 45253669398, 0, 0, 0, 0, 0, 0, 0, 36880720215,
    40976458071, 44715680087, 0, 0, 0, 0, 0, 0, 0, 0, 40067274408, 44647453848,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 44683174217, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 645239857, 913675297, 1231508257,
    1466516257, 1733903137, 1985561377, 2270774049, 2524267297, 2790867745, 0, 0, 913675282, 1231508242, 1466516242, 1733903122,
    1985561362, 2270774034, 2524267282, 2790867730, 0, 0, 0, 1231507987, 1466515987, 1733902867, 1985561107, 2270773779,
    2524267027, 2790867475, 0, 0, 0, 0, 1502044692, 1787384340, 1989489172, 2305110548, 2524262932, 2794795540,
    0, 0, 0, 0, 0, 1787380245, 1989423637, 2305045013, 2561028629, 2794730005, 0, 0,
    0, 0, 0, 0, 1972646422, 2303996438, 2557817366, 2828284438, 0, 0, 0, 0,
    0, 0, 0, 2302878039, 2520981847, 2789417303, 0, 0, 0, 0, 0, 0,
    0, 0, 2486310568, 2788299928, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 2790465865, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩

private def seed1_117 : Seed :=
  ⟨⟨[0, 0, 0, 4, 5, 14], 25⟩, [(0,2), (1,2), (2,2), (5,4), (6,1), (8,2), (9,1)], #[
    0, 166035035185, 234754511905, 315319866145, 375984309025, 457537307425, 518186943265, 0, 647071351585, 715235345185, 0, 0,
    234754511890, 315319866130, 375984309010, 457537307410, 518186943250, 0, 647071351570, 715235345170, 0, 0, 0, 315319865875,
    375984308755, 457537307155, 518186942995, 0, 647071351315, 715235344915, 0, 0, 0, 0, 0, 0,
    518190871060, 0, 647071347220, 715522388500, 0, 0, 0, 0, 0, 0, 518190805525, 0,
    636495505525, 713804781685, 0, 0, 0, 0, 0, 0, 503351384230, 0, 636495427750, 723527152150,
    0, 0, 0, 0, 0, 0, 0, 594471493975, 655624446295, 723320512855, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 715450881400, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 715234943305, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 10342470705, 14637437985, 18967253793, 23495000865, 28040577825, 32318767905, 37150606113,
    40976597793, 45203669793, 0, 0, 14637437970, 18967253778, 23495000850, 28040577810, 32318767890, 37150606098, 40976597778, 45203669778,
    0, 0, 0, 18967253523, 23495000595, 28040577555, 32318767635, 37150605843, 40976597523, 45203669523, 0, 0,
    0, 0, 23497945620, 28598153748, 32322695700, 37154533908, 40976593428, 45207597588, 0, 0, 0, 0,
    0, 28598088213, 32322630165, 37154468373, 40976527893, 45207532053, 0, 0, 0, 0, 0, 0,
    32368767510, 36332384790, 40925147670, 45253669398, 0, 0, 0, 0, 0, 0, 0, 36125745495,
    40907252055, 44715680087, 0, 0, 0, 0, 0, 0, 0, 0, 40067274408, 44647453848,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 45203267913, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 648582193, 917017633, 1183404833,
    1451836193, 1787380513, 1969832737, 2253996833, 2556773153, 2790867745, 0, 0, 917017618, 1183404818, 1451836178, 1787380498,
    1969832722, 2253996818, 2556773138, 2790867730, 0, 0, 0, 1183404563, 1451835923, 1787380243, 1969832467, 2253996563,
    2556772883, 2790867475, 0, 0, 0, 0, 1501966868, 1754608148, 2023043604, 2257924628, 2556768788, 2794795540,
    0, 0, 0, 0, 0, 1754542613, 2022978069, 2257859093, 2556703253, 2794730005, 0, 0,
    0, 0, 0, 0, 1972646422, 2303996438, 2557817366, 2828284438, 0, 0, 0, 0,
    0, 0, 0, 2302878039, 2520981847, 2789417303, 0, 0, 0, 0, 0, 0,
    0, 0, 2486310568, 2788299928, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 2790465865, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩

private def seed1_118 : Seed :=
  ⟨⟨[9, 1, 2, 2, 2, 4], 25⟩, [(2,3), (3,3), (4,3), (5,4), (6,2), (8,1), (9,1)], #[
    0, 0, 0, 0, 0, 0, 491039135905, 0, 645657688225, 724076606065, 0, 0,
    228817674610, 297268715890, 361693225330, 0, 488159728690, 0, 645658091890, 693512852530, 0, 0, 0, 298123400995,
    362547910435, 453288338755, 491042474515, 0, 645656971795, 724076603155, 0, 0, 0, 0, 358252943140, 453288338740,
    491025697300, 0, 645640194580, 724076537620, 0, 0, 0, 0, 0, 453288338485, 490757261845, 0,
    645371759125, 724075489045, 0, 0, 0, 0, 0, 0, 491038812310, 0, 655543653430, 693407856790,
    0, 0, 0, 0, 0, 0, 0, 0, 645656709655, 724076605975, 0, 0,
    0, 0, 0, 0, 0, 0, 645657686440, 693407856280, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 723472626025, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 10613052465, 14301103905, 18579293985, 22605825825, 28327433265, 32369885985, 36881838705,
    40353629985, 45254787873, 0, 0, 14301103890, 18579293970, 22605825810, 28330513458, 32369885970, 36881838450, 40353629970, 45254787858,
    0, 0, 0, 18632700435, 22659232275, 28327433235, 32369885715, 36881835795, 40353952275, 45254787603, 0, 0,
    0, 0, 22390796820, 28327432980, 32369881620, 36881770260, 40352903700, 45254783508, 0, 0, 0, 0,
    0, 28327428885, 32369816085, 36880721685, 40336126485, 45254717973, 0, 0, 0, 0, 0, 0,
    30689954326, 37068362806, 40922071830, 45217039126, 0, 0, 0, 0, 0, 0, 0, 36881838615,
    40892641815, 45254717975, 0, 0, 0, 0, 0, 0, 0, 0, 40353558840, 43338060856,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 45185442153, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 647517233, 949376033, 1217811233,
    1486242593, 1770341153, 2023113505, 2305114913, 2555790113, 2828419873, 0, 0, 949376018, 1217811218, 1486242578, 1770341138,
    2023113490, 2305114898, 2555790098, 2828419858, 0, 0, 0, 1217810963, 1486242323, 1770340883, 2023113235, 2305114643,
    2555789843, 2828419603, 0, 0, 0, 0, 1486238228, 1770336788, 2023109140, 2305110548, 2555785748, 2828415508,
    0, 0, 0, 0, 0, 1770271253, 2023109141, 2305045013, 2554737173, 2828415509, 0, 0,
    0, 0, 0, 0, 2018783766, 2267366166, 2555654678, 2824090134, 0, 0, 0, 0,
    0, 0, 0, 2305045015, 2522100247, 2824090135, 0, 0, 0, 0, 0, 0,
    0, 0, 2522095928, 2707767864, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 2822971753, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩

private def seed1_119 : Seed :=
  ⟨⟨[1, 9, 2, 2, 2, 4], 25⟩, [(2,3), (3,3), (4,3), (5,4), (6,2), (8,1), (9,1)], #[
    0, 0, 228817674865, 297268716145, 361693225585, 0, 492454695985, 0, 645658092145, 697807819825, 0, 0,
    0, 0, 0, 0, 486744168610, 0, 645657622690, 724076605810, 0, 0, 0, 298123405075,
    362547914515, 453289383235, 492454695955, 0, 645663434515, 697807819795, 0, 0, 0, 0, 358252947220, 453289383220,
    492454695700, 0, 645646657300, 697807819540, 0, 0, 0, 0, 0, 453289382965, 492454691605, 0,
    645378221845, 697807815445, 0, 0, 0, 0, 0, 0, 486743910550, 0, 655560365110, 697686046870,
    0, 0, 0, 0, 0, 0, 0, 0, 645658092055, 724076605975, 0, 0,
    0, 0, 0, 0, 0, 0, 645657621160, 697686046360, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 723472626025, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 11418358833, 14301103905, 18579293985, 22605825825, 28330578993, 32369885985, 36881838705,
    40353629985, 45254787873, 0, 0, 14301103890, 18579293970, 22605825810, 28327367730, 32369885970, 36881838450, 40353629970, 45254787858,
    0, 0, 0, 18632700435, 22659232275, 28330578963, 32369885715, 36881835795, 40353952275, 45254787603, 0, 0,
    0, 0, 22390796820, 28330578708, 32369881620, 36881770260, 40352903700, 45254783508, 0, 0, 0, 0,
    0, 28330574613, 32369816085, 36880721685, 40336126485, 45254717973, 0, 0, 0, 0, 0, 0,
    32382468886, 37085074486, 40972403478, 45217039126, 0, 0, 0, 0, 0, 0, 0, 36881838615,
    40892641815, 45254717975, 0, 0, 0, 0, 0, 0, 0, 0, 40353558840, 43605447736,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 45185442153, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 647517233, 949376033, 1217811233,
    1486242593, 1770341153, 2023113505, 2305114913, 2555790113, 2828419873, 0, 0, 949376018, 1217811218, 1486242578, 1770341138,
    2023113490, 2305114898, 2555790098, 2828419858, 0, 0, 0, 1217810963, 1486242323, 1770340883, 2023113235, 2305114643,
    2555789843, 2828419603, 0, 0, 0, 0, 1486238228, 1770336788, 2023109140, 2305110548, 2555785748, 2828415508,
    0, 0, 0, 0, 0, 1770271253, 2023109141, 2305045013, 2554737173, 2828415509, 0, 0,
    0, 0, 0, 0, 2018783766, 2317697814, 2555654678, 2824090134, 0, 0, 0, 0,
    0, 0, 0, 2305045015, 2522100247, 2824090135, 0, 0, 0, 0, 0, 0,
    0, 0, 2522095928, 2724544824, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 2822971753, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩

private def seed1_120 : Seed :=
  ⟨⟨[8, 9, 2, 2, 2, 4], 25⟩, [(2,3), (3,3), (4,3), (5,4), (6,1), (8,1), (9,2)], #[
    0, 0, 228817662625, 297268703905, 361693213345, 0, 492454695985, 0, 645658079905, 697807819825, 0, 0,
    0, 0, 0, 0, 517918175650, 0, 645657634930, 692902598770, 0, 0, 0, 298123209235,
    362547718675, 453239248195, 492454695955, 0, 645663238675, 697807819795, 0, 0, 0, 0, 358252751380, 453239248180,
    492454695700, 0, 645646461460, 697807819540, 0, 0, 0, 0, 0, 453239247925, 492454691605, 0,
    645378026005, 697807815445, 0, 0, 0, 0, 0, 0, 492332923030, 0, 654758204470, 692902328470,
    0, 0, 0, 0, 0, 0, 0, 590109415975, 645658091815, 724076605735, 0, 0,
    0, 0, 0, 0, 0, 0, 645657633400, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 723472626025, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 11418358833, 14301103905, 18579293985, 22605825825, 28330578993, 32369885985, 36881838753,
    40353629985, 45254787873, 0, 0, 14301104658, 18579294738, 22605826578, 28330513458, 32369885970, 36881838498, 40353630738, 45254787858,
    0, 0, 0, 18632700435, 22659232275, 28330578963, 32369885715, 36881836563, 40353952275, 45254787603, 0, 0,
    0, 0, 22390796820, 28330578708, 32369881620, 36881771028, 40352903700, 45254783508, 0, 0, 0, 0,
    0, 28330574613, 32369816085, 36880722453, 40336126485, 45254717973, 0, 0, 0, 0, 0, 0,
    32382468886, 36282913846, 40972403478, 45217039126, 0, 0, 0, 0, 0, 0, 0, 36881838375,
    40892641575, 45254717735, 0, 0, 0, 0, 0, 0, 0, 0, 40353571128, 43324289656,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 45185442153, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 647517233, 949376033, 1217811233,
    1486242593, 1770341153, 2023113505, 2305114913, 2555790113, 2828419873, 0, 0, 949376018, 1217811218, 1486242578, 1770341138,
    2023113490, 2305114898, 2555790098, 2828419858, 0, 0, 0, 1217810963, 1486242323, 1770340883, 2023113235, 2305114643,
    2555789843, 2828419603, 0, 0, 0, 0, 1486238228, 1770336788, 2023109140, 2305110548, 2555785748, 2828415508,
    0, 0, 0, 0, 0, 1770271253, 2023109141, 2305045013, 2554737173, 2828415509, 0, 0,
    0, 0, 0, 0, 2018783766, 2317697814, 2555654678, 2824090134, 0, 0, 0, 0,
    0, 0, 0, 2305044775, 2522100007, 2824089895, 0, 0, 0, 0, 0, 0,
    0, 0, 2522095928, 2724544824, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 2822971753, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩

private def seed1_121 : Seed :=
  ⟨⟨[1, 1, 10, 2, 2, 4], 25⟩, [(1,3), (3,2), (4,2), (5,3), (6,2), (8,1), (9,1)], #[
    0, 0, 251413217905, 298123407985, 362547917425, 453290312305, 491042474545, 0, 645658216225, 701495871265, 0, 0,
    251413217650, 298123407730, 362547917170, 453290312050, 486747507250, 0, 645658216210, 701495871250, 0, 0, 0, 297008535715,
    361433045155, 0, 491037038755, 0, 645628250275, 724076603155, 0, 0, 0, 0, 371928016660, 453290305300,
    491079115540, 0, 645648642580, 701532500500, 0, 0, 0, 0, 0, 453290239765, 490810680085, 0,
    645380207125, 701264065045, 0, 0, 0, 0, 0, 0, 491036846230, 0, 655575230230, 701462825110,
    0, 0, 0, 0, 0, 0, 0, 0, 645663437335, 724076605975, 0, 0,
    0, 0, 0, 0, 0, 0, 645656941480, 701491517080, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 701497811305, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 10613052465, 15713326113, 18632712993, 22659244833, 28330644513, 32369885985, 36881838705,
    40353964833, 45254787873, 0, 0, 15713326098, 18632712978, 22659244818, 28330644498, 32369885970, 36881838450, 40353964818, 45254787858,
    0, 0, 0, 18632700435, 22659232275, 28327433235, 32369885715, 36881835795, 40353952275, 45254787603, 0, 0,
    0, 0, 23245500948, 28330643988, 32369881620, 36881770260, 40358261268, 45254783508, 0, 0, 0, 0,
    0, 28330639893, 32369816085, 36880721685, 40341484053, 45254717973, 0, 0, 0, 0, 0, 0,
    32383517206, 37099939606, 40973451798, 43843613206, 0, 0, 0, 0, 0, 0, 0, 36881838615,
    40892641815, 45254717975, 0, 0, 0, 0, 0, 0, 0, 0, 40353558840, 43861045576,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 45185442153, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 647517233, 949376033, 1217811233,
    1486242593, 1770341153, 2023113505, 2305114913, 2555790113, 2828419873, 0, 0, 949376018, 1217811218, 1486242578, 1770341138,
    2023113490, 2305114898, 2555790098, 2828419858, 0, 0, 0, 1217810963, 1486242323, 1770340883, 2023113235, 2305114643,
    2555789843, 2828419603, 0, 0, 0, 0, 1486238228, 1770664468, 2023109140, 2305110548, 2555785748, 2828415508,
    0, 0, 0, 0, 0, 1770664469, 2023109141, 2305045013, 2554737173, 2828415509, 0, 0,
    0, 0, 0, 0, 2018783766, 2318746134, 2555654678, 2824090134, 0, 0, 0, 0,
    0, 0, 0, 2305045015, 2522100247, 2824090135, 0, 0, 0, 0, 0, 0,
    0, 0, 2522095928, 2741313864, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 2822971753, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩

private def seed1_122 : Seed :=
  ⟨⟨[8, 1, 10, 2, 2, 4], 25⟩, [(2,3), (3,2), (4,2), (5,3), (6,1), (8,1), (9,2)], #[
    0, 169808839585, 0, 298123207585, 362547717025, 453238932385, 491042474545, 0, 645658216225, 701495871265, 0, 0,
    249465051250, 297327302770, 361751812210, 0, 517918177810, 0, 645656098930, 701490436210, 0, 0, 0, 298123207075,
    362547716515, 453238931875, 491042474515, 0, 645656971795, 692905936675, 0, 0, 0, 0, 371924810260, 453238929940,
    491079115540, 0, 645648642580, 701532500500, 0, 0, 0, 0, 0, 453238864405, 490810680085, 0,
    645380207125, 701264065045, 0, 0, 0, 0, 0, 0, 491037276310, 0, 654753151510, 701490165910,
    0, 0, 0, 0, 0, 0, 0, 590109450535, 645663437095, 724076605735, 0, 0,
    0, 0, 0, 0, 0, 0, 645658186360, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 701497811305, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 10613052465, 15713326113, 18632712993, 22659244833, 28330644513, 32369885985, 36881834913,
    40353964833, 45254787873, 0, 0, 15713326098, 18632712978, 22659244818, 28330644498, 32369885970, 36881840658, 40353964818, 45254787858,
    0, 0, 0, 18632700435, 22659232275, 28327433235, 32369885715, 36881834403, 40353952275, 45254787603, 0, 0,
    0, 0, 23245500948, 28330643988, 32369881620, 36881709588, 40358261268, 45254783508, 0, 0, 0, 0,
    0, 28330639893, 32369816085, 36880661013, 40341484053, 45254717973, 0, 0, 0, 0, 0, 0,
    32383517206, 36277860886, 40973451798, 43843613206, 0, 0, 0, 0, 0, 0, 0, 36881838375,
    40892641575, 45254717735, 0, 0, 0, 0, 0, 0, 0, 0, 40353536568, 43861152376,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 45185442153, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 647517233, 949376033, 1217811233,
    1486242593, 1770341153, 2023113505, 2305114913, 2555790113, 2828419873, 0, 0, 949376018, 1217811218, 1486242578, 1770341138,
    2023113490, 2305114898, 2555790098, 2828419858, 0, 0, 0, 1217810963, 1486242323, 1770340883, 2023113235, 2305114643,
    2555789843, 2828419603, 0, 0, 0, 0, 1486238228, 1770664468, 2023109140, 2305110548, 2555785748, 2828415508,
    0, 0, 0, 0, 0, 1770664469, 2023109141, 2305045013, 2554737173, 2828415509, 0, 0,
    0, 0, 0, 0, 2018783766, 2318746134, 2555654678, 2824090134, 0, 0, 0, 0,
    0, 0, 0, 2305044775, 2522100007, 2824089895, 0, 0, 0, 0, 0, 0,
    0, 0, 2522095928, 2707767864, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 2822971753, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩

private def seed1_123 : Seed :=
  ⟨⟨[0, 9, 10, 2, 2, 4], 25⟩, [(0,3), (3,3), (4,3), (5,4), (6,1), (8,1), (9,2)], #[
    0, 0, 249771418945, 298123209265, 362547718705, 453239256385, 517918177825, 0, 645658216225, 701495871265, 0, 0,
    0, 0, 0, 0, 517918167970, 0, 645655668850, 701490436210, 0, 0, 0, 296731832995,
    361156342435, 0, 492454695955, 0, 645608796835, 697807819795, 0, 0, 0, 0, 371924837140, 453239256340,
    517918138900, 0, 645648642580, 701532500500, 0, 0, 0, 0, 0, 453239256085, 517917090325, 0,
    645380207125, 701264065045, 0, 0, 0, 0, 0, 0, 492366284950, 0, 654758335510, 701490165910,
    0, 0, 0, 0, 0, 0, 0, 590109293095, 645663437095, 724076605735, 0, 0,
    0, 0, 0, 0, 0, 0, 645655667320, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 701497811305, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 11418358833, 15713326113, 18632712993, 22659244833, 28330644513, 32369885985, 36881840673,
    40353964833, 45254787873, 0, 0, 15713326098, 18632712978, 22659244818, 28330644498, 32369885970, 36881830818, 40353964818, 45254787858,
    0, 0, 0, 18632700435, 22659232275, 28330578963, 32369885715, 36881830563, 40353952275, 45254787603, 0, 0,
    0, 0, 23245500948, 28330643988, 32369881620, 36881801748, 40358261268, 45254783508, 0, 0, 0, 0,
    0, 28330639893, 32369816085, 36880753173, 40341484053, 45254717973, 0, 0, 0, 0, 0, 0,
    32383517206, 36283044886, 40973451798, 43843613206, 0, 0, 0, 0, 0, 0, 0, 36881838375,
    40892641575, 45254717735, 0, 0, 0, 0, 0, 0, 0, 0, 40353475128, 43861152376,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 45185442153, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 647517233, 949376033, 1217811233,
    1486242593, 1770341153, 2023113505, 2305114913, 2555790113, 2828419873, 0, 0, 949376018, 1217811218, 1486242578, 1770341138,
    2023113490, 2305114898, 2555790098, 2828419858, 0, 0, 0, 1217810963, 1486242323, 1770340883, 2023113235, 2305114643,
    2555789843, 2828419603, 0, 0, 0, 0, 1486238228, 1770664468, 2023109140, 2305110548, 2555785748, 2828415508,
    0, 0, 0, 0, 0, 1770664469, 2023109141, 2305045013, 2554737173, 2828415509, 0, 0,
    0, 0, 0, 0, 2018783766, 2318746134, 2555654678, 2824090134, 0, 0, 0, 0,
    0, 0, 0, 2305044775, 2522100007, 2824089895, 0, 0, 0, 0, 0, 0,
    0, 0, 2522095928, 2724544824, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 2822971753, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩

private def seed1_124 : Seed :=
  ⟨⟨[1, 1, 2, 10, 2, 4], 25⟩, [(1,3), (2,2), (4,2), (5,3), (6,2), (8,1), (9,1)], #[
    0, 0, 229403935345, 320132690545, 371928085105, 453291356785, 491079115825, 0, 645642487585, 705774061345, 0, 0,
    229403935090, 320132690290, 371928084850, 453291356530, 486784148530, 0, 645642487570, 705774061330, 0, 0, 0, 320132687635,
    371928082195, 453291353875, 491079115795, 0, 645665419795, 705827467795, 0, 0, 0, 0, 357138077860, 0,
    491020261540, 0, 645628246180, 724076537620, 0, 0, 0, 0, 0, 453291222805, 491396940565, 0,
    645128548885, 705290596885, 0, 0, 0, 0, 0, 0, 491020134550, 0, 655591941910, 705757788310,
    0, 0, 0, 0, 0, 0, 0, 0, 645732250135, 724076605975, 0, 0,
    0, 0, 0, 0, 0, 0, 645640164520, 705769707160, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 705776001385, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 10613052465, 14337745953, 20008293153, 23245505313, 28330709793, 32369885985, 36881838705,
    40358265633, 45254787873, 0, 0, 14337745938, 20008293138, 23245505298, 28330709778, 32369885970, 36881838450, 40358265618, 45254787858,
    0, 0, 0, 20008292883, 23245505043, 28330709523, 32369885715, 36881835795, 40358265363, 45254787603, 0, 0,
    0, 0, 22390796820, 28327432980, 32369881620, 36881770260, 40352903700, 45254783508, 0, 0, 0, 0,
    0, 28330701333, 32369816085, 36880721685, 40974561813, 45254717973, 0, 0, 0, 0, 0, 0,
    32384561686, 37116651286, 40974496278, 44111000086, 0, 0, 0, 0, 0, 0, 0, 36881838615,
    40892641815, 45254717975, 0, 0, 0, 0, 0, 0, 0, 0, 40353558840, 44129481016,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 45185442153, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 647517233, 949376033, 1217811233,
    1486242593, 1770668833, 2023113505, 2305114913, 2555790113, 2828419873, 0, 0, 949376018, 1217811218, 1486242578, 1770668818,
    2023113490, 2305114898, 2555790098, 2828419858, 0, 0, 0, 1217810963, 1486242323, 1770668563, 2023113235, 2305114643,
    2555789843, 2828419603, 0, 0, 0, 0, 1486238228, 1770336788, 2023109140, 2305110548, 2555785748, 2828415508,
    0, 0, 0, 0, 0, 1770271253, 2024026645, 2305045013, 2560897557, 2828415509, 0, 0,
    0, 0, 0, 0, 2024026646, 2319790614, 2560897558, 2824090134, 0, 0, 0, 0,
    0, 0, 0, 2305045015, 2560897559, 2824090135, 0, 0, 0, 0, 0, 0,
    0, 0, 2522095928, 2758091064, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 2822971753, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩

private def seed1_125 : Seed :=
  ⟨⟨[8, 1, 2, 10, 2, 4], 25⟩, [(2,2), (3,3), (4,2), (5,3), (6,1), (8,1), (9,2)], #[
    0, 169808835745, 229403731105, 0, 358252749985, 453238928545, 491079115825, 0, 645642487585, 705774061345, 0, 0,
    228876261490, 318183479410, 357725280370, 0, 517918116370, 0, 645664946290, 705768626290, 0, 0, 0, 318186817315,
    371924814355, 453238934035, 491079115795, 0, 645665419795, 705827467795, 0, 0, 0, 0, 358252749220, 453238927780,
    491025697300, 0, 645640194580, 692889159460, 0, 0, 0, 0, 0, 453238802965, 491396940565, 0,
    645128548885, 705290596885, 0, 0, 0, 0, 0, 0, 491046123670, 0, 654753090070, 705768355990,
    0, 0, 0, 0, 0, 0, 0, 590108467495, 645732249895, 724076605735, 0, 0,
    0, 0, 0, 0, 0, 0, 645642457720, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 705776001385, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 10613052465, 14337745953, 20008293153, 23245505313, 28330709793, 32369885985, 36881769633,
    40358265633, 45254787873, 0, 0, 14337745938, 20008293138, 23245505298, 28330709778, 32369885970, 36881779218, 40358265618, 45254787858,
    0, 0, 0, 20008292883, 23245505043, 28330709523, 32369885715, 36881713683, 40358265363, 45254787603, 0, 0,
    0, 0, 22390796820, 28327432980, 32369881620, 36881768868, 40352903700, 45254783508, 0, 0, 0, 0,
    0, 28330701333, 32369816085, 36879616533, 40974561813, 45254717973, 0, 0, 0, 0, 0, 0,
    32384561686, 36277799446, 40974496278, 44111000086, 0, 0, 0, 0, 0, 0, 0, 36881838375,
    40892641575, 45254717735, 0, 0, 0, 0, 0, 0, 0, 0, 40351605048, 44129522296,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 45185442153, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 647517233, 949376033, 1217811233,
    1486242593, 1770668833, 2023113505, 2305114913, 2555790113, 2828419873, 0, 0, 949376018, 1217811218, 1486242578, 1770668818,
    2023113490, 2305114898, 2555790098, 2828419858, 0, 0, 0, 1217810963, 1486242323, 1770668563, 2023113235, 2305114643,
    2555789843, 2828419603, 0, 0, 0, 0, 1486238228, 1770336788, 2023109140, 2305110548, 2555785748, 2828415508,
    0, 0, 0, 0, 0, 1770271253, 2024026645, 2305045013, 2560897557, 2828415509, 0, 0,
    0, 0, 0, 0, 2024026646, 2319790614, 2560897558, 2824090134, 0, 0, 0, 0,
    0, 0, 0, 2305044775, 2560897319, 2824089895, 0, 0, 0, 0, 0, 0,
    0, 0, 2522095928, 2758091064, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 2822971753, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩

private def seed1_126 : Seed :=
  ⟨⟨[0, 9, 2, 10, 2, 4], 25⟩, [(0,3), (2,3), (4,3), (5,4), (6,1), (8,1), (9,2)], #[
    0, 0, 229403732545, 318490895665, 371924837425, 453239260465, 517918116385, 0, 645642487585, 705774061345, 0, 0,
    0, 0, 0, 0, 517918102690, 0, 645638957170, 705768626290, 0, 0, 0, 318490895635,
    371924837395, 453239260435, 517918204435, 0, 645665419795, 705827467795, 0, 0, 0, 0, 356861375140, 0,
    492454695700, 0, 645607748260, 697807819540, 0, 0, 0, 0, 0, 453239259925, 517916107285, 0,
    645128548885, 705290596885, 0, 0, 0, 0, 0, 0, 492383058070, 0, 654758400790, 705768355990,
    0, 0, 0, 0, 0, 0, 0, 590108248615, 645732249895, 724076605735, 0, 0,
    0, 0, 0, 0, 0, 0, 645638955640, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 705776001385, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 11418358833, 14337745953, 20008293153, 23245505313, 28330709793, 32369885985, 36881779233,
    40358265633, 45254787873, 0, 0, 14337745938, 20008293138, 23245505298, 28330709778, 32369885970, 36881765538, 40358265618, 45254787858,
    0, 0, 0, 20008292883, 23245505043, 28330709523, 32369885715, 36881867283, 40358265363, 45254787603, 0, 0,
    0, 0, 22390796820, 28330578708, 32369881620, 36881765028, 40352903700, 45254783508, 0, 0, 0, 0,
    0, 28330701333, 32369816085, 36879770133, 40974561813, 45254717973, 0, 0, 0, 0, 0, 0,
    32384561686, 36283110166, 40974496278, 44111000086, 0, 0, 0, 0, 0, 0, 0, 36881838375,
    40892641575, 45254717735, 0, 0, 0, 0, 0, 0, 0, 0, 40354062648, 44129522296,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 45185442153, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 647517233, 949376033, 1217811233,
    1486242593, 1770668833, 2023113505, 2305114913, 2555790113, 2828419873, 0, 0, 949376018, 1217811218, 1486242578, 1770668818,
    2023113490, 2305114898, 2555790098, 2828419858, 0, 0, 0, 1217810963, 1486242323, 1770668563, 2023113235, 2305114643,
    2555789843, 2828419603, 0, 0, 0, 0, 1486238228, 1770336788, 2023109140, 2305110548, 2555785748, 2828415508,
    0, 0, 0, 0, 0, 1770271253, 2024026645, 2305045013, 2560897557, 2828415509, 0, 0,
    0, 0, 0, 0, 2024026646, 2319790614, 2560897558, 2824090134, 0, 0, 0, 0,
    0, 0, 0, 2305044775, 2560897319, 2824089895, 0, 0, 0, 0, 0, 0,
    0, 0, 2522095928, 2758091064, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 2822971753, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩

private def seed1_127 : Seed :=
  ⟨⟨[0, 1, 10, 10, 2, 4], 25⟩, [(0,2), (3,3), (4,2), (5,3), (6,1), (8,1), (9,2)], #[
    0, 169808841265, 250272646945, 318723688225, 363518854945, 453238934065, 517918204705, 0, 645665097505, 705774061345, 0, 0,
    250267211890, 318718253170, 363513419890, 0, 517918204690, 0, 645608913010, 705768626290, 0, 0, 0, 0,
    371924800675, 453238920355, 491079115795, 0, 645665419795, 705827467795, 0, 0, 0, 0, 371924800420, 453238920100,
    491079115540, 0, 645648642580, 701532500500, 0, 0, 0, 0, 0, 453238891285, 517917520405, 0,
    645380207125, 705290596885, 0, 0, 0, 0, 0, 0, 490990090390, 0, 654753178390, 705768355990,
    0, 0, 0, 0, 0, 0, 0, 590109880615, 645732249895, 724076605735, 0, 0,
    0, 0, 0, 0, 0, 0, 645665067640, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 705776001385, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 10613052465, 15713326113, 20008293153, 23245505313, 28330709793, 32369885985, 36881867553,
    40358265633, 45254787873, 0, 0, 15713326098, 20008293138, 23245505298, 28330709778, 32369885970, 36881867538, 40358265618, 45254787858,
    0, 0, 0, 20008292883, 23245505043, 28330709523, 32369885715, 36881700003, 40358265363, 45254787603, 0, 0,
    0, 0, 23245500948, 28330643988, 32369881620, 36881699748, 40358261268, 45254783508, 0, 0, 0, 0,
    0, 28324803093, 32369816085, 36881183253, 40341484053, 45254717973, 0, 0, 0, 0, 0, 0,
    32301003286, 36277887766, 40890937878, 44111000086, 0, 0, 0, 0, 0, 0, 0, 36881838375,
    40892641575, 45254717735, 0, 0, 0, 0, 0, 0, 0, 0, 40351386168, 44129522296,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 45185442153, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 647517233, 949376033, 1217811233,
    1486242593, 1770668833, 2023113505, 2305114913, 2555790113, 2828419873, 0, 0, 949376018, 1217811218, 1486242578, 1770668818,
    2023113490, 2305114898, 2555790098, 2828419858, 0, 0, 0, 1217810963, 1486242323, 1770668563, 2023113235, 2305114643,
    2555789843, 2828419603, 0, 0, 0, 0, 1486238228, 1770664468, 2023109140, 2305110548, 2555785748, 2828415508,
    0, 0, 0, 0, 0, 1770664469, 2018128405, 2305045013, 2521444885, 2828415509, 0, 0,
    0, 0, 0, 0, 2018128406, 2236232214, 2554999318, 2824090134, 0, 0, 0, 0,
    0, 0, 0, 2305044775, 2560897319, 2824089895, 0, 0, 0, 0, 0, 0,
    0, 0, 2522095928, 2758091064, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 2822971753, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩

private def seed1_128 : Seed :=
  ⟨⟨[8, 1, 2, 2, 3, 4], 25⟩, [(2,2), (3,2), (4,3), (5,3), (6,2), (8,1), (9,1)], #[
    0, 168916588705, 224800446625, 289224956065, 374269712545, 0, 503637776545, 0, 645410207905, 724075501345, 0, 0,
    225108956530, 289533465970, 0, 453288146290, 503642163730, 0, 645374904850, 693260211250, 0, 0, 0, 298272262675,
    374273051155, 453288154915, 503625386515, 0, 645707106835, 724075639315, 0, 0, 0, 0, 374256273940, 453288089380,
    503356951060, 0, 645707041300, 724074590740, 0, 0, 0, 0, 0, 453288145525, 490757261845, 0,
    645371759125, 692620724005, 0, 0, 0, 0, 0, 0, 503637452950, 0, 655540573990, 692654848150,
    0, 0, 0, 0, 0, 0, 0, 0, 645658091815, 724076605735, 0, 0,
    0, 0, 0, 0, 0, 0, 645374878120, 692619519640, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 723521839465, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 10613052465, 14655378465, 18950345505, 23497949985, 28327625505, 32369885985, 36880733985,
    40925283105, 45254787873, 0, 0, 14655378450, 18950345490, 23497949970, 28327625490, 32369885970, 36880717170, 40925283090, 45254787858,
    0, 0, 0, 18950345235, 23497949715, 28327625235, 32369885715, 36880871955, 40925282835, 45254787603, 0, 0,
    0, 0, 23497945620, 28327621140, 32369881620, 36879823380, 40925278740, 45254783508, 0, 0, 0, 0,
    0, 28327428885, 32369816085, 36880716405, 40336126485, 45254717973, 0, 0, 0, 0, 0, 0,
    31476386326, 37065283366, 40925147670, 45220114966, 0, 0, 0, 0, 0, 0, 0, 36881838375,
    40892641575, 45254717735, 0, 0, 0, 0, 0, 0, 0, 0, 40338137400, 43323322936,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 45185442153, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 647517233, 949376033, 1217811233,
    1486242593, 1770341153, 2023113505, 2305114913, 2557821729, 2826257185, 0, 0, 949376018, 1217811218, 1486242578, 1770341138,
    2023113490, 2305114898, 2557821714, 2826257170, 0, 0, 0, 1217810963, 1486242323, 1770340883, 2023113235, 2305114643,
    2557821459, 2826256915, 0, 0, 0, 0, 1486238228, 1770336788, 2023109140, 2305110548, 2557817364, 2826252820,
    0, 0, 0, 0, 0, 1770271253, 2023109141, 2305045013, 2554737173, 2828415509, 0, 0,
    0, 0, 0, 0, 2018783766, 2270442006, 2555654678, 2824090134, 0, 0, 0, 0,
    0, 0, 0, 2305044775, 2522100007, 2824089895, 0, 0, 0, 0, 0, 0,
    0, 0, 2522095928, 2707767864, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 2822971753, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩

private def seed1_129 : Seed :=
  ⟨⟨[0, 9, 2, 2, 3, 4], 25⟩, [(0,3), (2,3), (3,3), (5,4), (6,2), (8,1), (9,1)], #[
    0, 0, 234489017665, 303208494385, 374375801905, 453289399345, 503642163745, 0, 645374904865, 724075501345, 0, 0,
    0, 0, 0, 0, 503636727970, 0, 645370575010, 724075484530, 0, 0, 0, 303208494355,
    374375801875, 453289399315, 503695581715, 0, 645410628115, 724075639315, 0, 0, 0, 0, 374375801620, 453289399060,
    503427146260, 0, 645142192660, 724074590740, 0, 0, 0, 0, 0, 0, 492454691605, 0,
    645339325045, 697807815445, 0, 0, 0, 0, 0, 0, 503636469910, 0, 655560622870, 697751910550,
    0, 0, 0, 0, 0, 0, 0, 0, 645655661095, 724076605735, 0, 0,
    0, 0, 0, 0, 0, 0, 645370573480, 697752032920, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 723521839465, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 11418358833, 14655378465, 18950345505, 23497949985, 28327625505, 32369885985, 36880733985,
    40925283105, 45254787873, 0, 0, 14655378450, 18950345490, 23497949970, 28327625490, 32369885970, 36880717170, 40925283090, 45254787858,
    0, 0, 0, 18950345235, 23497949715, 28327625235, 32369885715, 36880871955, 40925282835, 45254787603, 0, 0,
    0, 0, 23497945620, 28327621140, 32369881620, 36879823380, 40925278740, 45254783508, 0, 0, 0, 0,
    0, 28330574613, 32369816085, 36880716405, 40336126485, 45254717973, 0, 0, 0, 0, 0, 0,
    31477768726, 37085332246, 40925147670, 45220114966, 0, 0, 0, 0, 0, 0, 0, 36881838375,
    40892641575, 45254717735, 0, 0, 0, 0, 0, 0, 0, 0, 40338137400, 43609637176,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 45185442153, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 713511985, 949376033, 1217811233,
    1486242593, 1770341153, 2023113505, 2305114913, 2557821729, 2826257185, 0, 0, 949376018, 1217811218, 1486242578, 1770341138,
    2023113490, 2305114898, 2557821714, 2826257170, 0, 0, 0, 1217810963, 1486242323, 1770340883, 2023113235, 2305114643,
    2557821459, 2826256915, 0, 0, 0, 0, 1486238228, 1770336788, 2023109140, 2305110548, 2557817364, 2826252820,
    0, 0, 0, 0, 0, 1770271253, 2023109141, 2305045013, 2554737173, 2828415509, 0, 0,
    0, 0, 0, 0, 2018783766, 2270442006, 2555654678, 2824090134, 0, 0, 0, 0,
    0, 0, 0, 2305044775, 2522100007, 2824089895, 0, 0, 0, 0, 0, 0,
    0, 0, 2522095928, 2724544824, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 2822971753, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩

private def seed1_130 : Seed :=
  ⟨⟨[0, 1, 10, 2, 3, 4], 25⟩, [(0,2), (3,2), (4,3), (5,3), (6,2), (8,1), (9,1)], #[
    0, 168919927345, 251413157665, 303208552225, 374273051185, 453290252065, 503695581985, 0, 645410628385, 701850145825, 0, 0,
    251413140850, 303208535410, 0, 453290235250, 503695581970, 0, 645410628370, 701850145810, 0, 0, 0, 298266826915,
    374267615395, 0, 503619950755, 0, 645706893475, 724075639315, 0, 0, 0, 0, 374309692180, 453290324500,
    504281838100, 0, 645713768980, 701850145300, 0, 0, 0, 0, 0, 453290234485, 490810680085, 0,
    645380207125, 701264065045, 0, 0, 0, 0, 0, 0, 503619758230, 0, 655574266390, 701541468310,
    0, 0, 0, 0, 0, 0, 0, 0, 645663437095, 724076605735, 0, 0,
    0, 0, 0, 0, 0, 0, 645410198440, 701244774040, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 723521839465, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 10613052465, 15713326113, 18950345505, 23497949985, 28327625505, 32369885985, 36880733985,
    40925283105, 45254787873, 0, 0, 15713326098, 18950345490, 23497949970, 28327625490, 32369885970, 36880717170, 40925283090, 45254787858,
    0, 0, 0, 18950345235, 23497949715, 28327625235, 32369885715, 36880871955, 40925282835, 45254787603, 0, 0,
    0, 0, 23245500948, 27238478356, 32369881620, 36879823380, 40358261268, 45254783508, 0, 0, 0, 0,
    0, 28330639893, 32369816085, 36880716405, 40341484053, 45254717973, 0, 0, 0, 0, 0, 0,
    31483114006, 37098975766, 40925147670, 45220114966, 0, 0, 0, 0, 0, 0, 0, 36881838375,
    40892641575, 45254717735, 0, 0, 0, 0, 0, 0, 0, 0, 40338137400, 43861352776,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 45185442153, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 647517233, 949376033, 1217811233,
    1486242593, 1770341153, 2023113505, 2305114913, 2557821729, 2826257185, 0, 0, 949376018, 1217811218, 1486242578, 1770341138,
    2023113490, 2305114898, 2557821714, 2826257170, 0, 0, 0, 1217810963, 1486242323, 1770340883, 2023113235, 2305114643,
    2557821459, 2826256915, 0, 0, 0, 0, 1468674580, 1770664468, 1971991060, 2305110548, 2557817364, 2826252820,
    0, 0, 0, 0, 0, 1770664469, 2023109141, 2305045013, 2554737173, 2828415509, 0, 0,
    0, 0, 0, 0, 1971991062, 2270442006, 2555654678, 2824090134, 0, 0, 0, 0,
    0, 0, 0, 2305044775, 2522100007, 2824089895, 0, 0, 0, 0, 0, 0,
    0, 0, 2522095928, 2741313864, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 2822971753, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩

private def seed1_131 : Seed :=
  ⟨⟨[0, 1, 2, 10, 3, 4], 25⟩, [(0,2), (2,2), (4,3), (5,3), (6,2), (8,1), (9,1)], #[
    0, 168956568625, 234489141025, 320132568865, 374309692465, 453291235105, 504281842465, 0, 645713773345, 706145112865, 0, 0,
    234489124210, 320132552050, 0, 453291218290, 504281842450, 0, 645713773330, 706145112850, 0, 0, 0, 320132706835,
    374309692435, 453291373075, 504281842195, 0, 645713773075, 706145112595, 0, 0, 0, 0, 374250838180, 0,
    503351515300, 0, 645706889380, 724074590740, 0, 0, 0, 0, 0, 453291217525, 491396940565, 0,
    645128548885, 705290596885, 0, 0, 0, 0, 0, 0, 503351388310, 0, 655589995030, 705836431510,
    0, 0, 0, 0, 0, 0, 0, 0, 645732249895, 724076605735, 0, 0,
    0, 0, 0, 0, 0, 0, 645141763240, 705271305880, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 723521839465, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 10613052465, 14655378465, 20008293153, 23245505313, 27238482721, 32369885985, 36880733985,
    40358265633, 45254787873, 0, 0, 14655378450, 20008293138, 23245505298, 27238482706, 32369885970, 36880717170, 40358265618, 45254787858,
    0, 0, 0, 20008292883, 23245505043, 27238482451, 32369885715, 36880871955, 40358265363, 45254787603, 0, 0,
    0, 0, 23497945620, 28327621140, 32369881620, 36879823380, 40925278740, 45254783508, 0, 0, 0, 0,
    0, 28330701333, 32369816085, 36880716405, 40974561813, 45254717973, 0, 0, 0, 0, 0, 0,
    31551926806, 37114704406, 40925147670, 45220114966, 0, 0, 0, 0, 0, 0, 0, 36881838375,
    40892641575, 45254717735, 0, 0, 0, 0, 0, 0, 0, 0, 40338137400, 44129788216,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 45185442153, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 647517233, 949376033, 1217811233,
    1468678945, 1770668833, 1971995425, 2305114913, 2557821729, 2826257185, 0, 0, 949376018, 1217811218, 1468678930, 1770668818,
    1971995410, 2305114898, 2557821714, 2826257170, 0, 0, 0, 1217810963, 1468678675, 1770668563, 1971995155, 2305114643,
    2557821459, 2826256915, 0, 0, 0, 0, 1486238228, 1770336788, 2023109140, 2305110548, 2557817364, 2826252820,
    0, 0, 0, 0, 0, 1770271253, 2024026645, 2305045013, 2560897557, 2828415509, 0, 0,
    0, 0, 0, 0, 2024026646, 2270442006, 2560897558, 2824090134, 0, 0, 0, 0,
    0, 0, 0, 2305044775, 2560897319, 2824089895, 0, 0, 0, 0, 0, 0,
    0, 0, 2522095928, 2758091064, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 2822971753, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩

private def seed1_132 : Seed :=
  ⟨⟨[1, 9, 2, 2, 4, 4], 25⟩, [(2,1), (3,1), (4,1), (5,1), (6,1), (7,3), (8,1), (9,1)], #[
    0, 0, 233095864945, 301546906225, 361693225585, 430395925105, 518120887345, 0, 645658092145, 723474011185, 0, 0,
    234432329890, 303150758050, 383933053090, 452384094370, 487012538530, 0, 645657622690, 723457233970, 0, 0, 0, 302149936915,
    362547914515, 430998955795, 518120887315, 593361278275, 645663434515, 723474011155, 0, 0, 0, 0, 358252947220, 426703988500,
    518120887060, 593361278260, 645646657300, 723474010900, 0, 0, 0, 0, 0, 453289382965, 492454691605, 593361122965,
    645378221845, 697807815445, 0, 0, 0, 0, 0, 0, 492454626070, 593361122710, 641083254550, 697807749910,
    0, 0, 0, 0, 0, 0, 0, 593352803095, 645658092055, 724076605975, 0, 0,
    0, 0, 0, 0, 0, 0, 645657621160, 697687430200, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 723473674585, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 11418358833, 14568490785, 18846680865, 22605825825, 26899744545, 32369885985, 37084550193,
    40353629985, 45254787873, 0, 0, 14568490770, 18846680850, 22605825810, 26899744530, 32369885970, 36262466610, 40353629970, 45254787858,
    0, 0, 0, 18884358675, 22659232275, 26937422355, 32369885715, 37084550163, 40353952275, 45254787603, 0, 0,
    0, 0, 22390796820, 26668986900, 32369881620, 37084549908, 40352903700, 45254783508, 0, 0, 0, 0,
    0, 28330574613, 32369816085, 36880721685, 40336126485, 45254717973, 0, 0, 0, 0, 0, 0,
    32368767510, 36863944470, 40067691030, 45253669398, 0, 0, 0, 0, 0, 0, 0, 36881838615,
    40875930135, 45253669399, 0, 0, 0, 0, 0, 0, 0, 0, 40353558840, 43596988728,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 45170762073, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 713643057, 949376033, 1217811233,
    1452819233, 1704477473, 2023047969, 2305114913, 2554745633, 2828354337, 0, 0, 949376018, 1217811218, 1452819218, 1704477458,
    2023047954, 2305114898, 2554745618, 2828354322, 0, 0, 0, 1217810963, 1452818963, 1704477203, 2023047699, 2305114643,
    2554745363, 2828354067, 0, 0, 0, 0, 1452814868, 1704473108, 2023043604, 2305110548, 2553696788, 2828349972,
    0, 0, 0, 0, 0, 1770271253, 2023109141, 2305045013, 2554737173, 2828415509, 0, 0,
    0, 0, 0, 0, 2023043606, 2303996438, 2554671638, 2828349974, 0, 0, 0, 0,
    0, 0, 0, 2303996439, 2522100247, 2828349975, 0, 0, 0, 0, 0, 0,
    0, 0, 2522095928, 2724544824, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 2822971737, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩

private def seed1_133 : Seed :=
  ⟨⟨[1, 10, 2, 2, 4, 4], 25⟩, [(1,3), (2,2), (3,2), (5,3), (6,1), (8,2), (9,1)], #[
    0, 0, 234432407665, 303150835825, 383933130865, 452384172145, 518120887345, 0, 645657700465, 697551829105, 0, 0,
    234432329890, 303150758050, 383933053090, 452384094370, 487012538530, 0, 645657622690, 723457233970, 0, 0, 0, 303150302995,
    383932598035, 452383639315, 518120887315, 0, 645657167635, 697468290835, 0, 0, 0, 0, 383915820820, 452366862100,
    518120887060, 0, 645640390420, 697451513620, 0, 0, 0, 0, 0, 0, 486462294565, 0,
    645371954965, 696915691285, 0, 0, 0, 0, 0, 0, 486461245990, 0, 641076987670, 696914642710,
    0, 0, 0, 0, 0, 0, 0, 593352803095, 645658092055, 724076605975, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 697551827320, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 697466122585, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 11418358833, 14568491553, 18846681633, 22605826593, 26899745313, 32369885985, 37084550193,
    40353630753, 45254787873, 0, 0, 14568490770, 18846680850, 22605825810, 26899744530, 32369885970, 36262466610, 40353629970, 45254787858,
    0, 0, 0, 18884370963, 22659244563, 26937434643, 32369885715, 37084550163, 40353964563, 45254787603, 0, 0,
    0, 0, 22390809108, 26668999188, 32369881620, 37084549908, 40352915988, 45254783508, 0, 0, 0, 0,
    0, 28330574613, 32369816085, 37082044053, 40336138773, 45254717973, 0, 0, 0, 0, 0, 0,
    32368767510, 37082043798, 40067703318, 45253669398, 0, 0, 0, 0, 0, 0, 0, 36881838615,
    40875930135, 45253669399, 0, 0, 0, 0, 0, 0, 0, 0, 40353603960, 43596988728,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 45170762073, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 713643057, 949376033, 1217811233,
    1452819233, 1704477473, 2023047969, 2305114913, 2554745633, 2828354337, 0, 0, 949376018, 1217811218, 1452819218, 1704477458,
    2023047954, 2305114898, 2554745618, 2828354322, 0, 0, 0, 1217810963, 1452818963, 1704477203, 2023047699, 2305114643,
    2554745363, 2828354067, 0, 0, 0, 0, 1452814868, 1704473108, 2023043604, 2305110548, 2553696788, 2828349972,
    0, 0, 0, 0, 0, 1770271253, 2023109141, 2305045013, 2554737173, 2828415509, 0, 0,
    0, 0, 0, 0, 2023043606, 2303996438, 2554671638, 2828349974, 0, 0, 0, 0,
    0, 0, 0, 2303996439, 2522100247, 2828349975, 0, 0, 0, 0, 0, 0,
    0, 0, 2522100008, 2724544824, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 2822971737, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩

private def seed1_134 : Seed :=
  ⟨⟨[1, 2, 10, 2, 4, 4], 25⟩, [(1,2), (2,3), (3,2), (5,3), (6,1), (8,2), (9,1)], #[
    0, 165712996465, 0, 303149852785, 383932147825, 452383189105, 518137664545, 0, 645656717425, 701846792305, 0, 0,
    251374507330, 303151351570, 383933646610, 452384687890, 518137664530, 0, 645658216210, 701763258130, 0, 0, 0, 303149709475,
    383932004515, 452383045795, 487011489955, 0, 645656574115, 723457233955, 0, 0, 0, 0, 383900092180, 452351133460,
    518137664020, 0, 645624661780, 701729703700, 0, 0, 0, 0, 0, 0, 486515712805, 0,
    645356226325, 701193881365, 0, 0, 0, 0, 0, 0, 486498935590, 0, 641061259030, 701192832790,
    0, 0, 0, 0, 0, 0, 0, 593621238295, 645663437335, 724076605975, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 701846790520, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 701760041305, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 10273524273, 15713326113, 18884371233, 22659244833, 26937434913, 32369885985, 37101327393,
    40353964833, 45254787873, 0, 0, 15713326098, 18884371218, 22659244818, 26937434898, 32369885970, 37101327378, 40353964818, 45254787858,
    0, 0, 0, 18829903635, 22589048595, 26882967315, 32369885715, 36262466595, 40353564435, 45254787603, 0, 0,
    0, 0, 23245500948, 27272032788, 32369881620, 37101326868, 40973521428, 45254783508, 0, 0, 0, 0,
    0, 28330639893, 32369816085, 37098755733, 40341484053, 45254717973, 0, 0, 0, 0, 0, 0,
    32368767510, 37098755478, 40073048598, 45253669398, 0, 0, 0, 0, 0, 0, 0, 36881838615,
    40875930135, 45253669399, 0, 0, 0, 0, 0, 0, 0, 0, 40353603960, 43865424168,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 45170762073, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 680940593, 982078497, 1217811233,
    1452819233, 1704477473, 2023047969, 2305114913, 2554745633, 2828354337, 0, 0, 982078482, 1217811218, 1452819218, 1704477458,
    2023047954, 2305114898, 2554745618, 2828354322, 0, 0, 0, 1217810963, 1452818963, 1704477203, 2023047699, 2305114643,
    2554745363, 2828354067, 0, 0, 0, 0, 1502229012, 1770664468, 2023043604, 2305110548, 2560840212, 2828349972,
    0, 0, 0, 0, 0, 1770664469, 2023109141, 2305045013, 2554737173, 2828415509, 0, 0,
    0, 0, 0, 0, 2023043606, 2303996438, 2554671638, 2828349974, 0, 0, 0, 0,
    0, 0, 0, 2303996439, 2522100247, 2828349975, 0, 0, 0, 0, 0, 0,
    0, 0, 2522100008, 2741322024, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 2822971737, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩

private def seed1_135 : Seed :=
  ⟨⟨[1, 9, 2, 4, 4, 4], 25⟩, [(2,1), (3,1), (4,1), (5,1), (6,1), (7,3), (8,1), (9,1)], #[
    0, 0, 233347523185, 301546906225, 370249605745, 434674115185, 518120641585, 0, 645658092145, 723473765425, 0, 0,
    233425696930, 303150758050, 371853457570, 436277967010, 487029250210, 0, 645657622690, 723456988210, 0, 0, 0, 302149936915,
    370600978195, 435025487635, 518120641555, 593361278275, 645657167635, 723473765395, 0, 0, 0, 0, 358252947220, 426703988500,
    518120887060, 593361278260, 645646657300, 723474010900, 0, 0, 0, 0, 0, 426435553045, 518120882965, 593361278005,
    645378221845, 723474006805, 0, 0, 0, 0, 0, 0, 518119834390, 593361212470, 641083254550, 723472958230,
    0, 0, 0, 0, 0, 0, 0, 593348870935, 645658092055, 724076605975, 0, 0,
    0, 0, 0, 0, 0, 0, 645657621160, 697687159960, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 723473740105, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 11418358833, 14584219425, 18846680865, 23140599585, 27167131425, 32369885985, 37084304433,
    40353629985, 45254787873, 0, 0, 14584219410, 18846680850, 23140599570, 27167131410, 32369885970, 36262220850, 40353629970, 45254787858,
    0, 0, 0, 18884358675, 23162548755, 27189080595, 32369885715, 37084304403, 40972473363, 45254787603, 0, 0,
    0, 0, 22390796820, 26668986900, 32369881620, 37084549908, 40352903700, 45254783508, 0, 0, 0, 0,
    0, 26652209685, 32369816085, 37084545813, 40336126485, 45254717973, 0, 0, 0, 0, 0, 0,
    32368767510, 37083497238, 40067691030, 45253669398, 0, 0, 0, 0, 0, 0, 0, 36881838615,
    40859157015, 45253669399, 0, 0, 0, 0, 0, 0, 0, 0, 40353600168, 43592651928,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 45154115913, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 713643057, 949376033, 1180271393,
    1447658273, 1699316513, 2023047969, 2305114913, 2553697313, 2828354337, 0, 0, 949376018, 1180271378, 1447658258, 1699316498,
    2023047954, 2305114898, 2553697298, 2828354322, 0, 0, 0, 1167618579, 1419276819, 1687712275, 2023047699, 2305114643,
    2560775187, 2828354067, 0, 0, 0, 0, 1452814868, 1704473108, 2023043604, 2305110548, 2553696788, 2828349972,
    0, 0, 0, 0, 0, 1687695893, 2022978069, 2305045013, 2553692693, 2828284437, 0, 0,
    0, 0, 0, 0, 2022978070, 2303996438, 2553627158, 2828284438, 0, 0, 0, 0,
    0, 0, 0, 2303996439, 2522100247, 2828284439, 0, 0, 0, 0, 0, 0,
    0, 0, 2504200872, 2723353752, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 2822054217, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩

private def seed1_136 : Seed :=
  ⟨⟨[1, 10, 2, 4, 4, 4], 25⟩, [(1,3), (2,2), (3,2), (4,2), (5,2), (6,1), (8,2), (9,1)], #[
    0, 0, 233425774705, 303150835825, 371853535345, 436278044785, 518120641585, 0, 645657700465, 697482647665, 0, 0,
    233425696930, 303150758050, 371853457570, 436277967010, 487029250210, 0, 645657622690, 723456988210, 0, 0, 0, 303150302995,
    371853002515, 436277511955, 518120641555, 0, 645657167635, 697484019475, 0, 0, 0, 0, 383915820820, 452366862100,
    518120887060, 0, 645640390420, 697451513620, 0, 0, 0, 0, 0, 452098426645, 518120882965, 0,
    645371954965, 697450465045, 0, 0, 0, 0, 0, 0, 518119834390, 0, 641076987670, 697182029590,
    0, 0, 0, 0, 0, 0, 0, 593348870935, 645658092055, 724076605975, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 697488912760, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 697482899785, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 11418358833, 14584220193, 18846681633, 23140600353, 27167132193, 32369885985, 37084304433,
    40353630753, 45254787873, 0, 0, 14584219410, 18846680850, 23140599570, 27167131410, 32369885970, 36262220850, 40353629970, 45254787858,
    0, 0, 0, 18884370963, 23162561043, 27189092883, 32369885715, 37084304403, 40972473363, 45254787603, 0, 0,
    0, 0, 22390809108, 26668999188, 32369881620, 37084549908, 40352915988, 45254783508, 0, 0, 0, 0,
    0, 26652221973, 32369816085, 37084545813, 40336138773, 45254717973, 0, 0, 0, 0, 0, 0,
    32368767510, 37083497238, 40067703318, 45253669398, 0, 0, 0, 0, 0, 0, 0, 36881838615,
    40859157015, 45253669399, 0, 0, 0, 0, 0, 0, 0, 0, 40353603960, 43593056568,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 45154115913, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 713643057, 949376033, 1180271393,
    1447658273, 1699316513, 2023047969, 2305114913, 2553697313, 2828354337, 0, 0, 949376018, 1180271378, 1447658258, 1699316498,
    2023047954, 2305114898, 2553697298, 2828354322, 0, 0, 0, 1180271123, 1447658003, 1699316243, 2023047699, 2305114643,
    2560775187, 2828354067, 0, 0, 0, 0, 1452814868, 1704473108, 2023043604, 2305110548, 2553696788, 2828349972,
    0, 0, 0, 0, 0, 1687695893, 2022978069, 2305045013, 2553692693, 2828284437, 0, 0,
    0, 0, 0, 0, 2022978070, 2303996438, 2553627158, 2828284438, 0, 0, 0, 0,
    0, 0, 0, 2303996439, 2522100247, 2828284439, 0, 0, 0, 0, 0, 0,
    0, 0, 2522100008, 2723758392, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 2822054217, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩

private def seed1_137 : Seed :=
  ⟨⟨[1, 9, 4, 4, 4, 4], 25⟩, [(2,1), (3,1), (4,1), (5,1), (6,1), (7,3), (8,1), (9,1)], #[
    0, 0, 233347523185, 302050222705, 370501263985, 434925773425, 518120641585, 0, 645657700465, 723473765425, 0, 0,
    233425696930, 302144125090, 370595166370, 435019675810, 487030233250, 0, 645657622690, 723456988210, 0, 0, 0, 302149936915,
    370600978195, 435025487635, 518120641555, 593361278275, 645657167635, 723473765395, 0, 0, 0, 0, 370332542740, 434757052180,
    518120641300, 593361278260, 645640390420, 723473765140, 0, 0, 0, 0, 0, 430462084885, 518120575765, 593361278005,
    645371954965, 723473699605, 0, 0, 0, 0, 0, 0, 518119527190, 593361212470, 641076987670, 723472651030,
    0, 0, 0, 0, 0, 0, 0, 593348870935, 655559574295, 724076605975, 0, 0,
    0, 0, 0, 0, 0, 0, 645657621160, 697687163800, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 723473744185, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 11418358833, 14584219425, 18878138145, 23156328225, 27182860065, 32369885985, 37084304433,
    40972473393, 45254787873, 0, 0, 14584219410, 18878138130, 23156328210, 27182860050, 32369885970, 36262220850, 40921093170, 45254787858,
    0, 0, 0, 18884358675, 23162548755, 27189080595, 32369885715, 37084304403, 40972473363, 45254787603, 0, 0,
    0, 0, 23145771540, 27172303380, 32369881620, 37084304148, 40972473108, 45254783508, 0, 0, 0, 0,
    0, 26903867925, 32369816085, 37084238613, 40972469013, 45254717973, 0, 0, 0, 0, 0, 0,
    32368767510, 37083190038, 40972403478, 45253669398, 0, 0, 0, 0, 0, 0, 0, 36881838615,
    40972403479, 45253669399, 0, 0, 0, 0, 0, 0, 0, 0, 40353600168, 43592717208,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 45217038649, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 713643057, 894011169, 1161398049,
    1413056289, 1681491745, 2023047969, 2305114913, 2560775217, 2828354337, 0, 0, 894011154, 1161398034, 1413056274, 1681491730,
    2023047954, 2305114898, 2557563954, 2828354322, 0, 0, 0, 1167618579, 1419276819, 1687712275, 2023047699, 2305114643,
    2560775187, 2828354067, 0, 0, 0, 0, 1402499604, 1670935060, 2023043604, 2305110548, 2560774932, 2828349972,
    0, 0, 0, 0, 0, 1670935061, 2022978069, 2305045013, 2560770837, 2828284437, 0, 0,
    0, 0, 0, 0, 2022978070, 2303996438, 2560770838, 2828284438, 0, 0, 0, 0,
    0, 0, 0, 2303996439, 2522100247, 2828284439, 0, 0, 0, 0, 0, 0,
    0, 0, 2504200872, 2723419032, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 2826060089, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩

private def seed1_138 : Seed :=
  ⟨⟨[1, 10, 4, 4, 4, 4], 25⟩, [(1,3), (2,2), (3,2), (4,2), (5,2), (6,1), (8,2), (9,1)], #[
    0, 0, 233425774705, 302144202865, 370595244145, 435019753585, 518120641585, 0, 645657700465, 697483630705, 0, 0,
    233425696930, 302144125090, 370595166370, 435019675810, 487030233250, 0, 645657622690, 723456988210, 0, 0, 0, 303150302995,
    371853002515, 436277511955, 518120641555, 0, 645657167635, 697484019475, 0, 0, 0, 0, 371836225300, 436260734740,
    518120641300, 0, 645640390420, 697482970900, 0, 0, 0, 0, 0, 431965767445, 518120575765, 0,
    645371954965, 697466193685, 0, 0, 0, 0, 0, 0, 518119527190, 0, 641076987670, 697197758230,
    0, 0, 0, 0, 0, 0, 0, 593348870935, 655559574295, 724076605975, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 697488912760, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 723456967225, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 11418358833, 14584220193, 18878138913, 23156328993, 27182860833, 32369885985, 37084304433,
    40972473393, 45254787873, 0, 0, 14584219410, 18878138130, 23156328210, 27182860050, 32369885970, 36262220850, 40921093170, 45254787858,
    0, 0, 0, 18884370963, 23162561043, 27189092883, 32369885715, 37084304403, 40972473363, 45254787603, 0, 0,
    0, 0, 23145783828, 27172315668, 32369881620, 37084304148, 40972473108, 45254783508, 0, 0, 0, 0,
    0, 26903880213, 32369816085, 37084238613, 40972469013, 45254717973, 0, 0, 0, 0, 0, 0,
    32368767510, 37083190038, 40972403478, 45253669398, 0, 0, 0, 0, 0, 0, 0, 36881838615,
    40972403479, 45253669399, 0, 0, 0, 0, 0, 0, 0, 0, 40353603960, 43592717208,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 45137346873, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 713643057, 911513633, 1179883553,
    1447270433, 1698928673, 2023047969, 2305114913, 2560775217, 2828354337, 0, 0, 894011154, 1161398034, 1413056274, 1681491730,
    2023047954, 2305114898, 2557563954, 2828354322, 0, 0, 0, 1180271123, 1447658003, 1699316243, 2023047699, 2305114643,
    2560775187, 2828354067, 0, 0, 0, 0, 1446609428, 1698267668, 2023043604, 2305110548, 2560774932, 2828349972,
    0, 0, 0, 0, 0, 1681490453, 2022978069, 2305045013, 2560770837, 2828284437, 0, 0,
    0, 0, 0, 0, 2022978070, 2303996438, 2560770838, 2828284438, 0, 0, 0, 0,
    0, 0, 0, 2303996439, 2522100247, 2828284439, 0, 0, 0, 0, 0, 0,
    0, 0, 2522100008, 2723419032, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 2821013817, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩

private def seed1_139 : Seed :=
  ⟨⟨[1, 12, 4, 4, 4, 4], 25⟩, [(1,3), (2,2), (3,2), (4,2), (5,2), (6,1), (8,2), (9,1)], #[
    0, 0, 233425774705, 302144202865, 370595244145, 435019753585, 518120641585, 0, 645657700465, 697483630705, 0, 0,
    233425696930, 302144125090, 370595166370, 435019675810, 487030233250, 0, 645657622690, 723456988210, 0, 0, 0, 302143670035,
    370594711315, 435019220755, 518120641555, 0, 645657167635, 697484019475, 0, 0, 0, 0, 370326275860, 434750785300,
    518120641300, 0, 645640390420, 697482970900, 0, 0, 0, 0, 0, 430455818005, 518120575765, 0,
    645371954965, 697466193685, 0, 0, 0, 0, 0, 0, 518119527190, 0, 641076987670, 697197758230,
    0, 0, 0, 0, 0, 0, 0, 593348870935, 655559574295, 724076605975, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 697488912760, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 723456967465, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 11418358833, 14584220193, 18878138913, 23156328993, 27182860833, 32369885985, 37084304433,
    40972473393, 45254787873, 0, 0, 14584219410, 18878138130, 23156328210, 27182860050, 32369885970, 36262220850, 40921093170, 45254787858,
    0, 0, 0, 18884370963, 23162561043, 27189092883, 32369885715, 37084304403, 40972473363, 45254787603, 0, 0,
    0, 0, 23145783828, 27172315668, 32369881620, 37084304148, 40972473108, 45254783508, 0, 0, 0, 0,
    0, 26903880213, 32369816085, 37084238613, 40972469013, 45254717973, 0, 0, 0, 0, 0, 0,
    32368767510, 37083190038, 40972403478, 45253669398, 0, 0, 0, 0, 0, 0, 0, 36881838615,
    40972403479, 45253669399, 0, 0, 0, 0, 0, 0, 0, 0, 40353600168, 43592717208,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 45215990569, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 713643057, 894011937, 1161398817,
    1413057057, 1681492513, 2023047969, 2305114913, 2560775217, 2828354337, 0, 0, 894011154, 1161398034, 1413056274, 1681491730,
    2023047954, 2305114898, 2557563954, 2828354322, 0, 0, 0, 1167630867, 1419289107, 1687724563, 2023047699, 2305114643,
    2560775187, 2828354067, 0, 0, 0, 0, 1402511892, 1670947348, 2023043604, 2305110548, 2560774932, 2828349972,
    0, 0, 0, 0, 0, 1670947349, 2022978069, 2305045013, 2560770837, 2828284437, 0, 0,
    0, 0, 0, 0, 2022978070, 2303996438, 2560770838, 2828284438, 0, 0, 0, 0,
    0, 0, 0, 2303996439, 2522100247, 2828284439, 0, 0, 0, 0, 0, 0,
    0, 0, 2504200872, 2723419032, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 2825995049, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩

private def seed1_140 : Seed :=
  ⟨⟨[1, 2, 10, 4, 4, 4], 25⟩, [(1,2), (2,3), (3,2), (4,2), (5,2), (6,1), (8,2), (9,1)], #[
    0, 164706363505, 0, 303149852785, 371852552305, 436277061745, 518137418785, 0, 645656717425, 701776566385, 0, 0,
    251374507330, 303151351570, 371854051090, 436278560530, 518137418770, 0, 645658216210, 701778986770, 0, 0, 0, 303149709475,
    371852408995, 436276918435, 487028201635, 0, 645656574115, 723456988195, 0, 0, 0, 0, 383900092180, 452351133460,
    518137664020, 0, 645624661780, 701729703700, 0, 0, 0, 0, 0, 452082698005, 518137659925, 0,
    645356226325, 701728655125, 0, 0, 0, 0, 0, 0, 518136611350, 0, 641061259030, 701460219670,
    0, 0, 0, 0, 0, 0, 0, 593617306135, 655576351255, 724076605975, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 701783875960, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 701776818505, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 10289252913, 15713326113, 18884371233, 23162561313, 27189093153, 32369885985, 37101081633,
    40973521953, 45254787873, 0, 0, 15713326098, 18884371218, 23162561298, 27189093138, 32369885970, 37101081618, 40973521938, 45254787858,
    0, 0, 0, 18829903635, 23123822355, 27150354195, 32369885715, 36262220835, 40353564435, 45254787603, 0, 0,
    0, 0, 23245500948, 27272032788, 32369881620, 37101326868, 40973521428, 45254783508, 0, 0, 0, 0,
    0, 27003597333, 32369816085, 37101322773, 40973517333, 45254717973, 0, 0, 0, 0, 0, 0,
    32368767510, 37100274198, 40973451798, 45253669398, 0, 0, 0, 0, 0, 0, 0, 36881838615,
    40973451799, 45253669399, 0, 0, 0, 0, 0, 0, 0, 0, 40353603960, 43861492008,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 45154115913, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 680940593, 982078497, 1180271393,
    1447658273, 1699316513, 2023047969, 2305114913, 2560840737, 2828354337, 0, 0, 982078482, 1180271378, 1447658258, 1699316498,
    2023047954, 2305114898, 2560840722, 2828354322, 0, 0, 0, 1180271123, 1447658003, 1699316243, 2023047699, 2305114643,
    2552648723, 2828354067, 0, 0, 0, 0, 1502229012, 1770664468, 2023043604, 2305110548, 2560840212, 2828349972,
    0, 0, 0, 0, 0, 1770664469, 2022978069, 2305045013, 2560836117, 2828284437, 0, 0,
    0, 0, 0, 0, 2022978070, 2303996438, 2560836118, 2828284438, 0, 0, 0, 0,
    0, 0, 0, 2303996439, 2522100247, 2828284439, 0, 0, 0, 0, 0, 0,
    0, 0, 2522100008, 2740535592, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 2822054217, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩

private def seed1_141 : Seed :=
  ⟨⟨[1, 2, 12, 4, 4, 4], 25⟩, [(1,2), (2,3), (3,2), (4,2), (5,2), (6,1), (8,2), (9,1)], #[
    0, 164706363505, 0, 303149852785, 371852552305, 436277061745, 518137418785, 0, 645656717425, 701776566385, 0, 0,
    251374507330, 302144718610, 370595759890, 435020269330, 518137418770, 0, 645658216210, 701778986770, 0, 0, 0, 303149709475,
    371852408995, 436276918435, 487028201635, 0, 645656574115, 723456988195, 0, 0, 0, 0, 353952761620, 422403802900,
    518137664020, 0, 645624661780, 701729703700, 0, 0, 0, 0, 0, 422135367445, 518137659925, 0,
    645356226325, 701728655125, 0, 0, 0, 0, 0, 0, 518136611350, 0, 641061259030, 701460219670,
    0, 0, 0, 0, 0, 0, 0, 593617306135, 655576351255, 724076605975, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 701783875960, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 723456967225, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 10289252913, 15713326113, 18884371233, 23162561313, 27189093153, 32369885985, 37101081633,
    40973521953, 45254787873, 0, 0, 15713326098, 18884371218, 23162561298, 27189093138, 32369885970, 37101081618, 40973521938, 45254787858,
    0, 0, 0, 18829903635, 23123822355, 27150354195, 32369885715, 36262220835, 40353564435, 45254787603, 0, 0,
    0, 0, 23245500948, 27272032788, 32369881620, 37101326868, 40973521428, 45254783508, 0, 0, 0, 0,
    0, 27003597333, 32369816085, 37101322773, 40973517333, 45254717973, 0, 0, 0, 0, 0, 0,
    32368767510, 37100274198, 40973451798, 45253669398, 0, 0, 0, 0, 0, 0, 0, 36881838615,
    40973451799, 45253669399, 0, 0, 0, 0, 0, 0, 0, 0, 40353603960, 43861021848,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 45137346873, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 680940593, 982078497, 1167631137,
    1419289377, 1687724833, 2023047969, 2305114913, 2560840737, 2828354337, 0, 0, 982078482, 1167631122, 1419289362, 1687724818,
    2023047954, 2305114898, 2560840722, 2828354322, 0, 0, 0, 1180271123, 1447658003, 1699316243, 2023047699, 2305114643,
    2552648723, 2828354067, 0, 0, 0, 0, 1502229012, 1770664468, 2023043604, 2305110548, 2560840212, 2828349972,
    0, 0, 0, 0, 0, 1770664469, 2022978069, 2305045013, 2560836117, 2828284437, 0, 0,
    0, 0, 0, 0, 2022978070, 2303996438, 2560836118, 2828284438, 0, 0, 0, 0,
    0, 0, 0, 2303996439, 2522100247, 2828284439, 0, 0, 0, 0, 0, 0,
    0, 0, 2522100008, 2740065432, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 2821013817, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩

private def seed1_142 : Seed :=
  ⟨⟨[1, 4, 12, 4, 4, 4], 25⟩, [(1,2), (2,3), (3,2), (4,2), (5,2), (6,1), (8,2), (9,1)], #[
    0, 164706363505, 0, 302143219825, 370594261105, 435018770545, 518137418785, 0, 645656717425, 701778532465, 0, 0,
    251374507330, 302144718610, 370595759890, 435020269330, 518137418770, 0, 645658216210, 701778986770, 0, 0, 0, 302143076515,
    370594117795, 435018627235, 487030167715, 0, 645656574115, 723456988195, 0, 0, 0, 0, 370058888980, 434483398420,
    518137418260, 0, 645624661780, 701776889620, 0, 0, 0, 0, 0, 430188431125, 518137352725, 0,
    645356226325, 701760112405, 0, 0, 0, 0, 0, 0, 518136304150, 0, 641061259030, 701491676950,
    0, 0, 0, 0, 0, 0, 0, 593617306135, 655576351255, 724076605975, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 701783875960, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 723456967465, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 10289252913, 15713326113, 18884371233, 23162561313, 27189093153, 32369885985, 37101081633,
    40973521953, 45254787873, 0, 0, 15713326098, 18884371218, 23162561298, 27189093138, 32369885970, 37101081618, 40973521938, 45254787858,
    0, 0, 0, 18877089555, 23155279635, 27181811475, 32369885715, 36262220835, 40921093155, 45254787603, 0, 0,
    0, 0, 23146828308, 27173360148, 32383537684, 37101081108, 40973521428, 45254783508, 0, 0, 0, 0,
    0, 26904924693, 32383472149, 37101015573, 40973517333, 45254717973, 0, 0, 0, 0, 0, 0,
    32383472150, 37099966998, 40973451798, 45253669398, 0, 0, 0, 0, 0, 0, 0, 36881838615,
    40973451799, 45253669399, 0, 0, 0, 0, 0, 0, 0, 0, 40353534888, 43861152408,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 45215990569, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 625576497, 982078497, 1167631137,
    1419289377, 1687724833, 2023047969, 2305114913, 2560840737, 2828354337, 0, 0, 982078482, 1167631122, 1419289362, 1687724818,
    2023047954, 2305114898, 2560840722, 2828354322, 0, 0, 0, 1160349459, 1412007699, 1680443155, 2023047699, 2305114643,
    2557563939, 2828354067, 0, 0, 0, 0, 1403556372, 1671991828, 2023985684, 2318766612, 2560840212, 2741342740,
    0, 0, 0, 0, 0, 1671991829, 2023985685, 2318701077, 2560836117, 2741277205, 0, 0,
    0, 0, 0, 0, 2023985686, 2318701078, 2560836118, 2740228630, 0, 0, 0, 0,
    0, 0, 0, 2303996439, 2522100247, 2828284439, 0, 0, 0, 0, 0, 0,
    0, 0, 2504135592, 2740195992, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 2741322025, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩

private def seed1_143 : Seed :=
  ⟨⟨[1, 2, 2, 10, 4, 4], 25⟩, [(1,2), (2,2), (3,3), (5,3), (6,1), (8,2), (9,1)], #[
    0, 165712013425, 234430441585, 0, 383915436145, 452366477425, 518154441505, 0, 645640005745, 706141694065, 0, 0,
    234432923410, 320093984050, 383917917970, 452368959250, 518154441490, 0, 645642487570, 706041448210, 0, 0, 0, 320093984035,
    383901140755, 452352182035, 518154441235, 0, 645625710355, 706024670995, 0, 0, 0, 0, 383915227300, 452366268580,
    486994712740, 0, 645639796900, 723457233700, 0, 0, 0, 0, 0, 0, 487101973285, 0,
    645088839445, 705220413205, 0, 0, 0, 0, 0, 0, 486833537830, 0, 640793872150, 705219364630,
    0, 0, 0, 0, 0, 0, 0, 593889669655, 655593124375, 724076605975, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 706141692280, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 706038231385, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 10294436913, 14589404193, 20008293153, 23245505313, 27272037153, 32369885985, 37118104353,
    40974570273, 45254787873, 0, 0, 14589404178, 20008293138, 23245505298, 27272037138, 32369885970, 37118104338, 40974570258, 45254787858,
    0, 0, 0, 20008292883, 23245505043, 27272036883, 32369885715, 37118104083, 40974570003, 45254787603, 0, 0,
    0, 0, 22320613140, 26614531860, 32369881620, 36262466340, 40352515860, 45254783508, 0, 0, 0, 0,
    0, 28330701333, 32369816085, 37114484373, 40974561813, 45254717973, 0, 0, 0, 0, 0, 0,
    32368767510, 37114484118, 40974496278, 45253669398, 0, 0, 0, 0, 0, 0, 0, 36881838615,
    40974496279, 45253669399, 0, 0, 0, 0, 0, 0, 0, 0, 40353603960, 44133855528,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 45170762073, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 680940593, 949376033, 1250513697,
    1502233377, 1770668833, 2023047969, 2305114913, 2560906017, 2828354337, 0, 0, 949376018, 1250513682, 1502233362, 1770668818,
    2023047954, 2305114898, 2560906002, 2828354322, 0, 0, 0, 1250513427, 1502233107, 1770668563, 2023047699, 2305114643,
    2560905747, 2828354067, 0, 0, 0, 0, 1452814868, 1704473108, 2023043604, 2305110548, 2553696788, 2828349972,
    0, 0, 0, 0, 0, 1770271253, 2024026645, 2305045013, 2560897557, 2828415509, 0, 0,
    0, 0, 0, 0, 2024026646, 2303996438, 2560897558, 2828349974, 0, 0, 0, 0,
    0, 0, 0, 2303996439, 2560897559, 2828349975, 0, 0, 0, 0, 0, 0,
    0, 0, 2522100008, 2758095144, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 2822971737, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩

private def seed1_144 : Seed :=
  ⟨⟨[1, 2, 2, 12, 4, 4], 25⟩, [(1,2), (2,2), (3,3), (4,2), (5,2), (6,1), (8,2), (9,1)], #[
    0, 165712013425, 234430441585, 0, 383915436145, 452366477425, 518154441505, 0, 645640005745, 706038044785, 0, 0,
    233426290450, 320093984050, 358248777490, 426699818770, 518154441490, 0, 645642487570, 706041448210, 0, 0, 0, 320093984035,
    353953810195, 422404851475, 518154441235, 0, 645625710355, 706024670995, 0, 0, 0, 0, 383915227300, 452366268580,
    486994712740, 0, 645639796900, 723457233700, 0, 0, 0, 0, 0, 452221932325, 518157382165, 0,
    645088839445, 705220413205, 0, 0, 0, 0, 0, 0, 518157316630, 0, 640793872150, 705219364630,
    0, 0, 0, 0, 0, 0, 0, 593889669655, 655593124375, 724076605975, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 706141692280, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 723456963145, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 10294436913, 14589404193, 20008293153, 23245505313, 27272037153, 32369885985, 37118104353,
    40974570273, 45254787873, 0, 0, 14589404178, 20008293138, 23245505298, 27272037138, 32369885970, 37118104338, 40974570258, 45254787858,
    0, 0, 0, 20008292883, 23245505043, 27272036883, 32369885715, 37118104083, 40974570003, 45254787603, 0, 0,
    0, 0, 22320613140, 26614531860, 32369881620, 36262466340, 40352515860, 45254783508, 0, 0, 0, 0,
    0, 28330701333, 32369816085, 37121045013, 40974561813, 45254717973, 0, 0, 0, 0, 0, 0,
    32368767510, 37120979478, 40974496278, 45253669398, 0, 0, 0, 0, 0, 0, 0, 36881838615,
    40974496279, 45253669399, 0, 0, 0, 0, 0, 0, 0, 0, 40353603960, 44133855528,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 45154115913, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 680940593, 949376033, 1250513697,
    1502233377, 1770668833, 2023047969, 2305114913, 2560906017, 2828354337, 0, 0, 949376018, 1250513682, 1502233362, 1770668818,
    2023047954, 2305114898, 2560906002, 2828354322, 0, 0, 0, 1250513427, 1502233107, 1770668563, 2023047699, 2305114643,
    2560905747, 2828354067, 0, 0, 0, 0, 1452814868, 1704473108, 2023043604, 2305110548, 2553696788, 2828349972,
    0, 0, 0, 0, 0, 1687695893, 2022978069, 2305045013, 2560897557, 2828284437, 0, 0,
    0, 0, 0, 0, 2022978070, 2303996438, 2560897558, 2828284438, 0, 0, 0, 0,
    0, 0, 0, 2303996439, 2560897559, 2828284439, 0, 0, 0, 0, 0, 0,
    0, 0, 2522100008, 2761240872, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 2822054217, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩

private def seed1_145 : Seed :=
  ⟨⟨[1, 2, 4, 12, 4, 4], 25⟩, [(1,2), (2,2), (3,3), (4,2), (5,2), (6,1), (8,2), (9,1)], #[
    0, 164705380465, 234430441585, 0, 371835840625, 436260350065, 518154195745, 0, 645640005745, 706071468145, 0, 0,
    233426290450, 320093984050, 370328373010, 434752882450, 518154195730, 0, 645642487570, 706072905490, 0, 0, 0, 320093984035,
    353953810195, 422404851475, 518154441235, 0, 645625710355, 706024670995, 0, 0, 0, 0, 371835631780, 436260141220,
    487028136100, 0, 645639796900, 723456987940, 0, 0, 0, 0, 0, 421867980565, 518154433045, 0,
    645088839445, 706022573845, 0, 0, 0, 0, 0, 0, 518153384470, 0, 640793872150, 705754138390,
    0, 0, 0, 0, 0, 0, 0, 593885737495, 655593124375, 724076605975, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 706078777720, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 706071785785, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 10294436913, 14589404193, 20008293153, 23163605793, 27190137633, 32384586529, 37117858593,
    40974570273, 45254787873, 0, 0, 14589404178, 20008293138, 23163605778, 27190137618, 32384586514, 37117858578, 40974570258, 45254787858,
    0, 0, 0, 20008292883, 23245505043, 27272036883, 32369885715, 37118104083, 40974570003, 45254787603, 0, 0,
    0, 0, 23122773780, 27149305620, 32369881620, 36262220580, 40352515860, 45254783508, 0, 0, 0, 0,
    0, 27020309013, 32384823829, 37118095893, 40974561813, 45254717973, 0, 0, 0, 0, 0, 0,
    32384823830, 37117047318, 40974496278, 45253669398, 0, 0, 0, 0, 0, 0, 0, 37117047319,
    40974496279, 44129923607, 0, 0, 0, 0, 0, 0, 0, 0, 40353603960, 44129457048,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 45137346873, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 680940593, 899195937, 1250513697,
    1420333857, 1688769313, 2024051489, 2319815457, 2560906017, 2758120225, 0, 0, 899195922, 1250513682, 1420333842, 1688769298,
    2024051474, 2319815442, 2560906002, 2758120210, 0, 0, 0, 1250513427, 1502233107, 1770668563, 2023047699, 2305114643,
    2560905747, 2828354067, 0, 0, 0, 0, 1446609428, 1698267668, 2023043604, 2305110548, 2552648468, 2828349972,
    0, 0, 0, 0, 0, 1770668565, 2022978069, 2320052757, 2560897557, 2758357525, 0, 0,
    0, 0, 0, 0, 2022978070, 2320052758, 2560897558, 2757308950, 0, 0, 0, 0,
    0, 0, 0, 2320052759, 2560897559, 2757308951, 0, 0, 0, 0, 0, 0,
    0, 0, 2522100008, 2756842392, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 2758091065, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩

private def seed1_146 : Seed :=
  ⟨⟨[1, 4, 4, 12, 4, 4], 25⟩, [(1,2), (2,2), (3,3), (4,2), (5,2), (6,1), (8,2), (9,1)], #[
    0, 164705380465, 233423808625, 0, 370325891185, 434750400625, 518154195745, 0, 645640005745, 706072451185, 0, 0,
    233426290450, 320093984050, 370328373010, 434752882450, 518154195730, 0, 645642487570, 706072905490, 0, 0, 0, 320093984035,
    370059937555, 434484446995, 518154195475, 0, 645625710355, 706071856915, 0, 0, 0, 0, 370325682340, 434750191780,
    487029119140, 0, 645639796900, 723456987940, 0, 0, 0, 0, 0, 425894512405, 518154064405, 0,
    645088839445, 706038302485, 0, 0, 0, 0, 0, 0, 518153015830, 0, 640793872150, 705769867030,
    0, 0, 0, 0, 0, 0, 0, 593885737495, 655593124375, 724076605975, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 706078777720, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 723456967465, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 10294436913, 14589404193, 20008293153, 23163605793, 27190137633, 32384586529, 37117858593,
    40974570273, 45254787873, 0, 0, 14589404178, 20008293138, 23163605778, 27190137618, 32384586514, 37117858578, 40974570258, 45254787858,
    0, 0, 0, 20008292883, 23163605523, 27190137363, 32384586259, 37117858323, 40974570003, 45254787603, 0, 0,
    0, 0, 23138502420, 27165034260, 32369881620, 36262220580, 40921092900, 45254783508, 0, 0, 0, 0,
    0, 26653266453, 32384455189, 37117727253, 40974561813, 45254717973, 0, 0, 0, 0, 0, 0,
    32384455190, 37116678678, 40974496278, 45253669398, 0, 0, 0, 0, 0, 0, 0, 37117047319,
    40974496279, 44129923607, 0, 0, 0, 0, 0, 0, 0, 0, 40352486568, 44129522328,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 45215990569, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 630760497, 899195937, 1250513697,
    1420333857, 1688769313, 2024051489, 2319815457, 2560906017, 2758120225, 0, 0, 899195922, 1250513682, 1420333842, 1688769298,
    2024051474, 2319815442, 2560906002, 2758120210, 0, 0, 0, 1250513427, 1420333587, 1688769043, 2024051219, 2319815187,
    2560905747, 2758119955, 0, 0, 0, 0, 1395230484, 1663665940, 2023043604, 2305110548, 2557563684, 2828349972,
    0, 0, 0, 0, 0, 1688769045, 2024051221, 2319684117, 2560897557, 2757988885, 0, 0,
    0, 0, 0, 0, 2024051222, 2319684118, 2560897558, 2756940310, 0, 0, 0, 0,
    0, 0, 0, 2320052759, 2560897559, 2757308951, 0, 0, 0, 0, 0, 0,
    0, 0, 2503087272, 2756907672, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 2758095145, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩

private def seed1_147 : Seed :=
  ⟨⟨[1, 1, 2, 2, 10, 4], 25⟩, [(1,3), (2,2), (3,2), (5,3), (6,2), (8,1), (9,1)], #[
    0, 0, 234489201265, 303208673905, 388852101745, 453292339825, 491396944945, 0, 645375100705, 709800593185, 0, 0,
    234489201010, 303208673650, 388852101490, 453292339570, 487101977650, 0, 645375100690, 709800593170, 0, 0, 0, 303208670995,
    388852098835, 453292336915, 491396944915, 0, 645413761555, 709853999635, 0, 0, 0, 0, 388852033300, 453292271380,
    491396944660, 0, 645145326100, 709585564180, 0, 0, 0, 0, 0, 0, 490751826085, 0,
    645359810725, 724075489045, 0, 0, 0, 0, 0, 0, 490751764630, 0, 655607670550, 709784320150,
    0, 0, 0, 0, 0, 0, 0, 0, 655609836055, 724076605975, 0, 0,
    0, 0, 0, 0, 0, 0, 645371729320, 709796239000, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 709802533225, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 10613052465, 14655575073, 18950542113, 24303256353, 28330771233, 32369885985, 36881838705,
    40975614753, 45254787873, 0, 0, 14655575058, 18950542098, 24303256338, 28330771218, 32369885970, 36881838450, 40975614738, 45254787858,
    0, 0, 0, 18950541843, 24303256083, 28330770963, 32369885715, 36881835795, 40975614483, 45254787603, 0, 0,
    0, 0, 24303251988, 28330766868, 32369881620, 36881770260, 40975610388, 45254783508, 0, 0, 0, 0,
    0, 28327428885, 32369816085, 36880721685, 40336126485, 45254717973, 0, 0, 0, 0, 0, 0,
    32385544726, 37132379926, 40975479318, 44362658326, 0, 0, 0, 0, 0, 0, 0, 36881838615,
    40975479319, 45254717975, 0, 0, 0, 0, 0, 0, 0, 0, 40353558840, 44396867896,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 45185442153, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 663376945, 949376033, 1217811233,
    1486242593, 1770341153, 2024096545, 2305114913, 2560967457, 2828419873, 0, 0, 949376018, 1217811218, 1486242578, 1770341138,
    2024096530, 2305114898, 2560967442, 2828419858, 0, 0, 0, 1217810963, 1486242323, 1770340883, 2024096275, 2305114643,
    2560967187, 2828419603, 0, 0, 0, 0, 1486238228, 1770336788, 2024092180, 2305110548, 2560963092, 2828415508,
    0, 0, 0, 0, 0, 1770271253, 2023109141, 2305045013, 2554737173, 2828415509, 0, 0,
    0, 0, 0, 0, 2018783766, 2320773654, 2555654678, 2824090134, 0, 0, 0, 0,
    0, 0, 0, 2320773655, 2522100247, 2824090135, 0, 0, 0, 0, 0, 0,
    0, 0, 2522095928, 2774802744, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 2772640105, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩

private def seed1_148 : Seed :=
  ⟨⟨[8, 1, 2, 2, 10, 4], 25⟩, [(2,2), (3,2), (4,3), (5,3), (6,1), (8,1), (9,2)], #[
    0, 169808770465, 225108764065, 289533273505, 0, 453238863265, 491396944945, 0, 645375100705, 709800593185, 0, 0,
    224849729650, 289274239090, 386886178930, 0, 517917071890, 0, 645413288050, 709795158130, 0, 0, 0, 303205341715,
    386889516835, 453238872595, 491396944915, 0, 645413761555, 709853999635, 0, 0, 0, 0, 386872739620, 453238807060,
    491396944660, 0, 645145326100, 709585564180, 0, 0, 0, 0, 0, 453238862245, 490757261845, 0,
    645371759125, 692620724005, 0, 0, 0, 0, 0, 0, 490794465430, 0, 654752045590, 709794887830,
    0, 0, 0, 0, 0, 0, 0, 590091755815, 655609835815, 724076605735, 0, 0,
    0, 0, 0, 0, 0, 0, 645375070840, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 709802533225, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 10613052465, 14655575073, 18950542113, 24303256353, 28330771233, 32369885985, 36880721313,
    40975614753, 45254787873, 0, 0, 14655575058, 18950542098, 24303256338, 28330771218, 32369885970, 36880734738, 40975614738, 45254787858,
    0, 0, 0, 18950541843, 24303256083, 28330770963, 32369885715, 36880669203, 40975614483, 45254787603, 0, 0,
    0, 0, 24303251988, 28330766868, 32369881620, 36879620628, 40975610388, 45254783508, 0, 0, 0, 0,
    0, 28327428885, 32369816085, 36880720293, 40336126485, 45254717973, 0, 0, 0, 0, 0, 0,
    32385544726, 36276754966, 40975479318, 44362658326, 0, 0, 0, 0, 0, 0, 0, 36881838375,
    40975479079, 45254717735, 0, 0, 0, 0, 0, 0, 0, 0, 40334893368, 44396909176,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 45185442153, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 663376945, 949376033, 1217811233,
    1486242593, 1770341153, 2024096545, 2305114913, 2560967457, 2828419873, 0, 0, 949376018, 1217811218, 1486242578, 1770341138,
    2024096530, 2305114898, 2560967442, 2828419858, 0, 0, 0, 1217810963, 1486242323, 1770340883, 2024096275, 2305114643,
    2560967187, 2828419603, 0, 0, 0, 0, 1486238228, 1770336788, 2024092180, 2305110548, 2560963092, 2828415508,
    0, 0, 0, 0, 0, 1770271253, 2023109141, 2305045013, 2554737173, 2828415509, 0, 0,
    0, 0, 0, 0, 2018783766, 2320773654, 2555654678, 2824090134, 0, 0, 0, 0,
    0, 0, 0, 2320773415, 2522100007, 2824089895, 0, 0, 0, 0, 0, 0,
    0, 0, 2522095928, 2774802744, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 2772640105, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩

private def seed1_149 : Seed :=
  ⟨⟨[0, 9, 2, 2, 10, 4], 25⟩, [(0,3), (2,3), (3,3), (5,4), (6,1), (8,1), (9,2)], #[
    0, 0, 234485884225, 303205360945, 387210372145, 453239264305, 517917071905, 0, 645375100705, 709800593185, 0, 0,
    0, 0, 0, 0, 517917054370, 0, 645370587250, 709795158130, 0, 0, 0, 303205360915,
    387210372115, 453239264275, 517917221395, 0, 645413761555, 709853999635, 0, 0, 0, 0, 387210371860, 453239264020,
    517916172820, 0, 645145326100, 709585564180, 0, 0, 0, 0, 0, 0, 492454691605, 0,
    645339312805, 697807815445, 0, 0, 0, 0, 0, 0, 492398786710, 0, 654758462230, 709794887830,
    0, 0, 0, 0, 0, 0, 0, 590091475495, 655609835815, 724076605735, 0, 0,
    0, 0, 0, 0, 0, 0, 645370585720, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 709802533225, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 11418358833, 14655575073, 18950542113, 24303256353, 28330771233, 32369885985, 36880734753,
    40975614753, 45254787873, 0, 0, 14655575058, 18950542098, 24303256338, 28330771218, 32369885970, 36880717218, 40975614738, 45254787858,
    0, 0, 0, 18950541843, 24303256083, 28330770963, 32369885715, 36880884243, 40975614483, 45254787603, 0, 0,
    0, 0, 24303251988, 28330766868, 32369881620, 36879835668, 40975610388, 45254783508, 0, 0, 0, 0,
    0, 28330574613, 32369816085, 36880716453, 40336126485, 45254717973, 0, 0, 0, 0, 0, 0,
    32385544726, 36283171606, 40975479318, 44362658326, 0, 0, 0, 0, 0, 0, 0, 36881838375,
    40975479079, 45254717735, 0, 0, 0, 0, 0, 0, 0, 0, 40338334008, 44396909176,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 45185442153, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 663376945, 949376033, 1217811233,
    1486242593, 1770341153, 2024096545, 2305114913, 2560967457, 2828419873, 0, 0, 949376018, 1217811218, 1486242578, 1770341138,
    2024096530, 2305114898, 2560967442, 2828419858, 0, 0, 0, 1217810963, 1486242323, 1770340883, 2024096275, 2305114643,
    2560967187, 2828419603, 0, 0, 0, 0, 1486238228, 1770336788, 2024092180, 2305110548, 2560963092, 2828415508,
    0, 0, 0, 0, 0, 1770271253, 2023109141, 2305045013, 2554737173, 2828415509, 0, 0,
    0, 0, 0, 0, 2018783766, 2320773654, 2555654678, 2824090134, 0, 0, 0, 0,
    0, 0, 0, 2320773415, 2522100007, 2824089895, 0, 0, 0, 0, 0, 0,
    0, 0, 2522095928, 2774802744, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 2772640105, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩

private def seed1_150 : Seed :=
  ⟨⟨[0, 1, 10, 2, 10, 4], 25⟩, [(0,2), (3,2), (4,3), (5,3), (6,1), (8,1), (9,2)], #[
    0, 169808779825, 250524305185, 299094345505, 387426387745, 453238872625, 517917221665, 0, 645413439265, 709800593185, 0, 0,
    250518870130, 299088910450, 387420952690, 0, 517917221650, 0, 645341526130, 709795158130, 0, 0, 0, 303205324195,
    0, 453238855075, 491396944915, 0, 645413761555, 709853999635, 0, 0, 0, 0, 387463016980, 453238956820,
    517918568980, 0, 645648642580, 709585564180, 0, 0, 0, 0, 0, 453238854565, 490810680085, 0,
    645380207125, 701264065045, 0, 0, 0, 0, 0, 0, 490722703510, 0, 654752195350, 709794887830,
    0, 0, 0, 0, 0, 0, 0, 590094151975, 655609835815, 724076605735, 0, 0,
    0, 0, 0, 0, 0, 0, 645413409400, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 709802533225, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 10613052465, 14655575073, 18950542113, 24303256353, 28330771233, 32369885985, 36880884513,
    40975614753, 45254787873, 0, 0, 14655575058, 18950542098, 24303256338, 28330771218, 32369885970, 36880884498, 40975614738, 45254787858,
    0, 0, 0, 18950541843, 24303256083, 28330770963, 32369885715, 36880651683, 40975614483, 45254787603, 0, 0,
    0, 0, 23245500948, 28325851668, 32369881620, 36882231828, 40358261268, 45254783508, 0, 0, 0, 0,
    0, 28330639893, 32369816085, 36880651173, 40341484053, 45254717973, 0, 0, 0, 0, 0, 0,
    32285274646, 36276904726, 40875209238, 44362658326, 0, 0, 0, 0, 0, 0, 0, 36881838375,
    40975479079, 45254717735, 0, 0, 0, 0, 0, 0, 0, 0, 40334613048, 44396909176,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 45185442153, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 663376945, 949376033, 1217811233,
    1486242593, 1770341153, 2024096545, 2305114913, 2560967457, 2828419873, 0, 0, 949376018, 1217811218, 1486242578, 1770341138,
    2024096530, 2305114898, 2560967442, 2828419858, 0, 0, 0, 1217810963, 1486242323, 1770340883, 2024096275, 2305114643,
    2560967187, 2828419603, 0, 0, 0, 0, 1486238228, 1770664468, 2019176980, 2305110548, 2522493460, 2828415508,
    0, 0, 0, 0, 0, 1770664469, 2023109141, 2305045013, 2554737173, 2828415509, 0, 0,
    0, 0, 0, 0, 2019176982, 2220503574, 2556047894, 2824090134, 0, 0, 0, 0,
    0, 0, 0, 2320773415, 2522100007, 2824089895, 0, 0, 0, 0, 0, 0,
    0, 0, 2522095928, 2774802744, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 2772640105, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩

private def seed1_151 : Seed :=
  ⟨⟨[0, 1, 2, 10, 10, 4], 25⟩, [(0,2), (2,2), (4,3), (5,3), (6,1), (8,1), (9,2)], #[
    0, 169808864305, 230391645985, 319227004705, 387678045985, 453238957105, 517918573345, 0, 645759469345, 709800593185, 0, 0,
    230386210930, 319221569650, 387672610930, 0, 517918573330, 0, 645759318130, 709795158130, 0, 0, 0, 319280411155,
    387731452435, 453238957075, 517918573075, 0, 645665419795, 709853999635, 0, 0, 0, 0, 0, 453238789540,
    491396944660, 0, 645145326100, 709585564180, 0, 0, 0, 0, 0, 453238789285, 491396940565, 0,
    645128548885, 705290596885, 0, 0, 0, 0, 0, 0, 491140495510, 0, 654753547030, 709794887830,
    0, 0, 0, 0, 0, 0, 0, 590115778855, 645732249895, 724076605735, 0, 0,
    0, 0, 0, 0, 0, 0, 645759439480, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 709802533225, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 10613052465, 14655575073, 18950542113, 23245505313, 28325856033, 32369885985, 36882236193,
    40358265633, 45254787873, 0, 0, 14655575058, 18950542098, 23245505298, 28325856018, 32369885970, 36882236178, 40358265618, 45254787858,
    0, 0, 0, 18950541843, 23245505043, 28325855763, 32369885715, 36882235923, 40358265363, 45254787603, 0, 0,
    0, 0, 24303251988, 28330766868, 32369881620, 36879603108, 40975610388, 45254783508, 0, 0, 0, 0,
    0, 28330701333, 32369816085, 36879602853, 40974561813, 45254717973, 0, 0, 0, 0, 0, 0,
    32306901526, 36278256406, 40896836118, 44362658326, 0, 0, 0, 0, 0, 0, 0, 36881838375,
    40359964967, 45254717735, 0, 0, 0, 0, 0, 0, 0, 0, 40359960888, 44396909176,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 45185442153, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 663376945, 949376033, 1217811233,
    1486242593, 1770668833, 2019181345, 2305114913, 2522497825, 2828419873, 0, 0, 949376018, 1217811218, 1486242578, 1770668818,
    2019181330, 2305114898, 2522497810, 2828419858, 0, 0, 0, 1217810963, 1486242323, 1770668563, 2019181075, 2305114643,
    2522497555, 2828419603, 0, 0, 0, 0, 1486238228, 1770336788, 2024092180, 2305110548, 2560963092, 2828415508,
    0, 0, 0, 0, 0, 1770271253, 2024026645, 2305045013, 2560897557, 2828415509, 0, 0,
    0, 0, 0, 0, 2024026646, 2242130454, 2560897558, 2824090134, 0, 0, 0, 0,
    0, 0, 0, 2242130215, 2560897319, 2824089895, 0, 0, 0, 0, 0, 0,
    0, 0, 2522095928, 2774802744, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 2772640105, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩

private def seed1_152 : Seed :=
  ⟨⟨[0, 1, 2, 2, 11, 4], 25⟩, [(0,3), (2,3), (3,3), (5,4), (6,2), (8,1), (9,1)], #[
    0, 169022678065, 225108973345, 289533482785, 0, 453292532785, 505339593505, 0, 645378234145, 710692717345, 0, 0,
    223717401970, 288141911410, 0, 0, 505339593490, 0, 645339325810, 710692717330, 0, 0, 0, 303208690195,
    0, 453292532755, 505339593235, 0, 645463896595, 710692717075, 0, 0, 0, 0, 0, 453292532500,
    505339589140, 0, 645195461140, 710692712980, 0, 0, 0, 0, 0, 0, 490751826085, 0,
    645370378405, 724075483765, 0, 0, 0, 0, 0, 0, 490751764630, 0, 655610757910, 710586480790,
    0, 0, 0, 0, 0, 0, 0, 0, 655609835815, 724076605735, 0, 0,
    0, 0, 0, 0, 0, 0, 645370377640, 710586603160, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 723521839465, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 10613052465, 14655378465, 18950345505, 24303256353, 28330771233, 32369885985, 36880733985,
    40975614753, 45254787873, 0, 0, 14655378450, 18950345490, 24303256338, 28330771218, 32369885970, 36880717170, 40975614738, 45254787858,
    0, 0, 0, 18950345235, 24303256083, 28330770963, 32369885715, 36880871955, 40975614483, 45254787603, 0, 0,
    0, 0, 24303251988, 28330766868, 32369881620, 36879823380, 40975610388, 45254783508, 0, 0, 0, 0,
    0, 28327428885, 32369816085, 36880716405, 40336126485, 45254717973, 0, 0, 0, 0, 0, 0,
    32385544726, 37135467286, 40975479318, 45220114966, 0, 0, 0, 0, 0, 0, 0, 36881838375,
    40975479079, 45254717735, 0, 0, 0, 0, 0, 0, 0, 0, 40338137400, 44411797816,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 45185442153, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 647517233, 949376033, 1217811233,
    1486242593, 1770341153, 2024096545, 2305114913, 2560967457, 2826257185, 0, 0, 949376018, 1217811218, 1486242578, 1770341138,
    2024096530, 2305114898, 2560967442, 2826257170, 0, 0, 0, 1217810963, 1486242323, 1770340883, 2024096275, 2305114643,
    2560967187, 2826256915, 0, 0, 0, 0, 1486238228, 1770336788, 2024092180, 2305110548, 2560963092, 2826252820,
    0, 0, 0, 0, 0, 1770271253, 2023109141, 2305045013, 2554737173, 2828415509, 0, 0,
    0, 0, 0, 0, 2018783766, 2320773654, 2555654678, 2824090134, 0, 0, 0, 0,
    0, 0, 0, 2320773415, 2522100007, 2824089895, 0, 0, 0, 0, 0, 0,
    0, 0, 2522095928, 2774802744, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 2772640105, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩

private def seed1_153 : Seed :=
  ⟨⟨[1, 2, 2, 2, 12, 4], 25⟩, [(1,3), (2,3), (3,3), (5,4), (6,1), (8,2), (9,1)], #[
    0, 155534600305, 223985641585, 288410151025, 0, 0, 518174163745, 0, 645371635825, 711190587505, 0, 0,
    225105839890, 289530349330, 0, 452490368050, 518174163730, 0, 645375100690, 709800593170, 0, 0, 0, 285235382035,
    0, 452490368035, 518174163475, 0, 645358323475, 709783815955, 0, 0, 0, 0, 0, 452490367780,
    518174159380, 0, 645089888020, 709515380500, 0, 0, 0, 0, 0, 0, 486457907365, 0,
    645371361445, 723454731925, 0, 0, 0, 0, 0, 0, 486458041750, 0, 642776122150, 711227163430,
    0, 0, 0, 0, 0, 0, 0, 594205225495, 655609836055, 724076605975, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 711190585720, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 723456897625, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 10360607793, 14655575073, 18950542113, 24303256353, 28330771233, 32369885985, 37137826593,
    40975614753, 45254787873, 0, 0, 14655575058, 18950542098, 24303256338, 28330771218, 32369885970, 37137826578, 40975614738, 45254787858,
    0, 0, 0, 18950541843, 24303256083, 28330770963, 32369885715, 37137826323, 40975614483, 45254787603, 0, 0,
    0, 0, 24303251988, 28330766868, 32369881620, 37137822228, 40975610388, 45254783508, 0, 0, 0, 0,
    0, 28327363365, 32369816085, 36259964565, 40335738645, 45254717973, 0, 0, 0, 0, 0, 0,
    32368767510, 36259964310, 40975479318, 45253669398, 0, 0, 0, 0, 0, 0, 0, 36881838615,
    40975479319, 45253669399, 0, 0, 0, 0, 0, 0, 0, 0, 40353603960, 44449411368,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 45170762073, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 680940593, 949376033, 1217811233,
    1452819233, 1704477473, 2023047969, 2305114913, 2560967457, 2828354337, 0, 0, 949376018, 1217811218, 1452819218, 1704477458,
    2023047954, 2305114898, 2560967442, 2828354322, 0, 0, 0, 1217810963, 1452818963, 1704477203, 2023047699, 2305114643,
    2560967187, 2828354067, 0, 0, 0, 0, 1452814868, 1704473108, 2023043604, 2305110548, 2560963092, 2828349972,
    0, 0, 0, 0, 0, 1770271253, 2023109141, 2305045013, 2554737173, 2828415509, 0, 0,
    0, 0, 0, 0, 2023043606, 2303996438, 2560963094, 2828349974, 0, 0, 0, 0,
    0, 0, 0, 2303996439, 2522100247, 2774807063, 0, 0, 0, 0, 0, 0,
    0, 0, 2522100008, 2774806824, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 2822971737, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩

private def seed1_154 : Seed :=
  ⟨⟨[1, 2, 2, 4, 12, 4], 25⟩, [(1,2), (2,2), (3,2), (4,3), (5,2), (6,1), (8,2), (9,1)], #[
    0, 165695301745, 234413729905, 315196024945, 0, 452098107505, 518171214625, 0, 645371635825, 710332946545, 0, 0,
    233158903570, 289530349330, 388813460530, 426432431890, 518171214610, 0, 645375100690, 710335366930, 0, 0, 0, 285235382035,
    388813460515, 422137464595, 518171214355, 0, 645358323475, 710318589715, 0, 0, 0, 0, 388813235860, 452490367780,
    518174159380, 0, 645089888020, 709515380500, 0, 0, 0, 0, 0, 452097833125, 486994647205, 0,
    645371361445, 723457229605, 0, 0, 0, 0, 0, 0, 518174028310, 0, 636499953430, 709513283350,
    0, 0, 0, 0, 0, 0, 0, 594158039575, 655609836055, 724076605975, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 710435611000, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 710333198665, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 10910864433, 15205831713, 18950542113, 24303256353, 27288748833, 32385876769, 37134877473,
    40975614753, 45254787873, 0, 0, 15205831698, 18950542098, 24303256338, 27288748818, 32385876754, 37134877458, 40975614738, 45254787858,
    0, 0, 0, 18950541843, 24303256083, 27288748563, 32385876499, 37134877203, 40975614483, 45254787603, 0, 0,
    0, 0, 24303251988, 28330766868, 32369881620, 37137822228, 40975610388, 45254783508, 0, 0, 0, 0,
    0, 26613483285, 32369816085, 36262462245, 40335738645, 45254717973, 0, 0, 0, 0, 0, 0,
    32368767510, 37137691158, 40975479318, 45253669398, 0, 0, 0, 0, 0, 0, 0, 37137691159,
    40975479319, 44402225687, 0, 0, 0, 0, 0, 0, 0, 0, 40353603960, 44402225448,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 45154115913, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 681940017, 950375457, 1233802017,
    1518945057, 1770672929, 2023047969, 2321105697, 2560967457, 2775139105, 0, 0, 950375442, 1233802002, 1518945042, 1770672914,
    2023047954, 2321105682, 2560967442, 2775139090, 0, 0, 0, 1233801747, 1518944787, 1770672659, 2023047699, 2321105427,
    2560967187, 2775138835, 0, 0, 0, 0, 1452814868, 1704473108, 2023043604, 2305110548, 2560963092, 2828349972,
    0, 0, 0, 0, 0, 1687695893, 2022978069, 2305045013, 2553692693, 2828284437, 0, 0,
    0, 0, 0, 0, 2022978070, 2303996438, 2560963094, 2777952790, 0, 0, 0, 0,
    0, 0, 0, 2303996439, 2522100247, 2777952791, 0, 0, 0, 0, 0, 0,
    0, 0, 2522100008, 2777952552, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 2774737225, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩

private def seed1_155 : Seed :=
  ⟨⟨[1, 2, 4, 4, 12, 4], 25⟩, [(1,2), (2,2), (3,2), (4,3), (5,2), (6,1), (8,2), (9,1)], #[
    0, 164437010545, 234413729905, 303116429425, 0, 431965448305, 518170907425, 0, 645371635825, 710349658225, 0, 0,
    233158903570, 301609944850, 388813460530, 430458963730, 518170907410, 0, 645375100690, 710351095570, 0, 0, 0, 285235382035,
    388813460515, 422137464595, 518171214355, 0, 645358323475, 710318589715, 0, 0, 0, 0, 388813460260, 421869029140,
    518171210260, 0, 645089888020, 710317541140, 0, 0, 0, 0, 0, 431965173925, 487011358885, 0,
    645371361445, 723456922405, 0, 0, 0, 0, 0, 0, 518169113110, 0, 636499953430, 709780670230,
    0, 0, 0, 0, 0, 0, 0, 594153124375, 655609836055, 724076605975, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 710356967800, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 710349975865, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 10910864433, 14590448673, 18885415713, 24303256353, 26938479393, 32385569569, 37134570273,
    40975614753, 45254787873, 0, 0, 14590448658, 18885415698, 24303256338, 26938479378, 32385569554, 37134570258, 40975614738, 45254787858,
    0, 0, 0, 18950541843, 24303256083, 27288748563, 32385876499, 37134877203, 40975614483, 45254787603, 0, 0,
    0, 0, 24303251988, 27288744468, 32385872404, 37134873108, 40975610388, 45254783508, 0, 0, 0, 0,
    0, 26880870165, 32369816085, 36262155045, 40335738645, 45254717973, 0, 0, 0, 0, 0, 0,
    32385872406, 37132775958, 40975479318, 45253669398, 0, 0, 0, 0, 0, 0, 0, 37132775959,
    40975479319, 44397310487, 0, 0, 0, 0, 0, 0, 0, 0, 40353603960, 44396843928,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 45137346873, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 681940017, 900240417, 1168675617,
    1518945057, 1705546529, 2024117025, 2320798497, 2560967457, 2774831905, 0, 0, 900240402, 1168675602, 1518945042, 1705546514,
    2024117010, 2320798482, 2560967442, 2774831890, 0, 0, 0, 1233801747, 1518944787, 1770672659, 2023047699, 2321105427,
    2560967187, 2775138835, 0, 0, 0, 0, 1518940692, 1770672660, 2023043604, 2321101332, 2560963092, 2775134740,
    0, 0, 0, 0, 0, 1681490453, 2022978069, 2305045013, 2552644373, 2828284437, 0, 0,
    0, 0, 0, 0, 2022978070, 2321101334, 2560963094, 2773037590, 0, 0, 0, 0,
    0, 0, 0, 2321101335, 2522100247, 2773037591, 0, 0, 0, 0, 0, 0,
    0, 0, 2522100008, 2772571032, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 2774802745, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩

private def seed1_156 : Seed :=
  ⟨⟨[1, 4, 4, 4, 12, 4], 25⟩, [(1,2), (2,2), (3,2), (4,3), (5,2), (6,1), (8,2), (9,1)], #[
    0, 164437010545, 233155438705, 301606479985, 0, 430455498865, 518170907425, 0, 645371635825, 710350641265, 0, 0,
    233158903570, 301609944850, 388813460530, 430458963730, 518170907410, 0, 645375100690, 710351095570, 0, 0, 0, 301341509395,
    388813460515, 430190528275, 518170907155, 0, 645358323475, 710350046995, 0, 0, 0, 0, 388813460260, 425895560980,
    518170841620, 0, 645089888020, 710333269780, 0, 0, 0, 0, 0, 430455224485, 487012341925, 0,
    645371361445, 723456922405, 0, 0, 0, 0, 0, 0, 518168744470, 0, 636499953430, 709796398870,
    0, 0, 0, 0, 0, 0, 0, 594153124375, 655609836055, 724076605975, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 710356967800, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 723456967465, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 10295481393, 14590448673, 18885415713, 24303256353, 26938479393, 32385569569, 37134570273,
    40975614753, 45254787873, 0, 0, 14590448658, 18885415698, 24303256338, 26938479378, 32385569554, 37134570258, 40975614738, 45254787858,
    0, 0, 0, 18885415443, 24303256083, 26938479123, 32385569299, 37134570003, 40975614483, 45254787603, 0, 0,
    0, 0, 24303251988, 26670043668, 32385503764, 37134504468, 40975610388, 45254783508, 0, 0, 0, 0,
    0, 26896598805, 32369816085, 36262155045, 40921088805, 45254717973, 0, 0, 0, 0, 0, 0,
    32385503766, 37132407318, 40975479318, 45253669398, 0, 0, 0, 0, 0, 0, 0, 37132775959,
    40975479319, 44397310487, 0, 0, 0, 0, 0, 0, 0, 0, 40335709608, 44396909208,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 45215990569, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 631804977, 900240417, 1168675617,
    1518945057, 1705546529, 2024117025, 2320798497, 2560967457, 2774831905, 0, 0, 900240402, 1168675602, 1518945042, 1705546514,
    2024117010, 2320798482, 2560967442, 2774831890, 0, 0, 0, 1168675347, 1518944787, 1705546259, 2024116755, 2320798227,
    2560967187, 2774831635, 0, 0, 0, 0, 1518940692, 1705546260, 2024116756, 2320732692, 2560963092, 2774766100,
    0, 0, 0, 0, 0, 1663665941, 2022978069, 2305045013, 2557559589, 2828284437, 0, 0,
    0, 0, 0, 0, 2024116758, 2320732694, 2560963094, 2772668950, 0, 0, 0, 0,
    0, 0, 0, 2321101335, 2522100247, 2773037591, 0, 0, 0, 0, 0, 0,
    0, 0, 2486310312, 2772636312, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 2774806825, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩

private def seed1_157 : Seed :=
  ⟨⟨[8, 1, 2, 2, 2, 5], 25⟩, [(1,4), (2,3), (3,3), (4,3), (6,2), (8,1), (9,1)], #[
    0, 0, 228748335265, 297199376545, 361623885985, 0, 491039135905, 0, 646163216545, 724078580785, 0, 0,
    228734834290, 297185875570, 361610385010, 0, 509366850610, 0, 646268933170, 692902729330, 0, 0, 0, 297013971475,
    361438480915, 0, 491042474515, 0, 646163237395, 724078580755, 0, 0, 0, 0, 357143513620, 0,
    491025697300, 0, 646163171860, 724078580500, 0, 0, 0, 0, 0, 0, 490757261845, 0,
    646162123285, 724078576405, 0, 0, 0, 0, 0, 0, 491038812310, 0, 655541678710, 692902328470,
    0, 0, 0, 0, 0, 0, 0, 0, 645658091815, 724076605735, 0, 0,
    0, 0, 0, 0, 0, 0, 646163214760, 692902327960, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 723472626025, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 10613052465, 14303192865, 18581382945, 22607914785, 28327433265, 32369885985, 36883813425,
    40926266145, 45254787873, 0, 0, 14300973586, 18579163666, 22605695506, 28330513458, 32369885970, 37066389106, 40926266130, 45254787858,
    0, 0, 0, 18666123795, 22692655635, 28327433235, 32369885715, 36883813395, 40926265875, 45254787603, 0, 0,
    0, 0, 22424220180, 28327432980, 32369881620, 36883813140, 40926261780, 45254783508, 0, 0, 0, 0,
    0, 28327428885, 32369816085, 36883809045, 40926196245, 45254717973, 0, 0, 0, 0, 0, 0,
    30689954326, 37066388086, 40922071830, 45217039126, 0, 0, 0, 0, 0, 0, 0, 36881838375,
    40892641575, 45254717735, 0, 0, 0, 0, 0, 0, 0, 0, 40385200440, 43306611256,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 45185442153, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 647517233, 949376033, 1217811233,
    1486242593, 1770341153, 2023113505, 2305114913, 2555790113, 2828419873, 0, 0, 949376018, 1217811218, 1486242578, 1770341138,
    2023113490, 2305114898, 2555790098, 2828419858, 0, 0, 0, 1217810963, 1486242323, 1770340883, 2023113235, 2305114643,
    2555789843, 2828419603, 0, 0, 0, 0, 1486238228, 1770336788, 2023109140, 2305110548, 2555785748, 2828415508,
    0, 0, 0, 0, 0, 1770271253, 2023109141, 2305045013, 2554737173, 2828415509, 0, 0,
    0, 0, 0, 0, 2018783766, 2267366166, 2555654678, 2824090134, 0, 0, 0, 0,
    0, 0, 0, 2305044775, 2522100007, 2824089895, 0, 0, 0, 0, 0, 0,
    0, 0, 2522095928, 2707767864, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 2822971753, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩

private def seed1_158 : Seed :=
  ⟨⟨[0, 1, 10, 2, 2, 5], 25⟩, [(0,3), (2,4), (3,3), (4,3), (6,2), (8,1), (9,1)], #[
    0, 169274389825, 251413341505, 297334826785, 361759336225, 0, 509366981665, 0, 646269064225, 701497960225, 0, 0,
    0, 296682559090, 361107068530, 0, 509366981650, 0, 646269064210, 701443380850, 0, 0, 0, 296662505635,
    361087015075, 0, 491037038755, 0, 646163024035, 724078580755, 0, 0, 0, 0, 359310717460, 0,
    509366981140, 0, 646269063700, 701565923860, 0, 0, 0, 0, 0, 0, 509366977045, 0,
    646269059605, 701297488405, 0, 0, 0, 0, 0, 0, 491036846230, 0, 655575224950, 701490165910,
    0, 0, 0, 0, 0, 0, 0, 0, 645663437095, 724076605735, 0, 0,
    0, 0, 0, 0, 0, 0, 646163207080, 701490165400, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 701497811305, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 10613052465, 15713326113, 18632712993, 22659244833, 28330644513, 32369885985, 37099956001,
    40926266145, 45254787873, 0, 0, 15713326098, 18632712978, 22659244818, 28330644498, 32369885970, 37099935346, 40926266130, 45254787858,
    0, 0, 0, 18666123795, 22692655635, 28327433235, 32369885715, 36883813395, 40926265875, 45254787603, 0, 0,
    0, 0, 23245500948, 28330643988, 31835435540, 37100089876, 40358261268, 45254783508, 0, 0, 0, 0,
    0, 28330639893, 31835435541, 37099041301, 40341484053, 45254717973, 0, 0, 0, 0, 0, 0,
    32383517206, 37099934326, 40973451798, 43843613206, 0, 0, 0, 0, 0, 0, 0, 36881838375,
    40892641575, 45254717735, 0, 0, 0, 0, 0, 0, 0, 0, 40385200440, 43845624136,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 45185442153, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 647517233, 949376033, 1217811233,
    1486242593, 1770341153, 2023113505, 2305114913, 2555790113, 2828419873, 0, 0, 949376018, 1217811218, 1486242578, 1770341138,
    2023113490, 2305114898, 2555790098, 2828419858, 0, 0, 0, 1217810963, 1486242323, 1770340883, 2023113235, 2305114643,
    2555789843, 2828419603, 0, 0, 0, 0, 1486238228, 1770664468, 2023109140, 2305110548, 2555785748, 2828415508,
    0, 0, 0, 0, 0, 1770664469, 2023109141, 2305045013, 2554737173, 2828415509, 0, 0,
    0, 0, 0, 0, 2018783766, 2318746134, 2555654678, 2824090134, 0, 0, 0, 0,
    0, 0, 0, 2305044775, 2522100007, 2824089895, 0, 0, 0, 0, 0, 0,
    0, 0, 2522095928, 2741313864, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 2822971753, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩

private def seed1_159 : Seed :=
  ⟨⟨[0, 1, 2, 10, 2, 5], 25⟩, [(0,3), (2,3), (3,4), (4,3), (6,2), (8,1), (9,1)], #[
    0, 169274393905, 228883785505, 320132818225, 357732804385, 0, 509367046945, 0, 646269129505, 705776150305, 0, 0,
    227979859570, 0, 356828878450, 0, 509367046930, 0, 646269129490, 705737299570, 0, 0, 0, 320132818195,
    363605684755, 0, 509367046675, 0, 646269129235, 705860891155, 0, 0, 0, 0, 356792047780, 0,
    491020261540, 0, 646163019940, 724078580500, 0, 0, 0, 0, 0, 0, 509367038485, 0,
    646269121045, 705324020245, 0, 0, 0, 0, 0, 0, 491020134550, 0, 655591936630, 705768355990,
    0, 0, 0, 0, 0, 0, 0, 0, 645732249895, 724076605735, 0, 0,
    0, 0, 0, 0, 0, 0, 646163141800, 705768355480, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 705776001385, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 10613052465, 14337745953, 20008293153, 23245505313, 28330709793, 31835439905, 37116667681,
    40358265633, 45254787873, 0, 0, 14337745938, 20008293138, 23245505298, 28330709778, 31835439890, 37116647026, 40358265618, 45254787858,
    0, 0, 0, 20008292883, 23245505043, 28330709523, 31835439635, 37116867091, 40358265363, 45254787603, 0, 0,
    0, 0, 22424220180, 28327432980, 32369881620, 36883813140, 40926261780, 45254783508, 0, 0, 0, 0,
    0, 28330701333, 32369816085, 37114769941, 40926196245, 45254717973, 0, 0, 0, 0, 0, 0,
    32384561686, 37116646006, 40974496278, 44111000086, 0, 0, 0, 0, 0, 0, 0, 36881838375,
    40892641575, 45254717735, 0, 0, 0, 0, 0, 0, 0, 0, 40385200440, 44114059576,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 45185442153, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 647517233, 949376033, 1217811233,
    1486242593, 1770668833, 2023113505, 2305114913, 2555790113, 2828419873, 0, 0, 949376018, 1217811218, 1486242578, 1770668818,
    2023113490, 2305114898, 2555790098, 2828419858, 0, 0, 0, 1217810963, 1486242323, 1770668563, 2023113235, 2305114643,
    2555789843, 2828419603, 0, 0, 0, 0, 1486238228, 1770336788, 2023109140, 2305110548, 2555785748, 2828415508,
    0, 0, 0, 0, 0, 1770271253, 2024026645, 2305045013, 2560897557, 2828415509, 0, 0,
    0, 0, 0, 0, 2024026646, 2319790614, 2560897558, 2824090134, 0, 0, 0, 0,
    0, 0, 0, 2305044775, 2560897319, 2824089895, 0, 0, 0, 0, 0, 0,
    0, 0, 2522095928, 2758091064, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 2822971753, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩

private def seed1_160 : Seed :=
  ⟨⟨[0, 1, 2, 2, 10, 5], 25⟩, [(0,3), (2,3), (3,3), (4,4), (6,2), (8,1), (9,1)], #[
    0, 169274397745, 224857253665, 289281763105, 388852294705, 0, 509367108385, 0, 646269190945, 709802682145, 0, 0,
    223701669490, 288126178930, 0, 0, 509367108370, 0, 646269190930, 709763831410, 0, 0, 0, 299181175315,
    388852294675, 0, 509367108115, 0, 646269190675, 709887422995, 0, 0, 0, 0, 388852294420, 0,
    509367104020, 0, 646269186580, 709618987540, 0, 0, 0, 0, 0, 0, 490751826085, 0,
    646161971365, 724078576405, 0, 0, 0, 0, 0, 0, 490751764630, 0, 655607665270, 709794887830,
    0, 0, 0, 0, 0, 0, 0, 0, 655609835815, 724076605735, 0, 0,
    0, 0, 0, 0, 0, 0, 646162093480, 709794887320, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 709802533225, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 10613052465, 14655575073, 18950542113, 24303256353, 28330771233, 32369885985, 37132396321,
    40926266145, 45254787873, 0, 0, 14655575058, 18950542098, 24303256338, 28330771218, 32369885970, 37132375666, 40926266130, 45254787858,
    0, 0, 0, 18950541843, 24303256083, 28330770963, 32369885715, 37132595731, 40926265875, 45254787603, 0, 0,
    0, 0, 24303251988, 28330766868, 32369881620, 37131547156, 40926261780, 45254783508, 0, 0, 0, 0,
    0, 28327428885, 32369816085, 36883809045, 40926196245, 45254717973, 0, 0, 0, 0, 0, 0,
    32385544726, 37132374646, 40975479318, 44362658326, 0, 0, 0, 0, 0, 0, 0, 36881838375,
    40975479079, 45254717735, 0, 0, 0, 0, 0, 0, 0, 0, 40385200440, 44365717816,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 45185442153, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 663376945, 949376033, 1217811233,
    1486242593, 1770341153, 2024096545, 2305114913, 2560967457, 2828419873, 0, 0, 949376018, 1217811218, 1486242578, 1770341138,
    2024096530, 2305114898, 2560967442, 2828419858, 0, 0, 0, 1217810963, 1486242323, 1770340883, 2024096275, 2305114643,
    2560967187, 2828419603, 0, 0, 0, 0, 1486238228, 1770336788, 2024092180, 2305110548, 2560963092, 2828415508,
    0, 0, 0, 0, 0, 1770271253, 2023109141, 2305045013, 2554737173, 2828415509, 0, 0,
    0, 0, 0, 0, 2018783766, 2320773654, 2555654678, 2824090134, 0, 0, 0, 0,
    0, 0, 0, 2320773415, 2522100007, 2824089895, 0, 0, 0, 0, 0, 0,
    0, 0, 2522095928, 2774802744, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 2772640105, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩

private def seed1_161 : Seed :=
  ⟨⟨[8, 1, 2, 2, 2, 12], 25⟩, [(1,4), (2,3), (3,3), (4,3), (6,1), (8,1), (9,2)], #[
    0, 0, 228748465825, 297199507105, 361624016545, 0, 491039266465, 0, 647071159345, 715522200625, 0, 0,
    228734703730, 297185745010, 361610254450, 0, 517923230770, 0, 646951745650, 692902598770, 0, 0, 0, 297016060435,
    361440569875, 0, 491044563475, 0, 647071159315, 715522200595, 0, 0, 0, 0, 357145602580, 0,
    491027786260, 0, 647071159060, 715522200340, 0, 0, 0, 0, 0, 0, 490759350805, 0,
    647071154965, 715522196245, 0, 0, 0, 0, 0, 0, 491038812310, 0, 654753149350, 692902328470,
    0, 0, 0, 0, 0, 0, 0, 590190297895, 655625564455, 724076605735, 0, 0,
    0, 0, 0, 0, 0, 0, 646951744120, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 723472626025, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 10613052465, 14301103905, 18579293985, 22605825825, 28327433265, 32369885985, 36277860001,
    40976597793, 45254787873, 0, 0, 14303193618, 18581383698, 22607915538, 28330513458, 32369885970, 36886893618, 40976597778, 45254787858,
    0, 0, 0, 18632700435, 22659232275, 28327433235, 32369885715, 36277873171, 40976597523, 45254787603, 0, 0,
    0, 0, 22390796820, 28327432980, 32369881620, 36277807636, 40976593428, 45254783508, 0, 0, 0, 0,
    0, 28327428885, 32369816085, 36276759061, 40976527893, 45254717973, 0, 0, 0, 0, 0, 0,
    30689954326, 36277858726, 40922071830, 45217039126, 0, 0, 0, 0, 0, 0, 0, 36881838375,
    40976527655, 45254717735, 0, 0, 0, 0, 0, 0, 0, 0, 40434483768, 44648567416,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 45185442153, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 647517233, 949376033, 1217811233,
    1486242593, 1770341153, 2023113505, 2305114913, 2561032993, 2828419873, 0, 0, 949376018, 1217811218, 1486242578, 1770341138,
    2023113490, 2305114898, 2561032978, 2828419858, 0, 0, 0, 1217810963, 1486242323, 1770340883, 2023113235, 2305114643,
    2561032723, 2828419603, 0, 0, 0, 0, 1486238228, 1770336788, 2023109140, 2305110548, 2561028628, 2828415508,
    0, 0, 0, 0, 0, 1770271253, 2023109141, 2305045013, 2561028629, 2828415509, 0, 0,
    0, 0, 0, 0, 2018783766, 2267366166, 2555654678, 2824090134, 0, 0, 0, 0,
    0, 0, 0, 2305044775, 2522100007, 2790535463, 0, 0, 0, 0, 0, 0,
    0, 0, 2522095928, 2790531384, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 2822971753, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩

private def seed1_162 : Seed :=
  ⟨⟨[0, 1, 10, 2, 2, 12], 25⟩, [(0,3), (2,4), (3,3), (4,3), (6,1), (8,1), (9,2)], #[
    0, 169809163585, 250878567745, 297332737825, 361757247265, 0, 517923361825, 0, 646985320225, 701495871265, 0, 0,
    0, 296682428530, 361106937970, 0, 517923361810, 0, 646985107570, 701490436210, 0, 0, 0, 296662636195,
    361087145635, 0, 490989983395, 0, 647071159315, 715522200595, 0, 0, 0, 0, 359277294100, 0,
    517923361300, 0, 645648642580, 701532500500, 0, 0, 0, 0, 0, 0, 517923357205, 0,
    645380207125, 701264065045, 0, 0, 0, 0, 0, 0, 491036846230, 0, 654753141670, 701490165910,
    0, 0, 0, 0, 0, 0, 0, 590192394535, 655625564455, 724076605735, 0, 0,
    0, 0, 0, 0, 0, 0, 646985290360, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 701497811305, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 10613052465, 15713326113, 18666136353, 22692668193, 28330644513, 32369885985, 36887024673,
    40976597793, 45254787873, 0, 0, 15713326098, 18666136338, 22692668178, 28330644498, 32369885970, 36887024658, 40976597778, 45254787858,
    0, 0, 0, 18632700435, 22659232275, 28327433235, 32369885715, 36277851811, 40976597523, 45254787603, 0, 0,
    0, 0, 23780274708, 28330643988, 32370209300, 36887024148, 40893035028, 45254783508, 0, 0, 0, 0,
    0, 28330639893, 32370209301, 36887020053, 40876257813, 45254717973, 0, 0, 0, 0, 0, 0,
    32383517206, 36277851046, 40973451798, 43843613206, 0, 0, 0, 0, 0, 0, 0, 36881838375,
    40976527655, 45254717735, 0, 0, 0, 0, 0, 0, 0, 0, 40436572488, 44648567416,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 45185442153, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 647517233, 949376033, 1217811233,
    1486242593, 1770341153, 2023113505, 2305114913, 2561032993, 2828419873, 0, 0, 949376018, 1217811218, 1486242578, 1770341138,
    2023113490, 2305114898, 2561032978, 2828419858, 0, 0, 0, 1217810963, 1486242323, 1770340883, 2023113235, 2305114643,
    2561032723, 2828419603, 0, 0, 0, 0, 1486238228, 1770664468, 2023109140, 2305438228, 2561028628, 2828415508,
    0, 0, 0, 0, 0, 1770664469, 2023109141, 2305438229, 2561028629, 2828415509, 0, 0,
    0, 0, 0, 0, 2018783766, 2318746134, 2555654678, 2824090134, 0, 0, 0, 0,
    0, 0, 0, 2305044775, 2522100007, 2790535463, 0, 0, 0, 0, 0, 0,
    0, 0, 2522095928, 2790531384, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 2822971753, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩

private def seed1_163 : Seed :=
  ⟨⟨[0, 1, 2, 10, 2, 12], 25⟩, [(0,3), (2,3), (3,4), (4,3), (6,1), (8,1), (9,2)], #[
    0, 169809167665, 228881696545, 319598044465, 357730715425, 0, 517923427105, 0, 647002031905, 705774061345, 0, 0,
    227979729010, 0, 356828747890, 0, 517923427090, 0, 647001880690, 705768626290, 0, 0, 0, 319598044435,
    363572261395, 0, 517923426835, 0, 645665419795, 705827467795, 0, 0, 0, 0, 356792178340, 0,
    490988934820, 0, 647071159060, 715522200340, 0, 0, 0, 0, 0, 0, 517923418645, 0,
    645128548885, 705290596885, 0, 0, 0, 0, 0, 0, 491020134550, 0, 654753076390, 705768355990,
    0, 0, 0, 0, 0, 0, 0, 590193439015, 654288630055, 724076605735, 0, 0,
    0, 0, 0, 0, 0, 0, 647002002040, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 705776001385, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 10613052465, 14371169313, 20008293153, 23780279073, 28330709793, 32370213665, 36887089953,
    40893039393, 45254787873, 0, 0, 14371169298, 20008293138, 23780279058, 28330709778, 32370213650, 36887089938, 40893039378, 45254787858,
    0, 0, 0, 20008292883, 23780278803, 28330709523, 32370213395, 36887089683, 40893039123, 45254787603, 0, 0,
    0, 0, 22390796820, 28327432980, 32369881620, 36277786276, 40976593428, 45254783508, 0, 0, 0, 0,
    0, 28330701333, 32369816085, 36887081493, 40976527893, 45254717973, 0, 0, 0, 0, 0, 0,
    32384561686, 36277785766, 40974496278, 44111000086, 0, 0, 0, 0, 0, 0, 0, 36887081255,
    40976527655, 45254717735, 0, 0, 0, 0, 0, 0, 0, 0, 40437621048, 44648567416,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 45185442153, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 647517233, 949376033, 1217811233,
    1486242593, 1770668833, 2023113505, 2305442593, 2561032993, 2828419873, 0, 0, 949376018, 1217811218, 1486242578, 1770668818,
    2023113490, 2305442578, 2561032978, 2828419858, 0, 0, 0, 1217810963, 1486242323, 1770668563, 2023113235, 2305442323,
    2561032723, 2828419603, 0, 0, 0, 0, 1486238228, 1770336788, 2023109140, 2305110548, 2561028628, 2828415508,
    0, 0, 0, 0, 0, 1770271253, 2024026645, 2305045013, 2527343125, 2828415509, 0, 0,
    0, 0, 0, 0, 2024026646, 2319790614, 2560897558, 2824090134, 0, 0, 0, 0,
    0, 0, 0, 2305044775, 2527342887, 2790535463, 0, 0, 0, 0, 0, 0,
    0, 0, 2527338808, 2790531384, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 2822971753, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩

private def seed1_164 : Seed :=
  ⟨⟨[1, 2, 2, 2, 4, 12], 25⟩, [(1,3), (2,3), (3,3), (4,4), (6,1), (8,2), (9,1)], #[
    0, 155517888625, 223968929905, 288393439345, 0, 0, 518190875425, 0, 641076734065, 715468777585, 0, 0,
    224838453010, 289262962450, 384039326770, 0, 518190875410, 0, 641081181970, 714094511890, 0, 0, 0, 284967995155,
    384039326755, 0, 518190875155, 0, 641064404755, 714077734675, 0, 0, 0, 0, 384039326500, 0,
    518190871060, 0, 640795969300, 713809299220, 0, 0, 0, 0, 0, 0, 486458042005, 0,
    647071089445, 715522130725, 0, 0, 0, 0, 0, 0, 486457841830, 0, 641076394150, 723454731670,
    0, 0, 0, 0, 0, 0, 0, 594472612375, 655625564695, 724076605975, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 715468775800, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 714091295065, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 10912093233, 15207060513, 19502027553, 24035869473, 28598158113, 32369885985, 37154538273,
    40976597793, 45254787873, 0, 0, 15207060498, 19502027538, 24035869458, 28598158098, 32369885970, 37154538258, 40976597778, 45254787858,
    0, 0, 0, 19502027283, 24035869203, 28598157843, 32369885715, 37154538003, 40976597523, 45254787603, 0, 0,
    0, 0, 24035865108, 28598153748, 32369881620, 37154533908, 40976593428, 45254783508, 0, 0, 0, 0,
    0, 28327363365, 32369816085, 36259964565, 40976527893, 45254717973, 0, 0, 0, 0, 0, 0,
    32368767510, 36259964310, 40067303190, 45253669398, 0, 0, 0, 0, 0, 0, 0, 36881838615,
    40976527895, 44716798487, 0, 0, 0, 0, 0, 0, 0, 0, 40353603960, 44716798248,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 45170762073, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 680940593, 949376033, 1217811233,
    1452819233, 1704477473, 2023047969, 2305114913, 2561032993, 2794799905, 0, 0, 949376018, 1217811218, 1452819218, 1704477458,
    2023047954, 2305114898, 2561032978, 2794799890, 0, 0, 0, 1217810963, 1452818963, 1704477203, 2023047699, 2305114643,
    2561032723, 2794799635, 0, 0, 0, 0, 1452814868, 1704473108, 2023043604, 2305110548, 2561028628, 2794795540,
    0, 0, 0, 0, 0, 1770271253, 2023109141, 2305045013, 2561028629, 2828415509, 0, 0,
    0, 0, 0, 0, 2023043606, 2303996438, 2554671638, 2828349974, 0, 0, 0, 0,
    0, 0, 0, 2303996439, 2522100247, 2790535703, 0, 0, 0, 0, 0, 0,
    0, 0, 2522100008, 2790535464, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 2789417305, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩

private def seed1_165 : Seed :=
  ⟨⟨[1, 2, 2, 4, 4, 12], 25⟩, [(1,2), (2,2), (3,2), (4,2), (5,3), (6,1), (8,2), (9,1)], #[
    0, 161400399985, 230118828145, 314927655025, 383378696305, 0, 518186943265, 0, 641076734065, 714359478385, 0, 0,
    228864984850, 289262962450, 357714003730, 457532871730, 518186943250, 0, 641081181970, 714361898770, 0, 0, 0, 284967995155,
    353419036435, 457532871715, 518186942995, 0, 641064404755, 714345121555, 0, 0, 0, 0, 384039326500, 457532712340,
    518190871060, 0, 640795969300, 713809299220, 0, 0, 0, 0, 0, 457532712085, 518190805525, 0,
    636501002005, 713808250645, 0, 0, 0, 0, 0, 0, 486726211750, 0, 641076394150, 723456181030,
    0, 0, 0, 0, 0, 0, 0, 594409697815, 655625564695, 724076605975, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 714462142840, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 714359730505, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 10911847473, 15206814753, 18967253793, 23262216993, 28598158113, 32386925345, 37150606113,
    40976597793, 45254787873, 0, 0, 15206814738, 18967253778, 23262216978, 28598158098, 32386925330, 37150606098, 40976597778, 45254787858,
    0, 0, 0, 18967253523, 23262216723, 28598157843, 32386925075, 37150605843, 40976597523, 45254787603, 0, 0,
    0, 0, 24035865108, 28598153748, 32369881620, 37154533908, 40976593428, 45254783508, 0, 0, 0, 0,
    0, 28598088213, 32369816085, 37154468373, 40976527893, 45254717973, 0, 0, 0, 0, 0, 0,
    32368767510, 36261413670, 40067303190, 45253669398, 0, 0, 0, 0, 0, 0, 0, 37154468375,
    40976527895, 44653883927, 0, 0, 0, 0, 0, 0, 0, 0, 40353603960, 44653883688,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 45154115913, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 682005553, 950440993, 1233806113,
    1502241569, 1787380513, 2023047969, 2322154273, 2561032993, 2790867745, 0, 0, 950440978, 1233806098, 1502241554, 1787380498,
    2023047954, 2322154258, 2561032978, 2790867730, 0, 0, 0, 1233805843, 1502241299, 1787380243, 2023047699, 2322154003,
    2561032723, 2790867475, 0, 0, 0, 0, 1452814868, 1704473108, 2023043604, 2305110548, 2561028628, 2794795540,
    0, 0, 0, 0, 0, 1687695893, 2022978069, 2305045013, 2561028629, 2794730005, 0, 0,
    0, 0, 0, 0, 2022978070, 2303996438, 2553627158, 2828284438, 0, 0, 0, 0,
    0, 0, 0, 2303996439, 2522100247, 2794730007, 0, 0, 0, 0, 0, 0,
    0, 0, 2522100008, 2794729768, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 2790465865, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩

private def seed1_166 : Seed :=
  ⟨⟨[1, 2, 4, 4, 4, 12], 25⟩, [(1,2), (2,2), (3,2), (4,2), (5,3), (6,1), (8,2), (9,1)], #[
    0, 160142108785, 230118828145, 298821527665, 363246037105, 0, 518186636065, 0, 641076734065, 714376190065, 0, 0,
    228864984850, 297316026130, 361740535570, 457532871730, 518186636050, 0, 641081181970, 714377627410, 0, 0, 0, 284967995155,
    353419036435, 457532871715, 518186942995, 0, 641064404755, 714345121555, 0, 0, 0, 0, 353150600980, 457532871460,
    518186938900, 0, 640795969300, 714344072980, 0, 0, 0, 0, 0, 457532805925, 518185890325, 0,
    636501002005, 714075637525, 0, 0, 0, 0, 0, 0, 486742923430, 0, 641076394150, 723455873830,
    0, 0, 0, 0, 0, 0, 0, 594404782615, 655625564695, 724076605975, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 714383499640, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 714376507705, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 10911847473, 14338790433, 18633757473, 22660289313, 28598158113, 32386618145, 37150298913,
    40976597793, 45254787873, 0, 0, 14338790418, 18633757458, 22660289298, 28598158098, 32386618130, 37150298898, 40976597778, 45254787858,
    0, 0, 0, 18967253523, 23262216723, 28598157843, 32386925075, 37150605843, 40976597523, 45254787603, 0, 0,
    0, 0, 23262212628, 28598153748, 32386920980, 37150601748, 40976593428, 45254783508, 0, 0, 0, 0,
    0, 28598088213, 32386920981, 37149553173, 40976527893, 45254717973, 0, 0, 0, 0, 0, 0,
    32368767510, 36261106470, 40067303190, 45253669398, 0, 0, 0, 0, 0, 0, 0, 37149553175,
    40976527895, 44648968727, 0, 0, 0, 0, 0, 0, 0, 0, 40353603960, 44648502168,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 45137346873, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 682005553, 917017633, 1185452833,
    1453888289, 1787380513, 2024182561, 2321847073, 2561032993, 2790560545, 0, 0, 917017618, 1185452818, 1453888274, 1787380498,
    2024182546, 2321847058, 2561032978, 2790560530, 0, 0, 0, 1233805843, 1502241299, 1787380243, 2023047699, 2322154003,
    2561032723, 2790867475, 0, 0, 0, 0, 1502241300, 1787376148, 2023043604, 2322149908, 2561028628, 2790863380,
    0, 0, 0, 0, 0, 1787376149, 2022978069, 2322149909, 2561028629, 2789814805, 0, 0,
    0, 0, 0, 0, 2022978070, 2303996438, 2552578838, 2828284438, 0, 0, 0, 0,
    0, 0, 0, 2322149911, 2522100247, 2789814807, 0, 0, 0, 0, 0, 0,
    0, 0, 2522100008, 2789348248, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 2790531385, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩

private def seed1_167 : Seed :=
  ⟨⟨[1, 4, 4, 4, 4, 12], 25⟩, [(1,2), (2,2), (3,2), (4,2), (5,3), (6,1), (8,2), (9,1)], #[
    0, 160142108785, 228860536945, 297311578225, 361736087665, 0, 518186636065, 0, 641076734065, 714377173105, 0, 0,
    228864984850, 297316026130, 361740535570, 457532871730, 518186636050, 0, 641081181970, 714377627410, 0, 0, 0, 297047590675,
    361472100115, 457532871715, 518186635795, 0, 641064404755, 714376578835, 0, 0, 0, 0, 357177132820, 457532871460,
    518186570260, 0, 640795969300, 714359801620, 0, 0, 0, 0, 0, 457532805925, 518185521685, 0,
    636501002005, 714091366165, 0, 0, 0, 0, 0, 0, 486743906470, 0, 641076394150, 723455873830,
    0, 0, 0, 0, 0, 0, 0, 594404782615, 655625564695, 724076605975, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 714383499640, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 723456967465, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 10043823153, 14338790433, 18633757473, 22660289313, 28598158113, 32386618145, 37150298913,
    40976597793, 45254787873, 0, 0, 14338790418, 18633757458, 22660289298, 28598158098, 32386618130, 37150298898, 40976597778, 45254787858,
    0, 0, 0, 18633757203, 22660289043, 28598157843, 32386617875, 37150298643, 40976597523, 45254787603, 0, 0,
    0, 0, 22391853588, 28598153748, 32386552340, 37150233108, 40976593428, 45254783508, 0, 0, 0, 0,
    0, 28598088213, 32386552341, 37149184533, 40976527893, 45254717973, 0, 0, 0, 0, 0, 0,
    32368767510, 36261106470, 40921023270, 45253669398, 0, 0, 0, 0, 0, 0, 0, 37149553175,
    40976527895, 44648968727, 0, 0, 0, 0, 0, 0, 0, 0, 40067274408, 44648567448,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 45215990569, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 648582193, 917017633, 1185452833,
    1453888289, 1787380513, 2024182561, 2321847073, 2561032993, 2790560545, 0, 0, 917017618, 1185452818, 1453888274, 1787380498,
    2024182546, 2321847058, 2561032978, 2790560530, 0, 0, 0, 1185452563, 1453888019, 1787380243, 2024182291, 2321846803,
    2561032723, 2790560275, 0, 0, 0, 0, 1453888020, 1787376148, 2024182292, 2321781268, 2561028628, 2790494740,
    0, 0, 0, 0, 0, 1787376149, 2024182293, 2321781269, 2561028629, 2789446165, 0, 0,
    0, 0, 0, 0, 2022978070, 2303996438, 2557559590, 2828284438, 0, 0, 0, 0,
    0, 0, 0, 2322149911, 2522100247, 2789814807, 0, 0, 0, 0, 0, 0,
    0, 0, 2486310568, 2789413528, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 2790535465, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩

private def seed1_168 : Seed :=
  ⟨⟨[0, 1, 2, 2, 10, 12], 25⟩, [(0,3), (2,3), (3,3), (4,4), (6,1), (8,1), (9,2)], #[
    0, 169809171505, 224855164705, 289279674145, 388317520945, 0, 517923488545, 0, 647017760545, 709800593185, 0, 0,
    223701538930, 288126048370, 0, 0, 517923488530, 0, 647017609330, 709795158130, 0, 0, 0, 299147751955,
    388317520915, 0, 517923488275, 0, 645413761555, 709853999635, 0, 0, 0, 0, 388317520660, 0,
    517923484180, 0, 645145326100, 709585564180, 0, 0, 0, 0, 0, 0, 490720499365, 0,
    647071154965, 715522196245, 0, 0, 0, 0, 0, 0, 490751764630, 0, 654752028070, 709794887830,
    0, 0, 0, 0, 0, 0, 0, 590194422055, 655625564455, 724076605735, 0, 0,
    0, 0, 0, 0, 0, 0, 647017730680, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 709802533225, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 10613052465, 15190348833, 19485315873, 24303256353, 28330771233, 32369885985, 36887151393,
    40976597793, 45254787873, 0, 0, 15190348818, 19485315858, 24303256338, 28330771218, 32369885970, 36887151378, 40976597778, 45254787858,
    0, 0, 0, 19485315603, 24303256083, 28330770963, 32369885715, 36887151123, 40976597523, 45254787603, 0, 0,
    0, 0, 24303251988, 28330766868, 32369881620, 36887147028, 40976593428, 45254783508, 0, 0, 0, 0,
    0, 28327428885, 32369816085, 36276737701, 40976527893, 45254717973, 0, 0, 0, 0, 0, 0,
    32385544726, 36276737446, 40975479318, 44362658326, 0, 0, 0, 0, 0, 0, 0, 36881838375,
    40438608167, 45254717735, 0, 0, 0, 0, 0, 0, 0, 0, 40438604088, 44648567416,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 45185442153, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 663376945, 949376033, 1217811233,
    1486242593, 1770341153, 2024096545, 2305114913, 2527413025, 2828419873, 0, 0, 949376018, 1217811218, 1486242578, 1770341138,
    2024096530, 2305114898, 2527413010, 2828419858, 0, 0, 0, 1217810963, 1486242323, 1770340883, 2024096275, 2305114643,
    2527412755, 2828419603, 0, 0, 0, 0, 1486238228, 1770336788, 2024092180, 2305110548, 2527408660, 2828415508,
    0, 0, 0, 0, 0, 1770271253, 2023109141, 2305045013, 2561028629, 2828415509, 0, 0,
    0, 0, 0, 0, 2018783766, 2320773654, 2555654678, 2824090134, 0, 0, 0, 0,
    0, 0, 0, 2320773415, 2522100007, 2790535463, 0, 0, 0, 0, 0, 0,
    0, 0, 2522095928, 2790531384, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 2772640105, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩

private def seed1_169 : Seed :=
  ⟨⟨[0, 0, 1, 4, 4, 15], 25⟩, [(0,1), (1,1), (3,1), (4,1), (6,1), (7,3), (8,1), (9,1)], #[
    0, 160147597105, 238545114145, 298913788705, 363338298145, 457534968865, 518186943265, 594437051425, 641135571745, 723540067105, 0, 0,
    238545114130, 298913788690, 363338298130, 457534968850, 518186943250, 594437051410, 641135571730, 723540067090, 0, 0, 0, 283830167155,
    352532866675, 0, 518186942995, 0, 641058908275, 723540066835, 0, 0, 0, 0, 384574108180, 457534739860,
    518190871060, 594436822420, 641737372180, 723543994900, 0, 0, 0, 0, 0, 457534739605, 518190805525, 594436822165,
    637442404885, 723543929365, 0, 0, 0, 0, 0, 0, 495298320550, 0, 641058699430, 723489735190,
    0, 0, 0, 0, 0, 0, 0, 594409693495, 655625560375, 723258712375, 0, 0,
    0, 0, 0, 0, 0, 0, 641058698920, 714899330200, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 723539665225, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 10043823153, 14904824865, 18967253793, 23262216993, 28598158113, 32318767905, 37150606113,
    40976597793, 45203669793, 0, 0, 14904824850, 18967253778, 23262216978, 28598158098, 32318767890, 37150606098, 40976597778, 45203669778,
    0, 0, 0, 18967253523, 23262216723, 28598157843, 32318767635, 37150605843, 40976597523, 45203669523, 0, 0,
    0, 0, 24032719380, 28598153748, 32322695700, 37154533908, 40976593428, 45207597588, 0, 0, 0, 0,
    0, 28598088213, 32322630165, 37154468373, 40976527893, 45207532053, 0, 0, 0, 0, 0, 0,
    32368767510, 36294967830, 40923120150, 45253669398, 0, 0, 0, 0, 0, 0, 0, 36063945015,
    40908366135, 44653879607, 0, 0, 0, 0, 0, 0, 0, 0, 40067274408, 44647453848,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 45203267913, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 648582193, 929403937, 1183404833,
    1451836193, 1787380513, 1985561377, 2253996833, 2556773153, 2790867745, 0, 0, 929403922, 1183404818, 1451836178, 1787380498,
    1985561362, 2253996818, 2556773138, 2790867730, 0, 0, 0, 1183404563, 1451835923, 1787380243, 1985561107, 2253996563,
    2556772883, 2790867475, 0, 0, 0, 0, 1501966868, 1754608148, 1989489172, 2257924628, 2556768788, 2794795540,
    0, 0, 0, 0, 0, 1754542613, 1989423637, 2257859093, 2556703253, 2794730005, 0, 0,
    0, 0, 0, 0, 2022978070, 2303996438, 2557690390, 2828284438, 0, 0, 0, 0,
    0, 0, 0, 2257854775, 2522095927, 2794725687, 0, 0, 0, 0, 0, 0,
    0, 0, 2486310568, 2788299928, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 2790465865, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩

private def seed1_170 : Seed :=
  ⟨⟨[0, 0, 0, 1, 9, 15], 25⟩, [(0,1), (1,1), (2,1), (6,1), (7,4), (8,1), (9,1)], #[
    0, 165769737265, 234489213985, 307248124705, 388852302625, 453292540705, 517923488545, 590194623265, 654825571105, 724078773025, 0, 0,
    234489213970, 307248124690, 388852302610, 453292540690, 517923488530, 590194623250, 654825571090, 724078773010, 0, 0, 0, 307248124435,
    388852302355, 453292540435, 517923488275, 590194622995, 654825570835, 724078772755, 0, 0, 0, 0, 0, 0,
    517923484180, 0, 654825566740, 724078768660, 0, 0, 0, 0, 0, 0, 499056548005, 0,
    655627661845, 724078703125, 0, 0, 0, 0, 0, 0, 499056486550, 0, 655610884630, 709509806230,
    0, 0, 0, 0, 0, 0, 0, 590194352455, 654618861895, 724076536135, 0, 0,
    0, 0, 0, 0, 0, 0, 646194533800, 710619043480, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 723521839465, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 10360411185, 14655575073, 19200103201, 24301159201, 28330771233, 32323748641, 36887151393,
    40913683233, 45254787873, 0, 0, 14655575058, 19200103186, 24301159186, 28330771218, 32323748626, 36887151378, 40913683218, 45254787858,
    0, 0, 0, 19200102931, 24301158931, 28330770963, 32323748371, 36887151123, 40913682963, 45254787603, 0, 0,
    0, 0, 24301154836, 28330766868, 32323744276, 36887147028, 40913678868, 45254783508, 0, 0, 0, 0,
    0, 28327555605, 32369816085, 36883935765, 40976527893, 45254717973, 0, 0, 0, 0, 0, 0,
    32385544726, 37135594006, 40975479318, 45220114966, 0, 0, 0, 0, 0, 0, 0, 36143571271,
    40438538567, 45203267911, 0, 0, 0, 0, 0, 0, 0, 0, 40335709608, 44362241688,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 44413690217, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 646403121, 915035169, 1198150433,
    1518748449, 1755661089, 1990542113, 2258977569, 2527413025, 2825208609, 0, 0, 915035154, 1198150418, 1518748434, 1755661074,
    1990542098, 2258977554, 2527413010, 2825208594, 0, 0, 0, 1198150163, 1518748179, 1755660819, 1990541843, 2258977299,
    2527412755, 2825208339, 0, 0, 0, 0, 1518744084, 1755656724, 1990537748, 2258973204, 2527408660, 2825204244,
    0, 0, 0, 0, 0, 1752445461, 2019832341, 2305045013, 2556703253, 2825138709, 0, 0,
    0, 0, 0, 0, 2024092182, 2320773654, 2557751830, 2775855638, 0, 0, 0, 0,
    0, 0, 0, 2320703815, 2522030407, 2790465863, 0, 0, 0, 0, 0, 0,
    0, 0, 2519864744, 2771523224, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 2772640105, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩

private def seed1_171 : Seed :=
  ⟨⟨[0, 0, 0, 4, 12, 15], 25⟩, [(0,1), (1,1), (2,1), (6,1), (7,4), (8,1), (9,1)], #[
    0, 165232874545, 233952351265, 315804504865, 388818879265, 444702737185, 517180310305, 581604819745, 654825571105, 723540067105, 0, 0,
    233952351250, 315804504850, 388818879250, 444702737170, 517180310290, 581604819730, 654825571090, 723540067090, 0, 0, 0, 315804504595,
    388818878995, 444702736915, 517180310035, 581604819475, 654825570835, 723540066835, 0, 0, 0, 0, 0, 0,
    518190871060, 0, 654825566740, 723543994900, 0, 0, 0, 0, 0, 0, 518190805525, 0,
    636495493285, 723543929365, 0, 0, 0, 0, 0, 0, 518174028310, 0, 636495439990, 709509814390,
    0, 0, 0, 0, 0, 0, 0, 594203058535, 655607669095, 724058710375, 0, 0,
    0, 0, 0, 0, 0, 0, 636495439480, 711155914360, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 723539665225, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 10345616433, 14640583713, 18967253793, 24300307233, 28090909473, 31849005857, 36143973153,
    40913683233, 45203669793, 0, 0, 14640583698, 18967253778, 24300307218, 28090909458, 31849005842, 36143973138, 40913683218, 45203669778,
    0, 0, 0, 18967253523, 24300306963, 28090909203, 31849005587, 36143972883, 40913682963, 45203669523, 0, 0,
    0, 0, 24032719380, 28598153748, 32322695700, 37154533908, 40913678868, 45207597588, 0, 0, 0, 0,
    0, 28598088213, 32322630165, 37154468373, 40976527893, 45207532053, 0, 0, 0, 0, 0, 0,
    32368767510, 37137691158, 40975479318, 45253669398, 0, 0, 0, 0, 0, 0, 0, 36863943015,
    40975409511, 44447244647, 0, 0, 0, 0, 0, 0, 0, 0, 40335709608, 44647453848,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 45203267913, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 648385585, 916821025, 1183404833,
    1516847905, 1784234785, 1985561377, 2321105697, 2527413025, 2790867745, 0, 0, 916821010, 1183404818, 1516847890, 1784234770,
    1985561362, 2321105682, 2527413010, 2790867730, 0, 0, 0, 1183404563, 1516847635, 1784234515, 1985561107, 2321105427,
    2527412755, 2790867475, 0, 0, 0, 0, 1501966868, 1754608148, 1989489172, 2257924628, 2527408660, 2794795540,
    0, 0, 0, 0, 0, 1754542613, 1989423637, 2257859093, 2556703253, 2794730005, 0, 0,
    0, 0, 0, 0, 2022978070, 2303996438, 2560963094, 2777952790, 0, 0, 0, 0,
    0, 0, 0, 2302878055, 2504204647, 2772640103, 0, 0, 0, 0, 0, 0,
    0, 0, 2486310312, 2771522712, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 2790465865, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩

private def seed1_172 : Seed :=
  ⟨⟨[9, 10, 2, 2, 2, 4], 25⟩, [(2,3), (3,3), (4,3), (5,4), (6,1), (8,1), (9,2)], #[
    0, 0, 0, 0, 0, 0, 517918175905, 0, 645657700465, 697197566065, 0, 0,
    228817662370, 297268703650, 361693213090, 0, 488159728690, 0, 645658079650, 693512852530, 0, 0, 0, 298123205155,
    362547714595, 453238203715, 517918173715, 0, 645657167635, 697200903955, 0, 0, 0, 0, 358252747300, 453238203700,
    517918108180, 0, 645640390420, 697184126740, 0, 0, 0, 0, 0, 453238203445, 517917059605, 0,
    645371954965, 696915691285, 0, 0, 0, 0, 0, 0, 488054732950, 0, 654741492790, 697197230230,
    0, 0, 0, 0, 0, 0, 0, 590109420055, 645658092055, 724076605975, 0, 0,
    0, 0, 0, 0, 0, 0, 645657698680, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 697197687145, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 11418358833, 14301104673, 18579294753, 22605826593, 28330578993, 32369885985, 36881838753,
    40353630753, 45254787873, 0, 0, 14301103890, 18579293970, 22605825810, 28330513458, 32369885970, 36881838498, 40353629970, 45254787858,
    0, 0, 0, 18632712723, 22659244563, 28330578963, 32369885715, 36881836563, 40353964563, 45254787603, 0, 0,
    0, 0, 22390809108, 28330578708, 32369881620, 36881771028, 40352915988, 45254783508, 0, 0, 0, 0,
    0, 28330574613, 32369816085, 36880722453, 40336138773, 45254717973, 0, 0, 0, 0, 0, 0,
    32382468886, 36266202166, 40972403478, 43574855446, 0, 0, 0, 0, 0, 0, 0, 36881838615,
    40892641815, 45254717975, 0, 0, 0, 0, 0, 0, 0, 0, 40353602088, 43592724856,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 45185442153, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 680940593, 949376033, 1217811233,
    1486242593, 1770341153, 2023113505, 2305114913, 2555790113, 2828419873, 0, 0, 949376018, 1217811218, 1486242578, 1770341138,
    2023113490, 2305114898, 2555790098, 2828419858, 0, 0, 0, 1217810963, 1486242323, 1770340883, 2023113235, 2305114643,
    2555789843, 2828419603, 0, 0, 0, 0, 1486238228, 1770336788, 2023109140, 2305110548, 2555785748, 2828415508,
    0, 0, 0, 0, 0, 1770271253, 2023109141, 2305045013, 2554737173, 2828415509, 0, 0,
    0, 0, 0, 0, 2018783766, 2317697814, 2555654678, 2824090134, 0, 0, 0, 0,
    0, 0, 0, 2305045015, 2522100247, 2824090135, 0, 0, 0, 0, 0, 0,
    0, 0, 2522100008, 2707768104, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 2822971753, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩

private def seed1_173 : Seed :=
  ⟨⟨[9, 2, 10, 2, 2, 4], 25⟩, [(1,3), (3,3), (4,3), (5,4), (6,1), (8,1), (9,2)], #[
    0, 0, 0, 0, 0, 0, 517918172065, 0, 645656717425, 701491484785, 0, 0,
    249502983490, 298123205170, 362547714610, 453238207810, 517918177810, 0, 645658216210, 701495871250, 0, 0, 0, 297000268195,
    361424777635, 0, 488159728675, 0, 645657031075, 693512852515, 0, 0, 0, 0, 371924771620, 453238207780,
    517918046740, 0, 645624661780, 701462316820, 0, 0, 0, 0, 0, 453238207525, 517916998165, 0,
    645356226325, 701193881365, 0, 0, 0, 0, 0, 0, 488071506070, 0, 654741558310, 701491148950,
    0, 0, 0, 0, 0, 0, 0, 590109358615, 645663437335, 724076605975, 0, 0,
    0, 0, 0, 0, 0, 0, 645656715640, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 701491605865, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 10006137393, 15713326113, 18632712993, 22659244833, 28330644513, 32369885985, 36881834913,
    40353964833, 45254787873, 0, 0, 15713326098, 18632712978, 22659244818, 28330644498, 32369885970, 36881840658, 40353964818, 45254787858,
    0, 0, 0, 18562516755, 22589048595, 28330513443, 32369885715, 36881834403, 40353564435, 45254787603, 0, 0,
    0, 0, 23245500948, 28330643988, 32369881620, 36881709588, 40358261268, 45254783508, 0, 0, 0, 0,
    0, 28330639893, 32369816085, 36880661013, 40341484053, 45254717973, 0, 0, 0, 0, 0, 0,
    32383517206, 36266267686, 40973451798, 43843225366, 0, 0, 0, 0, 0, 0, 0, 36881838615,
    40892641815, 45254717975, 0, 0, 0, 0, 0, 0, 0, 0, 40353636648, 43861156216,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 45185442153, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 680940593, 949376033, 1217811233,
    1486242593, 1770341153, 2023113505, 2305114913, 2555790113, 2828419873, 0, 0, 949376018, 1217811218, 1486242578, 1770341138,
    2023113490, 2305114898, 2555790098, 2828419858, 0, 0, 0, 1217810963, 1486242323, 1770340883, 2023113235, 2305114643,
    2555789843, 2828419603, 0, 0, 0, 0, 1486238228, 1770664468, 2023109140, 2305110548, 2555785748, 2828415508,
    0, 0, 0, 0, 0, 1770664469, 2023109141, 2305045013, 2554737173, 2828415509, 0, 0,
    0, 0, 0, 0, 2018783766, 2318746134, 2555654678, 2824090134, 0, 0, 0, 0,
    0, 0, 0, 2305045015, 2522100247, 2824090135, 0, 0, 0, 0, 0, 0,
    0, 0, 2522100008, 2741322024, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 2822971753, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩

private def seed1_174 : Seed :=
  ⟨⟨[1, 10, 10, 2, 2, 4], 25⟩, [(2,3), (3,2), (4,2), (5,3), (6,1), (8,1), (9,2)], #[
    0, 181282445425, 249733486705, 297328351345, 361752860785, 0, 517918177825, 0, 645658191985, 701491484785, 0, 0,
    0, 298123203490, 362547712930, 453237883810, 486747507250, 0, 645658216210, 701495871250, 0, 0, 0, 298123203235,
    362547712675, 453237883555, 486747507235, 0, 645657167635, 697200903955, 0, 0, 0, 0, 359207110420, 453237881380,
    517918138900, 0, 645648254740, 701462316820, 0, 0, 0, 0, 0, 453237815845, 517917090325, 0,
    645379819285, 701193881365, 0, 0, 0, 0, 0, 0, 486744402070, 0, 654736374310, 701491148950,
    0, 0, 0, 0, 0, 0, 0, 590109450775, 645663437335, 724076605975, 0, 0,
    0, 0, 0, 0, 0, 0, 645658190200, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 701491605865, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 11418358833, 15713326113, 18632712993, 22659244833, 28330644513, 32369885985, 36881840673,
    40353964833, 45254787873, 0, 0, 15713326098, 18632712978, 22659244818, 28330644498, 32369885970, 36881830818, 40353964818, 45254787858,
    0, 0, 0, 18632712723, 22659244563, 28330578963, 32369885715, 36881830563, 40353964563, 45254787603, 0, 0,
    0, 0, 23245500948, 28330643988, 32369881620, 36881801748, 40358261268, 45254783508, 0, 0, 0, 0,
    0, 28330639893, 32369816085, 36880753173, 40341484053, 45254717973, 0, 0, 0, 0, 0, 0,
    32383517206, 36261083686, 40973451798, 43843225366, 0, 0, 0, 0, 0, 0, 0, 36881838615,
    40892641815, 45254717975, 0, 0, 0, 0, 0, 0, 0, 0, 40353479208, 43861156216,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 45185442153, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 680940593, 949376033, 1217811233,
    1486242593, 1770341153, 2023113505, 2305114913, 2555790113, 2828419873, 0, 0, 949376018, 1217811218, 1486242578, 1770341138,
    2023113490, 2305114898, 2555790098, 2828419858, 0, 0, 0, 1217810963, 1486242323, 1770340883, 2023113235, 2305114643,
    2555789843, 2828419603, 0, 0, 0, 0, 1486238228, 1770664468, 2023109140, 2305110548, 2555785748, 2828415508,
    0, 0, 0, 0, 0, 1770664469, 2023109141, 2305045013, 2554737173, 2828415509, 0, 0,
    0, 0, 0, 0, 2018783766, 2318746134, 2555654678, 2824090134, 0, 0, 0, 0,
    0, 0, 0, 2305045015, 2522100247, 2824090135, 0, 0, 0, 0, 0, 0,
    0, 0, 2522100008, 2741322024, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 2822971753, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩

private def seed1_175 : Seed :=
  ⟨⟨[9, 2, 2, 10, 2, 4], 25⟩, [(1,3), (2,3), (4,3), (5,4), (6,1), (8,1), (9,2)], #[
    0, 0, 0, 0, 0, 0, 517918106785, 0, 645640005745, 705769674865, 0, 0,
    229403728450, 318222460210, 371924771890, 453238211890, 517918116370, 0, 645642487570, 705774061330, 0, 0, 0, 318222460195,
    371924771875, 453238211875, 517918050835, 0, 645625710355, 705757284115, 0, 0, 0, 0, 357129810340, 0,
    488159728420, 0, 645640253860, 693512852260, 0, 0, 0, 0, 0, 453238211365, 517915953685, 0,
    645088839445, 705220413205, 0, 0, 0, 0, 0, 0, 488088217750, 0, 654741623590, 705769339030,
    0, 0, 0, 0, 0, 0, 0, 590108314135, 645732250135, 724076605975, 0, 0,
    0, 0, 0, 0, 0, 0, 645640003960, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 705769795945, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 10042778673, 14337745953, 20008293153, 23245505313, 28330709793, 32369885985, 36881769633,
    40358265633, 45254787873, 0, 0, 14337745938, 20008293138, 23245505298, 28330709778, 32369885970, 36881779218, 40358265618, 45254787858,
    0, 0, 0, 20008292883, 23245505043, 28330709523, 32369885715, 36881713683, 40358265363, 45254787603, 0, 0,
    0, 0, 22320613140, 28330513188, 32369881620, 36881768868, 40352515860, 45254783508, 0, 0, 0, 0,
    0, 28330701333, 32369816085, 36879616533, 40974561813, 45254717973, 0, 0, 0, 0, 0, 0,
    32384561686, 36266332966, 40974496278, 44110612246, 0, 0, 0, 0, 0, 0, 0, 36881838615,
    40892641815, 45254717975, 0, 0, 0, 0, 0, 0, 0, 0, 40352653608, 44129526136,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 45185442153, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 680940593, 949376033, 1217811233,
    1486242593, 1770668833, 2023113505, 2305114913, 2555790113, 2828419873, 0, 0, 949376018, 1217811218, 1486242578, 1770668818,
    2023113490, 2305114898, 2555790098, 2828419858, 0, 0, 0, 1217810963, 1486242323, 1770668563, 2023113235, 2305114643,
    2555789843, 2828419603, 0, 0, 0, 0, 1486238228, 1770336788, 2023109140, 2305110548, 2555785748, 2828415508,
    0, 0, 0, 0, 0, 1770271253, 2024026645, 2305045013, 2560897557, 2828415509, 0, 0,
    0, 0, 0, 0, 2024026646, 2319790614, 2560897558, 2824090134, 0, 0, 0, 0,
    0, 0, 0, 2305045015, 2560897559, 2824090135, 0, 0, 0, 0, 0, 0,
    0, 0, 2522100008, 2758095144, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 2822971753, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩

private def seed1_176 : Seed :=
  ⟨⟨[1, 10, 2, 10, 2, 4], 25⟩, [(2,2), (3,3), (4,2), (5,3), (6,1), (8,1), (9,2)], #[
    0, 181549832305, 228877310065, 318451914865, 357726328945, 0, 517918116385, 0, 645642463345, 705769674865, 0, 0,
    229403727010, 0, 358252745890, 453237879970, 486784148530, 0, 645642487570, 705774061330, 0, 0, 0, 318455252755,
    363502077715, 453237885475, 517918204435, 0, 645665031955, 705757284115, 0, 0, 0, 0, 358252745380, 453237879460,
    486730730020, 0, 645640390420, 697184126740, 0, 0, 0, 0, 0, 453237754405, 517916107285, 0,
    645128161045, 705220413205, 0, 0, 0, 0, 0, 0, 486728673430, 0, 654736312870, 705769339030,
    0, 0, 0, 0, 0, 0, 0, 590108467735, 645732250135, 724076605975, 0, 0,
    0, 0, 0, 0, 0, 0, 645642461560, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 705769795945, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 11418358833, 14337745953, 20008293153, 23245505313, 28330709793, 32369885985, 36881779233,
    40358265633, 45254787873, 0, 0, 14337745938, 20008293138, 23245505298, 28330709778, 32369885970, 36881765538, 40358265618, 45254787858,
    0, 0, 0, 20008292883, 23245505043, 28330709523, 32369885715, 36881867283, 40358265363, 45254787603, 0, 0,
    0, 0, 22390809108, 28330578708, 32369881620, 36881765028, 40352915988, 45254783508, 0, 0, 0, 0,
    0, 28330701333, 32369816085, 36879770133, 40974561813, 45254717973, 0, 0, 0, 0, 0, 0,
    32384561686, 36261022246, 40974496278, 44110612246, 0, 0, 0, 0, 0, 0, 0, 36881838615,
    40892641815, 45254717975, 0, 0, 0, 0, 0, 0, 0, 0, 40352434728, 44129526136,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 45185442153, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 680940593, 949376033, 1217811233,
    1486242593, 1770668833, 2023113505, 2305114913, 2555790113, 2828419873, 0, 0, 949376018, 1217811218, 1486242578, 1770668818,
    2023113490, 2305114898, 2555790098, 2828419858, 0, 0, 0, 1217810963, 1486242323, 1770668563, 2023113235, 2305114643,
    2555789843, 2828419603, 0, 0, 0, 0, 1486238228, 1770336788, 2023109140, 2305110548, 2555785748, 2828415508,
    0, 0, 0, 0, 0, 1770271253, 2024026645, 2305045013, 2560897557, 2828415509, 0, 0,
    0, 0, 0, 0, 2024026646, 2319790614, 2560897558, 2824090134, 0, 0, 0, 0,
    0, 0, 0, 2305045015, 2560897559, 2824090135, 0, 0, 0, 0, 0, 0,
    0, 0, 2522100008, 2758095144, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 2822971753, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩

private def seed1_177 : Seed :=
  ⟨⟨[1, 2, 10, 10, 2, 4], 25⟩, [(1,2), (3,3), (4,2), (5,3), (6,1), (8,1), (9,2)], #[
    0, 160158881905, 250268260465, 318719301745, 363514468465, 0, 517918204705, 0, 645665073265, 705769674865, 0, 0,
    250272646930, 318723688210, 363518854930, 453237885490, 517918204690, 0, 645665097490, 705774061330, 0, 0, 0, 0,
    353957778595, 453237875875, 486784148515, 0, 645625710355, 705757284115, 0, 0, 0, 0, 353957778340, 453237875620,
    486784148260, 0, 645624661780, 701462316820, 0, 0, 0, 0, 0, 453237842725, 517917520405, 0,
    645489919765, 705220413205, 0, 0, 0, 0, 0, 0, 486751283350, 0, 654736401190, 705769339030,
    0, 0, 0, 0, 0, 0, 0, 590109880855, 645732250135, 724076605975, 0, 0,
    0, 0, 0, 0, 0, 0, 645665071480, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 705769795945, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 10042778673, 15713326113, 20008293153, 23245505313, 28330709793, 32369885985, 36881867553,
    40358265633, 45254787873, 0, 0, 15713326098, 20008293138, 23245505298, 28330709778, 32369885970, 36881867538, 40358265618, 45254787858,
    0, 0, 0, 20008292883, 23245505043, 28330709523, 32369885715, 36881700003, 40358265363, 45254787603, 0, 0,
    0, 0, 23245500948, 28330643988, 32369881620, 36881699748, 40358261268, 45254783508, 0, 0, 0, 0,
    0, 28324803093, 32369816085, 36881183253, 40341484053, 45254717973, 0, 0, 0, 0, 0, 0,
    32301003286, 36261110566, 40890937878, 44110612246, 0, 0, 0, 0, 0, 0, 0, 36881838615,
    40892641815, 45254717975, 0, 0, 0, 0, 0, 0, 0, 0, 40354066728, 44129526136,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 45185442153, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 680940593, 949376033, 1217811233,
    1486242593, 1770668833, 2023113505, 2305114913, 2555790113, 2828419873, 0, 0, 949376018, 1217811218, 1486242578, 1770668818,
    2023113490, 2305114898, 2555790098, 2828419858, 0, 0, 0, 1217810963, 1486242323, 1770668563, 2023113235, 2305114643,
    2555789843, 2828419603, 0, 0, 0, 0, 1486238228, 1770664468, 2023109140, 2305110548, 2555785748, 2828415508,
    0, 0, 0, 0, 0, 1770664469, 2018128405, 2305045013, 2521444885, 2828415509, 0, 0,
    0, 0, 0, 0, 2018128406, 2236232214, 2554999318, 2824090134, 0, 0, 0, 0,
    0, 0, 0, 2305045015, 2560897559, 2824090135, 0, 0, 0, 0, 0, 0,
    0, 0, 2521444648, 2758095144, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 2822971753, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩

private def seed1_178 : Seed :=
  ⟨⟨[9, 2, 2, 2, 3, 4], 25⟩, [(1,3), (2,3), (3,3), (5,4), (6,2), (8,1), (9,1)], #[
    0, 0, 0, 0, 0, 0, 503637776545, 0, 645371623585, 724075488625, 0, 0,
    234488952130, 303208428850, 374107366450, 453288350770, 503642163730, 0, 645374904850, 724075501330, 0, 0, 0, 303208428835,
    374107366435, 453288350755, 503625386515, 0, 645358127635, 724075435795, 0, 0, 0, 0, 374107366180, 453288350500,
    503356951060, 0, 645089692180, 724074387220, 0, 0, 0, 0, 0, 0, 488159724325, 0,
    645371830645, 693512848165, 0, 0, 0, 0, 0, 0, 503637452950, 0, 655543845670, 693457070230,
    0, 0, 0, 0, 0, 0, 0, 0, 645657692695, 724076605975, 0, 0,
    0, 0, 0, 0, 0, 0, 645371621800, 693457069720, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 723521839465, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 10360411185, 14655378465, 18950345505, 23497949985, 28327625505, 32369885985, 36880721265,
    40925283105, 45254787873, 0, 0, 14655378450, 18950345490, 23497949970, 28327625490, 32369885970, 36880733970, 40925283090, 45254787858,
    0, 0, 0, 18950345235, 23497949715, 28327625235, 32369885715, 36880668435, 40925282835, 45254787603, 0, 0,
    0, 0, 23497945620, 28327621140, 32369881620, 36879619860, 40925278740, 45254783508, 0, 0, 0, 0,
    0, 28330509093, 32369816085, 36880720245, 40335738645, 45254717973, 0, 0, 0, 0, 0, 0,
    31477369366, 37068555046, 40925147670, 45220114966, 0, 0, 0, 0, 0, 0, 0, 36881838615,
    40892641815, 45254717975, 0, 0, 0, 0, 0, 0, 0, 0, 40335929640, 43341202216,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 45185442153, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 680940593, 949376033, 1217811233,
    1486242593, 1770341153, 2023113505, 2305114913, 2557821729, 2826257185, 0, 0, 949376018, 1217811218, 1486242578, 1770341138,
    2023113490, 2305114898, 2557821714, 2826257170, 0, 0, 0, 1217810963, 1486242323, 1770340883, 2023113235, 2305114643,
    2557821459, 2826256915, 0, 0, 0, 0, 1486238228, 1770336788, 2023109140, 2305110548, 2557817364, 2826252820,
    0, 0, 0, 0, 0, 1770271253, 2023109141, 2305045013, 2554737173, 2828415509, 0, 0,
    0, 0, 0, 0, 2018783766, 2270442006, 2555654678, 2824090134, 0, 0, 0, 0,
    0, 0, 0, 2305045015, 2522100247, 2824090135, 0, 0, 0, 0, 0, 0,
    0, 0, 2522100008, 2707768104, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 2822971753, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩

private def seed1_179 : Seed :=
  ⟨⟨[1, 10, 2, 2, 3, 4], 25⟩, [(2,2), (3,2), (4,3), (5,3), (6,2), (8,1), (9,1)], #[
    0, 182693672305, 225108960625, 289533470065, 0, 453289194865, 503642163745, 0, 645374904865, 697555178545, 0, 0,
    224799398050, 289223907490, 374001277090, 0, 503636727970, 0, 645410142370, 724075501330, 0, 0, 0, 303208486675,
    374004615715, 453289203475, 503695581715, 0, 645410628115, 697555178515, 0, 0, 0, 0, 373987838500, 453289137940,
    503427146260, 0, 645142192660, 697555178260, 0, 0, 0, 0, 0, 453289193845, 486462294565, 0,
    645371954965, 696915691285, 0, 0, 0, 0, 0, 0, 503636469910, 0, 655557351190, 696949749910,
    0, 0, 0, 0, 0, 0, 0, 0, 645658092055, 724076605975, 0, 0,
    0, 0, 0, 0, 0, 0, 645374874280, 696914482840, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 723521839465, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 11418358833, 14655378465, 18950345505, 23497949985, 28327625505, 32369885985, 36880721265,
    40925283105, 45254787873, 0, 0, 14655378450, 18950345490, 23497949970, 28327625490, 32369885970, 36880733970, 40925283090, 45254787858,
    0, 0, 0, 18950345235, 23497949715, 28327625235, 32369885715, 36880668435, 40925282835, 45254787603, 0, 0,
    0, 0, 23497945620, 28327621140, 32369881620, 36879619860, 40925278740, 45254783508, 0, 0, 0, 0,
    0, 28330574613, 32369816085, 36880720245, 40336138773, 45254717973, 0, 0, 0, 0, 0, 0,
    31477768726, 37082060566, 40925147670, 45220114966, 0, 0, 0, 0, 0, 0, 0, 36881838615,
    40892641815, 45254717975, 0, 0, 0, 0, 0, 0, 0, 0, 40335929640, 43591758136,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 45185442153, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 680940593, 949376033, 1217811233,
    1486242593, 1770341153, 2023113505, 2305114913, 2557821729, 2826257185, 0, 0, 949376018, 1217811218, 1486242578, 1770341138,
    2023113490, 2305114898, 2557821714, 2826257170, 0, 0, 0, 1217810963, 1486242323, 1770340883, 2023113235, 2305114643,
    2557821459, 2826256915, 0, 0, 0, 0, 1486238228, 1770336788, 2023109140, 2305110548, 2557817364, 2826252820,
    0, 0, 0, 0, 0, 1770271253, 2023109141, 2305045013, 2554737173, 2828415509, 0, 0,
    0, 0, 0, 0, 2018783766, 2270442006, 2555654678, 2824090134, 0, 0, 0, 0,
    0, 0, 0, 2305045015, 2522100247, 2824090135, 0, 0, 0, 0, 0, 0,
    0, 0, 2522100008, 2724544824, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 2822971753, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩

private def seed1_180 : Seed :=
  ⟨⟨[1, 2, 10, 2, 3, 4], 25⟩, [(1,2), (3,2), (4,3), (5,3), (6,2), (8,1), (9,1)], #[
    0, 156389487985, 251413144945, 303208539505, 0, 453290239345, 503695581985, 0, 645410628385, 701850145825, 0, 0,
    251413157650, 303208552210, 374004615730, 453290252050, 503695581970, 0, 645410628370, 701850145810, 0, 0, 0, 284928940195,
    374000228515, 0, 503619950755, 0, 645410138275, 724075435795, 0, 0, 0, 0, 374041256740, 453290120980,
    504281838100, 0, 645713768980, 701850145300, 0, 0, 0, 0, 0, 453290238325, 486515712805, 0,
    645356226325, 701193881365, 0, 0, 0, 0, 0, 0, 503619758230, 0, 655574062870, 701244713110,
    0, 0, 0, 0, 0, 0, 0, 0, 645663437335, 724076605975, 0, 0,
    0, 0, 0, 0, 0, 0, 645358097320, 701192672920, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 723521839465, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 10360411185, 15713326113, 18950345505, 23497949985, 28327625505, 32369885985, 36880721265,
    40925283105, 45254787873, 0, 0, 15713326098, 18950345490, 23497949970, 28327625490, 32369885970, 36880733970, 40925283090, 45254787858,
    0, 0, 0, 18950345235, 23497949715, 28327625235, 32369885715, 36880668435, 40925282835, 45254787603, 0, 0,
    0, 0, 23245500948, 27238478356, 32369881620, 36879619860, 40358261268, 45254783508, 0, 0, 0, 0,
    0, 28330639893, 32369816085, 36880720245, 40341484053, 45254717973, 0, 0, 0, 0, 0, 0,
    31483114006, 37098772246, 40925147670, 45220114966, 0, 0, 0, 0, 0, 0, 0, 36881838615,
    40892641815, 45254717975, 0, 0, 0, 0, 0, 0, 0, 0, 40335929640, 43860193576,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 45185442153, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 680940593, 949376033, 1217811233,
    1486242593, 1770341153, 2023113505, 2305114913, 2557821729, 2826257185, 0, 0, 949376018, 1217811218, 1486242578, 1770341138,
    2023113490, 2305114898, 2557821714, 2826257170, 0, 0, 0, 1217810963, 1486242323, 1770340883, 2023113235, 2305114643,
    2557821459, 2826256915, 0, 0, 0, 0, 1468674580, 1770664468, 1971991060, 2305110548, 2557817364, 2826252820,
    0, 0, 0, 0, 0, 1770664469, 2023109141, 2305045013, 2554737173, 2828415509, 0, 0,
    0, 0, 0, 0, 1971991062, 2270442006, 2555654678, 2824090134, 0, 0, 0, 0,
    0, 0, 0, 2305045015, 2522100247, 2824090135, 0, 0, 0, 0, 0, 0,
    0, 0, 2522100008, 2741322024, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 2822971753, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩

private def seed1_181 : Seed :=
  ⟨⟨[1, 2, 2, 10, 3, 4], 25⟩, [(1,2), (2,2), (4,3), (5,3), (6,2), (8,1), (9,1)], #[
    0, 165769655665, 234489128305, 320132556145, 0, 453291222385, 504281842465, 0, 645713773345, 706145112865, 0, 0,
    234489141010, 320132568850, 374041257010, 453291235090, 504281842450, 0, 645713773330, 706145112850, 0, 0, 0, 320132503315,
    374041256995, 453291169555, 504281842195, 0, 645713773075, 706145112595, 0, 0, 0, 0, 373983451300, 0,
    503351515300, 0, 645141702820, 724074387220, 0, 0, 0, 0, 0, 453291221365, 487101973285, 0,
    645088839445, 705220413205, 0, 0, 0, 0, 0, 0, 503351388310, 0, 655589791510, 705271244950,
    0, 0, 0, 0, 0, 0, 0, 0, 645732250135, 724076605975, 0, 0,
    0, 0, 0, 0, 0, 0, 645089662120, 705219204760, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 723521839465, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 10360411185, 14655378465, 20008293153, 23245505313, 27238482721, 32369885985, 36880721265,
    40358265633, 45254787873, 0, 0, 14655378450, 20008293138, 23245505298, 27238482706, 32369885970, 36880733970, 40358265618, 45254787858,
    0, 0, 0, 20008292883, 23245505043, 27238482451, 32369885715, 36880668435, 40358265363, 45254787603, 0, 0,
    0, 0, 23497945620, 28327621140, 32369881620, 36879619860, 40925278740, 45254783508, 0, 0, 0, 0,
    0, 28330701333, 32369816085, 36880720245, 40974561813, 45254717973, 0, 0, 0, 0, 0, 0,
    31551926806, 37114500886, 40925147670, 45220114966, 0, 0, 0, 0, 0, 0, 0, 36881838615,
    40892641815, 45254717975, 0, 0, 0, 0, 0, 0, 0, 0, 40335929640, 44127580456,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 45185442153, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 680940593, 949376033, 1217811233,
    1468678945, 1770668833, 1971995425, 2305114913, 2557821729, 2826257185, 0, 0, 949376018, 1217811218, 1468678930, 1770668818,
    1971995410, 2305114898, 2557821714, 2826257170, 0, 0, 0, 1217810963, 1468678675, 1770668563, 1971995155, 2305114643,
    2557821459, 2826256915, 0, 0, 0, 0, 1486238228, 1770336788, 2023109140, 2305110548, 2557817364, 2826252820,
    0, 0, 0, 0, 0, 1770271253, 2024026645, 2305045013, 2560897557, 2828415509, 0, 0,
    0, 0, 0, 0, 2024026646, 2270442006, 2560897558, 2824090134, 0, 0, 0, 0,
    0, 0, 0, 2305045015, 2560897559, 2824090135, 0, 0, 0, 0, 0, 0,
    0, 0, 2522100008, 2758095144, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 2822971753, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩

private def seed1_182 : Seed :=
  ⟨⟨[9, 2, 2, 2, 10, 4], 25⟩, [(1,3), (2,3), (3,3), (5,4), (6,1), (8,1), (9,2)], #[
    0, 0, 0, 0, 0, 0, 517917058465, 0, 645371635825, 709796206705, 0, 0,
    234485818690, 303205295410, 386941936690, 453238215730, 517917071890, 0, 645375100690, 709800593170, 0, 0, 0, 303205295395,
    386941936675, 453238215715, 517917006355, 0, 645358323475, 709783815955, 0, 0, 0, 0, 386941936420, 453238215460,
    517915957780, 0, 645089888020, 709515380500, 0, 0, 0, 0, 0, 0, 488159724325, 0,
    645371818405, 693512848165, 0, 0, 0, 0, 0, 0, 488103946390, 0, 654741685030, 709795870870,
    0, 0, 0, 0, 0, 0, 0, 590091541015, 655609836055, 724076605975, 0, 0,
    0, 0, 0, 0, 0, 0, 645371634040, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 709796327785, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 10360607793, 14655575073, 18950542113, 24303256353, 28330771233, 32369885985, 36880721313,
    40975614753, 45254787873, 0, 0, 14655575058, 18950542098, 24303256338, 28330771218, 32369885970, 36880734738, 40975614738, 45254787858,
    0, 0, 0, 18950541843, 24303256083, 28330770963, 32369885715, 36880669203, 40975614483, 45254787603, 0, 0,
    0, 0, 24303251988, 28330766868, 32369881620, 36879620628, 40975610388, 45254783508, 0, 0, 0, 0,
    0, 28330509093, 32369816085, 36880720293, 40335738645, 45254717973, 0, 0, 0, 0, 0, 0,
    32385544726, 36266394406, 40975479318, 44362270486, 0, 0, 0, 0, 0, 0, 0, 36881838615,
    40975479319, 45254717975, 0, 0, 0, 0, 0, 0, 0, 0, 40335941928, 44396913016,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 45185442153, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 680940593, 949376033, 1217811233,
    1486242593, 1770341153, 2024096545, 2305114913, 2560967457, 2828419873, 0, 0, 949376018, 1217811218, 1486242578, 1770341138,
    2024096530, 2305114898, 2560967442, 2828419858, 0, 0, 0, 1217810963, 1486242323, 1770340883, 2024096275, 2305114643,
    2560967187, 2828419603, 0, 0, 0, 0, 1486238228, 1770336788, 2024092180, 2305110548, 2560963092, 2828415508,
    0, 0, 0, 0, 0, 1770271253, 2023109141, 2305045013, 2554737173, 2828415509, 0, 0,
    0, 0, 0, 0, 2018783766, 2320773654, 2555654678, 2824090134, 0, 0, 0, 0,
    0, 0, 0, 2320773655, 2522100247, 2824090135, 0, 0, 0, 0, 0, 0,
    0, 0, 2522100008, 2774806824, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 2772640105, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩

private def seed1_183 : Seed :=
  ⟨⟨[1, 10, 2, 2, 10, 4], 25⟩, [(2,2), (3,2), (4,3), (5,3), (6,1), (8,1), (9,2)], #[
    0, 181801490545, 224850778225, 289275287665, 387154614385, 0, 517917071905, 0, 645375076465, 709796206705, 0, 0,
    225108759970, 289533269410, 0, 453237814690, 487101977650, 0, 645375100690, 709800593170, 0, 0, 0, 299077568275,
    387157952275, 453237824035, 517917221395, 0, 645413373715, 709783815955, 0, 0, 0, 0, 387141175060, 453237758500,
    517916172820, 0, 645144938260, 709515380500, 0, 0, 0, 0, 0, 453237813925, 486462294565, 0,
    645371954965, 696915691285, 0, 0, 0, 0, 0, 0, 486461286550, 0, 654735268390, 709795870870,
    0, 0, 0, 0, 0, 0, 0, 590091756055, 655609836055, 724076605975, 0, 0,
    0, 0, 0, 0, 0, 0, 645375074680, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 709796327785, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 11418358833, 14655575073, 18950542113, 24303256353, 28330771233, 32369885985, 36880734753,
    40975614753, 45254787873, 0, 0, 14655575058, 18950542098, 24303256338, 28330771218, 32369885970, 36880717218, 40975614738, 45254787858,
    0, 0, 0, 18950541843, 24303256083, 28330770963, 32369885715, 36880884243, 40975614483, 45254787603, 0, 0,
    0, 0, 24303251988, 28330766868, 32369881620, 36879835668, 40975610388, 45254783508, 0, 0, 0, 0,
    0, 28330574613, 32369816085, 36880716453, 40336138773, 45254717973, 0, 0, 0, 0, 0, 0,
    32385544726, 36259977766, 40975479318, 44362270486, 0, 0, 0, 0, 0, 0, 0, 36881838615,
    40975479319, 45254717975, 0, 0, 0, 0, 0, 0, 0, 0, 40335661608, 44396913016,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 45185442153, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 680940593, 949376033, 1217811233,
    1486242593, 1770341153, 2024096545, 2305114913, 2560967457, 2828419873, 0, 0, 949376018, 1217811218, 1486242578, 1770341138,
    2024096530, 2305114898, 2560967442, 2828419858, 0, 0, 0, 1217810963, 1486242323, 1770340883, 2024096275, 2305114643,
    2560967187, 2828419603, 0, 0, 0, 0, 1486238228, 1770336788, 2024092180, 2305110548, 2560963092, 2828415508,
    0, 0, 0, 0, 0, 1770271253, 2023109141, 2305045013, 2554737173, 2828415509, 0, 0,
    0, 0, 0, 0, 2018783766, 2320773654, 2555654678, 2824090134, 0, 0, 0, 0,
    0, 0, 0, 2320773655, 2522100247, 2824090135, 0, 0, 0, 0, 0, 0,
    0, 0, 2522100008, 2774806824, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 2772640105, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩

private def seed1_184 : Seed :=
  ⟨⟨[1, 2, 10, 2, 10, 4], 25⟩, [(1,2), (3,2), (4,3), (5,3), (6,1), (8,1), (9,2)], #[
    0, 156132350065, 250519918705, 299089959025, 387422001265, 0, 517917221665, 0, 645413415025, 709796206705, 0, 0,
    250524305170, 299094345490, 387426387730, 453237824050, 517917221650, 0, 645413439250, 709800593170, 0, 0, 0, 285238302115,
    0, 453237810595, 487101977635, 0, 645358323475, 709783815955, 0, 0, 0, 0, 387392833300, 453237908260,
    517918568980, 0, 645758355220, 709515380500, 0, 0, 0, 0, 0, 453237810085, 486515712805, 0,
    645356226325, 701193881365, 0, 0, 0, 0, 0, 0, 486499625110, 0, 654735418150, 709795870870,
    0, 0, 0, 0, 0, 0, 0, 590094152215, 655609836055, 724076605975, 0, 0,
    0, 0, 0, 0, 0, 0, 645413413240, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 709796327785, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 10360607793, 14655575073, 18950542113, 24303256353, 28330771233, 32369885985, 36880884513,
    40975614753, 45254787873, 0, 0, 14655575058, 18950542098, 24303256338, 28330771218, 32369885970, 36880884498, 40975614738, 45254787858,
    0, 0, 0, 18950541843, 24303256083, 28330770963, 32369885715, 36880651683, 40975614483, 45254787603, 0, 0,
    0, 0, 23245500948, 28325851668, 32369881620, 36882231828, 40358261268, 45254783508, 0, 0, 0, 0,
    0, 28330639893, 32369816085, 36880651173, 40341484053, 45254717973, 0, 0, 0, 0, 0, 0,
    32285274646, 36260127526, 40875209238, 44362270486, 0, 0, 0, 0, 0, 0, 0, 36881838615,
    40975479319, 45254717975, 0, 0, 0, 0, 0, 0, 0, 0, 40338338088, 44396913016,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 45185442153, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 680940593, 949376033, 1217811233,
    1486242593, 1770341153, 2024096545, 2305114913, 2560967457, 2828419873, 0, 0, 949376018, 1217811218, 1486242578, 1770341138,
    2024096530, 2305114898, 2560967442, 2828419858, 0, 0, 0, 1217810963, 1486242323, 1770340883, 2024096275, 2305114643,
    2560967187, 2828419603, 0, 0, 0, 0, 1486238228, 1770664468, 2019176980, 2305110548, 2522493460, 2828415508,
    0, 0, 0, 0, 0, 1770664469, 2023109141, 2305045013, 2554737173, 2828415509, 0, 0,
    0, 0, 0, 0, 2019176982, 2220503574, 2556047894, 2824090134, 0, 0, 0, 0,
    0, 0, 0, 2320773655, 2522100247, 2824090135, 0, 0, 0, 0, 0, 0,
    0, 0, 2522493224, 2774806824, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 2772640105, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩

private def seed1_185 : Seed :=
  ⟨⟨[1, 2, 2, 10, 10, 4], 25⟩, [(1,2), (2,2), (4,3), (5,3), (6,1), (8,1), (9,2)], #[
    0, 161668831345, 230387259505, 319222618225, 387673659505, 0, 517918573345, 0, 645759445105, 709796206705, 0, 0,
    230391645970, 319227004690, 387678045970, 453237908530, 517918573330, 0, 645759469330, 709800593170, 0, 0, 0, 319210227475,
    387661268755, 453237908515, 517918573075, 0, 645759403795, 709783815955, 0, 0, 0, 0, 0, 453237745060,
    487101977380, 0, 645089888020, 709515380500, 0, 0, 0, 0, 0, 453237744805, 487101973285, 0,
    645088839445, 705220413205, 0, 0, 0, 0, 0, 0, 486845655190, 0, 654736769830, 709795870870,
    0, 0, 0, 0, 0, 0, 0, 590115779095, 645732250135, 724076605975, 0, 0,
    0, 0, 0, 0, 0, 0, 645759443320, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 709796327785, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 10360607793, 14655575073, 18950542113, 23245505313, 28325856033, 32369885985, 36882236193,
    40358265633, 45254787873, 0, 0, 14655575058, 18950542098, 23245505298, 28325856018, 32369885970, 36882236178, 40358265618, 45254787858,
    0, 0, 0, 18950541843, 23245505043, 28325855763, 32369885715, 36882235923, 40358265363, 45254787603, 0, 0,
    0, 0, 24303251988, 28330766868, 32369881620, 36879603108, 40975610388, 45254783508, 0, 0, 0, 0,
    0, 28330701333, 32369816085, 36879602853, 40974561813, 45254717973, 0, 0, 0, 0, 0, 0,
    32306901526, 36261479206, 40896836118, 44362270486, 0, 0, 0, 0, 0, 0, 0, 36881838615,
    40359965207, 45254717975, 0, 0, 0, 0, 0, 0, 0, 0, 40359964968, 44396913016,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 45185442153, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 680940593, 949376033, 1217811233,
    1486242593, 1770668833, 2019181345, 2305114913, 2522497825, 2828419873, 0, 0, 949376018, 1217811218, 1486242578, 1770668818,
    2019181330, 2305114898, 2522497810, 2828419858, 0, 0, 0, 1217810963, 1486242323, 1770668563, 2019181075, 2305114643,
    2522497555, 2828419603, 0, 0, 0, 0, 1486238228, 1770336788, 2024092180, 2305110548, 2560963092, 2828415508,
    0, 0, 0, 0, 0, 1770271253, 2024026645, 2305045013, 2560897557, 2828415509, 0, 0,
    0, 0, 0, 0, 2024026646, 2242130454, 2560897558, 2824090134, 0, 0, 0, 0,
    0, 0, 0, 2242130455, 2560897559, 2824090135, 0, 0, 0, 0, 0, 0,
    0, 0, 2522100008, 2774806824, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 2772640105, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩

private def seed1_186 : Seed :=
  ⟨⟨[1, 2, 2, 2, 11, 4], 25⟩, [(1,3), (2,3), (3,3), (5,4), (6,2), (8,1), (9,1)], #[
    0, 155534796145, 223985837425, 288410346865, 0, 0, 505339593505, 0, 645371831665, 710692717345, 0, 0,
    225108973330, 289533482770, 0, 453292528690, 505339593490, 0, 645378234130, 710692717330, 0, 0, 0, 285238515475,
    0, 453292528675, 505339593235, 0, 645361456915, 710692717075, 0, 0, 0, 0, 0, 453292528420,
    505339589140, 0, 645093021460, 710692712980, 0, 0, 0, 0, 0, 0, 486457907365, 0,
    645371361445, 724075487605, 0, 0, 0, 0, 0, 0, 486457845910, 0, 655610692390, 710569830550,
    0, 0, 0, 0, 0, 0, 0, 0, 655609836055, 724076605975, 0, 0,
    0, 0, 0, 0, 0, 0, 645371360680, 710569830040, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 723521839465, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 10360411185, 14655378465, 18950345505, 24303256353, 28330771233, 32369885985, 36880721265,
    40975614753, 45254787873, 0, 0, 14655378450, 18950345490, 24303256338, 28330771218, 32369885970, 36880733970, 40975614738, 45254787858,
    0, 0, 0, 18950345235, 24303256083, 28330770963, 32369885715, 36880668435, 40975614483, 45254787603, 0, 0,
    0, 0, 24303251988, 28330766868, 32369881620, 36879619860, 40975610388, 45254783508, 0, 0, 0, 0,
    0, 28327363365, 32369816085, 36880720245, 40335738645, 45254717973, 0, 0, 0, 0, 0, 0,
    32385544726, 37135401766, 40975479318, 45220114966, 0, 0, 0, 0, 0, 0, 0, 36881838615,
    40975479319, 45254717975, 0, 0, 0, 0, 0, 0, 0, 0, 40335929640, 44410749736,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 45185442153, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 680940593, 949376033, 1217811233,
    1486242593, 1770341153, 2024096545, 2305114913, 2560967457, 2826257185, 0, 0, 949376018, 1217811218, 1486242578, 1770341138,
    2024096530, 2305114898, 2560967442, 2826257170, 0, 0, 0, 1217810963, 1486242323, 1770340883, 2024096275, 2305114643,
    2560967187, 2826256915, 0, 0, 0, 0, 1486238228, 1770336788, 2024092180, 2305110548, 2560963092, 2826252820,
    0, 0, 0, 0, 0, 1770271253, 2023109141, 2305045013, 2554737173, 2828415509, 0, 0,
    0, 0, 0, 0, 2018783766, 2320773654, 2555654678, 2824090134, 0, 0, 0, 0,
    0, 0, 0, 2320773655, 2522100247, 2824090135, 0, 0, 0, 0, 0, 0,
    0, 0, 2522100008, 2774806824, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 2772640105, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩

private def seed1_187 : Seed :=
  ⟨⟨[1, 10, 2, 2, 2, 5], 25⟩, [(1,4), (2,3), (3,3), (4,3), (6,2), (8,1), (9,1)], #[
    0, 0, 228751611505, 297202652785, 361627162225, 0, 509366916145, 0, 646268998705, 697197696625, 0, 0,
    228731558050, 297182599330, 361607108770, 0, 486744168610, 0, 646146439330, 724078515250, 0, 0, 0, 297066391315,
    361490900755, 0, 509366916115, 0, 646268998675, 697202992915, 0, 0, 0, 0, 357195933460, 0,
    509366915860, 0, 646268998420, 697186215700, 0, 0, 0, 0, 0, 0, 509366911765, 0,
    646268994325, 696917780245, 0, 0, 0, 0, 0, 0, 486743910550, 0, 655558455670, 697197230230,
    0, 0, 0, 0, 0, 0, 0, 0, 645658092055, 724076605975, 0, 0,
    0, 0, 0, 0, 0, 0, 646146437800, 697197229720, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 697197687145, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 11418358833, 14300973601, 18579163681, 22605695521, 28330578993, 32369885985, 37083166321,
    40926266145, 45254787873, 0, 0, 14303192850, 18581382930, 22607914770, 28327367730, 32369885970, 36883747890, 40926266130, 45254787858,
    0, 0, 0, 18632712723, 22659244563, 28330578963, 32369885715, 37083178771, 40926265875, 45254787603, 0, 0,
    0, 0, 22390809108, 28330578708, 32369881620, 37083113236, 40926261780, 45254783508, 0, 0, 0, 0,
    0, 28330574613, 32369816085, 37082064661, 40926196245, 45254717973, 0, 0, 0, 0, 0, 0,
    32382468886, 37083165046, 40972403478, 43574855446, 0, 0, 0, 0, 0, 0, 0, 36881838615,
    40892641815, 45254717975, 0, 0, 0, 0, 0, 0, 0, 0, 40384152360, 43575046456,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 45185442153, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 680940593, 949376033, 1217811233,
    1486242593, 1770341153, 2023113505, 2305114913, 2555790113, 2828419873, 0, 0, 949376018, 1217811218, 1486242578, 1770341138,
    2023113490, 2305114898, 2555790098, 2828419858, 0, 0, 0, 1217810963, 1486242323, 1770340883, 2023113235, 2305114643,
    2555789843, 2828419603, 0, 0, 0, 0, 1486238228, 1770336788, 2023109140, 2305110548, 2555785748, 2828415508,
    0, 0, 0, 0, 0, 1770271253, 2023109141, 2305045013, 2554737173, 2828415509, 0, 0,
    0, 0, 0, 0, 2018783766, 2317697814, 2555654678, 2824090134, 0, 0, 0, 0,
    0, 0, 0, 2305045015, 2522100247, 2824090135, 0, 0, 0, 0, 0, 0,
    0, 0, 2522100008, 2724544824, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 2822971753, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩

private def seed1_188 : Seed :=
  ⟨⟨[1, 2, 10, 2, 2, 5], 25⟩, [(1,3), (2,4), (3,3), (4,3), (6,2), (8,1), (9,1)], #[
    0, 160048911985, 0, 296950994545, 361375503985, 0, 509366981665, 0, 646269064225, 701491615345, 0, 0,
    251413337410, 297334826770, 361759336210, 0, 509366981650, 0, 646269064210, 701497960210, 0, 0, 0, 296914163875,
    361338673315, 0, 486743120035, 0, 646146435235, 724078515235, 0, 0, 0, 0, 353169401620, 0,
    509366981140, 0, 646269063700, 701464405780, 0, 0, 0, 0, 0, 0, 509366977045, 0,
    646269059605, 701195970325, 0, 0, 0, 0, 0, 0, 486742927510, 0, 655575228790, 701491148950,
    0, 0, 0, 0, 0, 0, 0, 0, 645663437335, 724076605975, 0, 0,
    0, 0, 0, 0, 0, 0, 646146433960, 701491148440, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 701491605865, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 10006006321, 15713326113, 18632712993, 22659244833, 28330644513, 32369885985, 37099939441,
    40926266145, 45254787873, 0, 0, 15713326098, 18632712978, 22659244818, 28330644498, 32369885970, 37099955986, 40926266130, 45254787858,
    0, 0, 0, 18564605715, 22591137555, 28327367715, 32369885715, 36883747875, 40926265875, 45254787603, 0, 0,
    0, 0, 23245500948, 28330643988, 31835435540, 37099824916, 40358261268, 45254783508, 0, 0, 0, 0,
    0, 28330639893, 31835435541, 37098776341, 40341484053, 45254717973, 0, 0, 0, 0, 0, 0,
    32383517206, 37099938166, 40973451798, 43843225366, 0, 0, 0, 0, 0, 0, 0, 36881838615,
    40892641815, 45254717975, 0, 0, 0, 0, 0, 0, 0, 0, 40384152360, 43843481896,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 45185442153, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 680940593, 949376033, 1217811233,
    1486242593, 1770341153, 2023113505, 2305114913, 2555790113, 2828419873, 0, 0, 949376018, 1217811218, 1486242578, 1770341138,
    2023113490, 2305114898, 2555790098, 2828419858, 0, 0, 0, 1217810963, 1486242323, 1770340883, 2023113235, 2305114643,
    2555789843, 2828419603, 0, 0, 0, 0, 1486238228, 1770664468, 2023109140, 2305110548, 2555785748, 2828415508,
    0, 0, 0, 0, 0, 1770664469, 2023109141, 2305045013, 2554737173, 2828415509, 0, 0,
    0, 0, 0, 0, 2018783766, 2318746134, 2555654678, 2824090134, 0, 0, 0, 0,
    0, 0, 0, 2305045015, 2522100247, 2824090135, 0, 0, 0, 0, 0, 0,
    0, 0, 2522100008, 2741322024, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 2822971753, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩

private def seed1_189 : Seed :=
  ⟨⟨[1, 2, 2, 10, 2, 5], 25⟩, [(1,3), (2,3), (3,4), (4,3), (6,2), (8,1), (9,1)], #[
    0, 159797253745, 228248295025, 0, 357097313905, 0, 509367046945, 0, 646269129505, 705769805425, 0, 0,
    228883785490, 320132814130, 357732804370, 0, 509367046930, 0, 646269129490, 705776150290, 0, 0, 0, 320132814115,
    353437837075, 0, 509367046675, 0, 646269129235, 705759373075, 0, 0, 0, 0, 357043706020, 0,
    486726342820, 0, 646146369700, 724078514980, 0, 0, 0, 0, 0, 0, 509367038485, 0,
    646269121045, 705222502165, 0, 0, 0, 0, 0, 0, 486726215830, 0, 655591940470, 705769339030,
    0, 0, 0, 0, 0, 0, 0, 0, 645732250135, 724076605975, 0, 0,
    0, 0, 0, 0, 0, 0, 646146368680, 705769338520, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 705769795945, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 10042778673, 14337745953, 20008293153, 23245505313, 28330709793, 31835439905, 37116651121,
    40358265633, 45254787873, 0, 0, 14337745938, 20008293138, 23245505298, 28330709778, 31835439890, 37116667666, 40358265618, 45254787858,
    0, 0, 0, 20008292883, 23245505043, 28330709523, 31835439635, 37116602131, 40358265363, 45254787603, 0, 0,
    0, 0, 22322702100, 28327367460, 32369881620, 36883747620, 40926261780, 45254783508, 0, 0, 0, 0,
    0, 28330701333, 32369816085, 37114504981, 40926196245, 45254717973, 0, 0, 0, 0, 0, 0,
    32384561686, 37116649846, 40974496278, 44110612246, 0, 0, 0, 0, 0, 0, 0, 36881838615,
    40892641815, 45254717975, 0, 0, 0, 0, 0, 0, 0, 0, 40384152360, 44110868776,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 45185442153, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 680940593, 949376033, 1217811233,
    1486242593, 1770668833, 2023113505, 2305114913, 2555790113, 2828419873, 0, 0, 949376018, 1217811218, 1486242578, 1770668818,
    2023113490, 2305114898, 2555790098, 2828419858, 0, 0, 0, 1217810963, 1486242323, 1770668563, 2023113235, 2305114643,
    2555789843, 2828419603, 0, 0, 0, 0, 1486238228, 1770336788, 2023109140, 2305110548, 2555785748, 2828415508,
    0, 0, 0, 0, 0, 1770271253, 2024026645, 2305045013, 2560897557, 2828415509, 0, 0,
    0, 0, 0, 0, 2024026646, 2319790614, 2560897558, 2824090134, 0, 0, 0, 0,
    0, 0, 0, 2305045015, 2560897559, 2824090135, 0, 0, 0, 0, 0, 0,
    0, 0, 2522100008, 2758095144, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 2822971753, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩

private def seed1_190 : Seed :=
  ⟨⟨[1, 2, 2, 2, 10, 5], 25⟩, [(1,3), (2,3), (3,3), (4,4), (6,2), (8,1), (9,1)], #[
    0, 155519063665, 223970104945, 288394614385, 0, 0, 509367108385, 0, 646269190945, 709796337265, 0, 0,
    224857253650, 289281763090, 388852290610, 0, 509367108370, 0, 646269190930, 709802682130, 0, 0, 0, 284986795795,
    388852290595, 0, 509367108115, 0, 646269190675, 709785904915, 0, 0, 0, 0, 388852290340, 0,
    509367104020, 0, 646269186580, 709517469460, 0, 0, 0, 0, 0, 0, 486457907365, 0,
    646145321125, 724078510885, 0, 0, 0, 0, 0, 0, 486457845910, 0, 655607669110, 709795870870,
    0, 0, 0, 0, 0, 0, 0, 0, 655609836055, 724076605975, 0, 0,
    0, 0, 0, 0, 0, 0, 646145320360, 709795870360, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 709796327785, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 10360607793, 14655575073, 18950542113, 24303256353, 28330771233, 32369885985, 37132379761,
    40926266145, 45254787873, 0, 0, 14655575058, 18950542098, 24303256338, 28330771218, 32369885970, 37132396306, 40926266130, 45254787858,
    0, 0, 0, 18950541843, 24303256083, 28330770963, 32369885715, 37132330771, 40926265875, 45254787603, 0, 0,
    0, 0, 24303251988, 28330766868, 32369881620, 37131282196, 40926261780, 45254783508, 0, 0, 0, 0,
    0, 28327363365, 32369816085, 36883743525, 40926196245, 45254717973, 0, 0, 0, 0, 0, 0,
    32385544726, 37132378486, 40975479318, 44362270486, 0, 0, 0, 0, 0, 0, 0, 36881838615,
    40975479319, 45254717975, 0, 0, 0, 0, 0, 0, 0, 0, 40384152360, 44362527016,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 45185442153, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 680940593, 949376033, 1217811233,
    1486242593, 1770341153, 2024096545, 2305114913, 2560967457, 2828419873, 0, 0, 949376018, 1217811218, 1486242578, 1770341138,
    2024096530, 2305114898, 2560967442, 2828419858, 0, 0, 0, 1217810963, 1486242323, 1770340883, 2024096275, 2305114643,
    2560967187, 2828419603, 0, 0, 0, 0, 1486238228, 1770336788, 2024092180, 2305110548, 2560963092, 2828415508,
    0, 0, 0, 0, 0, 1770271253, 2023109141, 2305045013, 2554737173, 2828415509, 0, 0,
    0, 0, 0, 0, 2018783766, 2320773654, 2555654678, 2824090134, 0, 0, 0, 0,
    0, 0, 0, 2320773655, 2522100247, 2824090135, 0, 0, 0, 0, 0, 0,
    0, 0, 2522100008, 2774806824, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 2772640105, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩

private def seed1_191 : Seed :=
  ⟨⟨[1, 10, 2, 2, 2, 12], 25⟩, [(1,4), (2,3), (3,3), (4,3), (6,1), (8,1), (9,2)], #[
    0, 0, 228751480945, 297202522225, 361627031665, 0, 517923296305, 0, 646968522865, 697197566065, 0, 0,
    228731688610, 297182729890, 361607239330, 0, 486744299170, 0, 647071093810, 715522135090, 0, 0, 0, 297064302355,
    361488811795, 0, 517923296275, 0, 646968542995, 697200903955, 0, 0, 0, 0, 357193844500, 0,
    517923296020, 0, 646968477460, 697184126740, 0, 0, 0, 0, 0, 0, 517923291925, 0,
    646967428885, 696915691285, 0, 0, 0, 0, 0, 0, 486743910550, 0, 654736372390, 697197230230,
    0, 0, 0, 0, 0, 0, 0, 590191346455, 655625564695, 724076605975, 0, 0,
    0, 0, 0, 0, 0, 0, 646968521080, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 697197687145, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 11418358833, 14303193633, 18581383713, 22607915553, 28330578993, 32369885985, 36886959153,
    40976597793, 45254787873, 0, 0, 14301103890, 18579293970, 22605825810, 28327367730, 32369885970, 36261082786, 40976597778, 45254787858,
    0, 0, 0, 18666136083, 22692667923, 28330578963, 32369885715, 36886959123, 40976597523, 45254787603, 0, 0,
    0, 0, 22424232468, 28330578708, 32369881620, 36886958868, 40976593428, 45254783508, 0, 0, 0, 0,
    0, 28330574613, 32369816085, 36886954773, 40976527893, 45254717973, 0, 0, 0, 0, 0, 0,
    32382468886, 36261081766, 40972403478, 43574855446, 0, 0, 0, 0, 0, 0, 0, 36881838615,
    40976527895, 45254717975, 0, 0, 0, 0, 0, 0, 0, 0, 40435532088, 44648571256,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 45185442153, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 680940593, 949376033, 1217811233,
    1486242593, 1770341153, 2023113505, 2305114913, 2561032993, 2828419873, 0, 0, 949376018, 1217811218, 1486242578, 1770341138,
    2023113490, 2305114898, 2561032978, 2828419858, 0, 0, 0, 1217810963, 1486242323, 1770340883, 2023113235, 2305114643,
    2561032723, 2828419603, 0, 0, 0, 0, 1486238228, 1770336788, 2023109140, 2305110548, 2561028628, 2828415508,
    0, 0, 0, 0, 0, 1770271253, 2023109141, 2305045013, 2561028629, 2828415509, 0, 0,
    0, 0, 0, 0, 2018783766, 2317697814, 2555654678, 2824090134, 0, 0, 0, 0,
    0, 0, 0, 2305045015, 2522100247, 2790535703, 0, 0, 0, 0, 0, 0,
    0, 0, 2522100008, 2790535464, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 2822971753, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩

private def seed1_192 : Seed :=
  ⟨⟨[1, 2, 10, 2, 2, 12], 25⟩, [(1,3), (2,4), (3,3), (4,3), (6,1), (8,1), (9,2)], #[
    0, 160048781425, 0, 296950863985, 361375373425, 0, 517923361825, 0, 646985295985, 701491484785, 0, 0,
    250878563650, 297332737810, 361757247250, 0, 517923361810, 0, 646985320210, 701495871250, 0, 0, 0, 296914294435,
    361338803875, 0, 486743250595, 0, 647071093795, 715522135075, 0, 0, 0, 0, 353167312660, 0,
    517923361300, 0, 646985189140, 701462316820, 0, 0, 0, 0, 0, 0, 517923357205, 0,
    646984140565, 701193881365, 0, 0, 0, 0, 0, 0, 486742927510, 0, 654736368550, 701491148950,
    0, 0, 0, 0, 0, 0, 0, 590192394775, 655625564695, 724076605975, 0, 0,
    0, 0, 0, 0, 0, 0, 646985294200, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 701491605865, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 10008226353, 15713326113, 18666136353, 22692668193, 28330644513, 32369885985, 36887024673,
    40976597793, 45254787873, 0, 0, 15713326098, 18666136338, 22692668178, 28330644498, 32369885970, 36887024658, 40976597778, 45254787858,
    0, 0, 0, 18562516755, 22589048595, 28327367715, 32369885715, 36261078691, 40976597523, 45254787603, 0, 0,
    0, 0, 23780274708, 28330643988, 32370209300, 36887024148, 40893035028, 45254783508, 0, 0, 0, 0,
    0, 28330639893, 32370209301, 36887020053, 40876257813, 45254717973, 0, 0, 0, 0, 0, 0,
    32383517206, 36261077926, 40973451798, 43843225366, 0, 0, 0, 0, 0, 0, 0, 36881838615,
    40976527895, 45254717975, 0, 0, 0, 0, 0, 0, 0, 0, 40436580648, 44648571256,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 45185442153, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 680940593, 949376033, 1217811233,
    1486242593, 1770341153, 2023113505, 2305114913, 2561032993, 2828419873, 0, 0, 949376018, 1217811218, 1486242578, 1770341138,
    2023113490, 2305114898, 2561032978, 2828419858, 0, 0, 0, 1217810963, 1486242323, 1770340883, 2023113235, 2305114643,
    2561032723, 2828419603, 0, 0, 0, 0, 1486238228, 1770664468, 2023109140, 2305438228, 2561028628, 2828415508,
    0, 0, 0, 0, 0, 1770664469, 2023109141, 2305438229, 2561028629, 2828415509, 0, 0,
    0, 0, 0, 0, 2018783766, 2318746134, 2555654678, 2824090134, 0, 0, 0, 0,
    0, 0, 0, 2305045015, 2522100247, 2790535703, 0, 0, 0, 0, 0, 0,
    0, 0, 2522100008, 2790535464, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 2822971753, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩

private def seed1_193 : Seed :=
  ⟨⟨[1, 2, 2, 10, 2, 12], 25⟩, [(1,3), (2,3), (3,4), (4,3), (6,1), (8,1), (9,2)], #[
    0, 159797123185, 228248164465, 0, 357097183345, 0, 517923427105, 0, 647002007665, 705769674865, 0, 0,
    228881696530, 319598040370, 357730715410, 0, 517923427090, 0, 647002031890, 705774061330, 0, 0, 0, 319598040355,
    353435748115, 0, 517923426835, 0, 647001966355, 705757284115, 0, 0, 0, 0, 357043836580, 0,
    486726473380, 0, 647071093540, 715522134820, 0, 0, 0, 0, 0, 0, 517923418645, 0,
    646999869205, 705220413205, 0, 0, 0, 0, 0, 0, 486726215830, 0, 654736303270, 705769339030,
    0, 0, 0, 0, 0, 0, 0, 590193439255, 654288630295, 724076605975, 0, 0,
    0, 0, 0, 0, 0, 0, 647002005880, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 705769795945, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 10076202033, 14371169313, 20008293153, 23780279073, 28330709793, 32370213665, 36887089953,
    40893039393, 45254787873, 0, 0, 14371169298, 20008293138, 23780279058, 28330709778, 32370213650, 36887089938, 40893039378, 45254787858,
    0, 0, 0, 20008292883, 23780278803, 28330709523, 32370213395, 36887089683, 40893039123, 45254787603, 0, 0,
    0, 0, 22320613140, 28327367460, 32369881620, 36261013156, 40976593428, 45254783508, 0, 0, 0, 0,
    0, 28330701333, 32369816085, 36887081493, 40976527893, 45254717973, 0, 0, 0, 0, 0, 0,
    32384561686, 36261012646, 40974496278, 44110612246, 0, 0, 0, 0, 0, 0, 0, 36887081495,
    40976527895, 45254717975, 0, 0, 0, 0, 0, 0, 0, 0, 40437625128, 44648571256,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 45185442153, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 680940593, 949376033, 1217811233,
    1486242593, 1770668833, 2023113505, 2305442593, 2561032993, 2828419873, 0, 0, 949376018, 1217811218, 1486242578, 1770668818,
    2023113490, 2305442578, 2561032978, 2828419858, 0, 0, 0, 1217810963, 1486242323, 1770668563, 2023113235, 2305442323,
    2561032723, 2828419603, 0, 0, 0, 0, 1486238228, 1770336788, 2023109140, 2305110548, 2561028628, 2828415508,
    0, 0, 0, 0, 0, 1770271253, 2024026645, 2305045013, 2527343125, 2828415509, 0, 0,
    0, 0, 0, 0, 2024026646, 2319790614, 2560897558, 2824090134, 0, 0, 0, 0,
    0, 0, 0, 2305045015, 2527343127, 2790535703, 0, 0, 0, 0, 0, 0,
    0, 0, 2527342888, 2790535464, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 2822971753, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩

private def seed1_194 : Seed :=
  ⟨⟨[1, 2, 2, 2, 10, 12], 25⟩, [(1,3), (2,3), (3,3), (4,4), (6,1), (8,1), (9,2)], #[
    0, 155518933105, 223969974385, 288394483825, 0, 0, 517923488545, 0, 647017736305, 709796206705, 0, 0,
    224855164690, 289279674130, 388317516850, 0, 517923488530, 0, 647017760530, 709800593170, 0, 0, 0, 284984706835,
    388317516835, 0, 517923488275, 0, 647017694995, 709783815955, 0, 0, 0, 0, 388317516580, 0,
    517923484180, 0, 647016646420, 709515380500, 0, 0, 0, 0, 0, 0, 486458037925, 0,
    647071089445, 715522130725, 0, 0, 0, 0, 0, 0, 486457845910, 0, 654735254950, 709795870870,
    0, 0, 0, 0, 0, 0, 0, 590194422295, 655625564695, 724076605975, 0, 0,
    0, 0, 0, 0, 0, 0, 647017734520, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 709796327785, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 10895381553, 15190348833, 19485315873, 24303256353, 28330771233, 32369885985, 36887151393,
    40976597793, 45254787873, 0, 0, 15190348818, 19485315858, 24303256338, 28330771218, 32369885970, 36887151378, 40976597778, 45254787858,
    0, 0, 0, 19485315603, 24303256083, 28330770963, 32369885715, 36887151123, 40976597523, 45254787603, 0, 0,
    0, 0, 24303251988, 28330766868, 32369881620, 36887147028, 40976593428, 45254783508, 0, 0, 0, 0,
    0, 28327363365, 32369816085, 36259964581, 40976527893, 45254717973, 0, 0, 0, 0, 0, 0,
    32385544726, 36259964326, 40975479318, 44362270486, 0, 0, 0, 0, 0, 0, 0, 36881838615,
    40438608407, 45254717975, 0, 0, 0, 0, 0, 0, 0, 0, 40438608168, 44648571256,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 45185442153, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 680940593, 949376033, 1217811233,
    1486242593, 1770341153, 2024096545, 2305114913, 2527413025, 2828419873, 0, 0, 949376018, 1217811218, 1486242578, 1770341138,
    2024096530, 2305114898, 2527413010, 2828419858, 0, 0, 0, 1217810963, 1486242323, 1770340883, 2024096275, 2305114643,
    2527412755, 2828419603, 0, 0, 0, 0, 1486238228, 1770336788, 2024092180, 2305110548, 2527408660, 2828415508,
    0, 0, 0, 0, 0, 1770271253, 2023109141, 2305045013, 2561028629, 2828415509, 0, 0,
    0, 0, 0, 0, 2018783766, 2320773654, 2555654678, 2824090134, 0, 0, 0, 0,
    0, 0, 0, 2320773655, 2522100247, 2790535703, 0, 0, 0, 0, 0, 0,
    0, 0, 2522100008, 2790535464, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 2772640105, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩

private def seed1_195 : Seed :=
  ⟨⟨[0, 0, 1, 9, 2, 15], 25⟩, [(0,1), (1,1), (4,1), (6,1), (7,4), (8,1), (9,1)], #[
    0, 161219233585, 238528644385, 320132822305, 380484481825, 453291488545, 517923427105, 590193571105, 654825509665, 724078711585, 0, 0,
    238528644370, 320132822290, 380484481810, 453291488530, 517923427090, 590193571090, 654825509650, 724078711570, 0, 0, 0, 0,
    352566420595, 0, 517923426835, 0, 654825509395, 724078711315, 0, 0, 0, 0, 352513988260, 0,
    494480692900, 0, 655627604500, 724078645780, 0, 0, 0, 0, 0, 453291487765, 517923418645, 590193570325,
    654825501205, 724078703125, 0, 0, 0, 0, 0, 0, 495298324630, 0, 655594050070, 706306201750,
    0, 0, 0, 0, 0, 0, 0, 590193434935, 654288625975, 724076601655, 0, 0,
    0, 0, 0, 0, 0, 0, 647004103000, 706309396120, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 723506110825, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 10076189745, 14908019745, 20006196001, 23780279073, 28330709793, 32370213665, 36887089953,
    40893039393, 45254787873, 0, 0, 14908019730, 20006195986, 23780279058, 28330709778, 32370213650, 36887089938, 40893039378, 45254787858,
    0, 0, 0, 20006195731, 23780278803, 28330709523, 32370213395, 36887089683, 40893039123, 45254787603, 0, 0,
    0, 0, 23780078100, 28327498260, 32369881620, 36883878420, 40976593428, 45254783508, 0, 0, 0, 0,
    0, 28330701333, 32323678741, 36887081493, 40913613333, 45254717973, 0, 0, 0, 0, 0, 0,
    32384561686, 37118759446, 40974496278, 45219131926, 0, 0, 0, 0, 0, 0, 0, 36887077175,
    40913609015, 45203333431, 0, 0, 0, 0, 0, 0, 0, 0, 40437490008, 44682125656,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 45185442153, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 647517233, 931550241, 1250317089,
    1483359009, 1770668833, 2020229921, 2305442593, 2557100833, 2825208609, 0, 0, 931550226, 1250317074, 1483358994, 1770668818,
    2020229906, 2305442578, 2557100818, 2825208594, 0, 0, 0, 1250316819, 1483358739, 1770668563, 2020229651, 2305442323,
    2557100563, 2825208339, 0, 0, 0, 0, 1484141076, 1770336788, 2019897876, 2305110548, 2556768788, 2825204244,
    0, 0, 0, 0, 0, 1755591189, 1990472213, 2258907669, 2527343125, 2825138709, 0, 0,
    0, 0, 0, 0, 2024026646, 2319790614, 2560897558, 2824090134, 0, 0, 0, 0,
    0, 0, 0, 2258903351, 2527338807, 2790531383, 0, 0, 0, 0, 0, 0,
    0, 0, 2520981848, 2789417304, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 2756911465, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩

private def seed1_196 : Seed :=
  ⟨⟨[0, 1, 2, 4, 4, 15], 25⟩, [(0,1), (2,1), (3,1), (4,1), (6,1), (7,3), (8,1), (9,1)], #[
    0, 169825637425, 228867073825, 289265051425, 357716092705, 457533920305, 518186943265, 594436002865, 641083270945, 723540067105, 0, 0,
    227978815090, 288125134450, 356827833970, 0, 518186943250, 0, 641044358770, 723540067090, 0, 0, 0, 298913788435,
    363338297875, 457533920275, 518186942995, 594436002835, 641135571475, 723540066835, 0, 0, 0, 0, 384574104340, 457533756820,
    518190871060, 594435839380, 640900559380, 723543994900, 0, 0, 0, 0, 0, 457533756565, 518190805525, 594435839125,
    636605592085, 723543929365, 0, 0, 0, 0, 0, 0, 491020130470, 0, 641075411110, 723472958230,
    0, 0, 0, 0, 0, 0, 0, 594409697575, 655625564455, 723258716455, 0, 0,
    0, 0, 0, 0, 0, 0, 641075410600, 714883023160, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 723539665225, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 10609857585, 15206814753, 18967253793, 23262216993, 28598158113, 32318767905, 37150606113,
    40976597793, 45203669793, 0, 0, 15206814738, 18967253778, 23262216978, 28598158098, 32318767890, 37150606098, 40976597778, 45203669778,
    0, 0, 0, 18967253523, 23262216723, 28598157843, 32318767635, 37150605843, 40976597523, 45203669523, 0, 0,
    0, 0, 24032719380, 28598153748, 32322695700, 37154533908, 40976593428, 45207597588, 0, 0, 0, 0,
    0, 28598088213, 32322630165, 37154468373, 40976527893, 45207532053, 0, 0, 0, 0, 0, 0,
    32368767510, 36278190870, 40067691030, 45253669398, 0, 0, 0, 0, 0, 0, 0, 36063949095,
    40908370215, 44653883687, 0, 0, 0, 0, 0, 0, 0, 0, 40070750520, 44653879608,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 45203267913, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 660968497, 946181153, 1183404833,
    1451836193, 1787380513, 1985561377, 2253996833, 2556773153, 2790867745, 0, 0, 946181138, 1183404818, 1451836178, 1787380498,
    1985561362, 2253996818, 2556773138, 2790867730, 0, 0, 0, 1183404563, 1451835923, 1787380243, 1985561107, 2253996563,
    2556772883, 2790867475, 0, 0, 0, 0, 1501966868, 1754608148, 1989489172, 2257924628, 2556768788, 2794795540,
    0, 0, 0, 0, 0, 1754542613, 1989423637, 2257859093, 2556703253, 2794730005, 0, 0,
    0, 0, 0, 0, 2022978070, 2303996438, 2553627158, 2828284438, 0, 0, 0, 0,
    0, 0, 0, 2257858855, 2522100007, 2794729767, 0, 0, 0, 0, 0, 0,
    0, 0, 2522095928, 2794725688, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 2790465865, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩

private def seed1_197 : Seed :=
  ⟨⟨[0, 1, 4, 4, 4, 15], 25⟩, [(0,1), (2,1), (3,1), (4,1), (6,1), (7,3), (8,1), (9,1)], #[
    0, 169825637425, 228867073825, 297318115105, 361742624545, 457533920305, 518186636065, 594436002865, 641081181985, 723539759905, 0, 0,
    227978815090, 296681514610, 361106024050, 0, 518186636050, 0, 641075685490, 723539759890, 0, 0, 0, 298913788435,
    363338297875, 457533920275, 518186942995, 594436002835, 641135571475, 723540066835, 0, 0, 0, 0, 359043330580, 457533920020,
    518186938900, 594436002580, 640867136020, 723540062740, 0, 0, 0, 0, 0, 457533854485, 518185890325, 594435937045,
    636572168725, 723539014165, 0, 0, 0, 0, 0, 0, 491036842150, 0, 641075411110, 723472651030,
    0, 0, 0, 0, 0, 0, 0, 594404782375, 655625564455, 723253801255, 0, 0,
    0, 0, 0, 0, 0, 0, 641075410600, 714882683800, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 723539730745, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 10609857585, 14338790433, 18633757473, 22660289313, 28598158113, 32318460705, 37150298913,
    40976597793, 45203362593, 0, 0, 14338790418, 18633757458, 22660289298, 28598158098, 32318460690, 37150298898, 40976597778, 45203362578,
    0, 0, 0, 18967253523, 23262216723, 28598157843, 32318767635, 37150605843, 40976597523, 45203669523, 0, 0,
    0, 0, 23262212628, 28598153748, 32318763540, 37150601748, 40976593428, 45203665428, 0, 0, 0, 0,
    0, 28598088213, 32317714965, 37149553173, 40976527893, 45202616853, 0, 0, 0, 0, 0, 0,
    32368767510, 36277883670, 40922071830, 45253669398, 0, 0, 0, 0, 0, 0, 0, 36059033895,
    40908370215, 44648968487, 0, 0, 0, 0, 0, 0, 0, 0, 40067274408, 44648502168,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 45203333433, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 660968497, 917017633, 1185452833,
    1453888289, 1787380513, 1985254177, 2253689633, 2556773153, 2790560545, 0, 0, 917017618, 1185452818, 1453888274, 1787380498,
    1985254162, 2253689618, 2556773138, 2790560530, 0, 0, 0, 1183404563, 1451835923, 1787380243, 1985561107, 2253996563,
    2556772883, 2790867475, 0, 0, 0, 0, 1451831828, 1787376148, 1985557012, 2253992468, 2556768788, 2790863380,
    0, 0, 0, 0, 0, 1787376149, 1984508437, 2252943893, 2556703253, 2789814805, 0, 0,
    0, 0, 0, 0, 2022978070, 2303996438, 2557625110, 2828284438, 0, 0, 0, 0,
    0, 0, 0, 2252943655, 2522100007, 2789814567, 0, 0, 0, 0, 0, 0,
    0, 0, 2486310568, 2789348248, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 2790531385, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩

private def seed1_198 : Seed :=
  ⟨⟨[0, 1, 9, 2, 2, 15], 25⟩, [(0,1), (3,1), (4,1), (6,1), (7,4), (8,1), (9,1)], #[
    0, 169809163585, 251413341505, 298658182945, 363082692385, 453290435905, 517923361825, 590192518465, 654825444385, 724078646305, 0, 0,
    0, 280659141490, 349110182770, 0, 517923361810, 0, 654825444370, 724078646290, 0, 0, 0, 296662636195,
    361087145635, 0, 490989983395, 0, 655627539475, 724078580755, 0, 0, 0, 0, 380484416020, 453290435860,
    517923361300, 590192518420, 654825443860, 724078645780, 0, 0, 0, 0, 0, 453290435605, 517923357205, 590192518165,
    654825439765, 724078641685, 0, 0, 0, 0, 0, 0, 491036846230, 0, 655577207830, 701997598870,
    0, 0, 0, 0, 0, 0, 0, 590192394535, 654251274535, 724076605735, 0, 0,
    0, 0, 0, 0, 0, 0, 646987272520, 701997782680, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 723489399145, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 10613052465, 15711228961, 18666124065, 22692655905, 28330644513, 32369885985, 36887024673,
    40976597793, 45254787873, 0, 0, 15711228946, 18666124050, 22692655890, 28330644498, 32369885970, 36887024658, 40976597778, 45254787858,
    0, 0, 0, 18666123795, 22692655635, 28327433235, 32369885715, 36883813395, 40976597523, 45254787603, 0, 0,
    0, 0, 23780274708, 28330643988, 32370209300, 36887024148, 40893035028, 45254783508, 0, 0, 0, 0,
    0, 28330639893, 32370209301, 36887020053, 40876257813, 45254717973, 0, 0, 0, 0, 0, 0,
    32383517206, 37101917206, 40973451798, 45218087446, 0, 0, 0, 0, 0, 0, 0, 35775983911,
    40876257575, 45203337511, 0, 0, 0, 0, 0, 0, 0, 0, 40436572488, 44681208136,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 45185442153, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 663114801, 981881889, 1215714081,
    1484145441, 1770341153, 2019902241, 2305114913, 2556773153, 2825208609, 0, 0, 981881874, 1215714066, 1484145426, 1770341138,
    2019902226, 2305114898, 2556773138, 2825208594, 0, 0, 0, 1215713811, 1484145171, 1770340883, 2019901971, 2305114643,
    2556772883, 2825208339, 0, 0, 0, 0, 1483354644, 1770664468, 2020225556, 2305438228, 2557096468, 2825204244,
    0, 0, 0, 0, 0, 1770664469, 2020225557, 2305438229, 2557096469, 2825138709, 0, 0,
    0, 0, 0, 0, 2018783766, 2318746134, 2555654678, 2824090134, 0, 0, 0, 0,
    0, 0, 0, 2305437991, 2557096231, 2790535463, 0, 0, 0, 0, 0, 0,
    0, 0, 2527273288, 2790465864, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 2822971753, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩

private def seed1_199 : Seed :=
  ⟨⟨[1, 2, 2, 4, 4, 15], 25⟩, [(1,1), (2,1), (3,1), (4,1), (6,1), (7,3), (8,1), (9,1)], #[
    0, 159796209265, 228247250545, 288393569905, 357096269425, 0, 518186943265, 0, 641076864625, 723540067105, 0, 0,
    228867073810, 289265051410, 357716092690, 457532871730, 518186943250, 594434954290, 641083270930, 723540067090, 0, 0, 0, 284970084115,
    353421125395, 457532871715, 518186942995, 594434954275, 641066493715, 723540066835, 0, 0, 0, 0, 384574100260, 457532712340,
    518190871060, 594434794900, 640798058260, 723543994900, 0, 0, 0, 0, 0, 457532712085, 518190805525, 594434794645,
    636503090965, 723543929365, 0, 0, 0, 0, 0, 0, 486726211750, 0, 641076394150, 723456181030,
    0, 0, 0, 0, 0, 0, 0, 594409697815, 655625564695, 723258716695, 0, 0,
    0, 0, 0, 0, 0, 0, 641076393640, 714866246440, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 723539665225, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 10911847473, 15206814753, 18967253793, 23262216993, 28598158113, 32318767905, 37150606113,
    40976597793, 45203669793, 0, 0, 15206814738, 18967253778, 23262216978, 28598158098, 32318767890, 37150606098, 40976597778, 45203669778,
    0, 0, 0, 18967253523, 23262216723, 28598157843, 32318767635, 37150605843, 40976597523, 45203669523, 0, 0,
    0, 0, 24032719380, 28598153748, 32322695700, 37154533908, 40976593428, 45207597588, 0, 0, 0, 0,
    0, 28598088213, 32322630165, 37154468373, 40976527893, 45207532053, 0, 0, 0, 0, 0, 0,
    32368767510, 36261413670, 40067303190, 45253669398, 0, 0, 0, 0, 0, 0, 0, 36063949335,
    40908370455, 44653883927, 0, 0, 0, 0, 0, 0, 0, 0, 40067559720, 44653883688,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 45203267913, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 677745713, 946181153, 1183404833,
    1451836193, 1787380513, 1985561377, 2253996833, 2556773153, 2790867745, 0, 0, 946181138, 1183404818, 1451836178, 1787380498,
    1985561362, 2253996818, 2556773138, 2790867730, 0, 0, 0, 1183404563, 1451835923, 1787380243, 1985561107, 2253996563,
    2556772883, 2790867475, 0, 0, 0, 0, 1501966868, 1754608148, 1989489172, 2257924628, 2556768788, 2794795540,
    0, 0, 0, 0, 0, 1754542613, 1989423637, 2257859093, 2556703253, 2794730005, 0, 0,
    0, 0, 0, 0, 2022978070, 2303996438, 2553627158, 2828284438, 0, 0, 0, 0,
    0, 0, 0, 2257859095, 2522100247, 2794730007, 0, 0, 0, 0, 0, 0,
    0, 0, 2522100008, 2794729768, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 2790465865, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩

private def seed1_200 : Seed :=
  ⟨⟨[1, 2, 4, 4, 4, 15], 25⟩, [(1,1), (2,1), (3,1), (4,1), (6,1), (7,3), (8,1), (9,1)], #[
    0, 160047867505, 228247250545, 296949950065, 361374459505, 0, 518186636065, 0, 641076864625, 723539759905, 0, 0,
    228867073810, 297318115090, 361742624530, 457532871730, 518186636050, 594434954290, 641081181970, 723539759890, 0, 0, 0, 284970084115,
    353421125395, 457532871715, 518186942995, 594434954275, 641066493715, 723540066835, 0, 0, 0, 0, 353152689940, 457532871460,
    518186938900, 594434954020, 640798058260, 723540062740, 0, 0, 0, 0, 0, 457532805925, 518185890325, 594434888485,
    636503090965, 723539014165, 0, 0, 0, 0, 0, 0, 486742923430, 0, 641076394150, 723455873830,
    0, 0, 0, 0, 0, 0, 0, 594404782615, 655625564695, 723253801495, 0, 0,
    0, 0, 0, 0, 0, 0, 641076393640, 714866246440, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 723539730745, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 10911847473, 14338790433, 18633757473, 22660289313, 28598158113, 32318460705, 37150298913,
    40976597793, 45203362593, 0, 0, 14338790418, 18633757458, 22660289298, 28598158098, 32318460690, 37150298898, 40976597778, 45203362578,
    0, 0, 0, 18967253523, 23262216723, 28598157843, 32318767635, 37150605843, 40976597523, 45203669523, 0, 0,
    0, 0, 23262212628, 28598153748, 32318763540, 37150601748, 40976593428, 45203665428, 0, 0, 0, 0,
    0, 28598088213, 32317714965, 37149553173, 40976527893, 45202616853, 0, 0, 0, 0, 0, 0,
    32368767510, 36261106470, 40067303190, 45253669398, 0, 0, 0, 0, 0, 0, 0, 36059034135,
    40908370455, 44648968727, 0, 0, 0, 0, 0, 0, 0, 0, 40067559720, 44648968488,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 45203333433, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 677745713, 917017633, 1185452833,
    1453888289, 1787380513, 1985254177, 2253689633, 2556773153, 2790560545, 0, 0, 917017618, 1185452818, 1453888274, 1787380498,
    1985254162, 2253689618, 2556773138, 2790560530, 0, 0, 0, 1183404563, 1451835923, 1787380243, 1985561107, 2253996563,
    2556772883, 2790867475, 0, 0, 0, 0, 1451831828, 1787376148, 1985557012, 2253992468, 2556768788, 2790863380,
    0, 0, 0, 0, 0, 1787376149, 1984508437, 2252943893, 2556703253, 2789814805, 0, 0,
    0, 0, 0, 0, 2022978070, 2303996438, 2552578838, 2828284438, 0, 0, 0, 0,
    0, 0, 0, 2252943895, 2522100247, 2789814807, 0, 0, 0, 0, 0, 0,
    0, 0, 2522100008, 2789814568, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 2790531385, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩

private def seed1_201 : Seed :=
  ⟨⟨[1, 4, 4, 4, 4, 15], 25⟩, [(1,1), (2,1), (3,1), (4,1), (6,1), (7,3), (8,1), (9,1)], #[
    0, 160047867505, 228750567025, 297201608305, 361626117745, 0, 518186636065, 0, 641076734065, 723539759905, 0, 0,
    228867073810, 297318115090, 361742624530, 457532871730, 518186636050, 594434954290, 641081181970, 723539759890, 0, 0, 0, 297049679635,
    361474189075, 457532871715, 518186635795, 594434954275, 641064404755, 723539759635, 0, 0, 0, 0, 357179221780, 457532871460,
    518186570260, 594434954020, 640795969300, 723539694100, 0, 0, 0, 0, 0, 457532805925, 518185521685, 594434888485,
    636501002005, 723538645525, 0, 0, 0, 0, 0, 0, 486743906470, 0, 641076394150, 723455873830,
    0, 0, 0, 0, 0, 0, 0, 594404782615, 655625564695, 723253801495, 0, 0,
    0, 0, 0, 0, 0, 0, 641076393640, 714865914520, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 723539734825, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 10043823153, 14338790433, 18633757473, 22660289313, 28598158113, 32318460705, 37150298913,
    40976597793, 45203362593, 0, 0, 14338790418, 18633757458, 22660289298, 28598158098, 32318460690, 37150298898, 40976597778, 45203362578,
    0, 0, 0, 18633757203, 22660289043, 28598157843, 32318460435, 37150298643, 40976597523, 45203362323, 0, 0,
    0, 0, 22391853588, 28598153748, 32318394900, 37150233108, 40976593428, 45203296788, 0, 0, 0, 0,
    0, 28598088213, 32317346325, 37149184533, 40976527893, 45202248213, 0, 0, 0, 0, 0, 0,
    32368767510, 36261106470, 40921023270, 45253669398, 0, 0, 0, 0, 0, 0, 0, 36059034135,
    40908370455, 44648968727, 0, 0, 0, 0, 0, 0, 0, 0, 40067274408, 44648567448,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 45203337513, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 648582193, 917017633, 1185452833,
    1453888289, 1787380513, 1985254177, 2253689633, 2556773153, 2790560545, 0, 0, 917017618, 1185452818, 1453888274, 1787380498,
    1985254162, 2253689618, 2556773138, 2790560530, 0, 0, 0, 1185452563, 1453888019, 1787380243, 1985253907, 2253689363,
    2556772883, 2790560275, 0, 0, 0, 0, 1453888020, 1787376148, 1985188372, 2253623828, 2556768788, 2790494740,
    0, 0, 0, 0, 0, 1787376149, 1984139797, 2252575253, 2556703253, 2789446165, 0, 0,
    0, 0, 0, 0, 2022978070, 2303996438, 2557559590, 2828284438, 0, 0, 0, 0,
    0, 0, 0, 2252943895, 2522100247, 2789814807, 0, 0, 0, 0, 0, 0,
    0, 0, 2486310568, 2789413528, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 2790535465, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩

private def seed1_202 : Seed :=
  ⟨⟨[8, 0, 0, 0, 15, 15], 25⟩, [(1,1), (2,1), (3,1), (6,1), (7,4), (8,1), (9,1)], #[
    0, 155534783905, 223985825185, 288410334625, 0, 0, 518190875425, 0, 655627731745, 724078773025, 0, 0,
    225108777490, 289533286930, 375967585330, 444686013490, 518190875410, 581588096050, 655627731730, 724078773010, 0, 0, 0, 285238319635,
    375967585315, 444686013475, 518190875155, 581588096035, 655627731475, 724078772755, 0, 0, 0, 0, 375967585060, 444686013220,
    518190871060, 581588095780, 655627727380, 724078768660, 0, 0, 0, 0, 0, 0, 517923226405, 0,
    654825308965, 692616337525, 0, 0, 0, 0, 0, 0, 517906449190, 0, 654808531750, 692616271990,
    0, 0, 0, 0, 0, 0, 0, 590190228055, 655624446295, 724075487575, 0, 0,
    0, 0, 0, 0, 0, 0, 646950626680, 692616336760, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 723538616665, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 10360411185, 14655378465, 18950345505, 24032723745, 28327625505, 32369885985, 36884005665,
    40976597793, 45254787873, 0, 0, 14655378450, 18950345490, 24032723730, 28327625490, 32369885970, 36884005650, 40976597778, 45254787858,
    0, 0, 0, 18950345235, 24032723475, 28327625235, 32369885715, 36884005395, 40976597523, 45254787603, 0, 0,
    0, 0, 24032719380, 28327621140, 32369881620, 36884001300, 40976593428, 45254783508, 0, 0, 0, 0,
    0, 28330509093, 32369816085, 36886889253, 40976527893, 45254717973, 0, 0, 0, 0, 0, 0,
    32368767510, 36870112038, 40975479318, 45253669398, 0, 0, 0, 0, 0, 0, 0, 36880720215,
    40907252055, 45202219351, 0, 0, 0, 0, 0, 0, 0, 0, 40434414168, 43288520536,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 45202219353, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 646403121, 914838561, 1183273761,
    1484145441, 1752515361, 2019902241, 2305114913, 2556773153, 2825208609, 0, 0, 914838546, 1183273746, 1484145426, 1752515346,
    2019902226, 2305114898, 2556773138, 2825208594, 0, 0, 0, 1183273491, 1484145171, 1752515091, 2019901971, 2305114643,
    2556772883, 2825208339, 0, 0, 0, 0, 1484141076, 1752510996, 2019897876, 2305110548, 2556768788, 2825204244,
    0, 0, 0, 0, 0, 1770656549, 2019832341, 2305045013, 2556703253, 2825138709, 0, 0,
    0, 0, 0, 0, 2018783766, 2303996438, 2555654678, 2824090134, 0, 0, 0, 0,
    0, 0, 0, 2252546391, 2520981847, 2789417303, 0, 0, 0, 0, 0, 0,
    0, 0, 2520981848, 2789417304, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 2789417305, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩

private def seed1_203 : Seed :=
  ⟨⟨[0, 8, 0, 0, 15, 15], 25⟩, [(0,1), (2,1), (3,1), (6,1), (7,4), (8,1), (9,1)], #[
    0, 182693876785, 225108777505, 289533286945, 375967589425, 444686017585, 518190875425, 581588100145, 655627731745, 724078773025, 0, 0,
    223717389730, 288141899170, 0, 0, 518190875410, 0, 655627731730, 724078773010, 0, 0, 0, 303205556755,
    375967589395, 444686017555, 517917221395, 581588100115, 654819303955, 724078772755, 0, 0, 0, 0, 375967589140, 444686017300,
    517916172820, 581588099860, 654818255380, 724078768660, 0, 0, 0, 0, 0, 0, 517923291925, 0,
    654825374485, 696910256245, 0, 0, 0, 0, 0, 0, 517906514710, 0, 654808597270, 696910190710,
    0, 0, 0, 0, 0, 0, 0, 590191276375, 655624446295, 724075487575, 0, 0,
    0, 0, 0, 0, 0, 0, 646967399800, 696910255480, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 723538616665, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 11416261681, 14655378465, 18950345505, 24032723745, 28327625505, 32369885985, 36884005665,
    40976597793, 45254787873, 0, 0, 14655378450, 18950345490, 24032723730, 28327625490, 32369885970, 36884005650, 40976597778, 45254787858,
    0, 0, 0, 18932408851, 24032748051, 28327649811, 32317481491, 36880884243, 40907416083, 45254787603, 0, 0,
    0, 0, 24032748052, 28327649812, 32316432916, 36879835668, 40906367508, 45254783508, 0, 0, 0, 0,
    0, 28330574613, 32369816085, 36886954773, 40976527893, 45254717973, 0, 0, 0, 0, 0, 0,
    32368767510, 36870177558, 40975479318, 45253669398, 0, 0, 0, 0, 0, 0, 0, 36880720215,
    40907252055, 45202219351, 0, 0, 0, 0, 0, 0, 0, 0, 40435462488, 43556890456,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 45202219353, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 713446449, 914838561, 1183273761,
    1484145441, 1752515361, 2019902241, 2305114913, 2556773153, 2825208609, 0, 0, 914838546, 1183273746, 1484145426, 1752515346,
    2019902226, 2305114898, 2556773138, 2825208594, 0, 0, 0, 1182114323, 1484169747, 1752539667, 1984274963, 2252710419,
    2521145875, 2825208339, 0, 0, 0, 0, 1484169748, 1752539668, 1983226388, 2251661844, 2520097300, 2825204244,
    0, 0, 0, 0, 0, 1770660629, 2023137813, 2305045013, 2557911573, 2825138709, 0, 0,
    0, 0, 0, 0, 2023072278, 2303996438, 2557846038, 2824090134, 0, 0, 0, 0,
    0, 0, 0, 2305433943, 2557092183, 2789417303, 0, 0, 0, 0, 0, 0,
    0, 0, 2520981848, 2789417304, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 2789417305, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩

private def seed1_204 : Seed :=
  ⟨⟨[0, 0, 8, 0, 15, 15], 25⟩, [(0,1), (1,1), (3,1), (6,1), (7,4), (8,1), (9,1)], #[
    0, 156389300785, 251413353505, 303205557025, 375967593505, 444686021665, 517917221665, 581588104225, 654819304225, 724078773025, 0, 0,
    251413353490, 303205557010, 375967593490, 444686021650, 517917221650, 581588104210, 654819304210, 724078773010, 0, 0, 0, 283846931875,
    0, 0, 518190875155, 0, 655627731475, 724078772755, 0, 0, 0, 0, 375967592980, 444686021140,
    517163594260, 581588103700, 654820651540, 724078768660, 0, 0, 0, 0, 0, 0, 517923357205, 0,
    654825439765, 701188446325, 0, 0, 0, 0, 0, 0, 517906579990, 0, 654808662550, 701188380790,
    0, 0, 0, 0, 0, 0, 0, 590192320855, 655624446295, 724075487575, 0, 0,
    0, 0, 0, 0, 0, 0, 646984111480, 701188445560, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 723538616665, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 10360411185, 15711228961, 18932409121, 24032748321, 28327650081, 32317481761, 36880884513,
    40907416353, 45254787873, 0, 0, 15711228946, 18932409106, 24032748306, 28327650066, 32317481746, 36880884498, 40907416338, 45254787858,
    0, 0, 0, 18950345235, 24032723475, 28327625235, 32369885715, 36884005395, 40976597523, 45254787603, 0, 0,
    0, 0, 23780274708, 28074193428, 31832289812, 36127257108, 40908763668, 45254783508, 0, 0, 0, 0,
    0, 28330639893, 32370209301, 36887020053, 40926589461, 45254717973, 0, 0, 0, 0, 0, 0,
    32369160726, 36870242838, 40925540886, 45253669398, 0, 0, 0, 0, 0, 0, 0, 36887011671,
    40913543511, 45202219351, 0, 0, 0, 0, 0, 0, 0, 0, 40436506968, 43824277336,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 45202219353, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 646403121, 981881889, 1182114593,
    1484170017, 1752539937, 1984275233, 2252710689, 2521146145, 2825208609, 0, 0, 981881874, 1182114578, 1484170002, 1752539922,
    1984275218, 2252710674, 2521146130, 2825208594, 0, 0, 0, 1183273491, 1484145171, 1752515091, 2019901971, 2305114643,
    2556772883, 2825208339, 0, 0, 0, 0, 1500131860, 1767518740, 1985622548, 2304389652, 2522493460, 2825204244,
    0, 0, 0, 0, 0, 1770664469, 2020225557, 2305438229, 2557096469, 2825138709, 0, 0,
    0, 0, 0, 0, 2019176982, 2304389654, 2556047894, 2824090134, 0, 0, 0, 0,
    0, 0, 0, 2258837847, 2527273303, 2789417303, 0, 0, 0, 0, 0, 0,
    0, 0, 2527273304, 2789417304, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 2789417305, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩

private def seed1_205 : Seed :=
  ⟨⟨[0, 0, 0, 8, 15, 15], 25⟩, [(0,1), (1,1), (2,1), (6,1), (7,4), (8,1), (9,1)], #[
    0, 165766603825, 234486080545, 320132829985, 375967597345, 444686025505, 517163598625, 581588108065, 654820655905, 724078773025, 0, 0,
    234486080530, 320132829970, 375967597330, 444686025490, 517163598610, 581588108050, 654820655890, 724078773010, 0, 0, 0, 320132829715,
    375967597075, 444686025235, 517163598355, 581588107795, 654820655635, 724078772755, 0, 0, 0, 0, 0, 0,
    518190871060, 0, 655627727380, 724078768660, 0, 0, 0, 0, 0, 0, 517923418645, 0,
    654825501205, 705214978165, 0, 0, 0, 0, 0, 0, 517906641430, 0, 654808723990, 705214912630,
    0, 0, 0, 0, 0, 0, 0, 590193303895, 654617813335, 724075487575, 0, 0,
    0, 0, 0, 0, 0, 0, 646999840120, 705214977400, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 723538616665, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 10360411185, 14637442081, 20006196001, 23780279073, 28074197793, 31832294177, 36127261473,
    40908768033, 45254787873, 0, 0, 14637442066, 20006195986, 23780279058, 28074197778, 31832294162, 36127261458, 40908768018, 45254787858,
    0, 0, 0, 20006195731, 23780278803, 28074197523, 31832293907, 36127261203, 40908767763, 45254787603, 0, 0,
    0, 0, 24032719380, 28327621140, 32369881620, 36884001300, 40976593428, 45254783508, 0, 0, 0, 0,
    0, 28330701333, 32323678741, 36887081493, 40913613333, 45254717973, 0, 0, 0, 0, 0, 0,
    32306901526, 36870304278, 40896836118, 45253669398, 0, 0, 0, 0, 0, 0, 0, 36142522711,
    40437490007, 45202219351, 0, 0, 0, 0, 0, 0, 0, 0, 40437490008, 44075935576,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 45202219353, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 646403121, 913679393, 1250317089,
    1500136225, 1767523105, 1985626913, 2304394017, 2522497825, 2825208609, 0, 0, 913679378, 1250317074, 1500136210, 1767523090,
    1985626898, 2304394002, 2522497810, 2825208594, 0, 0, 0, 1250316819, 1500135955, 1767522835, 1985626643, 2304393747,
    2522497555, 2825208339, 0, 0, 0, 0, 1484141076, 1752510996, 2019897876, 2305110548, 2556768788, 2825204244,
    0, 0, 0, 0, 0, 1755591189, 1990472213, 2258907669, 2527343125, 2825138709, 0, 0,
    0, 0, 0, 0, 1973694998, 2242130454, 2510565910, 2824090134, 0, 0, 0, 0,
    0, 0, 0, 2319655255, 2520981847, 2789417303, 0, 0, 0, 0, 0, 0,
    0, 0, 2520981848, 2789417304, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 2789417305, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩

private def seed1_206 : Seed :=
  ⟨⟨[1, 9, 2, 2, 2, 15], 25⟩, [(2,1), (3,1), (4,1), (6,1), (7,4), (8,1), (9,1)], #[
    0, 0, 228851098225, 297302139505, 361726648945, 0, 517923296305, 0, 654825378865, 724078580785, 0, 0,
    228731688610, 297182729890, 361607239330, 0, 486744299170, 0, 655627473970, 724078515250, 0, 0, 0, 298658178835,
    363082688275, 453289383235, 517923296275, 590191465795, 654825378835, 724078580755, 0, 0, 0, 0, 358787720980, 453289383220,
    517923296020, 590191465780, 654825378580, 724078580500, 0, 0, 0, 0, 0, 453289382965, 517923291925, 590191465525,
    654825374485, 724078576405, 0, 0, 0, 0, 0, 0, 486743910550, 0, 655560365110, 697686046870,
    0, 0, 0, 0, 0, 0, 0, 590191346455, 655625564695, 724076605975, 0, 0,
    0, 0, 0, 0, 0, 0, 646970430520, 697686046360, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 723472626025, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 11416261681, 14303192865, 18581382945, 22607914785, 28330578993, 32369885985, 36886959153,
    40976597793, 45254787873, 0, 0, 14303192850, 18581382930, 22607914770, 28327367730, 32369885970, 36883747890, 40976597778, 45254787858,
    0, 0, 0, 18666123795, 22692655635, 28330578963, 32369885715, 36886959123, 40976597523, 45254787603, 0, 0,
    0, 0, 22424220180, 28330578708, 32369881620, 36886958868, 40976593428, 45254783508, 0, 0, 0, 0,
    0, 28330574613, 32369816085, 36886954773, 40976527893, 45254717973, 0, 0, 0, 0, 0, 0,
    32382468886, 37085074486, 40972403478, 45217039126, 0, 0, 0, 0, 0, 0, 0, 36881838615,
    40908370455, 45203337751, 0, 0, 0, 0, 0, 0, 0, 0, 40435532088, 44680167736,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 45185442153, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 713446449, 947278881, 1215714081,
    1484145441, 1770341153, 2019902241, 2305114913, 2556773153, 2825208609, 0, 0, 947278866, 1215714066, 1484145426, 1770341138,
    2019902226, 2305114898, 2556773138, 2825208594, 0, 0, 0, 1215713811, 1484145171, 1770340883, 2019901971, 2305114643,
    2556772883, 2825208339, 0, 0, 0, 0, 1484141076, 1770336788, 2019897876, 2305110548, 2556768788, 2825204244,
    0, 0, 0, 0, 0, 1770271253, 2019832341, 2305045013, 2556703253, 2825138709, 0, 0,
    0, 0, 0, 0, 2018783766, 2317697814, 2555654678, 2824090134, 0, 0, 0, 0,
    0, 0, 0, 2253664791, 2522100247, 2790535703, 0, 0, 0, 0, 0, 0,
    0, 0, 2522095928, 2790531384, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 2822971753, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩

private def seed1_207 : Seed :=
  ⟨⟨[0, 0, 1, 2, 15, 15], 25⟩, [(0,1), (1,1), (3,1), (6,1), (7,4), (8,1), (9,1)], #[
    0, 156940982065, 238545359905, 312032457505, 388852298785, 457570726945, 518190875425, 594472809505, 655627731745, 724078773025, 0, 0,
    238545359890, 312032457490, 388852298770, 457570726930, 518190875410, 594472809490, 655627731730, 724078773010, 0, 0, 0, 283847988595,
    0, 0, 518190875155, 0, 655627731475, 724078772755, 0, 0, 0, 0, 388852298260, 457570726420,
    518190871060, 594472808980, 655627727380, 724078768660, 0, 0, 0, 0, 0, 0, 494479648405, 0,
    655627600405, 724078641685, 0, 0, 0, 0, 0, 0, 494479648150, 0, 655610823190, 724061864470,
    0, 0, 0, 0, 0, 0, 0, 594472608055, 654618927415, 723321626935, 0, 0,
    0, 0, 0, 0, 0, 0, 647020880200, 715471921480, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 723538616665, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 10360411185, 14908019745, 19485119265, 24032723745, 28327625505, 32369885985, 36884005665,
    40976597793, 45254787873, 0, 0, 14908019730, 19485119250, 24032723730, 28327625490, 32369885970, 36884005650, 40976597778, 45254787858,
    0, 0, 0, 19485118995, 24032723475, 28327625235, 32369885715, 36884005395, 40976597523, 45254787603, 0, 0,
    0, 0, 24032719380, 28327621140, 32369881620, 36884001300, 40976593428, 45254783508, 0, 0, 0, 0,
    0, 28327494165, 32369816085, 36883874325, 40976527893, 45254717973, 0, 0, 0, 0, 0, 0,
    32368767510, 36867097110, 40975479318, 45253669398, 0, 0, 0, 0, 0, 0, 0, 36126859575,
    40438604087, 44716794167, 0, 0, 0, 0, 0, 0, 0, 0, 40438538568, 44716728648,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 45202219353, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 646403121, 931550241, 1215714081,
    1484145441, 1752515361, 2019902241, 2305114913, 2556773153, 2825208609, 0, 0, 931550226, 1215714066, 1484145426, 1752515346,
    2019902226, 2305114898, 2556773138, 2825208594, 0, 0, 0, 1215713811, 1484145171, 1752515091, 2019901971, 2305114643,
    2556772883, 2825208339, 0, 0, 0, 0, 1484141076, 1752510996, 2019897876, 2305110548, 2556768788, 2825204244,
    0, 0, 0, 0, 0, 1770271253, 2019832341, 2305045013, 2556703253, 2825138709, 0, 0,
    0, 0, 0, 0, 2018783766, 2303996438, 2555654678, 2824090134, 0, 0, 0, 0,
    0, 0, 0, 2303992119, 2522095927, 2790531383, 0, 0, 0, 0, 0, 0,
    0, 0, 2522030408, 2790465864, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 2789417305, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩

private def seed1_208 : Seed :=
  ⟨⟨[0, 1, 2, 2, 15, 15], 25⟩, [(0,1), (2,1), (3,1), (6,1), (7,4), (8,1), (9,1)], #[
    0, 169825883185, 225660458785, 290084968225, 388852294705, 457570722865, 518190875425, 594472805425, 655627731745, 724078773025, 0, 0,
    211672274290, 280123315570, 0, 0, 518190875410, 0, 655627731730, 724078773010, 0, 0, 0, 312032457235,
    388852294675, 457570722835, 518190875155, 594472805395, 655627731475, 724078772755, 0, 0, 0, 0, 388852294420, 457570722580,
    518190871060, 594472805140, 655627727380, 724078768660, 0, 0, 0, 0, 0, 0, 490720503445, 0,
    655627535125, 724078576405, 0, 0, 0, 0, 0, 0, 490720503190, 0, 655610757910, 724061799190,
    0, 0, 0, 0, 0, 0, 0, 594472612135, 654618931495, 723321631015, 0, 0,
    0, 0, 0, 0, 0, 0, 647020822840, 715471864120, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 723538616665, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 10613052465, 15190152225, 19485119265, 24032723745, 28327625505, 32369885985, 36884005665,
    40976597793, 45254787873, 0, 0, 15190152210, 19485119250, 24032723730, 28327625490, 32369885970, 36884005650, 40976597778, 45254787858,
    0, 0, 0, 19485118995, 24032723475, 28327625235, 32369885715, 36884005395, 40976597523, 45254787603, 0, 0,
    0, 0, 24032719380, 28327621140, 32369881620, 36884001300, 40976593428, 45254783508, 0, 0, 0, 0,
    0, 28327428885, 32369816085, 36883809045, 40976527893, 45254717973, 0, 0, 0, 0, 0, 0,
    32368767510, 36867031830, 40975479318, 45253669398, 0, 0, 0, 0, 0, 0, 0, 36126863655,
    40438608167, 44716798247, 0, 0, 0, 0, 0, 0, 0, 0, 40438604088, 44716794168,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 45202219353, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 663114801, 947278881, 1215714081,
    1484145441, 1752515361, 2019902241, 2305114913, 2556773153, 2825208609, 0, 0, 947278866, 1215714066, 1484145426, 1752515346,
    2019902226, 2305114898, 2556773138, 2825208594, 0, 0, 0, 1215713811, 1484145171, 1752515091, 2019901971, 2305114643,
    2556772883, 2825208339, 0, 0, 0, 0, 1484141076, 1752510996, 2019897876, 2305110548, 2556768788, 2825204244,
    0, 0, 0, 0, 0, 1770271253, 2019832341, 2305045013, 2556703253, 2825138709, 0, 0,
    0, 0, 0, 0, 2018783766, 2303996438, 2555654678, 2824090134, 0, 0, 0, 0,
    0, 0, 0, 2303996199, 2522100007, 2790535463, 0, 0, 0, 0, 0, 0,
    0, 0, 2522095928, 2790531384, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 2789417305, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩

private def seed1_209 : Seed :=
  ⟨⟨[1, 2, 2, 2, 15, 15], 25⟩, [(1,1), (2,1), (3,1), (6,1), (7,4), (8,1), (9,1)], #[
    0, 155569263985, 224020305265, 288444814705, 0, 0, 518190875425, 0, 655627731745, 724078773025, 0, 0,
    225660458770, 290084968210, 388852290610, 457570718770, 518190875410, 594472801330, 655627731730, 724078773010, 0, 0, 0, 285790000915,
    388852290595, 457570718755, 518190875155, 594472801315, 655627731475, 724078772755, 0, 0, 0, 0, 388852290340, 457570718500,
    518190871060, 594472801060, 655627727380, 724078768660, 0, 0, 0, 0, 0, 0, 486458042005, 0,
    655627469605, 724078510885, 0, 0, 0, 0, 0, 0, 486458041750, 0, 655610692390, 724061733670,
    0, 0, 0, 0, 0, 0, 0, 594472612375, 654618931735, 723321631255, 0, 0,
    0, 0, 0, 0, 0, 0, 647020757800, 715471799080, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 723538616665, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 10895184945, 15190152225, 19485119265, 24032723745, 28327625505, 32369885985, 36884005665,
    40976597793, 45254787873, 0, 0, 15190152210, 19485119250, 24032723730, 28327625490, 32369885970, 36884005650, 40976597778, 45254787858,
    0, 0, 0, 19485118995, 24032723475, 28327625235, 32369885715, 36884005395, 40976597523, 45254787603, 0, 0,
    0, 0, 24032719380, 28327621140, 32369881620, 36884001300, 40976593428, 45254783508, 0, 0, 0, 0,
    0, 28327363365, 32369816085, 36883743525, 40976527893, 45254717973, 0, 0, 0, 0, 0, 0,
    32368767510, 36866966310, 40975479318, 45253669398, 0, 0, 0, 0, 0, 0, 0, 36126863895,
    40438608407, 44716798487, 0, 0, 0, 0, 0, 0, 0, 0, 40438608168, 44716798248,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 45202219353, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 678843441, 947278881, 1215714081,
    1484145441, 1752515361, 2019902241, 2305114913, 2556773153, 2825208609, 0, 0, 947278866, 1215714066, 1484145426, 1752515346,
    2019902226, 2305114898, 2556773138, 2825208594, 0, 0, 0, 1215713811, 1484145171, 1752515091, 2019901971, 2305114643,
    2556772883, 2825208339, 0, 0, 0, 0, 1484141076, 1752510996, 2019897876, 2305110548, 2556768788, 2825204244,
    0, 0, 0, 0, 0, 1770271253, 2019832341, 2305045013, 2556703253, 2825138709, 0, 0,
    0, 0, 0, 0, 2018783766, 2303996438, 2555654678, 2824090134, 0, 0, 0, 0,
    0, 0, 0, 2303996439, 2522100247, 2790535703, 0, 0, 0, 0, 0, 0,
    0, 0, 2522100008, 2790535464, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 2789417305, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩

private def seed1_210 : Seed :=
  ⟨⟨[0, 0, 15, 15, 15, 7], 25⟩, [], #[
    0, 165769737265, 251413353505, 320132829985, 388852302625, 453292540705, 509367108385, 594205426465, 646269190945, 724078773025, 0, 0,
    251413353490, 320132829970, 388852302610, 453292540690, 509367108370, 594205426450, 646269190930, 724078773010, 0, 0, 0, 320132829715,
    388852302355, 453292540435, 509367108115, 594205426195, 646269190675, 724078772755, 0, 0, 0, 0, 388852298260, 453292536340,
    509367104020, 594205422100, 646269186580, 724078768660, 0, 0, 0, 0, 0, 453291487765, 509367038485, 593936986645,
    646269121045, 724078703125, 0, 0, 0, 0, 0, 0, 518174028310, 594203324950, 655610884630, 724061925910,
    0, 0, 0, 0, 0, 0, 0, 594205221175, 646565863735, 723321626935, 0, 0,
    0, 0, 0, 0, 0, 0, 646218785080, 711193796920, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 723539730745, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 10360411185, 15713326113, 20008293153, 24303256353, 28327625505, 32369885985, 36884005665,
    40926266145, 45254787873, 0, 0, 15713326098, 20008293138, 24303256338, 28327625490, 32369885970, 36884005650, 40926266130, 45254787858,
    0, 0, 0, 20008292883, 24303256083, 28327625235, 32369885715, 36884005395, 40926265875, 45254787603, 0, 0,
    0, 0, 24303251988, 28327621140, 32369881620, 36884001300, 40926261780, 45254783508, 0, 0, 0, 0,
    0, 28327555605, 32369816085, 36883935765, 40926196245, 45254717973, 0, 0, 0, 0, 0, 0,
    32368767510, 36867158550, 40975479318, 45253669398, 0, 0, 0, 0, 0, 0, 0, 36126859575,
    40975474999, 45253665079, 0, 0, 0, 0, 0, 0, 0, 0, 40388272440, 44449407288,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 45203333433, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 646403121, 949376033, 1217811233,
    1486242593, 1752515361, 2019902241, 2305114913, 2556773153, 2825208609, 0, 0, 949376018, 1217811218, 1486242578, 1752515346,
    2019902226, 2305114898, 2556773138, 2825208594, 0, 0, 0, 1217810963, 1486242323, 1752515091, 2019901971, 2305114643,
    2556772883, 2825208339, 0, 0, 0, 0, 1486238228, 1752510996, 2019897876, 2305110548, 2556768788, 2825204244,
    0, 0, 0, 0, 0, 1752445461, 2019832341, 2305045013, 2556703253, 2825138709, 0, 0,
    0, 0, 0, 0, 2018783766, 2303996438, 2555654678, 2824090134, 0, 0, 0, 0,
    0, 0, 0, 2303992119, 2522095927, 2824085815, 0, 0, 0, 0, 0, 0,
    0, 0, 2522095928, 2774802744, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 2824085817, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]⟩

def seeds1 : Array Seed := #[
  seed1_0, seed1_1, seed1_2, seed1_3, seed1_4, seed1_5, seed1_6, seed1_7, seed1_8, seed1_9,
  seed1_10, seed1_11, seed1_12, seed1_13, seed1_14, seed1_15, seed1_16, seed1_17, seed1_18, seed1_19,
  seed1_20, seed1_21, seed1_22, seed1_23, seed1_24, seed1_25, seed1_26, seed1_27, seed1_28, seed1_29,
  seed1_30, seed1_31, seed1_32, seed1_33, seed1_34, seed1_35, seed1_36, seed1_37, seed1_38, seed1_39,
  seed1_40, seed1_41, seed1_42, seed1_43, seed1_44, seed1_45, seed1_46, seed1_47, seed1_48, seed1_49,
  seed1_50, seed1_51, seed1_52, seed1_53, seed1_54, seed1_55, seed1_56, seed1_57, seed1_58, seed1_59,
  seed1_60, seed1_61, seed1_62, seed1_63, seed1_64, seed1_65, seed1_66, seed1_67, seed1_68, seed1_69,
  seed1_70, seed1_71, seed1_72, seed1_73, seed1_74, seed1_75, seed1_76, seed1_77, seed1_78, seed1_79,
  seed1_80, seed1_81, seed1_82, seed1_83, seed1_84, seed1_85, seed1_86, seed1_87, seed1_88, seed1_89,
  seed1_90, seed1_91, seed1_92, seed1_93, seed1_94, seed1_95, seed1_96, seed1_97, seed1_98, seed1_99,
  seed1_100, seed1_101, seed1_102, seed1_103, seed1_104, seed1_105, seed1_106, seed1_107, seed1_108, seed1_109,
  seed1_110, seed1_111, seed1_112, seed1_113, seed1_114, seed1_115, seed1_116, seed1_117, seed1_118, seed1_119,
  seed1_120, seed1_121, seed1_122, seed1_123, seed1_124, seed1_125, seed1_126, seed1_127, seed1_128, seed1_129,
  seed1_130, seed1_131, seed1_132, seed1_133, seed1_134, seed1_135, seed1_136, seed1_137, seed1_138, seed1_139,
  seed1_140, seed1_141, seed1_142, seed1_143, seed1_144, seed1_145, seed1_146, seed1_147, seed1_148, seed1_149,
  seed1_150, seed1_151, seed1_152, seed1_153, seed1_154, seed1_155, seed1_156, seed1_157, seed1_158, seed1_159,
  seed1_160, seed1_161, seed1_162, seed1_163, seed1_164, seed1_165, seed1_166, seed1_167, seed1_168, seed1_169,
  seed1_170, seed1_171, seed1_172, seed1_173, seed1_174, seed1_175, seed1_176, seed1_177, seed1_178, seed1_179,
  seed1_180, seed1_181, seed1_182, seed1_183, seed1_184, seed1_185, seed1_186, seed1_187, seed1_188, seed1_189,
  seed1_190, seed1_191, seed1_192, seed1_193, seed1_194, seed1_195, seed1_196, seed1_197, seed1_198, seed1_199,
  seed1_200, seed1_201, seed1_202, seed1_203, seed1_204, seed1_205, seed1_206, seed1_207, seed1_208, seed1_209,
  seed1_210]

end RamseyC11.K6EarCores
end

section
namespace RamseyC11.K6EarCores
open RamseyC9

def low (short : Bool) (row : Nat) : Nat := if short then row % 8 else row

def assigned (short : Bool) (K : Core) (i : Nat) : Bool :=
  if i=0 then short && starCase K else
  if i=1 then short && middleOnly K else
  let seeds := if short then seeds1 else seeds0
  decide (i-2 < if short then 211 else 39) && (seeds[i-2]!).covers K

theorem assigned_cases {K : Core} {short : Bool} {i : Nat} (yes : assigned short K i = true)
    (ok0 : ∀ i : Fin 39, seeds0[i.val]!.checked = true)
    (ok1 : ∀ i : Fin 211, seeds1[i.val]!.checked = true) :
    (short = true ∧ middleOnly K = true) ∨ (short = true ∧ starCase K = true) ∨
    ∃ s : Seed, s.checked = true ∧ s.covers K = true := by
  unfold assigned at yes
  split at yes
  · exact .inr (.inl (Bool.and_eq_true_iff.mp yes))
  split at yes
  · exact .inl (Bool.and_eq_true_iff.mp yes)
  right; right
  obtain ⟨bound,cover⟩ := Bool.and_eq_true_iff.mp yes
  cases short
  · exact ⟨seeds0[i-2]!, ok0 ⟨i-2,of_decide_eq_true bound⟩,cover⟩
  · exact ⟨seeds1[i-2]!, ok1 ⟨i-2,of_decide_eq_true bound⟩,cover⟩

end RamseyC11.K6EarCores
end

section
namespace RamseyC11.K6EarCores
open RamseyC9

def packedSubset (a b : Nat) : Prop := a &&& b = a

theorem subset_bits {a b : Nat} :
    packedSubset a b ↔ ∀ i, a.testBit i=true → b.testBit i=true := by
  constructor
  · intro h i ha
    have r := congrArg (fun x : Nat => x.testBit i) h
    simpa [Nat.testBit_and,ha] using r
  · intro h
    apply Nat.eq_of_testBit_eq
    intro i
    rw [Nat.testBit_and]
    cases e : a.testBit i
    · rfl
    · simp [h i e]

theorem subset_le {a b : Nat} (h : packedSubset a b) : a≤b := by
  unfold packedSubset at h
  rw [← h]
  exact Nat.and_le_right

theorem regionSplit {lo hi x : Nat} (h₁ : packedSubset lo x) (h₂ : packedSubset x hi)
    (i : Nat) :
    packedSubset x (hi ^^^ 2^i) ∨ packedSubset (lo ||| 2^i) x := by
  cases e : x.testBit i with
  | false =>
    left
    apply subset_bits.mpr
    intro j yes
    have diff : i≠j := fun eq => by subst j; simp [e] at yes
    simp [Nat.testBit_xor, diff, subset_bits.mp h₂ j yes]
  | true =>
    right
    apply subset_bits.mpr
    intro j yes
    rw [Nat.testBit_or, Nat.testBit_two_pow] at yes
    rcases Bool.or_eq_true_iff.mp yes with orig | b
    · exact subset_bits.mp h₁ j orig
    · exact (of_decide_eq_true b) ▸ e

def sliceRow (x : Nat) (i : Fin 6) : Nat := (x >>> (4*i.val)) % 16

def packedCore (x : Nat) : Core := ⟨(List.finRange 6).map (sliceRow x),x >>> 24⟩

private theorem packed_row {x : Nat} (i : Fin 6) : row (packedCore x) i = sliceRow x i := by
  unfold packedCore row
  simp [List.getElem_finRange]

private theorem sliceRow_subset {x y : Nat} (h : packedSubset x y) (i : Fin 6) :
    packedSubset (sliceRow x i) (sliceRow y i) := by
  apply subset_bits.mpr
  intro j e
  have aux (z : Nat) :
      (sliceRow z i).testBit j = (decide (j<4) && z.testBit (4*i.val+j)) := by
    unfold sliceRow
    change ((z >>> (4*i.val)) % 2^4).testBit j = _
    rw [Nat.testBit_mod_two_pow,Nat.testBit_shiftRight]
  rw [aux] at e ⊢
  exact Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mp e).1,
    subset_bits.mp h _ (Bool.and_eq_true_iff.mp e).2⟩

private theorem inner_subset {x y : Nat} (h : packedSubset x y) :
    packedSubset (packedCore x).inner (packedCore y).inner := by
  apply subset_bits.mpr
  intro j
  simp [packedCore,Nat.testBit_shiftRight]
  exact subset_bits.mp h _

private theorem includes_packed {x y : Nat} (h : packedSubset x y) :
    includes (packedCore x) (packedCore y)=true := by
  apply Bool.and_eq_true_iff.mpr
  refine ⟨beq_iff_eq.mpr (inner_subset h),List.all_eq_true.mpr ?_⟩
  intro i _
  rw [packed_row,packed_row]
  exact beq_iff_eq.mpr (sliceRow_subset h i)

theorem countP_mono {α : Type} {l : List α} {p q : α→Bool}
    (h : ∀ a∈l, p a=true → q a=true) : l.countP p ≤ l.countP q := by
  induction l with
  | nil => simp
  | cons a rest ih =>
    have lower := ih (fun e he => h e (List.mem_cons_of_mem _ he))
    have yes := h a (List.mem_cons_self ..)
    cases ea : p a <;> cases eb : q a <;> simp [ea,eb] at yes ⊢ <;> omega

private theorem test_bit_mono {x y : Nat} (h : packedSubset x y)
    {p : Nat→Bool} (keep : ∀ a b, packedSubset a b → p a=true → p b=true) :
    (packedCore x).rows.countP p ≤ (packedCore y).rows.countP p := by
  simp only [packedCore,List.countP_map]
  apply countP_mono
  intro i _ yes
  exact keep _ _ (sliceRow_subset h i) yes

private theorem column_mono {x y : Nat} (h : packedSubset x y) (i : Nat) :
    column (packedCore x).rows i ≤ column (packedCore y).rows i :=
  test_bit_mono h (fun _ _ kept => subset_bits.mp kept i)

private theorem ends_mono {x y : Nat} (h : packedSubset x y) (i : Nat)
    (endsHere : ends (packedCore x).rows i=true) : ends (packedCore y).rows i=true := by
  obtain ⟨a,b,c⟩ : 0<column (packedCore x).rows 0 ∧ 0<column (packedCore x).rows i ∧
    2≤(packedCore x).rows.countP (fun m => m.testBit 0 || m.testBit i) := of_decide_eq_true endsHere
  have ca := column_mono h 0
  have cb := column_mono h i
  have cc := test_bit_mono h (p:=fun m => m.testBit 0 || m.testBit i) (fun _ _ hyp yes =>
    (Bool.or_eq_true_iff.mp yes).elim (fun e => Bool.or_eq_true_iff.mpr (.inl (subset_bits.mp hyp 0 e)))
      (fun e => Bool.or_eq_true_iff.mpr (.inr (subset_bits.mp hyp i e))))
  exact decide_eq_true ⟨by omega,by omega,by omega⟩

private theorem compatible_mono {α : Type} {p q : α→α→Bool} (keep : ∀ a b, p a b=true → q a b=true)
    {A B : List α} (h : A ∈ compatibleSubsets p B) : A∈compatibleSubsets q B := by
  induction B generalizing A with
  | nil => exact h
  | cons a B ih =>
    simp only [compatibleSubsets,List.mem_append] at h ⊢
    rcases h with earlier | set
    · exact .inl (ih earlier)
    · obtain ⟨T,ok,rfl⟩ := List.mem_map.mp set
      obtain ⟨tail,links⟩ := List.mem_filter.mp ok
      exact .inr (List.mem_map.mpr ⟨T,List.mem_filter.mpr ⟨ih tail,
        List.all_eq_true.mpr (fun b hb => keep a b (List.all_eq_true.mp links b hb))⟩,rfl⟩)

private theorem cliqueFree_mono {x y : Nat} (h : packedSubset x y)
    (valid : cliqueFree (packedCore y)=true) : cliqueFree (packedCore x)=true := by
  apply List.all_eq_true.mpr
  intro labels mem
  have bigger : labels ∈ compatibleSubsets (innerEdge (packedCore y).inner) (List.finRange 4) :=
    compatible_mono (fun a b yes => by
      obtain ⟨ne,ed⟩ := Bool.and_eq_true_iff.mp yes
      exact Bool.and_eq_true_iff.mpr ⟨ne,subset_bits.mp (inner_subset h) _ ed⟩) mem
  have shared : common (packedCore x).rows labels ≤ common (packedCore y).rows labels :=
    test_bit_mono h (fun _ _ keep yes =>
      List.all_eq_true.mpr (fun a ha => subset_bits.mp keep a.val (List.all_eq_true.mp yes a ha)))
  have count : common (packedCore y).rows labels + labels.length ≤ 6 :=
    of_decide_eq_true (List.all_eq_true.mp valid labels bigger)
  exact decide_eq_true (by omega : common (packedCore x).rows labels+labels.length≤6)

private theorem low_subset {x y : Nat} (h : packedSubset x y) (short : Bool) :
    packedSubset (low short x) (low short y) := by
  cases short
  · exact h
  · apply subset_bits.mpr
    intro i
    simp only [low,ite_true]
    change (x % 2^3).testBit i=true → (y % 2^3).testBit i=true
    simp only [Nat.testBit_mod_two_pow,Bool.and_eq_true]
    exact fun yes => ⟨yes.1,subset_bits.mp h i yes.2⟩

private theorem monotone_weight {x y : Nat} (h : packedSubset x y) :
    weight (packedCore x) ≤ weight (packedCore y) := by
  unfold weight
  apply countP_mono
  intro e _ yes
  exact includes_edge (includes_packed h) e.1 e.2 yes

private theorem covers_between {s : Seed} {lo hi x : Nat}
    (h₁ : packedSubset lo x) (h₂ : packedSubset x hi)
    (known : includes s.core (packedCore lo)=true)
    (spare : s.separated.all (fun (i,_) => coreDegree (packedCore hi) i ≤ 8)=true) :
    s.covers (packedCore x)=true := by
  have part := Bool.and_eq_true_iff.mp known
  apply Bool.and_eq_true_iff.mpr
  constructor
  · apply Bool.and_eq_true_iff.mpr
    constructor
    · apply beq_iff_eq.mpr
      apply subset_bits.mpr
      intro i yes
      exact subset_bits.mp (inner_subset h₁) i (subset_bits.mp (eq_of_beq part.1) i yes)
    · apply List.all_eq_true.mpr
      intro i _
      apply beq_iff_eq.mpr
      apply subset_bits.mpr
      intro j yes
      have bit := subset_bits.mp (eq_of_beq (List.all_eq_true.mp part.2 i (List.mem_finRange i))) j yes
      rw [packed_row] at bit ⊢
      exact subset_bits.mp (sliceRow_subset h₁ i) j bit
  · apply List.all_eq_true.mpr
    intro e he
    have bound : coreDegree (packedCore hi) e.1 ≤ 8 :=
      of_decide_eq_true (List.all_eq_true.mp spare e he)
    apply decide_eq_true
    refine Nat.le_trans ?_ bound
    unfold coreDegree
    exact countP_mono (fun j _ yes => includes_edge (includes_packed h₂) _ j yes)

def seedAt (short : Bool) (i : Nat) : Seed :=
  (if short then seeds1 else seeds0)[i]!

/-- An instruction either rejects a range by a monotone necessary
condition or certifies it using a single covering subgraph. -/
private def leafChecked (short : Bool) (lo hi tag : Nat) : Bool :=
  let lowK := packedCore lo
  let highK := packedCore hi
  if tag<37 then
    let i : Fin 6 := ⟨(tag-32)%5,by have := Nat.mod_lt (tag-32) (show 0<5 by decide); omega⟩
    decide (low short (row highK ⟨i.val+1,by change (tag-32)%5+1<6; have := Nat.mod_lt (tag-32) (show 0<5 by decide); omega⟩) <
      low short (row lowK i))
  else if tag=37 then !ends highK.rows (if short then 2 else 3)
  else if tag=38 then short && middleOnly highK && (lowK.inner == highK.inner)
  else if tag=39 then short && starCase highK && decide (0<column lowK.rows 3) &&
    (lowK.inner == highK.inner)
  else if tag<64 then !cliqueFree lowK
  else
    let i := tag-64
    let s := seedAt short i
    decide (i < if short then 211 else 39) &&
      includes s.core lowK && s.separated.all (fun (i,_) => coreDegree highK i ≤ 8)

private theorem leafChecked_sound {short : Bool} {lo hi x tag : Nat}
    (yes : leafChecked short lo hi tag=true) (withinL : packedSubset lo x) (withinH : packedSubset x hi)
    (valid : admissible short (packedCore x)=true)
    (order : (((packedCore x).rows.map (low short))).Pairwise (· ≤ ·)) :
    ∃ i, assigned short (packedCore x) i=true := by
  unfold leafChecked at yes
  simp only at yes
  split at yes
  · let i : Fin 6 := ⟨(tag-32)%5,by have := Nat.mod_lt (tag-32) (show 0<5 by decide); omega⟩
    let j : Fin 6 := ⟨i.val+1,by change (tag-32)%5+1<6; have := Nat.mod_lt (tag-32) (show 0<5 by decide); omega⟩
    have forbidden : low short (row (packedCore hi) j) < low short (row (packedCore lo) i) :=
      of_decide_eq_true yes
    have before : low short (sliceRow lo i) ≤ low short (sliceRow x i) :=
      subset_le (low_subset (sliceRow_subset withinL i) short)
    have after : low short (sliceRow x j) ≤ low short (sliceRow hi j) :=
      subset_le (low_subset (sliceRow_subset withinH j) short)
    have ordered := List.pairwise_iff_getElem.mp order (i:=i.val) (j:=j.val)
      (by simp [packedCore]) (by simp [packedCore]) (by simp [j])
    rw [packed_row,packed_row] at forbidden
    simp only [packedCore,List.getElem_map,List.getElem_finRange] at ordered
    change low short (sliceRow x i) ≤ low short (sliceRow x j) at ordered
    change low short (sliceRow x i) ≤ low short (sliceRow x j) at ordered
    exact (by omega : False).elim
  split at yes
  · have endOK := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp valid).1).2
    have trueEnd := ends_mono withinH _ endOK
    simp [trueEnd] at yes
  have same (eq : (packedCore lo).inner=(packedCore hi).inner) :
      (packedCore x).inner=(packedCore hi).inner := by
    have a := subset_le (inner_subset withinL)
    have b := subset_le (inner_subset withinH)
    omega
  split at yes
  · obtain ⟨⟨sh,h⟩,range⟩ := Bool.and_eq_true_iff.mp yes |>.imp (Bool.and_eq_true_iff.mp) id
    obtain ⟨e,form⟩ := Bool.and_eq_true_iff.mp h
    have col := column_mono withinH 3
    have zero : column (packedCore x).rows 3=0 := by have z := eq_of_beq e; omega
    refine ⟨1,?_⟩
    simp [assigned,middleOnly,sh,zero,same (eq_of_beq range)]
    exact (Bool.or_eq_true_iff.mp form).elim (fun e => .inl (eq_of_beq e))
      (fun e => .inr (eq_of_beq e))
  split at yes
  · obtain ⟨⟨⟨sh,h⟩,pos⟩,range⟩ := Bool.and_eq_true_iff.mp yes |>.imp
        (Bool.and_eq_true_iff.mp) id |>.imp (And.imp (Bool.and_eq_true_iff.mp) id) id
    obtain ⟨eq,num⟩ := Bool.and_eq_true_iff.mp h
    have ⟨_,cap⟩ : 0<column (packedCore hi).rows 3 ∧ weight (packedCore hi)≤32 :=
      of_decide_eq_true num
    have wc := monotone_weight withinH
    have cc := column_mono withinL 3
    have positive : 0<column (packedCore lo).rows 3 := of_decide_eq_true pos
    refine ⟨0,?_⟩
    simp [assigned,starCase,sh,same (eq_of_beq range),eq_of_beq eq,show 0<column (packedCore x).rows 3 by omega,
      show weight (packedCore x)≤32 by omega]
  split at yes
  · have ok := cliqueFree_mono withinL (Bool.and_eq_true_iff.mp valid).2
    simp [ok] at yes
  obtain ⟨⟨bound,inc⟩,deg⟩ := Bool.and_eq_true_iff.mp yes |>.imp (Bool.and_eq_true_iff.mp) id
  have cover := covers_between withinL withinH inc deg
  refine ⟨tag-64+2,?_⟩
  simp [assigned,show tag-64+2≠1 by omega,seedAt] at *
  exact ⟨bound,cover⟩

/-- A depth-bounded prefix tree covers every binary placement in the
specified interval. Success consumes the proof for that interval. -/
private def checkTree (short : Bool) : Nat → Nat → Nat → List Nat → Option (List Nat)
  | 0,_,_,_ => none
  | _,_,_,[] => none
  | fuel+1,lo,hi,tag::rest =>
    if tag<24 then
      match checkTree short fuel lo (hi ^^^ 2^tag) rest with
      | none => none
      | some tail => checkTree short fuel (lo ||| 2^tag) hi tail
    else
      if leafChecked short lo hi tag then some rest else none

private theorem checkTree_sound {short : Bool} {x lo hi fuel : Nat} {code tail : List Nat}
    (yes : checkTree short fuel lo hi code=some tail) (withinL : packedSubset lo x)
    (withinH : packedSubset x hi) (valid : admissible short (packedCore x)=true)
    (ordered : (((packedCore x).rows.map (low short))).Pairwise (· ≤ ·)) :
    ∃ i, assigned short (packedCore x) i=true := by
  induction fuel generalizing lo hi code tail with
  | zero => simp [checkTree] at yes
  | succ fuel ih =>
    cases code with
    | nil => simp [checkTree] at yes
    | cons tag rest =>
      simp only [checkTree] at yes
      split at yes
      · split at yes
        · contradiction
        · rename_i continuation first
          rcases regionSplit withinL withinH tag with left | right
          · exact ih first withinL left
          · exact ih yes right withinH
      · split at yes
        · rename_i ok
          exact leafChecked_sound ok withinL withinH valid ordered
        · contradiction

private def unpackTags (word : Nat) : List Nat :=
  (List.range 16).map (fun i => (word >>> (9*i))%512)

def boxChecked (short : Bool) (lo hi : Nat) (certificate : List Nat) : Bool :=
  (checkTree short 25 lo hi (certificate.flatMap unpackTags)).isSome

theorem boxChecked_sound {short : Bool} {lo hi x : Nat} {certificate : List Nat}
    (ok : boxChecked short lo hi certificate=true)
    (lower : lo &&& x=lo) (upper : x &&& hi=x)
    (valid : admissible short (packedCore x)=true)
    (sorted : (((packedCore x).rows.map (low short))).Pairwise (· ≤ ·)) :
    ∃ i, assigned short (packedCore x) i=true := by
  unfold boxChecked at ok
  cases eq : checkTree short 25 lo hi (certificate.flatMap unpackTags) with
  | none => simp [eq] at ok
  | some tail => exact checkTree_sound eq lower upper valid sorted

theorem exists_packed_core {K : Core} (len : K.rows.length=6)
    (bounded : ∀ x∈K.rows, x<16) :
    ∃ low : Nat, low<2^24 ∧ packedCore (2^24*K.inner+low) = K := by
  obtain ⟨a,b,c,d,e,f,eq⟩ : ∃ a b c d e f, K.rows=[a,b,c,d,e,f] := by
    match shape : K.rows with
    | [] => simp [shape] at len
    | [a] => simp [shape] at len
    | [a,b] => simp [shape] at len
    | [a,b,c] => simp [shape] at len
    | [a,b,c,d] => simp [shape] at len
    | [a,b,c,d,e] => simp [shape] at len
    | [a,b,c,d,e,f] => exact ⟨a,b,c,d,e,f,rfl⟩
    | a::b::c::d::e::f::g::tail =>
      simp only [shape,List.length_cons] at len
      omega
  have ha := bounded a (by simp [eq])
  have hb := bounded b (by simp [eq])
  have hc := bounded c (by simp [eq])
  have hd := bounded d (by simp [eq])
  have he := bounded e (by simp [eq])
  have hf := bounded f (by simp [eq])
  let low := a+16*b+256*c+4096*d+65536*e+1048576*f
  have fine : low<2^24 := by dsimp [low]; omega
  refine ⟨low,fine,?_⟩
  cases K with
  | mk rows inner =>
    simp only at eq
    subst rows
    unfold packedCore
    congr 1
    · change [sliceRow _ 0,sliceRow _ 1,sliceRow _ 2,sliceRow _ 3,sliceRow _ 4,sliceRow _ 5] =
        [a,b,c,d,e,f]
      simp only [sliceRow,Nat.shiftRight_eq_div_pow,List.cons.injEq,and_true]
      change ((2^24*inner+low)/1)%16=a ∧ ((2^24*inner+low)/16)%16=b ∧
        ((2^24*inner+low)/256)%16=c ∧ ((2^24*inner+low)/4096)%16=d ∧
        ((2^24*inner+low)/65536)%16=e ∧ ((2^24*inner+low)/1048576)%16=f
      simp only [Nat.div_one,low]
      exact ⟨by omega,by omega,by omega,by omega,by omega,by omega⟩
    · simp only [Nat.shiftRight_eq_div_pow]
      change (2^24*inner+low)/2^24=inner
      omega

theorem packed_interval (inner low : Nat) (valid : low<2^24) :
    let a := 2^24*inner
    let x := a+low
    let b := a+(2^24-1)
    a &&& x = a ∧ x &&& b = x := by
  have max : 2^24-1<2^24 := by decide
  have left (j : Nat) :
      (2^24*inner).testBit j = if j<24 then false else inner.testBit (j-24) := by
    simpa only [Nat.add_zero,Nat.zero_testBit] using
      Nat.testBit_two_pow_mul_add (i:=24) inner (b:=0) (by decide) j
  dsimp
  constructor
  · apply subset_bits.mpr
    intro j yes
    rw [left] at yes
    rw [Nat.testBit_two_pow_mul_add _ valid]
    by_cases hi : j<24
    · simp [hi] at yes
    · simpa only [hi,ite_false] using yes
  · apply subset_bits.mpr
    intro j yes
    rw [Nat.testBit_two_pow_mul_add _ valid] at yes
    rw [Nat.testBit_two_pow_mul_add _ max, Nat.testBit_two_pow_sub_one]
    by_cases hi : j<24
    · simp [hi]
    · simpa only [hi,ite_false] using yes

end RamseyC11.K6EarCores
end

section
namespace RamseyC11.K6EarCores
open RamseyC9

/-
The tree partitions the attachment rows by individual bits.
Leaves cover whole intervals by a path witness or a monotone rejection.
Each packed numeral stores sixteen nine-bit instructions.
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

private def tree25 : List Nat := [
  349216444164933950259609728887600576736790, 1527448302566659912113457664105808114486279, 1527784921431563595772107228732828182911502, 654706104418797946258013855785628806159395,
  1440166539721232742256119794826097013561870, 1527448302552689710394218380170700765285921, 1440676785760600364454631953565741246323727, 131009543983616698385483814131595770348065,
  1701922769295884821953690854348838186274342, 438881014327254376264771347990739842515489, 787079107594487134013689907305417617982503, 438881014327254376264780571431699641802769,
  436502868049426051894575826128907549819943, 1484228279029724195236318612511454115939367, 308212085993683206477353062982004569281034, 654706104418778139217385289665705276083239,
  1701502398994473935420833081388063641311758, 611067887151138377057500681193593412011042, 1440165543146937102369013325766058645919757, 1701922757916822930092857228265446670091303,
  1440166539721276149932404053987573474017825, 1484228288115608631915092245003677192438823, 523781964310010075854060802390396329792523, 1483806922854915015392078002306514268984331,
  1701502398995783671137230519451273744881191, 438459491673792070144414800377679023705095, 1701502398994473935420833081388063641322535, 261933693842568941246202285399503352892423,
  1484228286507627318353419590705793817905157, 392861654491781087372362419490039736583715, 1527363065804956875697106874072708273423399, 567426673593528019118322526832756110936099,
  438881014327254327907747715564780977395212, 523781970812422589390253319335671193420839, 438459491658551722602323042975964320240651, 567423344357681138850456752161918759473161,
  525571777590312024882924612715343410632204, 523781970812422589390244617499592175129611, 438459491658551722602323042975964320240651, 351768395438187947169435739583521203425289,
  264655776564369160284087515637261221250087, 523781964309987751759058695022401368375847, 1484232107712962832975296194901358525289483, 1527448136397954765758154818258843878573090,
  1701922757916822930092857228263588420394531, 261933684092407102825440209151803722580513, 1701922757916822930239472365268512619104261, 612769298660590683148739145177401728453635,
  1484228112551098388279800661535563342157837, 654709100708108770893960169460038442947618, 1440166539721232742256119794826097013561870, 174650924019880148760511989799332572843553,
  1655395136798726320396704793319052639226883, 349216444164959995470739612906347680776743, 131009543983655132663958345851733823196167, 1701922757916822930093134344531774746152486,
  351768395452793175837460486853628775910403, 1484228112565682501721983846986946607334439, 1440671480533228727201347458937349598615074, 308212085993683206477344361955503383790626,
  611067887150498412954782376054787229355047, 1440165543146937102369013325766058645919757, 218292304056143599239220091340945202103335, 133992496784196664755559818717214056908292,
  1440671480533228727201347458937352825884198, 1440166539721232742256119794826097013572642, 351772390603881255975342283101863717654049, 1440166539721232824614154922050780728134663,
  264655776564369160284087515637261221250087, 1440676785760600364454631953565744204628519, 264149683068173857420208425175542465839649, 1655389321772946044970176231359733274001959,
  1701922769295884821953690854138140646720039, 392861652565620590111071947126600808007172, 351261968979021568480824651948259890957832, 177543157660086039930405831083653594876935,
  90430538788140249047560221588549804512807, 438459491658551722498236840096538246791205, 1440671480533228727201347044605843646189577, 218296634105299927122664999719148433458210,
  1440671480533228727201347043831787458675239, 1440671480533190353482924978754655467867656, 218296634105299866648288851064963951496199, 1440671480533190353482712841232583487129639,
  218296634105299866648288851064963951496199, 174650932479583553209627815870786787084327, 438459326817737848667891705642364671100455, 1440671303670609616306461003754689766625289,
  218292304071383929851618783053965839043617, 131014040185046871158204283591672005920807, 1396944531767354931297577508414831088370727, 1396944531767311605819026205345765513758212,
  1875642554817058641397899548489979606074371, 1484228288115608631914907434689794472166433, 1527363065805554861319099456218626668643875, 482015634624431901559612662188234717808163,
  1483806756684309623960087583385435709903370, 1484227946072446536206775706264680854472227, 392861652883800895604079845698064870032418, 1483721686091904774886935345481184498683400,
  1484228112565682501721983846985569667925538, 1440671480533228727201347458937349598615074, 308212085993683206477344361955503383790626, 567426673592888055015604582651662956235815,
  436502866442045083537431618735337978205708, 264655776549121520496683360400864928600073, 436499211065049307966460774903293589340711, 1483806756684309623813925347008955847282697,
  1440671303687096436316812559556197056778762, 1527363063873691174296821741296353193758753, 1484227946072446536206775706264680854461987, 392861652883800895604079845698064870032418,
  1483721686091904774886935345481184498683400, 264655776564369160284087515637261215209506, 1440671470165114463240598760751316123271719, 1440671148224921338938779180460454308481542,
  1440671470165114463240598760751313036264481, 1440671148224921338938779180460454308481542, 90430550128502914251484608112885946125857, 261933684092435573047584566702791818493989,
  174650932473245302470519148205899018420775, 1440671148224921275928492699794830194902567, 1396944531767311671247127827893754321439777, 90430538788140249047560221588549797691937,
  1396944520103065452742275556595094182969381, 612769132188268486158628912614685238381058, 264655776549121520496692583841209338566669, 261937847662949836132591092202474738041383,
  1440671470149231702184611538578417242358311, 133986848215554064534077555841710568507910, 264655776549121464782212729754404089234471, 1440671470149261468379485958214476673860135,
  1440671470149231702184611538578417116776966, 133986848215554064534077555841710568507910, 264149683046668280699708304326145009255463, 1440165376321627374552648245870559714084869,
  307705826013141445157512701315323202913314, 1440165376321627374717672242033542257445382, 90430550128502914251392374392517398367752, 133986848215521878064971526373180613607461,
  131009544000139539827834370529987757605927, 1396944520085312239089231803389091389899815, 264149683047261258823692495710134254717442, 1396944531767354931297577508414831223113733,
  1611752759841466099185899584461793717142049, 131014040185046871158204283589881942524448, 87372826627436513053752905624523426235431, 307705823761789024964686804856186297925669,
  176952979147733831788991851450702872185350, 1396944520085278739901265011235416442143747, 89840693197551872113595055368526981253634, 567423344346251202133736383397093769494565,
  698347489982016770842722859708605015016999, 1484228288115608631915092245038861827447823, 1527784754952910503336302656239269187438115, 567423350523533658383964256073450949985827,
  1527363065805554861319099456994469025158668, 392857831353946846387914682753571783711779, 1527448134789939967406836630527438035108903, 1527448136397954765758154817553848345315364,
  1527448300944073272938290179004125783792675, 392857831353946846387914682753571783711759, 1527448134789939967406836630527438035108903, 1483806922839039616703804797696071571610126,
  305575064143275764943282715283197832467467, 1527363063873691176559094134530922560359463, 1527448302552689710299595481445529965053987, 480140584273747865846580421047528937495054,
  612769298660590683148739234227535791002663, 1484228112551098388279800661535563342157837, 654709100708108770893960169460038442947618, 1484228112565682501722187229405652821481998,
  612769298660590680867605117129364855330850, 1484228112551098388279800661535563342157837, 392857824214532534367459981607523489944610, 305579061220560194218153005152938277736487,
  567423344346251243312901223179333117152295, 1484228279029724195236318630525852767229452, 1484228279029724195141871300903303858885130, 308212085993683206477353062982004569281034,
  1484228112551071102706233055315929551604775, 264655786608561562530713854274682942133282, 1440671470165114463240598760751316123271719, 436499204237460851094419954367271016335878,
  349216451642837015334040549592073440347175, 1484227955807339554360659966043989359726119, 1440671480533190411648054783000242764911650, 349216451642837015334040152534719927174178,
  1483806756684309623960087583383855160640551, 1440671303687096436316812559556197056778762, 305579061220560194218153005151354775684129, 261937847662949836132591093011715163163687,
  2181125734107058532812885013890390036070951, 480140584273724301384085858777645269402657, 392861654491781034056881650168306958341159, 392861654491781034056881289880336901620775,
  264655786608561562639328372571075571631143, 438459491658551722498236840096607098126887, 1440671480533228727201347044605843646189577, 218296634105299927122664999719148433458210,
  1484228279029724195141696056834603616584231, 308212085993683206477353062982004569281034, 438459491657953792614095507191450878872615, 1483806756684309623813925347008955847282697,
  1484227946072446536206775706264680854472227, 392861652883800895604079845698064870032418, 1483721686091904774886935345481184498683400, 264655776564369160284087515637261215209506,
  1440671470165114463240598760751316123271719, 1440671148224921338938779180460454308481542, 438459491658551722498236839392919790568481, 1440671480533228727201347044605843646189577,
  218296634105299927122664999719148433458210, 1440671480533228727201347043831787458675239, 1440671480533190353482924978754655467867656, 218296634105299866648288851064963951496199,
  1440671480533190353482712841232583487129639, 218296634105299866648288851064963951496199, 174650932479583553209627815870786787084327, 438459326817737848667891705642364671100455,
  1440671303670609616306461003754689766625289, 218292304071383929851618783053965839043617, 131014040185046871158204283591672005920807, 1396944531767354931297577508414831088370727,
  1396944531767311605819026205345765513758212, 1875642554817058641397899548489979606074371, 392861652884434725598253410225205772305441, 264655776549121464886104792377945111662088,
  349216451642829645859136962145279973016103, 264149683047261258941973540106113117850631, 392857824214532534339365554178544300197893, 351261968979021568480824651948259890957832,
  349216451642829645859128332260967402179591, 264149683047261258941973540106113117850631, 177543157660055091401347715964508760180741, 90430538788140249047560221588549804507687,
  218296634105299866534739414538357475393573, 90430550128502914251392374425434303250983, 174650932473245300208486668861585282580517, 261937845732315484161998860205574705645095,
  1441016082238929720711306682389139134613509, 176952979147733831788991851450702872185350, 218292304056143654845168312363172114990083, 133986848215521878064980785842047179571751,
  87372826627436513053752905624523426235431, 90430550128502914128380154470464244695077, 90430538770988664728595336781852476194853, 1611752759841466031462764006139370903715877,
  1396944520103065452742275556595090690687520, 174650932479574967243978942221572684925442, 131014040185038287610148723963662716634115, 611064724382535733818496432993142459877890,
  567426673593521882733597485232328702433293, 1527448134790573797401010610161586864133644, 1484227946072446536206775706264680854461987, 392861652883800895604079845698064870032418,
  1483721686091904774886935345481184498683400, 392861652884434725598253410225205772305954, 264655776549121464886104792377945111662088, 349216451642829645859136962145279973016103,
  264149683047261258941973540106113117850631, 567423344357681138850456645553270793439237, 436502866442045083537431618735337978205708, 264655776549121520496683360400864928600073,
  436499211065049307966460774903293589340711, 1483806756684309623813925347008955847282697, 1440671303687096436316812559556197056778762, 1527363063873691174296821741296353193758753,
  305575064143275767361152260928204115811363, 1440671480533190353482712841232652206607399, 261933684092435575418221800607476998736903, 174650932473245302470519148205899018420775,
  264655776549121464782212729754406237242919, 1440671470149261468379485958214476673860135, 1440671470149231702184611538578417116776966, 133986848215554064534077555841710568507910,
  174650932473245300208486668861585282588711, 436499204237460897033591876317128672675367, 1483806756684309623813703464647337002668041, 218296634105299927122664999719148433446434,
  1440671303687096436316581434963717924340263, 1396944531767354931297577976789601019760161, 261937847662949836132591092200962909553185, 177543157676572859940535325332138807018023,
  1440671303687096436316581434963717924340263, 1396944531767354931297577976789601019760161, 133986848215554064534068926872596858815009, 436502866441403888757673696778070770582567,
  1440671303670609616306461003754689766625289, 218292304071383929851618783053965839043617, 131014040185046871158204283591672005920807, 1396944531767354931297577508414831088370727,
  1396944531767311605819026205345765513758212, 1875642554817058641397899548489979606074371, 1440671137191957764233436048377979284767777, 218296632174705126222821696319037351150113,
  351261966727669148287998755592953956926980, 1396944531767311671247127827893754321439751, 1611752759841466099185899584461793717142049, 131009543983647705019036493833847312222240,
  1396944520085312239089231803389091389899815, 133396836181853708465421070961982851533314, 1441016082238921137328274614347433416608258, 1483806756684309623813703463836581791024674,
  1483806920907811053235782184779652865987618, 218292312184355133524420969392078441419787, 1483806754753675271843111861357783336370727, 1440165543125389523013391144080018958717450,
  131009544000127160427441516729640181566471, 349216444164959995442627459414990124769319, 264149683047261258941973540106113117850631, 177543157660055091401347715964508760180741,
  90430538788140249047560221588549804507687, 264149683047261258823692495710201632276517, 1396944531767354931297577508414831223113733, 351261971916840135527946084243439099593249,
  1396944531767311671247127827893754321439751, 1483724513639214384880286698366366803051041, 1440671137191957764233436048377979284756002, 218296632174705126222821696319037351150113,
  351261966727669148287998755592953956926980, 1396944531767311671247127827893754321439751, 1611752759841466099185899584461793717142049, 131009543983647705019036493833847312222240,
  1396944520085312239089231803389091389899815, 133396836181853708465421070961982851533314, 1441016082238921137328274614347433416608258, 131009544000127162854755723282516839502882,
  87372826627436513053752904709729885118503, 134757146221132630672197261492357329076261, 1396944531767311605818785767203775124097538, 1440081125158257408164780050977316295410691,
  1441614233236578246492304342350296838835233, 89840693197586546358947205263792335490055, 131009544000139539827834245625325502349349, 785377695759247417184559783018434637351426,
  261933850571061382308256911886698803105804, 613106259580743873803496929690120741193221, 1440676785761235430122100208720392544339495, 567426674878262247622059767908607277420065,
  1655389477197692020448167498581037539935783, 1527785087922286593994920069374887116161575, 131094781054635091104464912854514013051406, 656325443235722357943054084338993244425766,
  872915168496166694679503509835934653487630, 830550015099242851254960422736225923505683, 612769300269842186262672545845815522630671, 567426674878262208846902267843536786036237,
  1484228288115609872372152937070477898958375, 1484228288115609872372152937070477894764067, 436499370728814011510501387466105482397219, 611065223818475143629065174553109692171303,
  1527788417160656495313028516156722425107467, 131094781054635091109196575330236563725863, 1527785087922286593994956872791384779935270, 261933850571062622685046796474220547937806,
  611067888435897374010002532847465449129477, 305660301200323965600476521835394196063783, 438881014990266586262589463351638002240006, 1484228279031019128893102875755757613892647,
  611067888435902267670755384226067636818442, 480314388946501962271104713425181182805543, 436499543696574179883559221360741433742375, 480314388946501962200278350326605472613415,
  436499543696574179883559221360741433742375, 1484228288115611112654485908622693265589287, 436499537206830800343363196866302235647011, 438459491658551722507884847500214527345703,
  611065223818475133957649394228854672592393, 656665725615984571364748061709295295403019, 1440676785761235430126831852689209603922983, 438881014990266537815794929521413587488289,
  1440676785761235430126831852689207589618727, 438881014990266537815794929521413587488289, 1440166539721233982618760810254072537695271, 438881014977585128523494489751467302077479,
  1527362899650189747146691253236812605047847, 438881014990266537815794929521685240227861, 656325277080352299301563920003781737858087, 264655777214040102440299871764524151084558,
  1484228288115611161105771989249839772221991, 305749368560020792350037630366416805305891, 612769134114472175978067143263987485641767, 436499537206830797925484408986522414224395,
  264655777199431232591773824119031611278375, 220763845489017711475601485644787482116647, 1484232109663198638232705314609989835303447, 131180018774693071870415299551258631489063,
  480314388946502000975435868546469177085478, 1701922758567132649469892311246798466061351, 438881014990266537815794929521413587488289, 1484232109663198638232705314609989839242279,
  1484228288115611112730034638204138620995111, 872915168171014306049519164607612893010979, 1484228288115611161105771989814092578430483, 480311064591144480168952815747423755052579,
  1440671480533192889946021382321059290420263, 656325277080352299301563920003781733926434, 264655777214040102440299871764524151084558, 436499543696574179883559221359642055033383,
  1484228279030994372486769112347812460774439, 1440671480533192834217605517277237400571402, 916635637273018392465655858756885667386402, 1701588466508510744449464292866984547994132,
  874105991909752915918123668760115541711907, 1527788418779453751363671101241327416518181, 612769134114472175978067431459519775643150, 830717658152846168485268930250457220912139,
  438881014977585128523494489751467302067215, 1527362899650189747146691253236812605047847, 1484228279031019128893102875755757609699860, 305749368560020792255599434818308101901834,
  438459325503186664063679922419536332852263, 436755747832354037770828093564767040179207, 1527362899670427588490892472089214119839238, 1701922758569039135253444849645485891787796,
  10456793231545898192182828200138106422969377, 915276328994224461926968592264384352484081, 654961815630555048572803172593451050739751, 611067888435897364362207718271134563310094,
  1483717689000690935373503710580120395204135, 612769300269842186262672545845815521594914, 392857824526351027223477486447802317542925, 1527784921431587160253140319316165400216609,
  436499370716117700866774061560006278650915, 1527448136397954765762886786416393820062217, 1484228279030359309251347302262433736039439, 567426674878262208846773140669864813531658,
  1484228288115609872372152937070477898958375, 1484228288115609872372152937070477894764067, 436499370728814011510501387466105482397219, 1527784921431567316926050973298868343030823,
  438881014652407993163351474855259617369123, 1527363063858443539368539095554946455323687, 436499370728814011510501387466105482389027, 1484228279030359260894323651821323399218215,
  438459489711440400552408447554877454029322, 392857824851508360364638398418637529039369, 438881014990266537815794929521413587485729, 480314388959202022861052985127423934481447,
  436499543696574179883559221360741433742375, 1438120018313207171935760852269330776736807, 438881014977585128523494489751467302077474, 654964312158779624977961973267422969087015,
  1484228279031019128893102786494310482712078, 1483717689015301094026807268587472643428874, 917662133267581112327334420098004840629794, 480311064591144480168952815747423755052564,
  1527363063858443539368539095591573803242535, 392861654491781038996661529868949467438611, 1527363063858443539368539095590199546627105, 654961820180807377882661815657005622760974,
  1483717689015301094026807628840598838711822, 480314387336607958605384956003067929314850, 436499537196690833458186156689975987671562, 438459489711440400557324486800866087027751,
  1438120025789832670776603220135337546760713, 1527363063858443539345139364562886776865826, 1527785094415186824484614808265410280173065, 436499537196690833453252193116024085421071,
  438881014977585128495160290854249430795297, 611065223827362363410059299827252600783905, 480311064591137052528717103465777049375755, 654964312158117387611627839468159172351015,
  1438209083725792676805587855113673587037710, 1438205256045326426607223862336026771736098, 438881014990266537815647013541542164173858, 1483717855480637721169573614947392090293281,
  436499543696566752243323509077992660288010, 1527362890256891379073368061130128222602273, 438881014977565287614274761334656642586126, 436499537206830797788793927419562730210337,
  830549846996755334117679717972073654010913, 438459316095286853782278820804946865953807, 436499543696566752219914518649777431528481, 7974091928169697188004013011199625064367137,
  305831276204636561972503753502660671311380, 1527785095701224519087963210954730762775079, 1484228280111673056662201392703607202916864, 9250011615006040078762283095724331673437219,
  829271624884559121502323956141437452927495, 1527359568472935987150199268642526787279887, 1482017116061785251610228130374084438793251, 654961820181441154849585580500881373939235,
  1527448127962978019415820974240889022454286, 1527359568485612490635469468111458470992398, 654961815638182692341619057472381073759779, 1527448127962978019415820974240889022454286,
  1527359568485612490635469468111458470992398, 611065223827363603781932893354644418862627, 612769298647249417970538821858042871301133, 1527448127963002778211690642599226779649037,
  829271624882025846596571476950222063803407, 654964312146105655320763381394282679639055, 654961820180782624035675099831594977608718, 611065228694482089134415662497014343287822,
  654961815638181406148623138564823873766946, 611065228694482089134415662497014343287822, 611065223827362317588936974447087218869794, 1482102347614718103322946947133869737395746,
  654962309535138950868361589552967699668003, 882953333449697289489585838154887159893003, 842226160301854696874199048867563905484811, 1484228280017890024484409442990543548454415,
  613107090339330537325162134950400309332003, 882951171987496578877370226866783827019298, 175927816266469281691543547834035337698443, 7405338188954049681969156548862797930893863,
  7536175140011003109739686040621420002414114, 5923998324311346546524323931640072496026645, 7535724995390695227475707041973022377971211, 1438146599402278560679293847269996869278213,
  1438226186907609867824323018203250619329066, 5967214349766360136480166479730733157466633, 1483744272038149585233710660915244250186250, 567426674878268403467693528612978472797713,
  1527448136397922586679506108934745622332967, 1527785095701202270168322853255348089526792, 4531557567130918737298244649219153840577556, 5847006317512059604824529931969816794241550,
  4575203264893611172727301934155741001426455, 5234994831340402389071848817850608678130196, 4312840241403959295482120683210025704677990, 5619595652198047365196474125928913591649800,
  611422613569460123737081137557420143346185, 4399272292360865429792460147835810140931618, 4399272292360865429792460147800625768876544, 872402082575887887050488814367830129035776,
  5271501407521845327748446631577038127634952, 4268677637514036232542870380120315671359011, 53850028251977772587112056492446521017345, 90095583069359489915059696615465647603833,
  1438205761320079353945656484018039474094695, 4965576266046016401611302622614313822602786, 1438205761320079353945610349418762188416001, 611065394848005022569101920323595935696418,
  612769132167329915297276396504770780086794, 5662405256841883606248748606263155623477770, 1527362890244217407083458829934584004936704, 1438205756118911475207381766062500498381843,
  1438205761320079353945647513581644521424418, 4486299839685903700676785941723044838655522, 436755586239254821545504164690790135375885, 4181745959510809669757848797041211338408993,
  1438205761320079353945647119690343723093506, 5270313403846145349987829838700703648597538, 4181916764604743029569282816127311498716685, 4181831030429590016389377671914597991060001,
  656325269025023449814659583205551099920388, 611405672712190389710732029392063789580806, 1482103012553234549439310125961293386499618, 220519755921098378179467581820035198884899,
  1527359740522235233447984874341855633132034, 5314295067532213135702807707611388225003011, 4399612576026494410607605406877909547021316, 4399612576026494410607605406842725175183876,
  873946141541083745220120346535808219007492, 4181903640441254192759100215964342402990086, 612613271168015510958595023961395487358981, 4181831030378921343215422681434481271784994,
  655134453329563856561401723482188389072900, 1482103012593123656324730966399062145024518, 220519755921098378179467581820035198884899, 1527359740522235233447984874341855633132034,
  611418625870260903758284043584598519062036, 4399341255799962371877902183297525528151586, 5314020424250255774390134706774690104396289, 87628535896533675697037509140443882910721,
  46539267439952852943795128204553830024206, 612933614719500128151124202388730087473411, 1701502398649675452888731357219530239913485, 261933850571063865460937005724859268613154,
  218292304381297225832864635206299856158725, 482437823543066379713918275271502063747616, 392861654491781087372362419490248720127015, 1484228288115642061146032623008348757312551,
  1484228288115612396627923173978101134927396, 1484228288115612355501054835522886430364683, 392861654491781041409790802578164028281867, 1440671480533191593954152788178635623777319,
  1440165365939529361560053198412962983068706, 218292304706454561292790986369969925407783, 1440165365939529361560053595434313140421152, 1484228288115642061146014176019357491807271,
  1440671480533192889946021383025018388878863, 830634919535603027328551861750647011158562, 436502868049426051908937066574602970078737, 1484228288115612355501045612047285692679207,
  1484228279031651713835289172217815482766347, 438459325503186664063680282637477751819786, 654791508293579708287477838001000461110279, 742076765855860869421879331581373768799243,
  261934017051646957258846276255636376786447, 438881023090526687063455522487137484948000, 264655777214040102440484410418430482334759, 1484228288115642061146032623008348757312032,
  1484228288115612396627923173978101134927396, 438881015303370092391165062317339341231115, 436499709524912598787783973396795167097895, 1440075986391081192000973457648776062190631,
  915276328993937976922498822766524792312866, 1440676785761874231488613510434397458273297, 1002558659203836735877108287967817029391394, 1701673539043543229627975275862235392779797,
  1701502398649675452898203832429482602144292, 305835269933853652501212636177122195162663, 1440671480533228734596601131474829885573638, 1440671480533228734596600698988937803996689,
  261937847662949836146980074821943077639693, 569550109476094293791376674721598080041511, 308212594191616193031092182555884549850663, 264655777537924821259367696092560365456423,
  1527784921757370883762882929740082893832743, 264655786610468002393799197347983973422605, 1440075809544984794005751653993191463207463, 1440075809544984794005751653993191463197217,
  1440075809528497973962343532811596655760929, 261934183854156254590747937250606006406177, 305830942144263537592077423303850557456928, 1702012822200691933514422464028757618606086,
  1440075986391117092285540225911824150171147, 1440075986391117092285539793425932209626641, 261937845391319960537992861239061367232013, 1527784929544528721210989974346796451250720,
  264655786610500183904688456109587129706020, 1440075986391082483124055168197974755131936, 308212585768107611769414586103470808370183, 305834270724121022456791190976115005983783,
  264655777525240950325393897217797209984039, 1394312491912433328022269507694595619439136, 567679550117965096135873213649285314776609, 569212825012795110008090208827515159971334,
  280854312393597487741884152996713352136198, 1527363896244729432613694219292325881593861, 394904179131846226292706603697438371095076, 305831275753401298875112788859176716356611,
  218548515690142411909537507051701359878677, 218552010107833320483087480298269398813699, 567459299826483801838416041023377130671107, 654794338754581822148132194893828459342359,
  1483806746951253672325665243582916388984359, 1484228286507619832575890498125515376563751, 1484228288115612355501054727436495373472779, 392861654491781041409790694491772971389963,
  829358859051597581058588709469460994999329, 1484228288115612355510499568525799870701073, 438881015303351530553833578667739814040587, 1484228279031651716224833761200377432917031,
  1483806746951282190961215113506751301030410, 1483717689000716980556271400727197818560017, 1438120025789832670776603238818170265670690, 916637132329995002404710019746616841094178,
  438881023090526691899426189434790652682771, 1483717864565260699465336258032401126540321, 743352316871049159253937756427635227366927, 436499709524885431778459082682860062905871,
  654791508300586390886115719233861925225505, 436502866102314729958219855351857266038311, 436502866102314729958219549177523147916321, 1438205262534400141140831630738166324413473,
  1438205262534400141140831630736998233543714, 1483717855493311693268271978321840737358882, 319893057431763608923215023651952192406026, 133477257168285824704080126857424035390101,
  1450284494069513023065210023127393373005335, 395325212432940363818040744597390919216643, 1482017115487503967908424109910143127350823, 490366532955719647110296624781037674432007,
  749472612159631909186417809774309215314538, 654962308237676522911505658255719000233474, 404765924131058872903786571980346345709095, 5967384325769246682102179562686251680415750,
  346599779135963043831784019280823128577, 4890138416384366994653269436573124635923495, 4704506739867849608602345494062288956361335, 1483717856248197625624603156282275845953540,
  1483734136636018623585236451389523259823239, 264656285064026527312542092256296955547147, 1527784927593606074439444847550601319160359, 662025184240435088573516993542167158668813,
  610904380774813576916529904471907132544515, 1483717857430919407560743439094905215658519, 1483717857430900838460154464528010412835338, 437013289652690001122342414816631765606948,
  755942764225285024974165334438801859691553, 572610177275827399763255272539390779065870, 1483717862956576151251733769761157607598615, 394903173144008172705221090280461740549653,
  8762470528511168335420079423352977852449, 830632757932059245771817543780734728673895, 306174934080887136274838523826429393125898, 1008256677850878658942176185859315400742915,
  917662126778508647860590549581320628479509, 138926102710502475478592682712153606069267, 1527359754739664391990221588304358715725322, 3223592229744964264794323329237821827847266,
  87457909874802316416721556402818150339588, 95364829425179823068027449250766631469644, 131265257813763790029233266399937340899938, 224076959879245233294827039232214003361303,
  436770694897688847375225311848454444025930, 4791279074442247459164345204849147969815626, 1483717856129671298268117356000798759979040, 131269749466793089811596962522067827764227,
  569124617600761158085169725555408817099881, 618378828680741408111813831671368613905954, 262022936751674364147999151712343383611938, 1402388903604064953312670801359934578494048,
  305831280952401154497661502168346620331012, 392691513308355239358353844689998411738627, 1571341737126946936637290161531156531251239, 917577064283233134792732268563131447124499,
  392724973277438878507969976914927177961491, 438882020015323312583350594293855000730643, 827605775093680762723535054035106334524455, 4149092216902344445437580577828193754160167,
  573716099187077740610960396603525349508695, 1483717855807058988668381971248459128516110, 1438205428687899614255315761797785729909258, 1483717855817830246926698705140318568977442,
  524125908230516021524444434005377199653386, 1483717862956576134246363406113410476687882, 525571602041648542641943595651536626390028, 8538823077309589980560711625533348085514762,
  438459316095920679082392935505695217818643, 399408118592507771435544111953888565543969, 569124591003453568702449481129548683415639, 569124596203977817487842400096239744468514,
  611408169179590420499609790869019540342306, 830632791675680233042780393271034177395234, 225353022977200621357771792555128923898894, 1482020604946793248604287789403476324517977,
  262195217816120255467957533737495973861923, 1444754552204963383819867529079486849237591, 7571477700914309678462151650607972484102, 1482017949825335216226577603888378804453465,
  1832424079551954013209117009558446935644707, 131265764524089048146047681451941043914773, 1531953238286040063316828834220439309655130, 916637814446512799941207791702967448243214,
  438459316095924395320362430875778264605203, 1483717855817830246926698705140316556510241, 438459316095945432934148205921140495368714, 436585113073313959837659428047830063006753,
  525571602041648542641943325542761227633697, 436587936694038828042967043597920218137098, 1438205423923448842282901669281289290138657, 930165682223732039737355755811565910365218,
  443047670289437370641024547349726336668708, 399491527323557247317712597598460005341217, 530247187141074071892423428769735347282465, 399408093624326679694998630721877754529369,
  1488396596857667248004977833875507211145303, 569127769977681726420193487589468773815308, 1444754859528404930283497427428380512095242, 1527362915225872088800491736353522346363913,
  567426674878264687149398100646381755305483, 523781970812428728197580397687136803624999, 1440671480533862554924257029504826013914151, 1484228288116243697672267051771226515064354,
  611238028008812627646193836400577829671948, 392861654491782274419688632038571086977037, 264655943027803083154032412204237192709159, 525656846256516825477653887676569037586983,
  1571341731282641967922058989093603669190669, 612852038544184947865749710702419434542097, 613107079295141319925699883135522095852071, 2006901339091566876447016079169336788477991,
  611493241394553452848815129056266968719588, 1527784921444268567151044533142218352379431, 1002903032659965187599759148492280840071203, 917662134875602148886757955232623543199765,
  612769134114441249337095061436389708798996, 1527785095701224519163502502385650723721738, 177207704455640052390454809461095915071509, 874444114289372211279549748934003046231557,
  610895300478235552782250362621382773972007, 174908969832116547681212383981391607507479, 611744123224527806097109072068212982289447, 189628343159690031969687237794432129176615,
  7886981967746800693420556927472286903840261, 392861654491788519848365649997571988999385, 438459491658551737118877611352917369439271, 1484228288119445027481911756593424825585673,
  1002217316842487255479894937792725108138517, 438882020015353685451590203452910439508519, 928804553095784771164658957922936089756711, 5750876684558237661880451303028360266916518,
  7840873089140791299198397594563779265040906, 43727007179854777615835234749600039701512, 189538111094864865196863625814508507780135, 3486453725141135637501948803005698138702338,
  10192904826822114546253842165831447809662997, 43727024703856675170878481040032398576648, 189538111094864865089613728217690600920103, 1397399447716530552075263088334676799783426,
  43731614805192782689290750331056225010219, 1875643443329166651636935837991350875215028, 741991695264768089154924334094560878225413, 392691679464357870753538011374346150091303,
  790904640685410276315572154766538431006759, 87497265216445726964130980159800569504342, 43727024703856615673570504518902437134375, 1441016084008522914492432988029853850686503,
  1832675924449739052554404610699199834495522, 1844670877901278829169628922709874739266080, 43731614805192782689290750331056225010208, 87482477554992404586249422384389016278196,
  1875643443329166651636935837523855901550593, 7840191147168588590349840976224679936135713, 221444080929652895233038139064908512509994, 741991695264768089154924334094835211066548,
  392691679464357870753538011374345747438119, 790564357020394087956336464999277846595623, 87496766755947300367123723438824799085139, 43727035088450332894341489031723742412839,
  1441016084008522914492728135935033203512359, 1832675924449845515397784702641112997173794, 1844670877901278829169628925735730738905632, 43731614805192782690083960326237278454304,
  87496766755947300367124112032414954443956, 1875643443329166652043059355050645389928449, 7840191147168588590349842525462951774130721, 221444080929652895233831349060089565954090,
  6210343041011655990560845703147561966858, 264149506186554712087469703350801669039177, 2007331001353638399415749517538161135206944, 7316264952245905960132189755937502534675,
  262022915983042827936071142434757287879766, 572187132970650787310374138747186079089184, 611493406251875230879426186786889667188806, 1571001453461382297555365265982410555136582,
  1531528050823609020213148878329014821592082, 1832675924449845515397784702641112997173774, 10192222858381355987211430502517086554964512, 1483723345379003339309974901183553367982122,
  1440955590683895780326424089793194433190402, 262047333100663424003603147528098939145249, 7840873041781998670571871848062659620595717, 7840191527480666617872903170289789371157512,
  1844670890975775939685419065345019627197994, 7840198505927690314917160777902589367379973, 7840876862637914520808219323232198964812288, 11587047648096666632912529671208618174977070,
  392863721998879849598459557529026577044492, 1394308330634503539208755285299632866855944, 569550438852885460484157329657184665996332, 611235204119980967854756443688135248581159,
  3664521792214605332031599765256447508891175, 436626643971642150415536889817431851675228, 392861652883793530827940015125477409822217, 10192563814625665090868285439066966674903307,
  371164490353630888822095628036178610226180, 87482477555022997771950255677928964622854, 7840532086503461215761231305400016549013505, 438461531255153474937269980282083158000644,
  218296632174711746121150131995816325420553, 189538111094972565980382726003702335277236, 7840532098780018499542003429074177344143874, 179669941274771844913229387746735074575364,
  1527784921433489874093531243734494459471424, 452240751645667750111855993505139285034019, 1571004277416692635668425906802713150460449, 1527784921435369023688657345679586211414537,
  394903173145260975254930240637273474604067, 1438205761320079353945665653353619714050081, 611575480281704110028138904375433429534242, 1438209083725793912228615065369614592251917,
  1438205428687899614255315761938107948877346, 436584609734871733819926584720444811908130, 612769132167354717501129192587778853454881, 102600619740252304121638591122586773506069,
  1483717864565862289906106987251282786910798, 567424181291029783461766521147419751106083, 438459316095919390372210471846740870042636, 1483717862956576134336097321703818820076577,
  394903173144008172672164524900374224050196, 1438209083725793914674671469315476322617377, 1438205422189319760686280266410904685921826, 1569813455625060446632910489562866518332450,
  1438210745260788694237834979765304002365460, 94854403927679665706552633546439760548396, 1483717864565862289906106987252244863255132, 567424181291029783461766521147419751106083,
  438459316095919390372210471846740870042636, 1483717862956576134336097321703818820076577, 394903173144008172672164524900374224050196, 569978450924831012227953185425448194026017,
  1438205422198825899721707975311978027559442, 612769132167354717501129192060082131833890, 1438205429328729147590141852166654563456012, 223226236462868116168588761311039782655010,
  436584441311015780724590553570383857977408, 1483717862956576134227427805342605284754465, 8539812857275656692776625636987851452728867, 612769132167354717501129192058911126209034,
  263044310229692959566624773492713491534860, 523781965284252709133817452056397454772800, 1438209083725793912228615065369614590951946, 1438209083725793914665156246698953334329890,
  50702431915896793639416791022737462150690, 569213155694040894818857456373122343108692, 224842576407483877165934809452342061570062, 438459316095919390603284511085170095032403,
  1438210745260788643467884627681796393288737, 43727035088453431366504062405591401252396, 10192222858381355993263133945801323346678823, 545304664047222067215835916204361182887978,
  196854190760707375717402371428760282468874, 196854182796017444815356741035872469647874, 218505479321149745455830013211581885710850, 1397399447716530760010753075408315737442570,
  1844670877901278829169628925735731068408363, 11587042274232276515893396865968952601741856, 439480162885470265841412886360331380855820, 569127745007528665967561009440596737397281,
  609830364860396439495193792187447963556107, 436584441327803475718452060771103620077069, 439310022013221806643825199704082154538017, 49596508057527703172582582658500184791073,
  569212989201480733117361016569036803932231, 1438209083725793912252226879732802608436236, 436584442933629634888454856327157593163298, 830549846996755334117688923329711999304737,
  1438209083725793912327775501264690136750093, 436587936694038828042967079696194098972194, 436587936694038828042967079134207828050977, 1438205428687899614255315761869184857293857,
  1483717855807671735081267386595482188125218, 524208154862454560408446615413346452128266, 1570919033222771502401439649119524144824842, 1483717855807692813968495996615604769924628,
  1438205428687899614255315761832970101998090, 1483717855817830246926698705140387288454178, 267377372514032294650077899704179788104202, 1919279292930464027219217046102148074441280,
  746494465474347788151951803309931913545228, 223991887026012727276942832881617298788899, 2006391412054573811324149250279772636055625, 785715496511281678975779382085299026529299,
  743434903598383771010340824244328799422499, 49766629787633193133316103031025546319395, 1438123839533126887321375601418954900504649, 225097804719220018175352580290938193839662,
  572272203562367349102410495763385719195734, 611493406251875230879463080415775111780423, 1571001453461382307226808716528397579983431, 1531613121417874565700914649203445496552466,
  1832675924449846753337824006035786406042126, 10192222858361073577607788055465176158454304, 1483723345379003339309974324722801064558634, 1397399447716530552075284182349390655003142,
  7840876699839846500004147249893380591716897, 438459160433481400437761883474552861755912, 87482477572135065394188235077421570811913, 1397399447716530552075284182351661045999617,
  7840538241828987926507152982845086910906882, 11630603743358319315443270966725978866326020, 223226236444952676821154362033237586613260, 436584442933608548983667496004805841651776,
  830549846996755334117688923329711999304737, 1438209083725793912327775501264690136750093, 1438205428687899614255315761869320552203810, 438459316095925592090629601799041446056994,
  436585273711266964796417244808392502952993, 395073487929684335500435359576083550192673, 49596508057527703172581665096804716783137, 569212989201474594177817224258062416347207,
  1438209083725793926731002516211134833628172, 436585273696889529175434471814358263928866, 395073487929684335500435359576083550192673, 747600387385598129027991234358087712003105,
  438459316095919441142353650125420318693906, 438459316095925577649814013983111127254049, 224842576732002430819629532893778988254241, 438459316095919397856839428772945143269459,
  224842576412555775417267191867548522791969, 1438209083725793912558858782697146156845139, 371079419761899416133973279937114545854498, 218505479321149750247667682139694672516101,
  1397408420005502308192895176109683481512202, 566405659674376851854248941177538325267499, 523788027612722386883048785669299464837387, 92557489188928957928770034359046689538570,
  179669941274768125563266352419939544728135, 224842577057788637500721241894657460012096, 1919279285465858945516585222884204080793683, 224842576403028615579688203938370623128074,
  1919279295860562904379974345274747790297171, 1919279285624272544299301832240377869243398, 6040201208510329325684389415894664626698, 179669941274768106229974406677062002418247,
  224842577056520984482632149891865552618560, 1526003263618786478040478341184210361649235, 1440082013670365418809939901763085565183505, 371079426920215863746278752167361674089477,
  11586365041513183274281879419256215589491717, 918636612841148095088205456257286087644164, 1525999619594283833125866727577228235508755, 1400006917949098881500252567760556515927076,
  262956533813017606829135450272014981661700, 1571001453461376107831556916594488053074499, 6210343040933697214222872734094091092998, 50872547804660892120119947981590205317193,
  1438209244702849633230229761293472913965142, 189538111852708238813784897696385507803657, 7840532474464166576230684318229481833195521, 220510132109114524383065463618018447720964,
  2006391412054572566125804415680017642935298, 394814289123981363099342033461002595587073, 785122485271969845840401094799420949290017, 610897747252414571617782435954604208310311,
  921403430794845372445319315332515196061223, 262061954594002150801754574633077625858127, 218292543550836254768722828935831632353285, 10192222858361073577723689363937698056243434,
  189538111094864865088068794648314482802730, 1397399447716530552075263088334676799783426, 7840191138169320351941978142498281160180226, 262047333086075215433504240640022159048746,
  43727007179854777615835295055383750600709, 1844670877883702133391488565612754333881524, 11673131719222547830982921668532547013051424, 872572237392363522480071416015961363071018,
  611323265079163794763881499307951589442572, 611320788981137173705001757354699307632162, 1527359574962673232506367215844104366212642, 1527359735927661426929469118439585068106765,
  612769126006555474180433962958544956826660, 786905144879878960990065591111536326744610, 94855068544212869036388958373023725922954, 1482102851592031934779244410133009254318685,
  1527359574962673232506366945664751391743011, 795753682911516916823072153631898697473042, 50277073118424682574596720522214213698574, 1482105675539155785338741196746950723764303,
  92643224721712187468392713576058513540109, 569212982726290574360294344604679766016591, 7231194036016895787695553725123556549666, 94174501214212659312187921792501292737109,
  393070334852170989699997981228761775080021, 11586705324198735222883286369041831041700106, 196854181999328753133355473409888115493896, 11586360381568517946595824078059401233564162,
  1844670877883808596235095045310613547123716, 43727035088450332894341903293090193736736, 1441016083974296348286565942094622216967348, 1844670877883808596234901371843163002639369,
  7840191138223829327932035071014782686725152, 525568286747389574253032020863429923848234, 609830531014186818895026223415031340731426, 1442798254085914376356642569477900139502114,
  179669941274824971555309768957778813519369, 3005629917616746884232136530258336699662912, 786744296956408722916483394091303863355906, 131186213179314158880671121688678738959381,
  94343786007790460298643552065069339903061, 1482105675539176825384416242331005381509717, 98682595158930845922532741832491236144131, 1527359735937820003688533953041096511849097,
  1400517343446683148270374665046304774181924, 1482103179020456544858414371372202093970948, 100213666561262585596289761123464892652579, 611490947039626806302530970644320596809882,
  437178284311595057067520956086623634212386, 611490908432639488735759546664102258545244, 6709438152956341765314506335650744983111202, 612769126006700277383733298688516836111380,
  747175697420881201205887780079358931393570, 1579678819643778376400999250776168456529938, 611320122422555842499835500316738911212564, 355596596079795083269066669247316910163490,
  1527359741115538880320728890416539934919764, 569124612410979803306055306205765563323409, 43727035412968886557490626523059458688546, 10192222858361073577607788056309532234634279,
  569044343095520749520423379946208112164906, 1440165378056994002127114295579186699704587, 394817946875871042498584090071428588636678, 7840532094468138432075293826579493920706827,
  525568286747397535025090268927788272845828, 7840536417472925561540683875285948823505414, 220510010625722032400855069700726558297134, 1852157089956071718443400445487561766886580,
  439480330337682811761241871790828149823008, 1444414579771003345848911919496893164424213, 87496766757533718126144590869351692504081, 1849264689837241265503443948885435059147777,
  11586701744421906903954012803953700801626656, 7840191138223829393145853315534578910759432, 7840191138223829333804289055841212395175978, 263124846339517400017461554229920391249962,
  1444414434694017414760812182670430464641600, 11586403580681754143891938997935593227029522, 179669941274768099113236863594515267850273, 181286288683492600534442436548631368319552,
  525568286747394493716916480092826151174739, 196854190442697477995094501258766209651717, 569124586290940215480781529695446029566466, 87457915391638773590644069425918714862626,
  1527359741453341734723868648478758797574749, 6707819495375416907315457064792734923496468, 611320639702666863956313081784867154827820, 784187737476125839080120590114778021643810,
  790734498852798777668751169647762012390414, 1876531641850759586489863167696414050624085, 877846925782268937021202202407294472817184, 747688447129762647971077780835667551724623,
  11680280167358017798304151997740614756605013, 611490908432564075905463591003801826109952, 88904422142563020171089973458262661023266, 55211152194607630638981917025365042157722,
  55211152193976334406775998160548642685065, 611750279235649891509482475362502803739785, 569127762513755040779582025891461726209543, 262193234355575869383772068946835547358727,
  397536560057627125148355840590101052932672, 1442798235932593244256926517475291087245377, 307790904717273428874424434451571529485321, 874188901212347627955963476343747589187075,
  920548895505368229030739937805315567658020, 787078935599633854143046031297595048731668, 917659308973180447705686019709296572113443, 1875726795924149038662139593081110821611556,
  351515019795340527223409819764221632840713, 743434915583455613562943579971214816329734, 437178358303100369433991675135123956705827, 1571001614748999999586187592348805949821508,
  1875894454222497441397762809642766051853842, 180435579520992338343909256825200827436042, 1443053447698534127613848948501682409980489, 87628214292985617823186199382325350632457,
  1399666468130049585289883693324800479215685, 1571001453461316773596639116698157842966549, 1400007062364326698922044778903679801771538, 49766630112151748893251759326552964465669,
  917659308973131007475357836431670377463881, 876996249558424144495237949580507742218276, 87495603681483813442436525170804989105221, 441688529479036560889827549405450169091585,
  528800981564865786327584518059297979241033, 1531698336116061928093384762830049476088904, 545474798735243265941657020863605835570193, 1483721683843767209857473158299916413440522,
  1440165378091220568333774551509583414957090, 537988585364273414152460119582233529420294, 218296632174711746121150131995816325376009, 363763356349425584504124564811456547653812,
  87482477555022997771952795708118801582598, 189538111097219436706296273359750153463809, 7840532098780018499542003429074177344143874, 1482022480009941507763574057623458320483332,
  1487971387676011467344132190717787943486476, 262061622288584675376842392924124296778770, 218292553935459679976737876399375334380549, 10192222858381355987327341034375045605493002,
  397536543202382712628607687029748442873898, 1487971242276428260481180712786703376204865, 437268511811245089811811106855998898705418, 1526001950616143952520268943714706316857921,
  1440082013670365418809939856674381319652881, 1440082013670365485453589662736195370880033, 1844670877901278829169628925735730732471305, 49426367850161919622315004387833957321248,
  49766631737232813069164511902315429756997, 790220750272727963644491934041789270589513, 1571001453461382297555365265978153159631395, 49426367850161919622315004352785482532370,
  790220750272727963649214300524658914754629, 1571001453461382297555365265978221879108131, 1525917025101894909618673766715766601942024, 262018929279585654872860413071014616376868,
  7316264952174160887980805279178858971680, 50872548785755617785623939927054169678934, 11281467389412160746536609463928056809259094, 439227119533735944657335341339656401453572,
  1440955590683895780326424089794913053189122, 743434892041827262271620310089513697545249, 1440075984459810543421512920734938518524451, 1919193548973443217084381391032144735244850,
  1844670878644075856576431930770219139612678, 1526003928886892082239510794379689443551233, 437268512136976836507644203112195901900305, 567086240958643923147554750259728676045890,
  218292554259978233717611650139811207190795, 1486525036700203758461176147658731644282090, 437013450953684815886079862434601835697172, 354065319587320549639371346524265463681620,
  355596596079796316038022998478926033994818, 264152553413868371249035451051716494509140, 917579103879857447251566876739040602318853, 1525999619921338935600955033586908278035475,
  1443563725531517152660003174514445796516900, 437181105676538100122392472789855185931272, 1571001453461377355447762037018018668614212, 180435579520992338343909256825200827436042,
  225097785580887327495421243572070082167369, 220761178272265676863066591827613769024086, 439227119533740896436350190724321966033155, 394820982311563625213915624120350724072454,
  10192571173066125840646214314495842956203014, 263125006473581650637439446824826526508036, 263125005996961157084324787530089528050240, 223226236441786026549868609651723939627584,
  1484997759246769911102532421033983111873088, 396094185100321490651584455841222034199564, 224842577050854923388262660793712966110229, 223226236132499016927378287270874715275859,
  829358863594948925563489547684975342520384, 179925154023499608669819527231508121914378, 49426347420707302890806120970740722844227, 829276115259174691853648013585730992603205,
  179925154023499608669819527231508121914378, 49426347420707302890806120970740722844227, 394817961041872709030719175611362136579141, 1401112980056185923689569613450147287008262,
  264317163853704694642109626384368755278853, 11281169133163291664072075999891379368764418, 59525290234450384661892302880]
theorem tree25_checked : boxChecked true 419430400 436207615 tree25 = true := by decide +kernel

end RamseyC11.K6EarCores
end

section
namespace RamseyC11.K6EarCores
open RamseyC9

/-
The tree partitions the attachment rows by individual bits.
Leaves cover whole intervals by a path witness or a monotone rejection.
Each packed numeral stores sixteen nine-bit instructions.
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

private def tree41 : List Nat := [
  349216444164933950259609728887600576736279, 1527448300944067143792989831292810140322823, 392857824201197400634435009265704769701923, 1483806921232322247081313733231280144256520,
  174650924019880148760308607379592474019363, 305575064128697785435156031225921464715779, 1611833167753157624886416598819186496506374, 1571089680980330591749963454390631608354336,
  218292304056143599135133887756592583550484, 611067887151133478589433748212271649409540, 1440165540874673401459912123583218150283277, 1396944686563931832213807736354380813190177,
  1440165376322252616474461899482056259551777, 349216444164933950259610053746009467012129, 392857831353940717242614335042256140241927, 174650924035755547538768988319486355967496,
  392857824214532536757226345777639188351491, 1611833167753157624886416598992840883179016, 1396944697272409037279153506138494308976160, 785632907860226764841743882031868015823364,
  1611833167753157564326576287919906177687569, 567423350523533660778425334555939396928032, 1440165541196064916156520732658162398139916, 1440081125464989249029086935026856075215906,
  1440165540874673469310846025189214816322081, 305575064128670499884784449145086992204834, 436502866442038954397075087626235863370246, 218292312184347773706848928983568231436297,
  436499211065050545878424584316010882139652, 218292312184347773706848928983568231436297, 131009543983616756522740372927241778365956, 1527363064198202370399948820907424593231909,
  1611833167753157564326576287919906177697315, 218292304056143599239220002150142370398752, 133396836488585549329959459946103859054084, 218292304056143599135327939527010175696933,
  133396836488585549329959459946103859054084, 1396944695670730023165540159164559896363045, 261933684092407102802049719616687471592964, 1396944686563931832332088674460091317749765,
  1611837830433831331613576767507098746505731, 133396836488585549329959459946035801753632, 917747536492127503955513512995526942933029, 218292304056143599135133887756592583550484,
  611067887151133478589433748212271649409540, 1440165540874673401459912123583218150283277, 1396944686563931832213807736354380813190177, 1440165376322252616474461899482056259551777,
  349216444164933950259610053746009467012129, 392857831353940717242614335042256140241927, 174650924035755547538768988319486355967496, 392857824214532536757226345777639188351491,
  1611833167753157624886416598992840883179016, 1396944697272409037279153506138494308976160, 480140584273747865846580331819551961664004, 1483806754754304217909172647980748670767626,
  1440165540874673401459912123583218150294562, 1483806754754302991898099170522910730751521, 1440165540874673401459912123583218150283298, 305579059290553562156164592290413298585121,
  1440165540874673401587701871942595165293062, 1440165376322217876796304277211763253462050, 351261967049061833206243344153078333719073, 1440165376322217942224655437212794932694023,
  133396836488619048645522363017085909995041, 436499204237460851009417375690084629889061, 482015633017713235945262227060192962154505, 261937845732944430228060276345126965481994,
  480144079999648074396204443313956595697669, 174650924035755547538814510775026269032970, 133816707032061348386958010707842542094851, 261933684092407102802049719616688134045733,
  1396944686563931832332088674460091317749765, 1611837830433831331613576767507098746505731, 133396836488585549329959459946035801753632, 480140590776159138987361209728874490904613,
  174650924035755547538814510775026269032970, 133816707032061348386958010707842542094851, 1611837830433831331613577217867062013083685, 174650924019880204474973271676108426446880,
  1483721684165073318927331473260208784148005, 523781964309987751759058695057585874945058, 1483721684162572757281974496099028229690379, 305575064128670499884784791418658672362530,
  436502866442038954397075087626235863370246, 218292312184347773706848928983568231436297, 1527448300944067141375138174187558074058244, 1396944686563931832213807736352866160877072,
  174650924019880148760511900571764821082657, 1611837830433831331613577217867061483555331, 174650924019880148760308986386954016014880, 1611837830433831331613577217867061483555331,
  176952979472252387869742994628433605313056, 523781964322052756556228892478627804891651, 1483721684162572757281974496099028229690379, 1440165376322217876796304277211763253462050,
  1483721684161945039612354037686002941444641, 1440165376322217876796304277211763247694882, 351261967049061833206243344153078333719073, 1440165376322217942224655437212794932694023,
  1440081125464989249029086935026856075215905, 1440165540874673469310846025189214816322081, 1440081125465022748344880855555075841986056, 1396944686581083481900295046802901399519777,
  480140584273724301464513626839715443395075, 1483806754754304217909172647980748670767626, 1440165540874673401459912123583218150294562, 1483806754754302991898099170522910730751521,
  1440165540874673401459912123583218150283298, 305579059290553562156164592290413298585121, 1440165540874673401587701871942595165293062, 1440165376322217876796304277211763253462050,
  351261967049061833206243344153078333719073, 1440165376322217942224655437212794932694023, 133396836488619048645522363017085909995041, 174650924019880148760308608084585316892709,
  1611837830433831331613577217867061483555331, 176952979472252387869742994628433605313056, 1396944695670730023165540160044169198324227, 131009543983616698494301031425041392469508,
  1611833167769674148350326951156961166245925, 436499204237460897033601099723248373088800, 1483806920907803693418210144371142656004105, 1440165541196064916156520732658162398139938,
  1483806920907803691023657266485482816277511, 1440165541196064916156520732658162398139916, 261933691895457602365957957476915199872007, 1483721684161945039480082271761693137438725,
  1440165540874673401459912123583218150294562, 305579059290553562156164592290413298585121, 1440165540874673401587701871942595165293062, 1611837830433831397041927926662121995373575,
  131009543983616698385483327003964198896160, 1396944695670730023165540160044169198583845, 131014040185672112914993941040182652584481, 176952979472252387869742994630151592230949,
  1611833167753157564326788822498856283425283, 1396944686563964091166979124367001033901600, 1611833167753157564326576288695408161735201, 1440081125482775964245789537416875193156128,
  1611833176534802203808079238337948356198945, 131014040185672112914993941040186008027680, 1396944686563931832213808151459465672802341, 1440081125464989312034854847894068224084483,
  1396944686581083481900295046802901399519777, 1527363063873682588335895233250059603692035, 349216444164933950259609728887600580675619, 1527448300944067143792989831292810140322823,
  1396944686563931832213807736352866160877091, 174650924019880148760511900571764821082657, 1611837830433831331613577217867061483555331, 480140584273724344985843132966434452554272,
  1483806921232322247081359255686820057321994, 307705824083809427552551852814837290898443, 525571775982959533963773977613800431421958, 218292312184347773730156426220003720958987,
  1611918404823540949515346664470297034622468, 611067887151132240649385221445832371358211, 1440165540874673401459912123583218150283277, 1396944686563931832213807736354380813190177,
  1440165376322252616474461899482056259551777, 1396944686563931832213807736352868984701985, 1440165376322252616474461899482056259551777, 1396944686581083481900295046802901399506977,
  1611833167753157564326576288695408161735201, 1440081125482775964245789537416875193156128, 1611833176534802203808079238337948356198945, 131014040185672112914993941040186008027680,
  567423344346272285866263443012853605089317, 1483806754754304229842611233035719306384908, 1440165540874673401459912123583218150294562, 1483806754754302991898099170522910730751521,
  307705824083815537473107400959802726946850, 218292304071383932246180760392028755331590, 392857831353940714824762766849905869474308, 174650924035755547538768988319486355967496,
  1611833167753157564440125618087727768553987, 131009543983647705023713372937870017562144, 1483806754753675274228219881339720469069861, 307705824083815537473107400959802726946829,
  218292304071383932246180760392028755331590, 1611833167753157624886416669891279081720324, 305575071606566207408545880869236089554464, 1440500996024981632019825821028846079576582,
  349216444164933950259785297814640988275233, 482015633017713235945262138149146985761799, 261937845732944430228060276345126965481994, 480144079999648074396204443313956595697669,
  261937845732944430228060276345126965481994, 174650924019909915035916120802706005428229, 1483806920907803691023656761908739025422851, 307705824083809427552551852814837290898443,
  218292304071383932246180760392028755331590, 261937845732943204216728455594468107879940, 1440081125482775964246039126767418387204101, 1396944686563931832213807736352866166129697,
  1440165376322252616474461899482056259551777, 1396944686581083481900295046802901399506977, 1611833176534802203808079238337948362752545, 133396836488585549329728443299618262091296,
  1440165376322217876919362417666582027190309, 1440081125464989249029086935026856075215905, 1440165540874673469310846025189214816322081, 1440081125465022748344880855555075841986056,
  1396944686581083481900295046802901399519777, 1611837830433831331613576766662673816373763, 1440165540874673401460152471513793968212000, 1611837830433831397041927926662121995373575,
  699881584592343560287485847947354584386080, 1440165542476352415573525037402485618383887, 1396944686563931832213807736354380813190177, 1440165376322252616474461899482056259551777,
  1440166196381873102966116152676709739021345, 351261967049061833206243344153078333719073, 1483806920907803702957344935364205418384391, 307705824083809427552551852814837290898443,
  218292304071383932246180760392028755331590, 261937845732943204216728455594468107879940, 1440081125482775964246039126767418387204101, 1440166196381873102966116152676706920449057,
  351261967049061833206243344153078333719073, 218292312184347783245983719976630993816583, 1440165376322252616474462386961256539227652, 220509122441260855945846843514077627289609,
  174650924019880148760511900571696101607940, 1611837830433831331613577217867061483555331, 176952979472252387869742994628433605313056, 1396944695670730023165540160044169198324227,
  131009543983616698494301031425041392469508, 1611833167769674148350326951156961166245925, 131014040185672112914993941040186008027680, 1483721683840553592634157974942271872450597,
  307705824083815537473107400959802726946850, 218292304071383932246180760392028755331590, 1611833167753157624886416669891279081720324, 305575071606566207408545880869236089554464,
  1440500996024981632019825821028846079576582, 1396944686581083481900295046802901399519777, 261933691895456376354883974490225656220163, 1611838650493518816736605553547812952868869,
  567423344346251202209432579689162536672288, 1440165541196064916156520732658162398139916, 349216444164933950259785297814709707752482, 482015633017713235945262138149146985761799,
  261937845732944430228060276345126965481994, 1527448134790566430320605641337081208506373, 1611833167753157564326576287919906177687587, 218292304056143599239220002150142370398752,
  133396836488585549329959459946103859054084, 218292304056143599135327939527010175696933, 133396836488585549329959459946103859054084, 1396944695670730023165540159164559896363045,
  567423350523533658360573677277098032760324, 1440165541196064916156520732658162398139916, 1440081125464989249029086935026856075215906, 1440165540874673469310846025189214816322081,
  1440081125464989249029086935026853122425890, 1440165540874673469310846025189214816322081, 1440081125465022748344880855555075841986056, 1396944686563931832213807736354380813189665,
  1440165376322252616474461899482056259551777, 1396944686581083481900295046802901399506977, 1611833176534802203808079238337948362752545, 436499204237460851009417375690084629894688,
  1483806920907803693418210144371142656004105, 1440165541196064916156520732658162398139938, 1483806920907803691023657266485482816277511, 1440165541196064916156520732658162398139916,
  261933691895457602365957957476915199872007, 1483721684161945039480082271761693137438725, 1440165540874673401459912123583218150294562, 305579059290553562156164592290413298585121,
  1440165540874673401587701871942595165293062, 1611837830433831397041927926662121995373575, 131009543983616698385483327003964198896160, 1396944695670730023165540160044169198583845,
  131014040185672112914993941040182652584481, 176952979472252387869742994630151592230949, 1611833167753157564326788822498856283425283, 1396944686563964091166979124367001033901600,
  392857824201197400724326299909293949076001, 1483806921232322247081313733231280144256520, 307705824083809427552551852814837290898443, 525571775982959533963773977613800431421958,
  307705824083809427552551852814837290898443, 218292304071383932246180760392028755331590, 1483806754754302991897840827230089813165572, 1440165541196064916156520732658162398139938,
  261933691895457602365957957476915199872007, 307705824083181709750659628477502198646789, 1396944695670730023293329907522284551145990, 1611833167753157564326576287919908867031585,
  1440081125482775964245789537416875193156128, 1611833176534802203808079238337948356198945, 131014040185672112914993941040186008027680, 1396944686563931832213808151459465672802341,
  1440081125464989312034854847894068224084483, 1396944686563931832213807736354380813189665, 1440165376322252616474461899482056259551777, 1396944686581083481900295046802901399506977,
  1611833176534802203808079238337948362752545, 133396836488585549329728443299618262091296, 1440165376322217876919362417666582027190309, 133396836488619048645522363017085909995041,
  1527448134789932602621261786671763109986341, 1396944686563931832213807736352866160877072, 174650924019880148760511900571764821082657, 1611837830433831331613577217867061483555331,
  174650924019880148760308986386954016014880, 1611837830433831331613577217867061483555331, 176952979472252387869742994628433605313056, 218292304056143599239220002114957998049795,
  133396836488585549329959459946103859054084, 1396944695670730023165540159164559896363045, 1611837830433831331613577217867061350630916, 436499204250160919051454187375415018653728,
  218292312184347773706848928983568231436297, 131009543983616756522740372927241778365956, 174650924035755547534092126244364473876517, 394818109693550509551359232110930683775491,
  133396836488619048645522363017085909995016, 392857831353940714824762677937000307507237, 174650924035755547538768988319486355967496, 1611833167753157564440125618087727768553987,
  131009543983647705023713372937870017562144, 349220272847536202425463096510347310022693, 1611837830433831397041927926662121995373575, 1396944686563931832332088674425245979904544,
  133396836488585612335496355356078292093443, 131009543983616698385483327742835878543397, 1396944695670730023165540160044169198583845, 131014040185672112914993941040182652584481,
  176952979472252387869742994630151592230949, 1611833167753157564326788822498856283425283, 1396944686563964091166979124367001033901600, 1611833176534802203808079238337948362752545,
  305579059289925844486285303105366948840992, 1396944695670730023293329907522284551145990, 611067887150498412988078712939948257576965, 1440165540874673401459912123583218150283277,
  1396944686563931832213807736354380813190177, 1440165376322252616474461899482056259551777, 1396944686563931832213807736352868984701985, 1440165376322252616474461899482056259551777,
  1396944686581083481900295046802901399506977, 1611833167753157564326576288695408161735201, 1440081125482775964245789537416875193156128, 1611833176534802203808079238337948356198945,
  131014040185672112914993941040186008027680, 218292304056143599135134248714236228026405, 133396836488585549329959459946103859054084, 1396944695670730023165540159164559896363045,
  1611837830433831331613577217867061350630916, 174650924019880204474973271676108426446880, 131009552440107718545822904374741396638211, 174650924019880148760511900571696101605413,
  1611837830433831331613577217867061483555331, 176952979472252387869742994628433605313056, 1396944695670730023165540160044169198324227, 131009543983616698494301031425041392469508,
  1611833167769674148350326951156961166245925, 131014040185672112914993941040186008027680, 1483721683840553592634157974942271872450597, 1440165540874673401459912123583218150283298,
  305579059290553562156164592290413298585121, 1440165540874673401587701871942595165293062, 1611837830433831397041927926662121995373575, 176952979472252387869742994628430384087584,
  261937845732943204216727969032119060023811, 220509122438132511193304533731961117345797, 1611833167753157564440125600246918550914564, 1396944686563964091166979124367001033901600,
  131009543983616698385483724059536112241155, 1396944695670730023165540160044169198583845, 131014040185672112914993941040182652584481, 176952979472252387869742994630151592230949,
  133396836488585549329728443299619737192963, 1440165376322217876919362417666582027190309, 133396836488619048645522363017085909995041, 218292304071383929851627881519007877316645,
  174655253743282470854172221922510560822788, 133396836488585549329959694098371094530563, 2006310984039217567448845551595962493845541, 916553385764461244714616614013176919114785,
  1483806920907803690872568757805121556192271, 1440165540854394712948859658641356817712675, 218292304381297220878880599594886651986978, 392857824526351065979939193344241564926496,
  916552726677417575645027798550327139240967, 1527363064198202370399653727149409715362831, 1483806920907803690872568757805121556454947, 1483721684161905432666334533063908011558435,
  1440165540854394712948859658676612593632290, 1394222927065793737983729195728979030983714, 1440075809528469448063794065537890909438497, 1440075809528469448063793813336380496429601,
  1440165365939529361560043939576042618372641, 1440075976008390195935418923939672309122081, 1483806754753636907654276919717759170397217, 1527448134789932602474904921960148039386659,
  567435313575494484658658917339292934872079, 1483806754754302914540782726177945836333590, 1483806920907803690872568757805121556727330, 1483806920907803690872568757805121556718115,
  1527363064198202370399653727149409715363363, 1483806920907803690872568757805121556718101, 1527363064198202370399653727149409715363363, 1527363064198202370399653727149409715363345,
  394988417677683223914494371447235670447631, 1527363063873683814195880707591641516747286, 480396467489867526896047199211580566279695, 261934017051641993409375598392994713570826,
  218292304706454561302226406489607173849093, 1440165365939529361560053523200796436742688, 1483721684161905432666343774591289710363681, 220763845813528905316161078263346580178466,
  480399457928338251353323372902474349554198, 1394308164785217891097752957126751777459722, 1527363063873682513401180500939703962845729, 436499709850067518880293957225363455877653,
  1440075976008390198362844640536177112255495, 3835923711981579138610438258777334993142817, 1483721684161905432666353033992121701896714, 261934190680474577762094807317361215686179,
  1440075809528470690844277442568372636368901, 1483721684161905432666353033993360534684193, 305830942144266011030840042118870965161483, 1394222927066430041676350194302513737370118,
  654794170974685388578179503018521280135713, 305830942155692195170870096307022223644173, 1483721684161905432666353412928910223477254, 1527448134465412748017055603991157080066595,
  1483721683820909909302003262003988029774351, 480225994000041936735451708981163010564643, 742246739273366571147652147112172582865927, 261934183854178576258564804127476830444047,
  480225988158707970883770626884357463491104, 1440165366264686699551380357265722410273799, 654791840913689723704152144451055487030818, 1394393568009733319722571489041605728671245,
  567508753421626533061998645620544650101793, 1440076142811563080059377489231323311378955, 567508748879001847619848883259294966629410, 1440076142811563080059377489231323311378955,
  480225988158707970878818163368657267999778, 1483721509556353027133347263201710184599049, 567423368731433054734005404073617839625762, 1483806754754302914540782726177946105031190,
  1483721684161905432666334533064114576574498, 1570919207164082493722965676900676046439458, 1483806920907803690872568757805121557242901, 436500041832547911450845148069726446162955,
  436500036641518705938819773654202179915273, 261933850571087427495969014450687852416521, 1394222927065158667499585731814652842885125, 1440165540854394712948859659381605570724385,
  1440165365939529361560071663241870793262114, 1440165540854394712953591356760090881836065, 785803048393379995431148334034386665882658, 261934017063683433748930467613463135393297,
  1440165365939529361560071951930402917335045, 1483721684161905432666343774661727308235809, 305745539905365055984884421995121951118882, 1440165365939529361560228749219845076158982,
  1483721683820909906775389349114231678059553, 436502866441403888611325930534105718474786, 1394308164785220369329588483135643114802183, 436500041832546673505834014977893174100513,
  1440075976008390203203279508849600311069703, 305745539905365055984874730319368015070241, 4010063212928849542829961637430319049359366, 1483721684161905432666353034062559165551114,
  305830942793955515166248530319313194192395, 1483721684161905432666353412928910223477254, 1440075809528470741704312000925947725092365, 1440165540854394712958332169986003444449825,
  1394222927066430087606068141897098718877218, 480226325981253440760754295840138556883489, 1440165540854394712958526149557743217019911, 305834437219244964978231710598773659420706,
  1440165540854394712958332476759367917505030, 218292305032243282601087733295868639188514, 480229150266225927503211196909000128217632, 1440165540854394712958526149557743217019911,
  305834437219243664183540763381546664593954, 1440165366264686699560668310991671142924294, 1483721683820909909202842789272733278279202, 1394308165111006573588243439285111325462027,
  1440075976009026545557757851319475418710561, 1440075976009026504459002369834076045329441, 261934183855425184295976821293558597960737, 1394308165111027654893316878175484682453536,
  1394308165111006612330510357651005511320097, 1440075976009026545557757851319475418710561, 741989197437180214633316854630602045670433, 1440076150613311256903323774089418911258125,
  305660474830448993081378741543751495206946, 392946723475522466915887762461399577281056, 1394393568009735754433077508888662269771783, 305660468015559366254639218117071348450337,
  480226325981252139961543806111778551120416, 1570919040345066452952787311349863941148169, 307705649477589748268515505167499613446674, 1440076142811589122729910737221271547298336,
  305660474830448993081378741543753641902087, 392946723475522466915887762461399577281056, 741989197439720269618723037356176489857031, 611235204050255286246596387732730001758734,
  1394222927067698978573632028910907624525325, 611235199182476976534492188562565298930209, 1394222927067698978573632028910907624525325, 261934516486963721905762322358131730170401,
  218292305693976700538019299565944887853061, 1440165365939529368827793680906916932633120, 1394222927080399000586531625522082286945825, 261937845732943126859670426741070662746657,
  567426672943215881880185053109573292146693, 306004412249204657878177799361057007078407, 916551396799114551959084011761778867309062, 611235204050255286246596368803676198281746,
  307705823742146584313855050330834766138893, 1440165366264689177858598250765570367832070, 743437394925405045882657284829488847799843, 1394308165772740027726827709113821491370510,
  612769298335429631342007237019358362092065, 306001250141686766531037274298010572426765, 1527277826786790037456296104801781445574662, 1394308165772740027726827709113821491370510,
  567423677304827474724827282058530722169377, 393113536062675704163829043291489036144137, 1394397562504799868564334544625412631445511, 393113536062657135063221296951070593651233,
  1394397562504799868564334544625412631445511, 1440076142812831973435329798748762837619233, 307705649477592221721057914953963657248775, 1527277652537470939864575631397528930107936,
  1394397562504799917006111635419502185028643, 1440076142825530738170348430687347618891297, 305660800647710691442148285552741058887687, 1394393568671467910313065522725398691725856,
  218292333318618578175942338470845572189729, 392857824526351022378200112430218927457824, 656325441950983230985177563015455033265159, 1483806754754302991897849581172643616004622,
  218292312184347771312295563618708651251234, 567423344682199692508883371773339419822595, 482015633017079410640462026910426288362507, 1611833334231841663400453820829132553720330,
  131094781054635091104649723061266155832864, 1440165376322252616474471140905462702293029, 1440165376322219180164694722593069966298633, 1396944686889085453957554375534332892431394,
  1440081125465624314696555190921753172132385, 569127918624319875223032338722269167370785, 131094781069875424210780176526491783533579, 1611837830433832571976208955703469896646693,
  131094781054635091203819401187062138538528, 1440165376322252616474471140905462702293029, 1440165376322219180164694722593069966298633, 1396944695670730025711181546751542900820999,
  1611833334231811897124855548829633501479969, 392857824526351065979939193344241564926496, 305660301213024028721825762864210021452807, 1611837830433832571976430316632354411252230,
  261933850571061382308238735851942148588064, 218292304381297271748387813237680663430661, 1440081125482775964250521146200973876677123, 1440165540874673403882495388766686610474017,
  131094781054663617008041424660639157324807, 656325441626463436964173897245771172692005, 1483806754754302991897849581172643616004622, 218292312184347771312295563618708651251234,
  261933850571061430755144021430073934498307, 1396944695670730025588123857502695161333253, 1396944686905602035558721773621310646403617, 1440165540874673403882495388766689429045793,
  131094781054663617008041424660639157324807, 1611833334231841663395776958789126189760549, 785802882239245468606246959763489629144608, 1440165540874673403882495388766686605221393,
  131094781054635091104464913417463965172770, 1611833334231811897125049600599982235467813, 1483721683840553592634157992990136238096928, 1396944686889085453957554375534330476512802,
  1440081125465624314696555190921753172132385, 569127918624319875223032338722269167370785, 131094781069875424210780176526491783533579, 1611837830433832571976208955703469896646693,
  436499370716137507902680153883906971273760, 392857831353940714824762677937000441974281, 133396836489220615110746027776082839866375, 1396944686889085453957554376239325735305253,
  305664129881656079102151146792474625983009, 1483806754753675274100670481896420724705798, 131094781069875424210780176526491783533579, 1611837830433832571976208955703469896646693,
  1396944695670730025588123857502627104033312, 480225821344742732850185767387059757254149, 1527448134790566430320605641335221622936074, 1440165540874673403882495388766686605221411,
  307705824083181709755141647065049257755682, 654794171299839005481731585717625084971526, 1483806754754302991897849581172643616004622, 218292312184347771312295563618708651251234,
  261933850571061430755144021430073934498307, 1396944695670730025588123857502695161333253, 1396944686905602035558721773621310646403617, 131094781054635091104464913417463830954529,
  1611833334231811897125049600599982235467813, 1483721683840553592634157992990136238096928, 261937845732943204216737209537021910719010, 1396944686889085454066372061907132739749381,
  261933850571087427491246630092164328081923, 1396944695670730025588123857502695161333253, 1396944686905602035558721773621310646403617, 2006310984022098176848050317022355351421473,
  218292304381297220878880599136250582811681, 392857824526351065979939193344241564926496, 611065561002140854986656148535517507750919, 1527448134790566430320605064980160278173197,
  1483806754754302914540782726177945567108643, 1394222927065158667485243153686576457598498, 218292304381297223301639324914077648831009, 305660301200323970436188934438039492772384,
  392857824851528203734534152543484327758342, 655132285234419464000552376811757491194887, 611067887150498412926697082031265190254094, 611065561002139617041885273263224102065163,
  480311064591772173769178902502271956554763, 655132283936345249366836246307024211021322, 436499537206832038260012425019642251580942, 261934017050983377881145297382988557847559,
  1440165366264685456770730959538577297654304, 261933850571063865470252143005672384775202, 218292304381297225813929052414224684564485, 218292304381297225728935679094676644971040,
  1394222927065158667490150222221019126710816, 218292304381297225728806569900559321809441, 1394222927065158667490150222221019126710816, 1394222927065158667489984219538754384445985,
  1440075809528468207691736041444564353172001, 218292304706454561302106052328418550759969, 1440165365939529361560053523200796436742688, 1483721684161905432666343774591289710363681,
  917662133267610878489152274283607877240354, 480399457928338251358285510888492161048081, 305745539245554158928704328609838191349258, 1394222927065793740496148285469178732743174,
  1394308164785217891031528623555015451361825, 1527363063873682513401180500939703962845729, 305745539256961776385996722394070105464337, 1440075976008390198362715531342128374628358,
  743437561404090382655289826437425487430689, 261934017051641993409375598356023904572943, 305830942144265979480498423372351736660512, 1394222927066430041676350194302513737370118,
  654794170974685388578179503018521280135713, 305830942155692195170870096307022223644173, 1483721684161905432666353412928910223477254, 1527448134465414048811746551278821269842467,
  1394222927066456081929041476689305549937167, 1440165540854394712958332133922983857373729, 305834437219244964978231710598773395441186, 305830942144265979461838568893837415025158,
  1483721683820909909202667581303339870339078, 1440075976009026499543037325962290748984843, 261934190680474575221480176560942416151585, 1483721683820909909202667256551654344114720,
  1440075976009052539880721513365051363051043, 656325441625829609123150057995540198343713, 1527362897719517030982523716415423126443533, 1527363063873017746872556377594446417759321,
  307705649477589748268515505167499613445667, 1527448134789931304102778702969312622690848, 1394397562504799863823069336386552866806287, 1527448134789931304102778702969310743905313,
  1394397562504799863823069336386552866806287, 656325441626463434428004985923231904711713, 1440076150613311256903323774089418911258125, 132460250303304268001291240179003197769250,
  3745842584645675506948485002396644601234500, 1483806746951253667475757683498703317640224, 1527448134790566372183357747956400406677026, 656325441950983230984955787014885198276643,
  611065390305381633072049517837455324879374, 436499370716137507907402538416424461276685, 1438120018312572099024200913320929091142153, 1483806920892563360311894881297368063951906,
  1483806920892563360349747563367917754795555, 482015633017049644369614764886662666523659, 436502866441375365286511773592967627149834, 3441196166353261997729611433456785584309281,
  959002452839331741177070245176254033862146, 917576889059088208632908654446038584400405, 3484752308980709174436856944083578447468045, 50447219490973325096221404098766202773506,
  264070416146632172129708154934600027865169, 306684976680673642815779879319298938275843, 2961914091401683746171730369774173296822275, 94428856924040488935557214852949957427744,
  3571702419081871691610129050306565453120086, 1394235552505747025636441086220105323684864, 3746084680644778689750334835770998678890529, 1440076150272407307463957898032086775251488,
  132375334186797798216007391319804697380373, 1401113146550048284324041327293176115627091, 3658974725729791852298689715711671035243553, 3658815037321898530321293710026738376157186,
  3746084353239781955118279207555900114774016, 1483806920892563360316626560730790395920944, 611065394848640143932123093651004191426083, 1483717689000692175825989520749712428504075,
  1527363064198172604129036652545750661350434, 480311059723995106837548875181216759291427, 1483806746951253669898516427325769538343434, 1483806920892563360420573999579206079235618,
  961133205641731000926166115986999479899669, 49341297579704415497106784288145566336519, 131099120836888169290859228831436964642884, 3746012726427504197688888314936082077582404,
  1569811291071095735302030868029552219392544, 1440086276225395504281760181105289675162123, 3484674871721368931631907597033877871005205, 3484589800841844845716669140472118888144897,
  3484504729925594962013802792607033272344576, 1440089266713916076828439055662942487592965, 1440075817965979066090756075360705203930646, 1440075817965979066090756075360705203930645,
  1440075817965979066090756075360705203930644, 50872574072182604519375973069223682901511, 3571617348165621810325344871856380905275478, 873935507431249989624107628845225669312517,
  1440089266988399632715631062523755014693891, 132460404778528032831873234971662639433238, 94173650017195078336632751980640624968787, 961047819598949431145528157682174045979219,
  3658900108198272060811247030625616989300739, 3658729966405648658636850329451640161085441, 1441450396454834435623688997997136662511623, 611067887150498412817879414834087050356233,
  1527363063859078554138415582303294448735243, 436499537197307330020333956318591536602659, 655049383075029709220520582845675766039585, 1527363063859078554138553932848662758037006,
  1438205258316322476915884751991502439983139, 480909714986127335131694858221242672759842, 307616282903628331933925538571464769029153, 1440076000665551121546413025425715719062048,
  1399581875891951850306779195369279044757507, 92897586597392538632642813224457287501318, 3266971427720787942582981175474436530520132, 828674970922610202128534222292678923818498,
  436499709850067521297933531096450075732502, 1527363064198172604129045912475243335139849, 1438120018313843475604631450830895099418127, 480396467489867529313677081406915664692258,
  1527363064198172604129046236699232133452298, 392857825188722023037342574189319733651477, 656325275472963905717118789066798175634465, 1483717689000693418530896587345459348247563,
  436499704009367380751310273062286192821282, 656325275472963905717118789700048153756169, 436500042481585021185328483831509146414100, 306685471874477235331275042675043426910729,
  2961914091401683746171730369774173296822275, 94428856924040488935557214852949957427744, 3571787489959497988598757041545001639084630, 3571617348165621810325326425921213677216769,
  50617361323456056106586884537672626618373, 7061052203519306852563570377981682253907, 3658974721829263016514540557957872069119059, 3658815037321898530321293710026738376157186,
  3746084353239781955118279207555900114774016, 656325275472301612655471651936647860470320, 480399457928338195643649165862778955895819, 480399457928338195643649165335082094313994,
  436499709850067518771485999789739050811914, 480399457928338195643649165334120155857953, 436499709850067518771485999789739050811914, 436499709850067518771485999788708392879137,
  1438205256369844982791894900385128259273761, 743522631995792093927443309810347728978978, 2962074103367270056313953320935049201456139, 94428857248559044639045799515002927582240,
  7061052203519306857313427746259300794454, 1440076000665551121546413025424825458363475, 3658729966405648658636859336300830930765319, 308981708401066668411843345097400262868999,
  3310279493445541265390875701930545490471939, 567508748545594850520843417902789433245701, 654794170974658156319944696980736567689739, 874105989963269282745846613665499060639245,
  1483718029110076847709441266671278265474577, 1438294154318159215019507265650180719649315, 1438290659268575401576777514769858027603490, 480225994000041936631384564772412972078626,
  656325441625802328545698329244729715999777, 1527448134451445092361908816105653200492045, 567679559535975233006032830655161950804495, 569127745332047222046256313963645824942603,
  3658729966405648658636969566827520083902987, 1440089266988399633012411628510571141545991, 93748301276620389335195185311848902203907, 959854316964018040837686907773061076353614,
  1527448300930732007760089785387834603743253, 917662299746237925742207370138678566854164, 874106156780357802418895420387412235787796, 611067887151132189779887483376383089187855,
  3136298346516288737355969607383251529778189, 394739508725887515504053117163685558915074, 3136298346516288737355969607383251529516065, 394739508725887515504053117163685558915074,
  3136298346516288737355969607383251529253921, 394739508725887515504053117163685558915074, 131184193051769529227992397553029853496353, 93322938907012789571113389712257386284105,
  1400007228849951869361715195110163445187145, 131014051867123065265487634747697999906310, 131267257164302231038009871624988684190793, 1400006917949182990984383422067768229904457,
  482015459399624728536685016850427803862532, 3223337016994949011421115693368779614979591, 3223251946121764274181395117541167505082912, 264071413067627775299184464729916756235264,
  3223410466295815928379905914432368786576387, 306600072529605216257822318560077823644674, 3223251946121764276599246774784883964285955, 394814288471137725410519748866746262226976,
  3746084514200984572011406955083485611312161, 1441450396454834435623688997997136652288560, 1527448128288155157170240725645624066447906, 1482102347930364391489792962095728282836500,
  1482102352807014961763198497804441932809763, 1400007084103233417854899321711247329347107, 6210343041019044633678663509191501809157, 1400007084103233417854899321676065506082889,
  6210343041019044633678663509191501809157, 1400007084103233417854899321640881133994057, 6210343041019044633678663509191501809157, 3223410961485815312062038679453733935923273,
  176959126529273292154964039817365176454176, 306685143121969278587512045636711088690179, 3223251946121764276599246774784883964285955, 1483717862618140808493318492648404538886176,
  3223337016994315186116896834852833685409300, 438370597305890148020543563286415973323777, 3746084514200984572011406955083485611312161, 3005629917616746884232136496233879320412720,
  394739010263487613006675846329906883758594, 1527359901756642358191561445864924841776673, 656325269296320325862076990253001951953935, 656325269296320292017051291343474525488674,
  1482190746131518568629055660664643150693922, 3223410961162550796164118935498568069030435, 176959126529273292154964039817365176454176, 3223410960836778153715947747526216037995523,
  176959126529273292154964039817365176454176, 3746084673506672650669850603493007825605635, 3049186060583260835273414199950336724582944, 394739176417620913839134936607833108810754,
  131099121810447544086257319364926997009953, 1399836609962549638034677311673525383988295, 305749200169108089274005300783721109799434, 264069751532618186451804633609231677816835,
  305579058985645281937624002636970931552259, 2787688854921630059220052766433699518513155, 305832277548269207556501155592869411293216, 1440085611322983511707075132590671769141251,
  2787773925800519197560327581568391640256009, 220513608278340058654340539555077060329473, 2787603784005380175521466135251047896612867, 264069751532619424391843934998947512730144,
  2787773925801153022864638439582278017908739, 264069751532616948511765330214497326729760, 2787849036630676417967036643899268575821827, 438374103683869344424306513513834313187330,
  1401028075943107541142015563168098043561479, 351261817750937984980417393164341390607878, 50787503155933816240361018136941565314567, 741991361019588311110832989992479439732821,
  480397132103864179142208936165194806861843, 1483721528050102677266987231076875285562887, 1399496805293217358329225667369481515310627, 131265429150724897777849158490050640221217,
  1399496492451682833698392179089231685632067, 92812515681142510283634800066597045932065, 656154812670108771668236364354550525329987, 1399496805292597143271549713975209097698338,
  92812516005661066076627003727813469275654, 1399496805291329492671304118380046698430531, 131014049920004315646357362869482291987974, 480824810874314112854043331072162779628611,
  1399496658605740688180809699781666927281671, 92812515681142510283634800066597045932577, 1399496658605740688180809699711298183103043, 5699917543518887347687420530654955963909,
  1483721535189510857752513552168841038282819, 2098011433679044717511183367269931324020238, 131184190455621070941627914236898346550305, 1399326516773243111622779825910715338982465,
  131184190455621066105924635711997433087493, 92642374173161009086093281477049417204801, 480739740282583878242723998470687252808257, 1399411587689491899901794762863783319176711,
  92727445089411037723007304551525840065057, 1399411587689491899901794762793414574998082, 5614846627268861133355546700898864989701, 438374097518016824833936955476252209463362,
  1399411734700233083350839228334702200358407, 351261811585061944519838198883324982199814, 49171155747206838939076874423581331162631, 656236881485498835077908601727399456948290,
  1399326664109136674030373293705410325781026, 92642374822198120964816745663410347443718, 1399326664107869023430127662081657065979969, 131014049270964732439980605576743722681862,
  1527359741116805242295896363948329872393281, 480314220857386639592799222805671609387030, 1483724193320982687090947790800088160536071, 2097926363087313244955278238237729763366413,
  33122507022703756484864216510763553]
theorem tree41_checked : boxChecked false 687865856 704643071 tree41 = true := by decide +kernel

end RamseyC11.K6EarCores
end
