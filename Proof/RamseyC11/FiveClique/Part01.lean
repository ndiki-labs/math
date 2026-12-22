module
import all RamseyC11.SixClique.Part01

section
namespace RamseyC11

open RamseyC9

private theorem fiveClique_cut_budget : ∀ n : Fin 42,
    (n.val=29 ∨ n.val=30 ∨ (32≤n.val ∧ n.val≤41)) →
    n.val-5+5≤incidentFloor n.val 5 := by decide

private theorem fiveClique_contact_budget {α : Type} (xs : List α) (q : α → Nat)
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

/-- The hereditary cut forces an ear of length four, five or six. -/
theorem fiveClique_has_short_ear {G : Graph n} {f : Fin 5 → Fin n}
    (A : AttachmentFrame f) (h : MinimalDensityCounterexample G)
    (clique : ∀ i j, i ≠ j → G.Adj (f i) (f j)) :
    A.HasEarPath G 2 ∨ A.HasEarPath G 3 ∨ A.HasEarPath G 4 := by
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
  have noFive : ¬ A.HasEarPath G 3 := fun e => neither (.inr (.inl e))
  have noSix : ¬ A.HasEarPath G 4 := fun e => neither (.inr (.inr e))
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
  have noSixClique := h.no_six_clique
  have minR (x : Fin n) (hx : x ∈ R) : 4 ≤ G.degreeIn R x := by
    have n := deg x
    have cap := clique_contact_cap A clique noSixClique hx
    change q x ≤ 4 at cap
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
  have budget := fiveClique_contact_budget R q (fun x hx => clique_contact_cap A clique noSixClique hx)
  change A.cut G + Z.length ≤ R.length + 3 * D.length at budget
  have ord := h.remaining_order
  have top := h.orderUpper
  have size := A.size
  have rEq : R.length=n-5 := by change 5+R.length=n at size; omega
  have floor := fiveClique_cut_budget ⟨n,by omega⟩ ord
  change n-5+5≤incidentFloor n 5 at floor
  have inside (x) (hx : x ∈ labelList f) : G.degreeIn (labelList f) x ≤4 := by
    simpa [labelList] using G.degreeIn_le_pred_length hx
  have cap := sum_bounded inside
  rw [G.degree_sum] at cap
  have count : (labelList f).length=5 := by simp [labelList]
  rw [count] at cap
  have cut := incident_floor_of_minimal h A (by decide) (by omega)
  have dEmpty : D=[] := by
    apply Classical.byContradiction
    intro notEmpty
    obtain ⟨x,hx⟩ := List.exists_mem_of_ne_nil D notEmpty
    have dPositive := List.length_pos_of_mem hx
    have dOne : D.length=1 := by omega
    have zCap : Z.length≤8 := by omega
    obtain ⟨y,hy,_,xy,dy⟩ := choose x hx
    let L := (R.erase x).filter (fun z => decide (G.Adj y z))
    have hL (z : Fin n) (hz : z∈L) : z∈R ∧ z≠x ∧ G.Adj y z := by
      obtain ⟨rest,edge⟩ := List.mem_filter.mp hz
      exact ⟨List.mem_of_mem_erase rest,fun eq => A.nodup.not_mem_erase (eq ▸ rest),of_decide_eq_true edge⟩
    have inZ (z : Fin n) (hz : z∈L) : z∈Z := by
      obtain ⟨zr,zx,yz⟩ := hL z hz
      apply Classical.byContradiction
      intro absent
      exact fromDouble x hx z zr absent 2 (by decide)
        (G.pathIn_two zx.symm xy yz (dSub hx) hy zr)
    have room : 6≤L.length := by
      have eq : G.degreeIn R y = G.degreeIn ([x] ++ R.erase x) y :=
        (List.perm_cons_erase (dSub hx)).countP_eq _
      have len : L.length=G.degreeIn (R.erase x) y := by simp [L,Graph.degreeIn,List.countP_eq_length_filter]
      rw [G.degreeIn_append] at eq
      have one : G.degreeIn [x] y≤1 := by
        simp only [Graph.degreeIn,List.countP_cons,List.countP_nil,decide_eq_true_eq]
        split <;> decide
      omega
    have filled (z : Fin n) (hz : z∈L) (u : Fin n) (hu : u∈Z) (zu : z≠u) :
        G.Adj z u := by
      apply Classical.byContradiction
      intro missing
      obtain ⟨zr,zx,yz⟩ := hL z hz
      have zero := ((zMem z).mp (inZ z hz)).2
      have low := deg z
      let cover := [x,y] ++ ((Z.erase z).erase u)
      have bounded : G.degreeIn R z≤cover.length := by
        apply degree_count_of_bounded_cover A.nodup
        intro t tr zt
        by_cases tx : t=x
        · simp [cover,tx]
        by_cases ty : t=y
        · simp [cover,ty]
        have tz : t≠z := (G.loopless z ∘ (· ▸ zt))
        have tZ : t∈Z := by
          apply Classical.byContradiction
          intro offZ
          obtain ⟨j,tj⟩ := A.contact_of_positive (digits t tr offZ)
          obtain ⟨i,ij,xi⟩ := A.different_contact_of_double ((dMem x).mp hx).2 j
          exact noFive ⟨x,t,i,j,ij,xi,tj,
            G.pathIn_three zx.symm (Ne.symm tx) (Ne.symm ty) xy yz zt (dSub hx) hy zr tr⟩
        have tt : t≠u := fun eq => missing (eq ▸ zt)
        exact List.mem_append_right _ ((List.mem_erase_of_ne tt).mpr ((List.mem_erase_of_ne tz).mpr tZ))
      have l1 := List.length_erase_of_mem (inZ z hz)
      have l2 := List.length_erase_of_mem ((List.mem_erase_of_ne (Ne.symm zu)).mpr hu)
      simp only [cover,List.length_append,List.length_cons,List.length_nil] at bounded
      omega
    have ndL : L.Nodup := (A.nodup.erase _).filter _
    let label (i : Fin 6) := inList L (i.castLE room)
    have injective : Function.Injective label := fun i j eq =>
      Fin.ext (congrArg (fun k : Fin L.length => k.val) (inList_injective L ndL eq))
    exact noSixClique ⟨label,injective,fun i j ij =>
      filled _ (inList_mem _ _) _ (inZ _ (inList_mem _ _)) (fun eq => ij (injective eq))⟩
  have zSmall : Z.length≤5 := by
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
  have unique (x) (hx : x ∈ R) {i j : Fin 5}
      (xi : G.Adj x (f i)) (xj : G.Adj x (f j)) : i=j := by
    apply Classical.byContradiction
    intro ne
    have nd : ([f i,f j] : List (Fin n)).Nodup := by simp [show f i ≠ f j from fun e => ne (A.injective e)]
    have m (k : Fin 5) : f k ∈ labelList f := List.mem_map.mpr ⟨k,List.mem_finRange _,rfl⟩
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
  have differentOff {x y} (hx : x∈R) (hy : y∈R) {i j : Fin 5} (ij : i≠j)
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
  have representatives (i : Fin 5) : ∃ x ∈ R, G.Adj x (f i) := by
    have d := deg (f i)
    have own := inside (f i) (List.mem_map.mpr ⟨i,List.mem_finRange i,rfl⟩)
    change q (f i) ≤ 4 at own
    obtain ⟨x,hx,e,_⟩ := G.neighbour_outside_given_list A.nodup [] (x:=f i) (by
      change 0 < G.degreeIn R (f i)
      omega)
    exact ⟨x,hx,G.symmetric e⟩
  let x (i : Fin 5) := Classical.choose (representatives i)
  have hit (i : Fin 5) : x i ∈ R ∧ G.Adj (x i) (f i) := Classical.choose_spec (representatives i)
  let bubble (i : Fin 5) := x i :: R.filter (fun z => decide (G.Adj (x i) z))
  have coords (i : Fin 5) (z : Fin n) : z∈bubble i ↔ z=x i ∨ z∈R ∧ G.Adj (x i) z := by simp [bubble]
  have bSub (i : Fin 5) : bubble i ⊆ R := fun z hz =>
    ((coords i z).mp hz).elim (· ▸ (hit i).1) And.left
  have bNd (i : Fin 5) : (bubble i).Nodup := by
    apply List.nodup_cons.mpr
    exact ⟨fun e => G.loopless _ (of_decide_eq_true (List.mem_filter.mp e).2),A.nodup.filter _⟩
  have bBig (i : Fin 5) : 9≤(bubble i).length := by
    have h := minExt (x i) (hit i).1
    rw [Graph.degreeIn,List.countP_eq_length_filter] at h
    simp only [bubble,List.length_cons]
    omega
  have bDisj (i j : Fin 5) (ij : i≠j) (z : Fin n) (zi : z∈bubble i) : z∉bubble j := by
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
  have total := length_disjoint_bubbles (List.nodup_finRange 5) bubble
    (fun i _ => bNd i) (fun i _ => bSub i) (fun i _ j _ => bDisj i j)
  have lower := sum_at_least (xs:=List.finRange 5) (fun i _ => bBig i)
  simp only [List.length_finRange] at lower
  omega

private theorem fiveClique_no_four_ear {G : Graph n} {c : Fin 5 → Fin n}
    (A : AttachmentFrame c) (h : MinimalDensityCounterexample G)
    (clique : ∀ i j, i ≠ j → G.Adj (c i) (c j))
    (noFive : ¬ A.HasEarPath G 3) (noSix : ¬ A.HasEarPath G 4) :
    ¬ A.HasEarPath G 2 := by
  classical
  rintro ⟨u,w,a,b,ab,ua,wb,P,loc⟩
  let f := glueLabels c P.vertex
  obtain ⟨F⟩ := exists_attachmentFrame f (injection_on_extension A P.injective loc)
  let mid := P.vertex 1
  have c0 : G.Adj (P.vertex 0) (c a) := P.first.symm ▸ ua
  have c2 : G.Adj (P.vertex 2) (c b) := P.last.symm ▸ wb
  have p01 : G.Adj (P.vertex 0) mid := P.consecutive 0
  have p12 : G.Adj mid (P.vertex 2) := P.consecutive 1
  have absent : SixEarExtension.NoCliqueEarAt G c := by
    apply SixEarExtension.noLongEarAt_of_forbidden A
    intro d low high
    by_cases three : d=3
    · subst d
      exact noFive
    by_cases four : d=4
    · subst d
      exact noSix
    exact no_long_clique_ear A clique h.restrictions.noCycle (by omega) high
  have outOfClique (z : Fin n) (hz : z∈F.out) : z∈A.out := by
    apply frame_mem_of_fresh A
    intro i
    simpa only [f,glueLabels,Fin.addCases_left] using F.fresh z hz (i.castAdd 3)
  have newToPath (z : Fin n) (hz : z∈F.out) (i : Fin 3) : z ≠ P.vertex i := by
    simpa only [f,glueLabels,Fin.addCases_right] using F.fresh z hz (Fin.natAdd 5 i)
  have endDistinct : P.vertex 0 ≠ P.vertex 2 := fun e => (by decide : (0 : Fin 3) ≠ 2) (P.injective e)
  have middleOnly (y : Fin n) (hy : y∈F.out) (yM : G.Adj y mid) :
      (∀ i, ¬ G.Adj y (c i)) ∧ ¬ G.Adj y (P.vertex 0) ∧ ¬ G.Adj y (P.vertex 2) := by
    have outerY := outOfClique y hy
    have uStop : ¬ G.Adj y (P.vertex 0) := fun yu => noFive ⟨_,_,a,b,ab,c0,c2,
      G.pathIn_three (adj_ne p01) endDistinct (newToPath y hy 2)
        (G.symmetric yu) yM p12 (loc 0) outerY (loc 1) (loc 2)⟩
    have wStop : ¬ G.Adj y (P.vertex 2) := fun yw => noFive ⟨_,_,a,b,ab,c0,c2,
      G.pathIn_three (newToPath y hy 0).symm endDistinct (adj_ne p12)
        p01 (G.symmetric yM) yw (loc 0) (loc 1) outerY (loc 2)⟩
    refine ⟨?_,uStop,wStop⟩
    intro i yi
    let g : Fin 9 → Fin n := glueLabels f (fun _ : Fin 1 => y)
    have inj : Function.Injective g :=
      injection_on_extension F (fun i j _ => Subsingleton.elim i j) (fun _ => hy)
    obtain ⟨E⟩ := exists_attachmentFrame g inj
    have gLeft (j : Fin 8) : g (j.castAdd 1) = f j := Fin.addCases_left ..
    have gRight (j : Fin 1) : g (Fin.natAdd 8 j) = y := Fin.addCases_right ..
    have memY : y∈labelList g := List.mem_map.mpr ⟨Fin.natAdd 8 (0 : Fin 1),List.mem_finRange _,gRight _⟩
    have exteriorIn (z : Fin n) (hz : z∈E.out) : z∈F.out :=
      frame_mem_of_fresh F (fun j e => E.fresh z hz (j.castAdd 1) (e.trans (gLeft j).symm))
    have exteriorFresh (z : Fin n) (hz : z∈E.out) : z≠y :=
      fun e => E.fresh z hz (Fin.natAdd 8 (0 : Fin 1)) (e.trans (gRight _).symm)
    have shape : labelList g = labelList c ++ labelList P.vertex ++ [y] := by
      have indices : (List.finRange 9) = ((List.finRange 5).map (fun i => (i.castAdd 3).castAdd 1)) ++
          ((List.finRange 3).map (fun i => (Fin.natAdd 5 i).castAdd 1)) ++ [Fin.natAdd 8 (0 : Fin 1)] := by
        decide
      unfold labelList
      rw [indices,List.map_append,List.map_append,List.map_map,List.map_map]
      simp only [Function.comp_def,gLeft,gRight,f,glueLabels,Fin.addCases_left,Fin.addCases_right,
        List.map_cons,List.map_nil]
    have one : G.degreeIn (labelList P.vertex) y ≤ 1 := by
      change G.degreeIn (labelList P.vertex) y ≤ ([mid] : List (Fin n)).length
      apply degree_count_of_bounded_cover
        ((List.nodup_finRange 3).map _ (fun _ _ h eq => h (P.injective eq)))
      intro z hz yz
      obtain ⟨j,_,rfl⟩ := List.mem_map.mp hz
      rcases (show ∀ j : Fin 3, j=0∨j=1∨j=2 by decide) j with rfl|rfl|rfl
      · exact (uStop yz).elim
      · exact List.mem_singleton.mpr rfl
      · exact (wStop yz).elim
    have base := clique_contact_cap A clique h.no_six_clique outerY
    have degree := minimum_degree_nine h y
    rw [E.degree_split,shape,G.degreeIn_append,G.degreeIn_append] at degree
    have zero : G.degreeIn [y] y=0 := by simp [Graph.degreeIn,G.loopless]
    have atLeastFour : 4≤G.degreeIn E.out y := by omega
    apply four_neighbours_layers_impossible h E y memY atLeastFour
    intro x reach j different touching
    obtain ⟨z,zy,d,dsmall,T,Tout⟩ := reach
    obtain ⟨V,Vout,_⟩ := push_path T.reverse (fun k => exteriorIn _ (Tout k.rev))
      zy hy (fun k => exteriorFresh _ (Tout k.rev))
    let W := V.reverse
    have Wout (k) : W.vertex k∈F.out := Vout k.rev
    have noReturn : ¬ G.Adj x mid := by
      intro xM
      have appendTo (t : Fin 3) (notMid : t≠1) (edge : G.Adj mid (P.vertex t))
          (other : Fin 5) (diff : i≠other) (last : G.Adj (P.vertex t) (c other)) : False := by
        obtain ⟨L,Lout,Lcase⟩ := push_path W (fun k => outOfClique _ (Wout k))
          xM (loc 1) (fun k => newToPath _ (Wout k) 1)
        obtain ⟨L',L'out,_⟩ := push_path L Lout edge (loc t) (fun k same => by
          rcases Lcase k with eq|⟨j,eq⟩
          · exact notMid ((P.injective (eq.symm.trans same)).symm)
          · exact newToPath _ (Wout j) t (eq.symm.trans same))
        exact absent _ (by omega) (by omega) diff yi last L' (fun k j => A.fresh _ (L'out k) j)
      by_cases same : i=a
      · exact appendTo 2 (by decide) p12 b (same.symm ▸ ab) c2
      · exact appendTo 0 (by decide) (G.symmetric p01) a same c0
    change Fin (8+1) at j
    induction j using Fin.addCases with
    | left t =>
      rw [gLeft] at touching
      by_cases eq : f t=mid
      · exact noReturn (eq ▸ touching)
      · exact short_ear_positive_path_closed A P F loc ab c0 c2 absent W Wout yM
          (by omega) (by omega) t eq touching
    | right t => exact different (gRight t)
  have center : mid ∈ labelList f := List.mem_map.mpr ⟨Fin.natAdd 5 (1 : Fin 3), List.mem_finRange _,
    Fin.addCases_right ..⟩
  exact short_ear_layers_impossible h F (by decide) (by decide) mid center
    (short_layers_closed A P F loc ab c0 c2 absent middleOnly)

theorem fiveClique_has_five_or_six_ear {G : Graph n} {c : Fin 5 → Fin n}
    (A : AttachmentFrame c) (h : MinimalDensityCounterexample G)
    (clique : ∀ i j, i ≠ j → G.Adj (c i) (c j)) :
    A.HasEarPath G 3 ∨ A.HasEarPath G 4 := by
  apply Classical.byContradiction
  intro neither
  have noFive : ¬ A.HasEarPath G 3 := fun e => neither (.inl e)
  have noSix : ¬ A.HasEarPath G 4 := fun e => neither (.inr e)
  exact neither ((fiveClique_has_short_ear A h clique).resolve_left
    (fiveClique_no_four_ear A h clique noFive noSix))

#print axioms fiveClique_has_five_or_six_ear

end RamseyC11
end

section
namespace RamseyC11.CliqueProfiles

open RamseyC9

abbrev Profile (m : Nat) := List (Fin m)

noncomputable def externalProfile {G : Graph n} (f : Fin m → Fin n) (x : Fin n) : Profile m := by
  classical exact (List.finRange m).filter (fun i => decide (G.Adj x (f i)))

theorem externalProfile_mem {G : Graph n} (f : Fin m → Fin n) (x : Fin n) (i : Fin m) :
    i ∈ externalProfile (G := G) f x ↔ G.Adj x (f i) := by
  classical simp [externalProfile]

theorem externalProfile_length {G : Graph n} (f : Fin m → Fin n) (x : Fin n) :
    (externalProfile (G := G) f x).length = G.degreeIn (labelList f) x := by
  classical
  unfold externalProfile Graph.degreeIn labelList
  rw [List.countP_map,List.countP_eq_length_filter]
  rfl

structure ProfileRules (m : Nat) where
  allowed : List (Profile m)
  blocked : Profile m → Profile m → Nat → Bool

structure ProfileSound {G : Graph n} {f : Fin m → Fin n}
    (F : AttachmentFrame f) (rules : ProfileRules m) : Prop where
  admitted : ∀ x ∈ F.out, externalProfile (G := G) f x ∈ rules.allowed
  block {x y : Fin n} {d : Nat} : d ≤ 2 → G.HasPathIn d x y F.out →
    rules.blocked (externalProfile (G := G) f x) (externalProfile (G := G) f y) d = true → False
  blockMarked {x y : Fin n} {d : Nat} (first last : Profile m) : d ≤ 2 → G.HasPathIn d x y F.out →
    (∀ i ∈ first, G.Adj x (f i)) → (∀ j ∈ last, G.Adj y (f j)) →
      rules.blocked first last d = true → False

def profileCap (ps : List (Profile m)) : Nat := (ps.map List.length).foldr max 0

theorem profileCap_ge {ps : List (Profile m)} {p : Profile m} (mem : p ∈ ps) :
    p.length ≤ profileCap ps := by
  induction ps with
  | nil => simp at mem
  | cons a as ih =>
    simp only [profileCap,List.map_cons,List.foldr_cons]
    rcases List.mem_cons.mp mem with rfl | e
    · exact Nat.le_max_left _ _
    · exact Nat.le_trans (ih e) (Nat.le_max_right _ _)

def separated (rules : ProfileRules m) (i j : Fin m) : Bool :=
  (rules.allowed.all (fun P => !(P.contains i && P.contains j))) &&
    rules.blocked [i] [j] 1 && rules.blocked [i] [j] 2

def capAt (rules : ProfileRules m) (i : Fin m) : Nat :=
  profileCap (rules.allowed.filter (fun p => p.contains i))

theorem separation_of_close_neighbourhoods {G : Graph n} {f : Fin m → Fin n}
    {F : AttachmentFrame f} {rules : ProfileRules m} (sound : ProfileSound (G := G) F rules)
    {i j : Fin m} (sep : separated rules i j = true)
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

theorem exists_label_neighbour {G : Graph n} {f : Fin m → Fin n}
    (F : AttachmentFrame f) (degree : ∀ v, 9 ≤ G.degreeIn (List.finRange n) v)
    {i : Fin m} (small : G.degreeIn (labelList f) (f i) ≤ 8) :
    ∃ x ∈ F.out, G.Adj x (f i) := by
  have d := degree (f i)
  rw [F.degree_split] at d
  obtain ⟨x,hx,e,_⟩ := G.neighbour_outside_given_list F.nodup [] (x := f i) (by
    change 0 < G.degreeIn F.out (f i)
    omega)
  exact ⟨x,hx,G.symmetric e⟩

theorem no_neighbourhood_size_case {G : Graph n} {f : Fin m → Fin n}
    (F : AttachmentFrame f) (hi : n ≤ 41) (degree : ∀ v, 9 ≤ G.degreeIn (List.finRange n) v)
    {rules : ProfileRules m} (sound : ProfileSound (G := G) F rules)
    (labels : List (Fin m)) (nd : labels.Nodup)
    (separates : ∀ i ∈ labels, ∀ j ∈ labels, i ≠ j → separated rules i j = true)
    (required : ∀ i ∈ labels, G.degreeIn (labelList f) (f i) ≤ 8)
    (large : 41-m < (labels.map (fun i => 10-capAt rules i)).sum) : False := by
  classical
  let B (i : Fin m) := F.out.filter (fun z =>
    decide (∃ x ∈ F.out, G.Adj x (f i) ∧ (z = x ∨ G.Adj x z)))
  have big (i : Fin m) (hi : i∈labels) : 10-capAt rules i ≤ (B i).length := by
    obtain ⟨x,hx,xi⟩ := exists_label_neighbour F degree (required i hi)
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
  have sep (i : Fin m) (hi : i ∈ labels) (j : Fin m) (hj : j ∈ labels)
      (ij : i ≠ j) (z : Fin n) (zi : z ∈ B i) : z ∉ B j := by
    intro zj
    have h := List.mem_filter.mp zi
    obtain ⟨x,hx,xi,xz⟩ := of_decide_eq_true h.2
    obtain ⟨y,hy,yj,yz⟩ := of_decide_eq_true (List.mem_filter.mp zj).2
    exact separation_of_close_neighbourhoods sound (separates i hi j hj ij)
      hx hy xi yj z h.1 xz yz
  have total := length_disjoint_bubbles nd B (fun _ _ => F.nodup.filter _)
    (fun _ _ _ h => (List.mem_filter.mp h).1) sep
  have atLeast := sum_le_pointwise labels (fun i => 10-capAt rules i) (fun i => (B i).length)
    big
  have size := F.size
  omega


def neighbourCap (rules : ProfileRules m) (P : Profile m) : Nat :=
  profileCap (rules.allowed.filter (fun Q => !rules.blocked P Q 1))

def profileDeficit (rules : ProfileRules m) (P : Profile m) : Nat :=
  let cap := profileCap rules.allowed
  cap - P.length + (9 - P.length) * (cap - neighbourCap rules P)

def minDeficitAt (rules : ProfileRules m) (i : Fin m) : Nat :=
  ((rules.allowed.filter (fun P => P.contains i)).map (profileDeficit rules)).foldr min 100

theorem minDeficitAt_le {rules : ProfileRules m} {i : Fin m} {P : Profile m}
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

theorem no_deficit_case {G : Graph n} {f : Fin m → Fin n}
    (F : AttachmentFrame f)
    (degree : ∀ v, 9 ≤ G.degreeIn (List.finRange n) v)
    (need : incidentFloor n m ≤ G.edgeCountIn (labelList f) + F.cut G)
    (edges : Nat) (coreCap : G.edgeCountIn (labelList f) ≤ edges)
    {rules : ProfileRules m} (sound : ProfileSound (G := G) F rules)
    (labels : List (Fin m)) (nd : labels.Nodup)
    (separates : ∀ i ∈ labels, ∀ j ∈ labels, i ≠ j → separated rules i j = true)
    (required : ∀ i ∈ labels, G.degreeIn (labelList f) (f i) ≤ 8)
    (test : edges + profileCap rules.allowed * F.out.length <
      incidentFloor n m + (labels.map (minDeficitAt rules)).sum) :
    False := by
  classical
  let cap := profileCap rules.allowed
  let R := F.out
  let P (x : Fin n) := externalProfile (G := G) f x
  let score (x : Fin n) := cap - (P x).length
  have rowCap (x : Fin n) (hx : x ∈ R) : (P x).length ≤ cap := profileCap_ge (sound.admitted x hx)
  have contacts (i : Fin m) (hi : i∈labels) := exists_label_neighbour F degree (required i hi)
  let x (i : Fin m) := if hi : i∈labels then Classical.choose (contacts i hi) else f i
  have xdata (i : Fin m) (hi : i∈labels) : x i ∈ R ∧ G.Adj (x i) (f i) := by
    dsimp only [x]
    rw [dite_eq_left hi]
    exact Classical.choose_spec (contacts i hi)
  let N (i : Fin m) := R.filter (fun z => decide (G.Adj (x i) z))
  let B (i : Fin m) := x i :: N i
  have lower (i : Fin m) (hi : i∈labels) : minDeficitAt rules i ≤ ((B i).map score).sum := by
    have h := xdata i hi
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
    change 9 ≤ G.degreeIn R (x i) + (P (x i)).length at deg
    have len : (N i).length = G.degreeIn R (x i) := by simp [N,Graph.degreeIn,List.countP_eq_length_filter]
    have grow := Nat.mul_le_mul_left (cap-neighbourCap rules (P (x i)))
      (show 9-(P (x i)).length ≤ (N i).length by omega)
    simp only [B,List.map_cons,List.sum_cons]
    change minDeficitAt rules i ≤ score (x i) + ((N i).map score).sum
    change minDeficitAt rules i ≤ score (x i) + (9-(P (x i)).length)*(cap-neighbourCap rules (P (x i))) at low
    rw [Nat.mul_comm (9-(P (x i)).length)] at low
    omega
  have ndB (i : Fin m) : (B i).Nodup := List.nodup_cons.mpr
    ⟨fun h => G.loopless _ (of_decide_eq_true (List.mem_filter.mp h).2), F.nodup.filter _⟩
  have be (i : Fin m) (z : Fin n) : z ∈ B i ↔ z = x i ∨ z ∈ R ∧ G.Adj (x i) z := by
    simp [B,N]
  have sub (i : Fin m) (hi : i∈labels) : B i ⊆ R := fun z h =>
    ((be i z).mp h).elim (· ▸ (xdata i hi).1) And.left
  have sep (i : Fin m) (hi : i ∈ labels) (j : Fin m) (hj : j ∈ labels) (ij : i ≠ j)
      (z : Fin n) (zi : z ∈ B i) : z ∉ B j := by
    intro zj
    have a := xdata i hi
    have b := xdata j hj
    exact separation_of_close_neighbourhoods sound (separates i hi j hj ij) a.1 b.1 a.2 b.2 z
      (sub i hi zi) (((be i z).mp zi).imp_right And.right) (((be j z).mp zj).imp_right And.right)
  have scoreSum := sum_disjoint_bubbles nd B score (fun i _ => ndB i)
    sub sep
  have deficit := sum_le_pointwise labels (minDeficitAt rules) (fun i => ((B i).map score).sum)
    lower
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
  change edges + cap * R.length < incidentFloor n m + (labels.map (minDeficitAt rules)).sum at test
  omega

end RamseyC11.CliqueProfiles
end
