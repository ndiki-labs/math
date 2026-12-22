module
import all C8BipartiteRectangle

/-! Christian Hissibini, private. Account for the actual edges of the
recruited complete four-by-three rectangle and its exterior. -/
namespace Erdos556External.C8BipartiteBudget
open RamseyC9 ExteriorBlockReduction C8BipartiteNumbers C8BipartiteTriples C8BipartiteRectangle
open scoped Classical BigOperators
set_option autoImplicit false
set_option maxHeartbeats 4000000

private noncomputable def cross {n : Nat} (G : Graph n) (X Y : Finset (Fin n)) : Nat :=
  ∑ y∈Y,(neighbors G X y).card

private theorem cross_symm {n : Nat} (G : Graph n) (X Y : Finset (Fin n)) :
    cross G X Y=cross G Y X := by
  simp only [cross,neighbors_count,←sum_as_list]
  exact CutEdgeBudget.cross_symmetric G Y.toList X.toList

private theorem cross_split {n : Nat} (G : Graph n) (X Y T : Finset (Fin n))
    (included : T⊆Y) : cross G X Y=cross G X T+cross G X (Y\T) := by
  have apart : Disjoint (Y\T) T :=
    Finset.disjoint_left.mpr (fun _ left right=>(Finset.mem_sdiff.mp left).2 right)
  have ledger := Finset.sum_union (f:=fun y=>(neighbors G X y).card) apart
  rw [Finset.sdiff_union_of_subset included] at ledger
  exact ledger.trans (Nat.add_comm _ _)

private theorem cross_le {n c : Nat} (G : Graph n) (X Y : Finset (Fin n))
    (bound : ∀ y∈Y,(neighbors G X y).card≤c) : cross G X Y≤Y.card*c := by
  simpa only [cross,Finset.sum_const,Nat.nsmul_eq_mul] using
    Finset.sum_le_sum (s:=Y) (g:=fun _=>c) bound

private theorem cross_ge {n c : Nat} (G : Graph n) (X Y : Finset (Fin n))
    (bound : ∀ y∈Y,c≤(neighbors G X y).card) : Y.card*c≤cross G X Y := by
  simpa only [cross,Finset.sum_const,Nat.nsmul_eq_mul] using
    Finset.sum_le_sum (s:=Y) (f:=fun _=>c) bound

private theorem edge_from_left {n : Nat} (G : Graph n) (L R : Finset (Fin n))
    (cover : L∪R=Finset.univ) (left : ∀ x∈L,∀ y∈L,¬G.Adj x y)
    {x y : Fin n} (xl : x∈L) (edge : G.Adj x y) : y∈R := by
  have hit : y∈L∪R := cover.symm ▸ Finset.mem_univ _
  exact (Finset.mem_union.mp hit).resolve_left (fun hy=>left x xl y hy edge)

theorem contains {n : Nat} (G : Graph n) (L R T : Finset (Fin n))
    (apart : Disjoint L R) (cover : L∪R=Finset.univ)
    (left : ∀ x∈L,∀ y∈L,¬G.Adj x y) (right : ∀ x∈R,∀ y∈R,¬G.Adj x y)
    (floor : ∀ x,5≤G.degreeIn (List.finRange n) x)
    (possible : feasible L.card R.card) (density : target L.card R.card≤G.edgeCount)
    (insideT : T⊆R) (three : T.card=3) (wide : 4≤(common G L T).card) :
    ContainsExact G 8 := by
  classical
  by_contra absent
  let A := common G L T
  let K := L\A
  let C := K.filter (fun x=>∃ r∈T,G.Adj x r)
  let E := K\C
  let H := R\T
  let D := H.filter (fun y=>∃ x∈A,G.Adj y x)
  let O := H\D
  have inL : A⊆L := Finset.filter_subset _ _
  have cIn : C⊆K := Finset.filter_subset _ _
  have dIn : D⊆H := Finset.filter_subset _ _
  have rectangle (x : Fin n) (xa : x∈A) (r : Fin n) (rt : r∈T) : G.Adj x r :=
    (Finset.mem_filter.mp xa).2 r rt
  have splitL : K.card+A.card=L.card := by
    rw [Finset.card_sdiff_of_subset inL]
    have cap := Finset.card_le_card inL
    omega
  have splitK : E.card+C.card=K.card := by
    rw [Finset.card_sdiff_of_subset cIn]
    have cap := Finset.card_le_card cIn
    omega
  have splitR : H.card+3=R.card := by
    rw [Finset.card_sdiff_of_subset insideT,three]
    have cap := Finset.card_le_card insideT
    omega
  have splitH : O.card+D.card=H.card := by
    rw [Finset.card_sdiff_of_subset dIn]
    have cap := Finset.card_le_card dIn
    omega
  have everyR (r : Fin n) (hr : r∈R) : 5≤(neighbors G L r).card := by
    have cover' : R∪L=Finset.univ := (Finset.union_comm _ _).trans cover
    exact (floor r).trans_eq
      (degree_into G L r (fun y e=>edge_from_left G R L cover' right hr e)).symm
  have everyL (x : Fin n) (hx : x∈L) : 5≤(neighbors G R x).card :=
    (floor x).trans_eq (degree_into G R x (fun y e=>edge_from_left G L R cover left hx e)).symm
  have smallD (y : Fin n) (yd : y∈D) : (neighbors G A y).card=1 := by
    obtain ⟨hy,reach⟩ := Finset.mem_filter.mp yd
    obtain ⟨yr,yt⟩ := Finset.mem_sdiff.mp hy
    have cap := at_most_one G L R A T apart inL insideT wide three rectangle absent yr yt
    obtain ⟨x,xa,edge⟩ := reach
    have pos : 0<(neighbors G A y).card := Finset.card_pos.mpr ⟨x,Finset.mem_filter.mpr ⟨xa,edge⟩⟩
    omega
  have dCard : cross G A D=D.card := by
    unfold cross
    calc
      _ = ∑ _y∈D, (1:Nat) := Finset.sum_congr rfl (fun y hit=>smallD y hit)
      _ = _ := (Finset.card_eq_sum_ones D).symm
  have toD (x : Fin n) (hx : x∈A) : 2≤(neighbors G D x).card := by
    have included : neighbors G R x⊆T∪neighbors G D x := by
      intro y hit
      obtain ⟨yr,xy⟩ := Finset.mem_filter.mp hit
      by_cases yt : y∈T
      · exact Finset.mem_union_left _ yt
      have finD : y∈D := Finset.mem_filter.mpr
        ⟨Finset.mem_sdiff.mpr ⟨yr,yt⟩,⟨x,hx,G.symmetric xy⟩⟩
      exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨finD,xy⟩)
    have cap := (Finset.card_le_card included).trans (Finset.card_union_le _ _)
    have pay := everyL x (inL hx)
    omega
  have twoA : 2*A.card≤D.card := by
    have paid := cross_ge G D A toD
    rw [cross_symm G D A,dCard,Nat.mul_comm] at paid
    exact paid
  have payT : cross G L T≤3*A.card+2*C.card := by
    rw [cross_symm G L T,cross_split G T L A inL,cross_split G T K C cIn]
    have aPay := cross_le (c:=3) G T A (fun x _=>by
      exact (Finset.card_le_card (Finset.filter_subset _ _)).trans_eq three)
    have cPay := cross_le (c:=2) G T C (fun x hx=>by
      obtain ⟨outside,_⟩ := Finset.mem_filter.mp hx
      obtain ⟨inLx,notA⟩ := Finset.mem_sdiff.mp outside
      have sub : neighbors G T x⊆T := Finset.filter_subset _ _
      by_contra! wideX
      have full : neighbors G T x=T := Finset.eq_of_subset_of_card_le sub (by omega)
      apply notA
      exact Finset.mem_filter.mpr ⟨inLx,fun y hit=>(Finset.mem_filter.mp (full.symm ▸ hit)).2⟩)
    have ePay := cross_le (c:=0) G T E (fun x hx=>by
      obtain ⟨inK,notC⟩ := Finset.mem_sdiff.mp hx
      exact (Finset.card_eq_zero.mpr (Finset.eq_empty_iff_forall_notMem.mpr (fun y hit=>
        notC (Finset.mem_filter.mpr ⟨inK,y,(Finset.mem_filter.mp hit).1,(Finset.mem_filter.mp hit).2⟩)))).le)
    change cross G T A+(cross G T C+cross G T E)≤3*A.card+2*C.card
    omega
  have rightPaid := cross_ge G L T (fun r rt=>everyR r (insideT rt))
  rw [three] at rightPaid
  change 15≤cross G L T at rightPaid
  have dRows (y : Fin n) (yd : y∈D) : neighbors G L y⊆neighbors G A y∪E := by
    obtain ⟨hy,a,ha,ya⟩ := Finset.mem_filter.mp yd
    obtain ⟨yr,yt⟩ := Finset.mem_sdiff.mp hy
    intro x hit
    obtain ⟨xl,yx⟩ := Finset.mem_filter.mp hit
    by_cases xa : x∈A
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨xa,yx⟩)
    have xk : x∈K := Finset.mem_sdiff.mpr ⟨xl,xa⟩
    have xc : x∉C := by
      intro xc
      obtain ⟨r,hr,xr⟩ := (Finset.mem_filter.mp xc).2
      exact separated G L R A T apart inL insideT wide three rectangle absent xl xa yr yt ha hr xr
        (G.symmetric ya) (G.symmetric yx)
    exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨xk,xc⟩)
  have perD (y : Fin n) (yd : y∈D) : (neighbors G L y).card≤1+E.card := by
    have pay := (Finset.card_le_card (dRows y yd)).trans (Finset.card_union_le _ _)
    rw [smallD y yd] at pay
    exact pay
  have payD := cross_le G L D perD
  have payO : cross G L O≤O.card*K.card := by
    apply cross_le G L O
    intro y yo
    obtain ⟨inH,notD⟩ := Finset.mem_sdiff.mp yo
    apply Finset.card_le_card
    intro x hit
    obtain ⟨xl,yx⟩ := Finset.mem_filter.mp hit
    have xa : x∉A := fun ha=>notD (Finset.mem_filter.mpr ⟨inH,x,ha,yx⟩)
    exact Finset.mem_sdiff.mpr ⟨xl,xa⟩
  have total : G.edgeCount=cross G L T+cross G L D+cross G L O := by
    rw [edge_payment G L R apart cover left right]
    change cross G L R=_
    rw [cross_split G L R T insideT,cross_split G L H D dIn]
    change cross G L T+(cross G L D+cross G L O)=_
    omega
  have totalCost :
      D.card*(1+E.card)+O.card*K.card+D.card*C.card=D.card+(R.card-3)*K.card := by
    have counting : R.card-3=D.card+O.card := by omega
    have other : K.card=E.card+C.card := by omega
    rw [counting,other]
    ring
  have paid : target L.card R.card+D.card*C.card≤
      3*A.card+2*C.card+D.card+(R.card-3)*(L.card-A.card) := by
    have kSize : K.card=L.card-A.card := by omega
    rw [←kSize]
    omega
  have rightStock : 15≤3*A.card+2*C.card := rightPaid.trans payT
  obtain ⟨lCount,rCount,aCount,cCount,dCount⟩ :=
    surviving_shape possible wide (Finset.card_le_card inL) twoA (by omega) rightStock paid
  have eCount : E.card=10 := by omega
  have oEmpty : O.card=0 := by omega
  have dTight : 121≤cross G L D := by
    change target L.card R.card≤G.edgeCount at density
    rw [lCount,rCount] at density
    change 136≤G.edgeCount at density
    rw [aCount,cCount] at payT
    rw [oEmpty,Nat.zero_mul] at payO
    omega
  have whole (y : Fin n) (yd : y∈D) : 11≤(neighbors G L y).card := by
    by_contra! miss
    have sub : ({y} : Finset (Fin n))⊆D := Finset.singleton_subset_iff.mpr yd
    have bounds := cross_le (c:=11) G L (D\{y}) (fun x hx=>by
      have limit := perD x (Finset.mem_sdiff.mp hx).1
      omega)
    have size : (D\{y}).card=10 := by rw [Finset.card_sdiff_of_subset sub,Finset.card_singleton,dCount]
    have twist := cross_split G L D {y} sub
    have single : cross G L {y}=(neighbors G L y).card := by simp [cross]
    rw [size] at bounds
    omega
  have edges (x : Fin n) (xe : x∈E) (y : Fin n) (yd : y∈D) : G.Adj x y := by
    by_contra miss
    have sub : neighbors G L y⊆neighbors G A y∪E.erase x := by
      intro z hit
      rcases Finset.mem_union.mp (dRows y yd hit) with za|ze
      · exact Finset.mem_union_left _ za
      have ne : z≠x := fun same=>miss (G.symmetric (same ▸ (Finset.mem_filter.mp hit).2))
      exact Finset.mem_union_right _ (Finset.mem_erase.mpr ⟨ne,ze⟩)
    have cap := (Finset.card_le_card sub).trans (Finset.card_union_le _ _)
    rw [smallD y yd,Finset.card_erase_of_mem xe,eCount] at cap
    have lower := whole y yd
    omega
  have sides : Disjoint E D := by
    apply Finset.disjoint_left.mpr
    intro x xe xd
    exact Finset.disjoint_left.mp apart
      (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp xe).1).1 (Finset.mem_sdiff.mp (dIn xd)).1
  exact absent (contains_of_complete G E D (by omega) (by omega) sides edges)

#print axioms contains
end Erdos556External.C8BipartiteBudget
