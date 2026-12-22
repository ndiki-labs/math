module
public meta import Lean.PrivateName
import all C8BipartiteClosure

/-! Christian Hissibini, private. The same four-by-three rectangle budget
at arbitrary minimum degree. -/
namespace Erdos556External.C8RectangleCap
open RamseyC9 ExteriorBlockReduction C8BipartiteTriples C8BipartiteRectangle
open scoped Classical BigOperators
set_option autoImplicit false
set_option maxHeartbeats 3000000

macro "c8BudgetFact%" name:ident : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `C8BipartiteBudget name.getId))

private noncomputable abbrev cross {n : Nat} (G : Graph n) (X Y : Finset (Fin n)) :=
  (c8BudgetFact% Erdos556External.C8BipartiteBudget.cross) G X Y
private theorem cross_symm {n : Nat} (G : Graph n) (X Y : Finset (Fin n)) : cross G X Y=cross G Y X :=
  (c8BudgetFact% Erdos556External.C8BipartiteBudget.cross_symm) G X Y
private theorem cross_split {n : Nat} (G : Graph n) (X Y T : Finset (Fin n)) (included : T⊆Y) :
    cross G X Y=cross G X T+cross G X (Y\T) :=
  (c8BudgetFact% Erdos556External.C8BipartiteBudget.cross_split) G X Y T included
private theorem cross_le {n c : Nat} (G : Graph n) (X Y : Finset (Fin n))
    (upper : ∀ y∈Y,(neighbors G X y).card≤c) : cross G X Y≤Y.card*c :=
  (c8BudgetFact% Erdos556External.C8BipartiteBudget.cross_le) G X Y upper

def bound (l b a : Nat) : Nat := 3*a + (b-3)*(l-a) + max (2*(l-a)) (b-3)

theorem edge_bound {n : Nat} (G : Graph n) (L R T : Finset (Fin n))
    (apart : Disjoint L R) (cover : L∪R=Finset.univ)
    (left : ∀ x∈L,∀ y∈L,¬G.Adj x y) (right : ∀ x∈R,∀ y∈R,¬G.Adj x y)
    (insideT : T⊆R) (three : T.card=3) (wide : 4≤(common G L T).card)
    (absent : ¬ContainsExact G 8) : G.edgeCount≤bound L.card R.card (common G L T).card := by
  classical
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
  have smallD (y : Fin n) (yd : y∈D) : (neighbors G A y).card=1 := by
    obtain ⟨hy,reach⟩ := Finset.mem_filter.mp yd
    obtain ⟨yr,yt⟩ := Finset.mem_sdiff.mp hy
    have cap := at_most_one G L R A T apart inL insideT wide three rectangle absent yr yt
    obtain ⟨x,xa,edge⟩ := reach
    have pos : 0<(neighbors G A y).card := Finset.card_pos.mpr ⟨x,Finset.mem_filter.mpr ⟨xa,edge⟩⟩
    omega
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
  have eCharge : G.edgeCount+D.card*C.card≤3*A.card+2*C.card+D.card+(R.card-3)*K.card := by omega
  have leftover : 2*C.card+D.card≤D.card*C.card+max (2*K.card) (R.card-3) := by
    by_cases empty : C.card=0
    · have dd : D.card≤R.card-3 := by omega
      have pay := Nat.le_max_right (2*K.card) (R.card-3)
      simp only [empty,Nat.mul_zero,Nat.zero_add]
      omega
    have dc := Nat.mul_le_mul_left D.card (show 1≤C.card by omega)
    rw [Nat.mul_one] at dc
    have cc := Nat.le_max_left (2*K.card) (R.card-3)
    omega
  have kSize : K.card=L.card-A.card := by omega
  change G.edgeCount≤3*A.card+(R.card-3)*(L.card-A.card)+max (2*(L.card-A.card)) (R.card-3)
  rw [←kSize]
  omega

#print axioms edge_bound
end Erdos556External.C8RectangleCap
