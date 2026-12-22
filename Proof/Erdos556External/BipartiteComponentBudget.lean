module
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Rat.Lemmas
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Christian Hissibini. The disconnected part of the GRS numerical
composition. Count complete bipartite components by their true two
side budgets, retaining the orientation of the two sides. -/
namespace Erdos556External.BipartiteComponentBudget

open scoped BigOperators
set_option autoImplicit false
universe u

def bound (c a b : ℚ) : ℚ :=
  if a≤c then a*b else if a≤2*c then c*b else c*(a+b-2*c)

private theorem two_terms {I : Type u} (T : Finset I) (f : I → ℚ) {i j : I}
    (hi : i ∈ T) (hj : j ∈ T) (different : i ≠ j)
    (nonneg : ∀ k ∈ T, 0≤f k) : f i+f j≤∑ k ∈ T,f k := by
  classical
  have inErase : j ∈ T.erase i := Finset.mem_erase.2 ⟨different.symm,hj⟩
  have dominates := Finset.single_le_sum
    (fun k (hk : k ∈ T.erase i) => nonneg k (Finset.mem_of_mem_erase hk)) inErase
  have whole := Finset.sum_erase_add T f hi
  linarith

/-- The sharp rectangular envelope uses the two global side totals.
Each small complete component contributes its product of side sizes. -/
theorem rectangles {I : Type u} (T : Finset I) (x y : I → ℚ) {c a b : ℚ}
    (hc : 0≤c) (ha : 0≤a) (ordered : a≤b)
    (nonneg : ∀ i ∈ T, 0≤x i ∧ 0≤y i)
    (xMass : (∑ i ∈ T,x i)≤a) (yMass : (∑ i ∈ T,y i)≤b)
    (smallSide : ∀ i ∈ T,x i≤c ∨ y i≤c) :
    (∑ i ∈ T,x i*y i) ≤ bound c a b := by
  classical
  have hb : 0≤b := ha.trans ordered
  have xAt (i : I) (hi : i ∈ T) : x i≤a :=
    (Finset.single_le_sum (fun j hj => (nonneg j hj).1) hi).trans xMass
  by_cases aSmall : a≤c
  · rw [bound,if_pos aSmall]
    calc
      _ ≤ ∑ i ∈ T,a*y i :=
        Finset.sum_le_sum (fun i hi => mul_le_mul_of_nonneg_right (xAt i hi) (nonneg i hi).2)
      _ = a*(∑ i ∈ T,y i) := by rw [Finset.mul_sum]
      _ ≤ _ := mul_le_mul_of_nonneg_left yMass ha
  rw [bound,if_neg aSmall]
  have smaller : (∑ i ∈ T,x i*y i) ≤ c*b →
      (∑ i ∈ T,x i*y i) ≤ if a≤2*c then c*b else c*(a+b-2*c) := by
    intro base
    split
    · exact base
    · have h : b≤a+b-2*c := by linarith
      exact base.trans (mul_le_mul_of_nonneg_left h hc)
  by_cases xAll : ∀ i ∈ T,x i≤c
  · apply smaller
    calc
      _ ≤ ∑ i ∈ T,c*y i :=
        Finset.sum_le_sum (fun i hi => mul_le_mul_of_nonneg_right (xAll i hi) (nonneg i hi).2)
      _ = c*(∑ i ∈ T,y i) := by rw [Finset.mul_sum]
      _ ≤ _ := mul_le_mul_of_nonneg_left yMass hc
  by_cases yAll : ∀ i ∈ T,y i≤c
  · apply smaller
    calc
      _ ≤ ∑ i ∈ T,c*x i :=
        Finset.sum_le_sum (fun i hi => by
          calc
            x i*y i ≤ x i*c := mul_le_mul_of_nonneg_left (yAll i hi) (nonneg i hi).1
            _ = c*x i := mul_comm _ _)
      _ = c*(∑ i ∈ T,x i) := by rw [Finset.mul_sum]
      _ ≤ c*b := mul_le_mul_of_nonneg_left (xMass.trans ordered) hc
  obtain ⟨i,failedX⟩ := Classical.not_forall.mp xAll
  obtain ⟨j,failedY⟩ := Classical.not_forall.mp yAll
  obtain ⟨hi,notX⟩ := Classical.not_imp.mp failedX
  obtain ⟨hj,notY⟩ := Classical.not_imp.mp failedY
  have largeX : c<x i := lt_of_not_ge notX
  have largeY : c<y j := lt_of_not_ge notY
  have smallY : y i≤c := (smallSide i hi).resolve_left (not_le_of_gt largeX)
  have smallX : x j≤c := (smallSide j hj).resolve_right (not_le_of_gt largeY)
  have different : i≠j := fun same => (not_le_of_gt largeY) (same ▸ smallY)
  by_cases aMiddle : a≤2*c
  · rw [if_pos aMiddle]
    let f (k : I) := (c-x k)*y k
    have rest (k : I) (hk : k ∈ T.erase i) : 0≤f k := by
      have pair := two_terms T x hi (Finset.mem_of_mem_erase hk) (Finset.mem_erase.1 hk).1.symm
        (fun k inside => (nonneg k inside).1)
      have below : x k≤c := by linarith
      exact mul_nonneg (sub_nonneg.2 below) (nonneg k (Finset.mem_of_mem_erase hk)).2
    have balance : 0≤f i+f j := by
      have sides := two_terms T x hi hj different (fun k inside => (nonneg k inside).1)
      have loss : x i-c≤c-x j := by linarith
      have atI := mul_le_mul_of_nonneg_right loss (nonneg i hi).2
      have atJ := mul_le_mul_of_nonneg_left (show y i≤y j by linarith) (sub_nonneg.2 smallX)
      dsimp only [f]
      linarith only [atI,atJ]
    have joins := Finset.sum_erase_add T f hi
    have nonnegSum : 0≤∑ k ∈ T,f k := by
      have paid := Finset.single_le_sum rest (Finset.mem_erase.2 ⟨different.symm,hj⟩)
      linarith only [joins,paid,balance]
    have expanded : (∑ k ∈ T,f k) = c*(∑ k ∈ T,y k)-(∑ k ∈ T,x k*y k) := by
      simp only [f,sub_mul,Finset.sum_sub_distrib,Finset.mul_sum]
    have cap := mul_le_mul_of_nonneg_left yMass hc
    linarith only [nonnegSum,expanded,cap]
  rw [if_neg aMiddle]
  let f (k : I) := c*(x k+y k)-x k*y k
  have atLeastZero (k : I) (hk : k ∈ T) : 0≤f k := by
    rcases smallSide k hk with xSmall | ySmall
    · have positive := mul_nonneg (sub_nonneg.2 xSmall) (nonneg k hk).2
      have other := mul_nonneg hc (nonneg k hk).1
      dsimp only [f]
      linarith only [positive,other]
    · have positive := mul_nonneg (sub_nonneg.2 ySmall) (nonneg k hk).1
      have other := mul_nonneg hc (nonneg k hk).2
      dsimp only [f]
      linarith only [positive,other]
  have leftStock : c^2≤f i := by
    have product := mul_nonneg (sub_nonneg.2 largeX.le) (sub_nonneg.2 smallY)
    dsimp only [f]
    linarith only [product]
  have rightStock : c^2≤f j := by
    have product := mul_nonneg (sub_nonneg.2 largeY.le) (sub_nonneg.2 smallX)
    dsimp only [f]
    linarith only [product]
  have payment := two_terms T f hi hj different atLeastZero
  have expanded : (∑ k ∈ T,f k) =
      c*((∑ k ∈ T,x k)+(∑ k ∈ T,y k))-(∑ k ∈ T,x k*y k) := by
    simp only [f,mul_add,Finset.sum_sub_distrib,Finset.sum_add_distrib,Finset.mul_sum]
  have cap := mul_le_mul_of_nonneg_left (add_le_add xMass yMass) hc
  linarith only [leftStock,rightStock,payment,expanded,cap]

private def orderedSlices (c a b : ℚ) (which : Bool) : ℚ × ℚ :=
  if a≤c then
    if which then (a,b) else (0,0)
  else if a≤2*c then
    if which then (c,b) else (0,0)
  else
    if which then (a-c,c) else (c,b-c)

private theorem ordered_slices_spec {c a b : ℚ} (hc : 0≤c) (ha : 0≤a) (ordered : a≤b) :
    (∀ which : Bool,
      0≤(orderedSlices c a b which).1 ∧ 0≤(orderedSlices c a b which).2 ∧
        ((orderedSlices c a b which).1≤c ∨ (orderedSlices c a b which).2≤c)) ∧
    (∑ which : Bool,(orderedSlices c a b which).1) ≤ a ∧
    (∑ which : Bool,(orderedSlices c a b which).2) ≤ b ∧
    (∑ which : Bool,(orderedSlices c a b which).1*(orderedSlices c a b which).2) = bound c a b := by
  have hb : 0≤b := ha.trans ordered
  by_cases small : a≤c
  · refine ⟨?_,?_,?_,?_⟩
    · intro which
      cases which <;> simp [orderedSlices,small,hc,ha,hb]
    · simp [orderedSlices,small,Fintype.sum_bool]
    · simp [orderedSlices,small,Fintype.sum_bool]
    · simp [orderedSlices,bound,small,Fintype.sum_bool]
  by_cases middle : a≤2*c
  · refine ⟨?_,?_,?_,?_⟩
    · intro which
      cases which <;> simp [orderedSlices,small,middle,hc,hb]
    · simpa [orderedSlices,small,middle,Fintype.sum_bool] using (le_of_lt (lt_of_not_ge small))
    · simp [orderedSlices,small,middle,Fintype.sum_bool]
    · simp [orderedSlices,bound,small,middle,Fintype.sum_bool]
  have aLower : 0≤a-c := by linarith
  have bLower : 0≤b-c := by linarith
  refine ⟨?_,?_,?_,?_⟩
  · intro which
    cases which <;> simp [orderedSlices,small,middle,hc,aLower,bLower]
  · simp [orderedSlices,small,middle,Fintype.sum_bool] <;> linarith
  · simp [orderedSlices,small,middle,Fintype.sum_bool] <;> linarith
  · simp [orderedSlices,bound,small,middle,Fintype.sum_bool] <;> ring

private def slices (c a b : ℚ) (which : Bool) : ℚ × ℚ :=
  if a≤b then orderedSlices c a b which else (orderedSlices c b a which).swap

private theorem slices_spec {c a b : ℚ} (hc : 0≤c) (ha : 0≤a) (hb : 0≤b) :
    (∀ which : Bool,
      0≤(slices c a b which).1 ∧ 0≤(slices c a b which).2 ∧
        ((slices c a b which).1≤c ∨ (slices c a b which).2≤c)) ∧
    (∑ which : Bool,(slices c a b which).1) ≤ a ∧
    (∑ which : Bool,(slices c a b which).2) ≤ b ∧
    (∑ which : Bool,(slices c a b which).1*(slices c a b which).2) =
      bound c (min a b) (max a b) := by
  by_cases ordered : a≤b
  · simpa [slices,ordered,min_eq_left ordered,max_eq_right ordered] using ordered_slices_spec hc ha ordered
  have reverse : b≤a := le_of_lt (lt_of_not_ge ordered)
  obtain ⟨each,xMass,yMass,value⟩ := ordered_slices_spec hc hb reverse
  simp only [slices,if_neg ordered,Prod.fst_swap,Prod.snd_swap,min_eq_right reverse,max_eq_left reverse]
  refine ⟨fun q => ⟨(each q).2.1,(each q).1,(each q).2.2.symm⟩,yMass,xMass,?_⟩
  simpa only [mul_comm] using value

/-- Compose the exact envelope over components whose two sides may have
different relative sizes. Each interior envelope uses at most two rectangles. -/
theorem components {I : Type u} (T : Finset I) (x y : I → ℚ) {c a b : ℚ}
    (hc : 0≤c) (ha : 0≤a) (ordered : a≤b)
    (nonneg : ∀ i ∈ T, 0≤x i ∧ 0≤y i)
    (xMass : (∑ i ∈ T,x i)≤a) (yMass : (∑ i ∈ T,y i)≤b) :
    (∑ i ∈ T,bound c (min (x i) (y i)) (max (x i) (y i))) ≤ bound c a b := by
  classical
  let R := T ×ˢ (Finset.univ : Finset Bool)
  let u (p : I × Bool) := (slices c (x p.1) (y p.1) p.2).1
  let v (p : I × Bool) := (slices c (x p.1) (y p.1) p.2).2
  have data (i : I) (hi : i ∈ T) := slices_spec hc (nonneg i hi).1 (nonneg i hi).2
  have first : (∑ p ∈ R,u p) ≤ a := by
    calc
      _ = ∑ i ∈ T,∑ q : Bool,u (i,q) := by dsimp only [R]; rw [Finset.sum_product]
      _ ≤ ∑ i ∈ T,x i := Finset.sum_le_sum (fun i hi => (data i hi).2.1)
      _ ≤ _ := xMass
  have second : (∑ p ∈ R,v p) ≤ b := by
    calc
      _ = ∑ i ∈ T,∑ q : Bool,v (i,q) := by dsimp only [R]; rw [Finset.sum_product]
      _ ≤ ∑ i ∈ T,y i := Finset.sum_le_sum (fun i hi => (data i hi).2.2.1)
      _ ≤ _ := yMass
  have qData (p : I × Bool) (hp : p∈R) :
      0≤u p ∧ 0≤v p ∧ (u p≤c ∨ v p≤c) :=
    (data p.1 (Finset.mem_product.1 hp).1).1 p.2
  have envelope := rectangles R u v hc ha ordered
    (fun p hp => ⟨(qData p hp).1,(qData p hp).2.1⟩) first second (fun p hp => (qData p hp).2.2)
  have value : (∑ p ∈ R,u p*v p) =
      ∑ i ∈ T,bound c (min (x i) (y i)) (max (x i) (y i)) := by
    dsimp only [R]
    rw [Finset.sum_product]
    exact Finset.sum_congr rfl (fun i hi => (data i hi).2.2.2)
  rwa [value] at envelope

#check rectangles
#check components
#print axioms rectangles
#print axioms components

end Erdos556External.BipartiteComponentBudget
