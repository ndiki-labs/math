module
import Mathlib.Data.Rat.Lemmas
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Christian Hissibini. The three-part cut comparison at k≥116
using the actual relaxed ramp based at 4k−3. -/
namespace Erdos556External.EvenTripleCutArithmetic
set_option autoImplicit false

private theorem large_displacement {k d : ℚ} (large : 116≤k) (far : 10*k/7≤d) :
    52*k < -3*k+427/24*d+217/4+d^2/8 := by
  have kNonneg : 0≤k := by linarith
  have squared : (10*k/7)^2≤d^2 := by
    have product := mul_nonneg (sub_nonneg.2 far) (show 0≤d+10*k/7 by linarith)
    linarith only [product]
  have shifted : 25/98*k^2-355/12*k+217/4 =
      32479/588+17405/588*(k-116)+25/98*(k-116)^2 := by ring
  have positive : 0<25/98*k^2-355/12*k+217/4 := by
    have x : 0≤k-116 := sub_nonneg.2 large
    rw [shifted]
    positivity
  linarith only [squared,far,positive]

private theorem completed_square {k d : ℚ} (large : 116≤k) :
    0<k^2-81*k+217/4+d^2/8+(427/24-k/2)*d := by
  have identity : k^2-81*k+217/4+d^2/8+(427/24-k/2)*d =
    253679/288+847/12*(k-116)+(k-116)^2/2+(d-2*k+427/6)^2/8 := by ring
  have x : 0≤k-116 := sub_nonneg.2 large
  rw [identity]
  positivity

/-- The true minimum-side bounds, upper envelope and growth are sufficient
to exclude every listed three-part edge budget. -/
theorem no_three_groups (k s j a b w T eA eB eW : ℚ)
    (large : 116≤k) (lower : 4*k-2≤s) (upper : s≤8*k-3)
    (separator : j≤26) (ordered : a≤b ∧ b≤w) (mass : a+b+w=s+2*j)
    (sideA : s/4+41/2≤a) (sideB : s/4+41/2≤b)
    (ramp : -3*k+427/24*(s-4*k)+217/4+(s-4*k)^2/8≤T-k*s)
    (linearA : a<4*k-3 → eA≤k*a) (linearB : b<4*k-3 → eB≤k*b)
    (linearW : w<4*k-3 → eW≤k*w)
    (shortA : k≤a → a≤3*k → eA≤3*k*a/2-k^2)
    (shortB : k≤b → b≤3*k → eB≤3*k*b/2-k^2)
    (shortW : k≤w → w≤3*k → eW≤3*k*w/2-k^2)
    (longW : 4*k-3≤w → eW+(k+18)*(s-w)≤T) :
    eA+eB+eW<T := by
  have kNonneg : 0≤k := by linarith
  have upperW : w≤s/2+11 := by linarith
  have smallSide : b<4*k-3 := by
    by_contra tooLarge
    have bLarge : 4*k-3≤b := le_of_not_gt tooLarge
    have wLarge : 4*k-3≤w := bLarge.trans ordered.2
    linarith
  have ea := linearA (ordered.1.trans_lt smallSide)
  have eb := linearB smallSide
  have jK : k*j≤26*k := by
    have product := mul_le_mul_of_nonneg_left separator kNonneg
    linarith only [product]
  by_cases big : 4*k-3≤w
  · have behind : s-w≥4*k-25 := by linarith
    have residue : k*(a+b)=k*(s-w)+2*(k*j) := by
      have eq : a+b=s-w+2*j := by linarith
      rw [eq]
      ring
    have gap : k*(a+b)<(k+18)*(s-w) := by
      linarith only [large,behind,jK,residue]
    linarith only [ea,eb,gap,longW big]
  let d := s-4*k
  by_cases far : 10*k/7≤d
  · have bound := large_displacement large far
    have exactMass : k*(a+b+w)=k*s+2*(k*j) := by rw [mass];ring
    have ew := linearW (lt_of_not_ge big)
    have combined : eA+eB+eW≤k*s+52*k := by
      linarith only [ea,eb,ew,exactMass,jK]
    exact combined.trans_lt (by dsimp only [d] at bound; linarith only [ramp,bound])
  have wSmall : w≤3*k := by dsimp only [d] at far; linarith only [large,upperW,far]
  have aStock : k≤a := by linarith
  have bStock : k≤b := aStock.trans ordered.1
  have wStock : k≤w := bStock.trans ordered.2
  have group :=
    add_le_add (add_le_add (shortA aStock (ordered.1.trans (ordered.2.trans wSmall)))
      (shortB bStock (ordered.2.trans wSmall))) (shortW wStock wSmall)
  have exactMass : k*(a+b+w)=k*s+2*(k*j) := by rw [mass];ring
  have upperEdges : eA+eB+eW≤3*k*s/2-3*k^2+78*k := by
    linarith only [group,exactMass,jK]
  have bound := completed_square (d := s-4*k) large
  have surplus : 3*k*s/2-3*k^2+78*k<T := by linarith only [bound,ramp]
  exact upperEdges.trans_lt surplus

#check no_three_groups
#print axioms no_three_groups

end Erdos556External.EvenTripleCutArithmetic
