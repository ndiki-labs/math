module
import all Erdos556External.OddCutOverlap188
import all C39TwoCutNumbers
import all Erdos556External.OddTwoCuts188

namespace Erdos556External.C39ShoreOverlap

open Erdos556 OddCutGeometry188 OddCutBudgetArithmetic188 OddTwoCuts188
set_option autoImplicit false

private theorem row_margin {l r o t u v x y : Nat}
    (cover : l+r+o=153) (other : r≤57) (one : o=38+u) (two : t=38+v)
    (row : l≤x+y+t) : 20-u-v≤x+y := by omega

private theorem total_margin {x y z w o t u v : Nat}
    (mass : 153≤x+y+z+w+o+t) (one : o=38+u) (two : t=38+v) (positive : 1≤u+v) :
    4*(20-u-v)≤x+y+z+w := by omega

theorem missing {c d : Fin 3} (different : c≠d) (colour : EdgeColouring 153)
    (symmetric : ∀ x y,colour x y=colour y x) (a b : Cut 153) (u v : Nat)
    (firstLeft : a.left.card≤57) (firstRight : a.right.card≤57)
    (secondLeft : b.left.card≤57) (secondRight : b.right.card≤57)
    (firstOuter : a.outside.card=38+u) (secondOuter : b.outside.card=38+v) :
    (20-u-v)^2≤(a.missing colour c).card+(b.missing colour d).card := by
  classical
  have row1 := b.row_covers a.left
  have row2 := b.row_covers a.right
  have col1 := a.row_covers b.left
  have col2 := a.row_covers b.right
  rw [Finset.inter_comm b.left a.left,Finset.inter_comm b.left a.right] at col1
  rw [Finset.inter_comm b.right a.left,Finset.inter_comm b.right a.right] at col2
  have ac := a.coverage
  have bc := b.coverage
  have sum := a.mass b
  have positive : 1≤u+v := by omega
  have result := OddCutOverlap188.from_margins
    (a.left∩b.left).card (a.left∩b.right).card (a.right∩b.left).card (a.right∩b.right).card
    (20-u-v) (row_margin ac firstRight firstOuter secondOuter row1)
    (row_margin (by rw [Nat.add_comm a.right.card a.left.card]; exact ac) firstLeft firstOuter secondOuter row2)
    (by simpa only [Nat.sub_sub,Nat.add_comm u v] using row_margin bc secondRight secondOuter firstOuter col1)
    (by
      have turned := row_margin (by rw [Nat.add_comm b.right.card b.left.card]; exact bc) secondLeft secondOuter firstOuter col2
      simpa only [Nat.sub_sub,Nat.add_comm u v] using turned)
    (total_margin sum firstOuter secondOuter positive)
  simpa only [pow_two] using result.trans (a.common_cross_edges b colour symmetric different)

theorem impossible {c d : Fin 3} {colour : EdgeColouring 153}
    {sym : ∀ x y,colour x y=colour y x} (different : c≠d)
    (a : SaturatedCut (m:=19) colour sym c) (b : SaturatedCut (m:=19) colour sym d)
    (uLo : 1≤a.excess) (uHi : a.excess≤5) (vLo : 1≤b.excess) (vHi : b.excess≤5)
    (aL : a.cut.left.card≤57) (aR : a.cut.right.card≤57)
    (bL : b.cut.left.card≤57) (bR : b.cut.right.card≤57)
    (aNear : a.excess=1 → (a.cut.missing colour c).card+edges (m:=19) colour sym c≤4016)
    (bNear : b.excess=1 → (b.cut.missing colour d).card+edges (m:=19) colour sym d≤4016)
    (dense : sumFloor 19≤edges (m:=19) colour sym c+edges (m:=19) colour sym d) :
    False := by
  have aOut := a.outside
  have bOut := b.outside
  have h := missing different colour sym a.cut b.cut a.excess b.excess
    aL aR bL bR (by omega) (by omega)
  have aBound : (a.cut.missing colour c).card+edges (m:=19) colour sym c≤C39TwoCutNumbers.limit a.excess := by
    by_cases near : a.excess=1
    · simpa [C39TwoCutNumbers.limit,near] using aNear near
    simpa [C39TwoCutNumbers.limit,near] using a.budget
  have bBound : (b.cut.missing colour d).card+edges (m:=19) colour sym d≤C39TwoCutNumbers.limit b.excess := by
    by_cases near : b.excess=1
    · simpa [C39TwoCutNumbers.limit,near] using bNear near
    simpa [C39TwoCutNumbers.limit,near] using b.budget
  have strict := C39TwoCutNumbers.strong_overlap uLo uHi vLo vHi
  omega

#print axioms missing
#print axioms impossible
end Erdos556External.C39ShoreOverlap
