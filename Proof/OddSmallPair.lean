module
import all OddSmallCeiling
import all Erdos556External.OddCutOverlap188
import all Erdos556External.OddTwoCuts188

namespace Erdos556External.OddSmallSelection

open Erdos556 OddFixedActualLayerStop188 ActualBipartiteLayers OddCutDefect188 OddCutGeometry188 OddCutBudgetArithmetic188 OddTwoCuts188
set_option autoImplicit false
set_option maxHeartbeats 5000000
variable {m : Nat}

private theorem row_margin {l r o t u v x y : Nat}
    (cover : l+r+o=(8*m+1)) (other : r≤3*m) (one : o=2*m+u) (two : t=2*m+v)
    (row : l≤x+y+t) : m+1-u-v≤x+y := by omega

private theorem total_margin {x y z w o t u v : Nat}
    (mass : (8*m+1)≤x+y+z+w+o+t) (one : o=2*m+u) (two : t=2*m+v) (positive : 1≤u+v) :
    4*(m+1-u-v)≤x+y+z+w := by omega

theorem overlap {c d : Fin 3} (different : c≠d) (colour : EdgeColouring (8*m+1))
    (symmetric : ∀ x y,colour x y=colour y x) (a b : Cut (8*m+1)) (u v : Nat)
    (firstLeft : a.left.card≤3*m) (firstRight : a.right.card≤3*m)
    (secondLeft : b.left.card≤3*m) (secondRight : b.right.card≤3*m)
    (firstOuter : a.outside.card=2*m+u) (secondOuter : b.outside.card=2*m+v) :
    (m+1-u-v)^2≤(a.missing colour c).card+(b.missing colour d).card := by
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
    (m+1-u-v) (row_margin ac firstRight firstOuter secondOuter row1)
    (row_margin (by rw [Nat.add_comm a.right.card a.left.card]; exact ac) firstLeft firstOuter secondOuter row2)
    (by simpa only [Nat.sub_sub,Nat.add_comm u v] using row_margin bc secondRight secondOuter firstOuter col1)
    (by
      have turned := row_margin (by rw [Nat.add_comm b.right.card b.left.card]; exact bc) secondLeft secondOuter firstOuter col2
      simpa only [Nat.sub_sub,Nat.add_comm u v] using turned)
    (total_margin sum firstOuter secondOuter positive)
  simpa only [pow_two] using result.trans (a.common_cross_edges b colour symmetric different)


theorem impossible (enough : 14≤m) (small : m≤19) {c d : Fin 3} (different : c≠d)
    {colour : EdgeColouring (8*m+1)} (sym : ∀ x y,colour x y=colour y x)
    (free : ¬MonochromaticCycle (2*m+1) colour)
    (S : Stop (m:=m) colour c) (T : Stop (m:=m) colour d)
    (joint : sumFloor m≤edges (m:=m) colour sym c+edges (m:=m) colour sym d) : False := by
  classical
  let a := fromLists (S.sides false) (S.sides true) S.distinct
  let b := fromLists (T.sides false) (T.sides true) T.distinct
  let u := (exterior S.sides).length-2*m
  let v := (exterior T.sides).length-2*m
  have get {k : Fin 3} (R : Stop (m:=m) colour k) :
      let t := fromLists (R.sides false) (R.sides true) R.distinct
      let r := (exterior R.sides).length-2*m
      t.left.card≤3*m ∧ t.right.card≤3*m ∧ t.outside.card=2*m+r ∧ 1≤r ∧ r≤5 := by
    intro t r
    have side := shore (by omega) colour sym k free R
    have left : t.left.card≤3*m := (List.toFinset_card_le _).trans (side false)
    have right : t.right.card≤3*m := (List.toFinset_card_le _).trans (side true)
    have nd : (exterior R.sides).Nodup := (List.nodup_finRange _).filter _
    have count : t.outside.card=(exterior R.sides).length := by
      have eq : t.outside=(exterior R.sides).toFinset :=
        fromLists_outside (R.sides false) (R.sides true) (exterior R.sides)
          R.distinct (exterior_partition R.sides R.distinct)
      exact (congrArg Finset.card eq).trans (List.toFinset_card_of_nodup nd)
    have full := t.coverage
    have rest := R.smallRest
    have eq : r=(exterior R.sides).length-2*m := rfl
    exact ⟨left,right,by omega,by omega,by omega⟩
  obtain ⟨aL,aR,outerA,loA,hiA⟩ := get S
  obtain ⟨bL,bR,outerB,loB,hiB⟩ := get T
  have lower := overlap different colour sym a b u v aL aR bL bR outerA outerB
  have first : (a.missing colour c).card+edges (m:=m) colour sym c≤limit m u :=
    precise (by omega) small sym free S
  have other : (b.missing colour d).card+edges (m:=m) colour sym d≤limit m v :=
    precise (by omega) small sym free T
  have cut : limit m u+limit m v<(m+1-u-v)^2+sumFloor m :=
    strict enough small loA hiA loB hiB
  omega

#print axioms overlap
#print axioms impossible
end Erdos556External.OddSmallSelection
