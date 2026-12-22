module
import all C13ThetaKernel
import all C16ShortenBase
import all C16Splice
namespace Erdos556External.OddFanGrid
set_option autoImplicit false
set_option maxHeartbeats 5000000

def distance (a b : Nat) : Nat := (a-b)+(b-a)

def clash (width a b : Nat) : Bool :=
  let d := distance (a%width) (b%width)
  let r := distance (a/width) (b/width)
  decide ((0<d ∨ r=0) ∧ d≤3*r+1 ∧ 3*r+2≤d+max 2 (17-width))

inductive Certificate where
  | cover (groups : List (List Nat))
  | split (pivot : Nat) (accepted rejected : Certificate)

def withPivot (width pivot : Nat) (vertices : List Nat) : List Nat :=
  vertices.filter fun v=> !(clash width pivot v)

def withoutPivot (pivot : Nat) (vertices : List Nat) : List Nat :=
  vertices.filter fun v=> v != pivot

def verify (width limit : Nat) (vertices : List Nat) : Certificate → Bool
  | .cover groups =>
    decide (groups.length≤limit) &&
      vertices.all (fun v=>groups.any (fun group=>group.contains v)) &&
      groups.all (fun group=>group.all (fun a=>group.all (fun b=>clash width a b)))
  | .split pivot accepted rejected =>
    decide (0<limit) &&
      verify width (limit-1) (withPivot width pivot vertices) accepted &&
      verify width limit (withoutPivot pivot vertices) rejected

def Independent (width : Nat) (vertices : Finset Nat) : Prop :=
  ∀ a∈vertices, ∀ b∈vertices, clash width a b=true → a=b

theorem sound {width limit : Nat} {vertices : List Nat} {certificate : Certificate}
    (valid : verify width limit vertices certificate=true) (S : Finset Nat)
    (subset : ∀ v∈S,v∈vertices) (independent : Independent width S) : S.card≤limit := by
  classical
  induction certificate generalizing limit vertices S with
  | cover groups =>
    simp only [verify,Bool.and_eq_true_iff] at valid
    rcases valid with ⟨⟨budget,covering⟩,conflicts⟩
    have covered (v : S) : ∃ i : Fin groups.length, v.val∈groups[i.val] := by
      have any := List.all_eq_true.mp covering v.val (subset v.val v.property)
      obtain ⟨group,inGroups,member⟩ := List.any_eq_true.mp any
      obtain ⟨index,bound,eq⟩ := List.mem_iff_getElem.mp inGroups
      exact ⟨⟨index,bound⟩,eq.symm ▸ (List.contains_iff_mem.mp member)⟩
    let index (v : S) := Classical.choose (covered v)
    have injective : Function.Injective index := by
      intro a b same
      have left := Classical.choose_spec (covered a)
      have right := Classical.choose_spec (covered b)
      change a.val∈groups[(index a).val] at left
      change b.val∈groups[(index b).val] at right
      simp only [same] at left
      have groupIn := List.getElem_mem (l := groups) (n := (index b).val) (index b).isLt
      have ledger := List.all_eq_true.mp conflicts _ groupIn
      exact Subtype.ext (independent a.val a.property b.val b.property
        (List.all_eq_true.mp (List.all_eq_true.mp ledger _ left) _ right))
    have count := Fintype.card_le_of_injective index injective
    rw [Fintype.card_coe,Fintype.card_fin] at count
    exact count.trans (of_decide_eq_true budget)
  | split pivot included excluded includeSound excludeSound =>
    simp only [verify,Bool.and_eq_true_iff] at valid
    rcases valid with ⟨⟨positive,includeOK⟩,excludeOK⟩
    by_cases present : pivot∈S
    · have includedSubset (v : Nat) (member : v∈S.erase pivot) :
          v∈withPivot width pivot vertices := by
        obtain ⟨other,inS⟩ := Finset.mem_erase.mp member
        apply List.mem_filter.mpr
        refine ⟨subset v inS,?_⟩
        cases clashEq : clash width pivot v with
        | false => rfl
        | true => exact (other (independent _ present _ inS clashEq).symm).elim
      have reduced : Independent width (S.erase pivot) :=
        fun a ha b hb=>independent a (Finset.mem_of_mem_erase ha) b (Finset.mem_of_mem_erase hb)
      have bound := includeSound includeOK (S.erase pivot) includedSubset reduced
      rw [Finset.card_erase_of_mem present] at bound
      have nonempty : 0<S.card := Finset.card_pos.mpr ⟨pivot,present⟩
      have room : 0<limit := of_decide_eq_true positive
      omega
    · apply excludeSound excludeOK S _ independent
      intro v inS
      apply List.mem_filter.mpr
      refine ⟨subset v inS,?_⟩
      have different : v≠pivot := fun eq=>present (eq ▸ inS)
      simpa using different



private def grid4 : Certificate := (.cover [[2, 4, 9, 15], [3, 5, 8, 14], [6, 11, 12, 13], [0, 1, 7, 10]])
theorem grid_ok4 : verify 4 5 (List.range 16) grid4=true := by decide +kernel
private def grid5 : Certificate := (.cover [[7, 10, 11, 18, 19], [4, 8, 12, 15, 16], [0, 1, 9, 13, 17], [2, 3, 5, 6, 14]])
theorem grid_ok5 : verify 5 6 (List.range 20) grid5=true := by decide +kernel
private def grid6 : Certificate := (.cover [[5, 8, 12, 13, 21, 22], [0, 1, 9, 10, 17, 20], [2, 3, 11, 16, 18, 19], [4, 6, 7, 14, 15, 23]])
theorem grid_ok6 : verify 6 7 (List.range 24) grid6=true := by decide +kernel
private def grid7 : Certificate := (.cover [[4, 7, 8, 16, 17, 26, 27], [2, 3, 12, 13, 18, 21, 22], [5, 6, 9, 10, 14, 15, 25], [0, 1, 11, 19, 20, 23, 24]])
theorem grid_ok7 : verify 7 8 (List.range 28) grid7=true := by decide +kernel
private def grid8 : Certificate := (.cover [[0, 1, 11, 12, 22, 23, 29], [2, 3, 8, 9, 20, 30, 31], [4, 14, 15, 21, 25, 26], [5, 6, 10, 16, 17, 27], [7, 13, 18, 19, 28], [24]])
theorem grid_ok8 : verify 8 9 (List.range 32) grid8=true := by decide +kernel
private def grid9 : Certificate := (.cover [[6, 16, 17, 22, 23, 28, 29], [2, 9, 10, 21, 33, 34], [4, 5, 11, 12, 18, 19], [7, 8, 14, 15, 20, 27], [3, 13, 24, 25, 35], [0, 30, 31], [1, 26, 32]])
theorem grid_ok9 : verify 9 10 (List.range 36) grid9=true := by decide +kernel
private def grid10 : Certificate := (.cover [[7, 18, 19, 25, 26, 32, 33], [8, 9, 16, 17, 23, 24, 30, 31], [10, 11, 22, 34, 35], [5, 6, 12, 13, 20, 21], [0, 1, 14, 27, 38, 39], [3, 4, 15, 28, 29], [2, 36, 37]])
theorem grid_ok10 : verify 10 11 (List.range 40) grid10=true := by decide +kernel
private def grid11 : Certificate := (.cover [[4, 5, 13, 14, 22, 23], [7, 8, 15, 16, 24, 25, 33, 34], [6, 18, 19, 31, 32], [2, 3, 17, 29, 30, 42, 43], [9, 10, 26, 27, 35, 36], [0, 1, 28, 40, 41], [20, 21, 38, 39], [11, 12, 37]])
theorem grid_ok11 : verify 11 12 (List.range 44) grid11=true := by decide +kernel
private def grid12 : Certificate := (.cover [[5, 6, 20, 21, 34, 35], [3, 4, 18, 19, 32, 33, 46, 47], [7, 15, 16, 24, 25], [8, 9, 17, 26, 27, 36, 37], [10, 11, 28, 29, 38, 39], [22, 23, 31, 40, 41], [0, 13, 14, 42, 43], [1, 2, 12], [30, 44, 45]])
theorem grid_ok12 : verify 12 13 (List.range 48) grid12=true := by decide +kernel
private def grid13 : Certificate := (.cover [[3, 4, 19, 20, 35, 36, 50, 51], [8, 9, 18, 28, 29, 39, 40], [13, 14, 30, 45, 46], [24, 25, 34, 44], [1, 2, 16, 17, 32, 33, 48, 49], [0, 15, 31, 47], [10, 11, 21, 22, 41, 42], [12, 23, 43], [5, 6, 37, 38], [7, 26, 27]])
theorem grid_ok13 : verify 13 14 (List.range 52) grid13=true := by decide +kernel
private def grid14 : Certificate := (.cover [[6, 7, 23, 24, 40, 41], [12, 13, 34, 35, 45, 46], [17, 18, 28, 29], [0, 16, 33, 50, 51], [1, 2, 19, 36, 52, 53], [10, 11, 21, 22, 32, 43, 44], [8, 9, 20, 30, 31, 42], [25, 26, 37, 47, 48], [27, 38, 39, 49], [4, 5, 15], [3, 14], [54, 55]])
theorem grid_ok14 : verify 14 15 (List.range 56) grid14=true := by decide +kernel
private def grid15 : Certificate := (.cover [[0, 18, 36, 54, 55], [16, 17, 35, 53], [7, 8, 26, 44], [6, 24, 42, 43], [4, 5, 23, 41, 59], [19, 30, 31], [12, 47, 48], [13, 14, 25, 37, 49], [1, 2, 20, 38, 56], [3, 21, 39, 57, 58], [32, 50, 51], [9, 27, 28], [15, 33, 34, 52], [29, 40], [10, 22, 45, 46], [11]])
theorem grid_ok15 : verify 15 16 (List.range 60) grid15=true := by decide +kernel
private def grid16 : Certificate := (.cover [[5, 6, 25, 44, 63], [7, 26, 45, 46], [32, 33, 52], [12, 13, 38, 51], [11, 24, 37, 49, 50], [30, 31, 43, 56], [18, 19, 57], [4, 23, 42, 61, 62], [16, 17, 36, 55], [9, 10, 22, 35, 48], [2, 3, 41, 60], [28, 29, 54], [8, 27, 47], [34, 53], [14, 15, 40], [1, 20, 21, 59], [0, 39, 58]])
theorem grid_ok16 : verify 16 17 (List.range 64) grid16=true := by decide +kernel
private def grid17 : Certificate := (.cover [[6, 7, 27, 47, 67], [8, 28, 48, 49], [34, 35, 55], [14, 15, 42, 56], [9, 22, 23, 36], [10, 24, 37, 38, 51], [11, 25, 39, 52, 53], [29, 30, 50], [16, 43, 44, 57], [31, 45, 58, 59], [4, 17, 18], [3, 63, 64], [5, 65, 66], [1, 2, 62], [19, 20, 40, 60], [0, 21, 41, 61], [12, 13, 26, 54], [32, 33, 46]])
theorem grid_ok17 : verify 17 18 (List.range 68) grid17=true := by decide +kernel
private def grid18 : Certificate := (.cover [[7, 8, 29, 50, 71], [9, 30, 51, 52], [34, 35, 49, 64], [6, 27, 48, 69, 70], [36, 37, 58], [38, 39, 60], [14, 15, 44, 59], [13, 28, 42, 43, 57], [0, 21, 22], [1, 2, 23, 65], [20, 41, 62, 63], [11, 32, 33], [12, 26, 56], [3, 24, 45, 66, 67], [10, 31, 53], [25, 40, 54, 55], [18, 19, 61], [16, 17, 46], [4, 5, 47, 68]])
theorem grid_ok18 : verify 18 19 (List.range 72) grid18=true := by decide +kernel
private def grid19 : Certificate := (.cover [[11, 12, 34, 56], [17, 18, 33, 49, 65], [10, 32, 54, 55], [26, 41, 42, 57], [27, 43, 58, 59], [4, 48, 70, 71], [19, 20, 64], [15, 16, 31, 47, 63], [2, 3, 25, 69], [5, 6, 28, 50, 72], [21, 22, 44, 66], [35, 36, 51, 67], [0, 1, 23, 45], [7, 29, 73, 74], [13, 60, 61], [38, 39], [8, 9, 24, 40], [30, 52, 53, 75], [37, 68], [14, 46, 62]])
theorem grid_ok19 : verify 19 20 (List.range 76) grid19=true := by decide +kernel
private def grid20 : Certificate := (.cover [[39, 56, 72, 73], [9, 32, 55, 78, 79], [37, 38, 54, 71], [2, 25, 26, 49], [3, 4, 27, 50], [10, 43, 44, 60], [20, 21, 67], [16, 33, 66], [8, 41, 42], [17, 18, 34, 51, 68], [57, 58, 74], [14, 15, 31, 48, 65], [7, 30, 53, 76, 77], [0, 1, 24, 47, 70], [40, 63, 64], [19, 35, 36, 52, 69], [12, 13, 59], [22, 23, 46], [5, 6, 29, 75], [11, 28, 45, 61, 62]])
theorem grid_ok20 : verify 20 21 (List.range 80) grid20=true := by decide +kernel
private def grid21 : Certificate := (.cover [[20, 38, 56, 73, 74], [39, 40, 57, 75], [41, 58, 59, 76], [10, 34, 82, 83], [8, 9, 33, 81], [27, 28, 45, 63], [26, 43, 44], [2, 3, 51], [0, 1, 25, 49], [21, 22, 46, 70], [15, 16, 69], [11, 29, 47, 64, 65], [14, 32, 50, 67, 68], [6, 7, 24, 42], [31, 55, 79, 80], [13, 37, 61, 62], [12, 30, 48, 66], [23, 71, 72], [18, 19, 36, 54], [60, 77, 78], [4, 5, 53], [17, 35, 52]])
theorem grid_ok21 : verify 21 22 (List.range 84) grid21=true := by decide +kernel
private def grid22 : Certificate := (.cover [[21, 40, 59, 77, 78], [41, 42, 60, 79], [9, 34, 84, 85], [14, 39, 64, 65], [19, 20, 38, 57, 76], [7, 8, 33, 58, 83], [15, 52, 53, 71], [1, 2, 27], [46, 47, 72], [26, 44, 45], [16, 17, 35, 54, 73], [13, 32, 51, 69, 70], [0, 25, 50, 75], [4, 22, 23], [3, 28, 29], [10, 48, 66, 67], [5, 6, 24], [11, 36, 61, 86, 87], [43, 62, 80, 81], [31, 56, 82], [12, 37, 63], [30, 49, 68], [18, 55, 74]])
theorem grid_ok22 : verify 22 23 (List.range 88) grid22=true := by decide +kernel
private def grid23 : Certificate := (.cover [[12, 13, 39, 65, 91], [14, 40, 66, 67], [44, 45, 64, 84], [11, 37, 63, 89, 90], [19, 20, 59, 79], [18, 38, 58, 77, 78], [6, 32, 33, 85], [46, 72, 73], [31, 51, 70, 71], [0, 26, 52, 53], [5, 24, 25], [1, 27, 28, 54, 80], [2, 3, 29, 55, 81], [47, 48, 74], [21, 22, 41, 61], [7, 8, 34, 60, 86], [9, 35, 87, 88], [15, 16, 42, 68], [43, 62, 82], [4, 30, 56, 57, 83], [17, 36, 76], [23, 49, 75], [10, 50, 69]])
theorem grid_ok23 : verify 23 24 (List.range 92) grid23=true := by decide +kernel
private def grid24 : Certificate := (.cover [[9, 10, 30, 51, 72], [8, 29, 49, 50], [24, 25, 52, 79], [11, 32, 53, 73, 74], [2, 3, 57, 84], [4, 31, 58, 85, 86], [23, 44, 64, 65], [22, 42, 43, 63], [20, 21, 41, 62, 83], [71, 91, 92], [69, 70, 90], [0, 1, 28, 55, 82], [16, 36, 37, 78], [14, 15, 35, 56, 77], [13, 34, 75, 76], [6, 7, 27, 48], [47, 68, 88, 89], [40, 67, 94, 95], [26, 54, 81], [19, 60, 61], [5, 33, 87], [45, 46, 66], [12, 39, 93], [17, 18, 38, 59, 80]])
theorem grid_ok24 : verify 24 25 (List.range 96) grid24=true := by decide +kernel
private def grid25 : Certificate := (.cover [[6, 7, 28, 50], [8, 30, 51, 52], [0, 1, 29, 57, 85], [27, 55, 56, 84], [12, 34, 77, 78], [2, 3, 31, 59, 87], [25, 26, 54, 82], [11, 32, 33, 76], [9, 10, 53, 75], [5, 61, 62, 90], [4, 60, 88, 89], [17, 18, 39, 83], [16, 37, 38, 81], [24, 45, 46, 67], [73, 74, 95], [40, 68, 96, 97], [22, 23, 44, 66], [72, 93, 94], [47, 48, 69, 91], [19, 20, 41, 63], [49, 70, 71, 92], [13, 14, 42, 98], [15, 43, 99], [35, 36, 79], [58, 80], [21, 64, 65, 86]])
theorem grid_ok25 : verify 25 26 (List.range 100) grid25=true := by decide +kernel
private def grid26 : Certificate := (.cover [[18, 47, 76, 77], [25, 48, 71, 93, 94], [49, 50, 72, 95], [23, 24, 46, 69, 92], [12, 41, 70, 99, 100], [14, 43, 101, 102], [16, 45, 74, 75], [15, 44, 73, 103], [21, 22, 51], [17, 40, 63, 85, 86], [10, 39, 68, 97, 98], [8, 9, 38, 67, 96], [33, 55, 56, 78], [11, 34, 57, 79, 80], [4, 26, 27], [5, 6, 28], [54, 83, 84], [3, 32, 61, 62, 91], [2, 31, 60, 89, 90], [7, 30, 52, 53], [0, 1, 59, 88], [29, 58, 87], [36, 37, 66], [13, 81, 82], [35, 64, 65], [19, 20, 42]])
theorem grid_ok26 : verify 26 27 (List.range 104) grid26=true := by decide +kernel
private def grid27 : Certificate := (.cover [[26, 50, 74, 97, 98], [51, 52, 75, 99], [14, 44, 104, 105], [19, 49, 79, 80], [24, 25, 48, 72, 96], [12, 13, 43, 73, 103], [20, 67, 68, 91], [21, 22, 45, 69, 93], [16, 46, 76, 106, 107], [53, 77, 100, 101], [17, 47, 78], [11, 41, 42, 102], [18, 66, 89, 90], [23, 70, 71, 94], [0, 30, 60, 61], [28, 29, 59], [36, 83, 84], [6, 7, 37], [54, 55, 85], [4, 5, 35, 65, 95], [10, 34, 58, 81, 82], [27, 57, 87, 88], [9, 39, 40], [3, 33, 63, 64], [8, 32, 56], [1, 31, 62, 92], [2], [15, 38, 86]])
theorem grid_ok27 : verify 27 28 (List.range 108) grid27=true := by decide +kernel
private def grid28 : Certificate := (.cover [[17, 18, 49, 80, 111], [19, 50, 81, 82], [16, 47, 48, 79, 110], [15, 46, 77, 78, 109], [14, 45, 76, 107, 108], [20, 51, 52, 83], [26, 27, 101], [22, 53, 54], [21, 70, 71, 95], [23, 24, 55], [25, 75, 99, 100], [8, 39, 40, 102], [10, 41, 72, 103, 104], [9, 34, 58, 59], [35, 60, 84, 85], [57, 88, 89], [28, 90, 91], [6, 7, 31, 56], [29, 30, 61, 92], [12, 43, 74, 105, 106], [11, 42, 73], [37, 62, 86, 87], [13, 38, 63], [0, 1, 32, 94], [44, 68, 69, 93], [4, 5, 36, 67, 98], [3, 65, 66, 97], [2, 33, 64, 96]])
theorem grid_ok28 : verify 28 29 (List.range 112) grid28=true := by decide +kernel
private def grid29 : Certificate := (.cover [[21, 22, 54, 86], [20, 52, 84, 85], [27, 53, 78, 79, 104], [28, 80, 105, 106], [55, 56, 81, 107], [25, 26, 51, 77, 103], [57, 82, 83, 108], [18, 50, 114, 115], [16, 17, 49, 113], [15, 47, 111, 112], [24, 76, 101, 102], [23, 48, 74, 100], [10, 42, 43, 75], [12, 44, 45, 109], [13, 14, 46, 110], [19, 70, 71, 96], [30, 31, 63, 95], [11, 36, 37, 62, 88], [38, 64, 89, 90], [4, 5, 69], [9, 35, 61, 87], [29, 93, 94], [3, 67, 68], [6, 7, 32, 58], [8, 34, 59, 60], [2, 66, 98, 99], [40, 41, 73], [91, 92], [39, 72], [0, 1, 33, 65, 97]])
theorem grid_ok29 : verify 29 30 (List.range 116) grid29=true := by decide +kernel
end Erdos556External.OddFanGrid

namespace Erdos556External.OddFanContact

open SimpleGraph Erdos556.OddWindows PathExtension TwoPathExtension
open PathDoubleSweep (contacts)
open OddFanGrid
open scoped BigOperators
set_option autoImplicit false
set_option maxHeartbeats 5000000
universe u

private def reversePath {V : Type u} {q : Nat} (G : SimpleGraph V)
    (Q : Path G.Adj (q+1)) : Path G.Adj (q+1) where
  vertex i := Q.vertex ⟨q-i.val,by omega⟩
  injective := by
    intro i j same
    have values := congrArg Fin.val (Q.injective same)
    apply Fin.ext
    have hb := j.isLt
    have ha := i.isLt
    change q-i.val=q-j.val at values
    omega
  step i := by
    have bound := i.isLt
    have edge := (Q.step ⟨q-i.val-1,by omega⟩).symm
    change G.Adj (Q.vertex ⟨q-i.val,_⟩) (Q.vertex ⟨q-(i.val+1),_⟩)
    convert edge using 2 <;> (apply Fin.ext; simp; omega)

variable {rim : Nat}

private theorem use_segment {V : Type u} {p q : Nat} (G : SimpleGraph V)
    (P : Path G.Adj (p+1)) (Q : Path G.Adj (q+1)) (apart : ∀ i j,P.vertex i≠Q.vertex j)
    {a b : Fin (p+1)} {i j : Fin (q+1)} (before : a.val<b.val) (order : i.val≤j.val)
    (room : b.val<a.val+(j.val-i.val+2)) (limit : a.val+(j.val-i.val+2)≤b.val+(rim-p))
    (one : G.Adj (P.vertex a) (Q.vertex i)) (two : G.Adj (P.vertex b) (Q.vertex j)) :
    ShortExteriorSplice.ExtendsBy P (rim-p) := by
  let R := Q.window (D:=j.val-i.val) ⟨i.val,by omega⟩
  have fresh (u v) : P.vertex u≠R.vertex v := apart u _
  apply C16Splice.insert G P R fresh a b before room limit
  · exact one
  have last : R.vertex (Fin.last (j.val-i.val))=Q.vertex j := by
    dsimp [R,Path.window]
    congr 1
    apply Fin.ext
    simp
    omega
  rw [last]
  exact two.symm

theorem from_independence {V : Type u} [Fintype V] {p q : Nat} (G : SimpleGraph V)
    (P : Path G.Adj (p+1)) (Q : Path G.Adj (q+1))
    (apart : ∀ i j,P.vertex i≠Q.vertex j) (absent : ¬ShortExteriorSplice.ExtendsBy P (rim-p)) (long : 9≤q)
    (room : max 2 (17-(p+1))≤rim-p)
    (capacity : ∀ S : Finset Nat, (∀ v∈S,v<4*(p+1)) →
      Independent (p+1) S → S.card≤p+2) :
    (∑ r : Fin 4,contacts P (Q.vertex ⟨3*r.val,by have := r.isLt;omega⟩))≤p+2 := by
  classical
  let row (r : Fin 4) : Fin (q+1) := ⟨3*r.val,by have := r.isLt;omega⟩
  let C := {x : Fin 4×Fin (p+1) // G.Adj (Q.vertex (row x.1)) (P.vertex x.2)}
  let code (x : C) := x.val.1.val*(p+1)+x.val.2.val
  have col (x : C) : code x%(p+1)=x.val.2.val := by
    simp [code,Nat.mod_eq_of_lt x.val.2.isLt]
  have level (x : C) : code x/(p+1)=x.val.1.val := by
    change (x.val.1.val*(p+1)+x.val.2.val)/(p+1)=x.val.1.val
    rw [Nat.mul_comm x.val.1.val,Nat.mul_add_div (by omega : 0<p+1),
      Nat.div_eq_of_lt x.val.2.isLt, Nat.add_zero]
  have code_once : Function.Injective code := by
    intro x y same
    apply Subtype.ext
    apply Prod.ext <;> apply Fin.ext
    · simpa only [level] using congrArg (fun n=>n/(p+1)) same
    simpa only [col] using congrArg (fun n=>n%(p+1)) same
  have code_bound (x : C) : code x<4*(p+1) := by
    have first : x.val.1.val+1≤4 := x.val.1.isLt
    have room := Nat.mul_le_mul_right (p+1) first
    rw [Nat.add_mul,Nat.one_mul] at room
    have limit := x.val.2.isLt
    dsimp [code]
    omega
  have impossible (x y : C) (before : x.val.2.val<y.val.2.val)
      (hit : clash (p+1) (code x) (code y)=true) : False := by
    unfold clash at hit
    simp only [col,level] at hit
    have payment := of_decide_eq_true hit
    change (_ ∨ _) ∧ _ ∧ _ at payment
    by_cases ordered : x.val.1.val≤y.val.1.val
    · exact absent (use_segment G P Q apart before
        (show (row x.val.1).val≤(row y.val.1).val by dsimp [row];omega)
        (by dsimp [row];unfold distance at payment;omega)
        (by dsimp [row];unfold distance at payment;omega) x.property.symm y.property.symm)
    let R := reversePath G Q
    let rev (a : Fin 4) : Fin (q+1) := ⟨q-(row a).val,by omega⟩
    have fresh (i j) : P.vertex i≠R.vertex j := apart i _
    have atRev (a : Fin 4) : R.vertex (rev a)=Q.vertex (row a) := by
      dsimp [R,reversePath,rev]
      congr 1
      apply Fin.ext
      change q-(q-(row a).val)=(row a).val
      have h := (row a).isLt
      omega
    exact absent (use_segment G P R fresh before
      (show (rev x.val.1).val≤(rev y.val.1).val by dsimp [rev,row];omega)
      (by dsimp [rev,row];unfold distance at payment;omega)
      (by dsimp [rev,row];unfold distance at payment;omega)
      (by rw [atRev];exact x.property.symm) (by rw [atRev];exact y.property.symm))
  let S := (Finset.univ : Finset C).image code
  have independent : Independent (p+1) S := by
    intro a inA b inB hit
    obtain ⟨x,_,rfl⟩ := Finset.mem_image.mp inA
    obtain ⟨y,_,rfl⟩ := Finset.mem_image.mp inB
    rcases lt_trichotomy x.val.2.val y.val.2.val with before|columns|after
    · exact (impossible x y before hit).elim
    · unfold clash at hit
      simp only [col,level,columns] at hit
      have eq := of_decide_eq_true hit
      have rows : x.val.1.val=y.val.1.val := by unfold distance at eq;omega
      apply congrArg code
      exact Subtype.ext (Prod.ext (Fin.ext rows) (Fin.ext columns))
    have reverse : clash (p+1) (code y) (code x)=true := by
      unfold clash distance at *
      simpa only [Nat.add_comm] using hit
    exact (impossible y x after reverse).elim
  have count := capacity S (by intro a ha;obtain ⟨x,_,rfl⟩ := Finset.mem_image.mp ha;exact code_bound x) independent
  have support : S.card=Fintype.card C := by
    dsimp [S]
    rw [Finset.card_image_of_injective _ code_once,Finset.card_univ]
  rw [support] at count
  let split : C ≃ (Σ r : Fin 4,{i : Fin (p+1) // G.Adj (Q.vertex (row r)) (P.vertex i)}) :=
    ⟨fun x=>⟨x.val.1,⟨x.val.2,x.property⟩⟩,fun x=>⟨(x.1,x.2.val),x.2.property⟩,
      by rintro ⟨⟨a,b⟩,h⟩;rfl,by rintro ⟨a,b,h⟩;rfl⟩
  rw [Fintype.card_congr split,Fintype.card_sigma] at count
  exact count


theorem selected {V : Type u} [Fintype V] {p q : Nat} (G : SimpleGraph V)
    (P : Path G.Adj (p+1)) (Q : Path G.Adj (q+1))
    (apart : ∀ i j,P.vertex i≠Q.vertex j) (wide : 9≤q)
    (low : 3≤p) (roof : p≤28) (wideRim : 16≤rim) (freeRim : p+2≤rim) (stuck : ¬ShortExteriorSplice.ExtendsBy P (rim-p)) :
    (∑ r : Fin 4,contacts P (Q.vertex ⟨3*r.val,by have := r.isLt;omega⟩))≤p+2 := by
  apply from_independence G P Q apart stuck wide (by omega)
  intro S bound ind
  rcases (by omega : p=3 ∨ 4≤p) with rfl|more4
  · exact sound grid_ok4 S (fun v hv=>List.mem_range.mpr (bound v hv)) ind
  rcases (by omega : p=4 ∨ 5≤p) with rfl|more5
  · exact sound grid_ok5 S (fun v hv=>List.mem_range.mpr (bound v hv)) ind
  rcases (by omega : p=5 ∨ 6≤p) with rfl|more6
  · exact sound grid_ok6 S (fun v hv=>List.mem_range.mpr (bound v hv)) ind
  rcases (by omega : p=6 ∨ 7≤p) with rfl|more7
  · exact sound grid_ok7 S (fun v hv=>List.mem_range.mpr (bound v hv)) ind
  rcases (by omega : p=7 ∨ 8≤p) with rfl|more8
  · exact sound grid_ok8 S (fun v hv=>List.mem_range.mpr (bound v hv)) ind
  rcases (by omega : p=8 ∨ 9≤p) with rfl|more9
  · exact sound grid_ok9 S (fun v hv=>List.mem_range.mpr (bound v hv)) ind
  rcases (by omega : p=9 ∨ 10≤p) with rfl|more10
  · exact sound grid_ok10 S (fun v hv=>List.mem_range.mpr (bound v hv)) ind
  rcases (by omega : p=10 ∨ 11≤p) with rfl|more11
  · exact sound grid_ok11 S (fun v hv=>List.mem_range.mpr (bound v hv)) ind
  rcases (by omega : p=11 ∨ 12≤p) with rfl|more12
  · exact sound grid_ok12 S (fun v hv=>List.mem_range.mpr (bound v hv)) ind
  rcases (by omega : p=12 ∨ 13≤p) with rfl|more13
  · exact sound grid_ok13 S (fun v hv=>List.mem_range.mpr (bound v hv)) ind
  rcases (by omega : p=13 ∨ 14≤p) with rfl|more14
  · exact sound grid_ok14 S (fun v hv=>List.mem_range.mpr (bound v hv)) ind
  rcases (by omega : p=14 ∨ 15≤p) with rfl|more15
  · exact sound grid_ok15 S (fun v hv=>List.mem_range.mpr (bound v hv)) ind
  rcases (by omega : p=15 ∨ 16≤p) with rfl|more16
  · exact sound grid_ok16 S (fun v hv=>List.mem_range.mpr (bound v hv)) ind
  rcases (by omega : p=16 ∨ 17≤p) with rfl|more17
  · exact sound grid_ok17 S (fun v hv=>List.mem_range.mpr (bound v hv)) ind
  rcases (by omega : p=17 ∨ 18≤p) with rfl|more18
  · exact sound grid_ok18 S (fun v hv=>List.mem_range.mpr (bound v hv)) ind
  rcases (by omega : p=18 ∨ 19≤p) with rfl|more19
  · exact sound grid_ok19 S (fun v hv=>List.mem_range.mpr (bound v hv)) ind
  rcases (by omega : p=19 ∨ 20≤p) with rfl|more20
  · exact sound grid_ok20 S (fun v hv=>List.mem_range.mpr (bound v hv)) ind
  rcases (by omega : p=20 ∨ 21≤p) with rfl|more21
  · exact sound grid_ok21 S (fun v hv=>List.mem_range.mpr (bound v hv)) ind
  rcases (by omega : p=21 ∨ 22≤p) with rfl|more22
  · exact sound grid_ok22 S (fun v hv=>List.mem_range.mpr (bound v hv)) ind
  rcases (by omega : p=22 ∨ 23≤p) with rfl|more23
  · exact sound grid_ok23 S (fun v hv=>List.mem_range.mpr (bound v hv)) ind
  rcases (by omega : p=23 ∨ 24≤p) with rfl|more24
  · exact sound grid_ok24 S (fun v hv=>List.mem_range.mpr (bound v hv)) ind
  rcases (by omega : p=24 ∨ 25≤p) with rfl|more25
  · exact sound grid_ok25 S (fun v hv=>List.mem_range.mpr (bound v hv)) ind
  rcases (by omega : p=25 ∨ 26≤p) with rfl|more26
  · exact sound grid_ok26 S (fun v hv=>List.mem_range.mpr (bound v hv)) ind
  rcases (by omega : p=26 ∨ 27≤p) with rfl|more27
  · exact sound grid_ok27 S (fun v hv=>List.mem_range.mpr (bound v hv)) ind
  rcases (by omega : p=27 ∨ 28≤p) with rfl|more28
  · exact sound grid_ok28 S (fun v hv=>List.mem_range.mpr (bound v hv)) ind
  rcases (by omega : p=28 ∨ 29≤p) with rfl|more29
  · exact sound grid_ok29 S (fun v hv=>List.mem_range.mpr (bound v hv)) ind
  omega
#print axioms selected
end Erdos556External.OddFanContact
namespace Erdos556External.OddFanMin
open SimpleGraph Erdos556.OddWindows PathExtension
open PathDoubleSweep (contacts)
open TwoPathExtension
open ThreeSegmentFan (Exterior)
open scoped Classical
universe u
set_option autoImplicit false
set_option maxHeartbeats 2000000

def Shortest {V : Type u} {p q : Nat} {G : SimpleGraph V}
    (P : Path G.Adj (p+1)) (Q : Path G.Adj (q+1)) :=
  ∀ r,4≤r → r<q → ∀ R : Path G.Adj (r+1),
    R.vertex 0=Q.vertex 0 → R.vertex (Fin.last r)=Q.vertex (Fin.last q) →
    (∀ a b,P.vertex a≠R.vertex b) → False

variable {rim : Nat}

theorem cap {V : Type u} [Fintype V] {p q δ : Nat} (G : SimpleGraph V)
    (minimumDegree : ∀v,δ≤degree G.Adj v)
    (margin : Fintype.card V≤4*δ+1) (pLong : 3≤p) (roof : p≤28) (wideRim : 16≤rim) (freeRim : p+2≤rim)
    (P : Path G.Adj (p+1)) (T : Path G.Adj (q+1))
    (noP : ∀i j,P.vertex i≠T.vertex j)
    (stuck : ¬ShortExteriorSplice.ExtendsBy P (rim-p)) (minimal : Shortest P T) : q≤11 := by
  classical
  by_contra! wide
  let pick:Fin 4 → Fin (q+1):=fun a=>⟨3*a.val,by have h:=a.isLt;omega⟩
  let CP:Fin 4 → Nat:=fun r=>contacts P (T.vertex (pick r))
  let CQ:Fin 4 → Nat:=fun r=>contacts T (T.vertex (pick r))
  let lifted:=liftOutside P T noP
  let Z:=Exterior P T noP
  let W:Fin 4 → Outside P:=fun r=>⟨T.vertex (pick r),fun i=>noP i _⟩
  let CZ:Fin 4 → Nat:=fun r=>outsideContacts lifted (W r)
  have pBound : (∑ r : Fin 4,CP r)≤p+2 := OddFanContact.selected G P T noP (by omega) pLong roof wideRim freeRim stuck
  have band (i j : Fin (q+1)) (edge : G.Adj (T.vertex i) (T.vertex j)) :
      j.val ≤ i.val+1 ∨ q+i.val≤j.val+2 := by
    by_contra! denied
    obtain ⟨r,len,_,sh,R,first,last,mem⟩:=PathSegmentSplice.chord_shortcut T i j
      (by omega) (by omega) edge
    apply minimal r (by omega) sh R first last
    intro a b h
    obtain ⟨k,hk⟩:=mem b
    exact noP a k (h.trans hk)
  have qEach (r : Fin 4) : CQ r≤(if r=0 then 4 else 2) := by
    let i:=pick r
    let A := {j : Fin (q+1) // G.Adj (T.vertex i) (T.vertex j)}
    have options (j : A) : j.val.val+1=i.val ∨ i.val+1=j.val.val ∨
        r=0 ∧ (j.val.val=q ∨ j.val.val=q-1 ∨ j.val.val=q-2) := by
      have f:=band i j.val j.property
      have b:=band j.val i j.property.symm
      have ne : i.val≠j.val.val := by
        intro e
        exact G.ne_of_adj j.property (congrArg T.vertex (Fin.ext e))
      have eq : i.val=3*r.val:=rfl
      have upper:=r.isLt
      have hx:=j.val.isLt
      omega
    let label (j : A) : Fin (if r=0 then 4 else 2) :=
      ⟨if j.val.val+1=i.val then 0 else if i.val+1=j.val.val then 1 else
        if j.val.val=q then 0 else if j.val.val=q-1 then 2 else 3,by
        have := options j
        split_ifs<;>omega⟩
    have injective : Function.Injective label := by
      intro a b same
      have e:=congrArg Fin.val same
      have eq : i.val=3*r.val:=rfl
      have l:=options a
      have h:=options b
      apply Subtype.ext
      apply Fin.ext
      dsimp only [label] at e
      split_ifs at e <;>omega
    exact (Fintype.card_le_of_injective label injective).trans_eq (Fintype.card_fin _)
  have split (r:Fin 4):δ ≤ CP r+CQ r+CZ r := by
    have lower:=minimumDegree (T.vertex (pick r))
    have equality:=ShortWindowDetours.two_path_degree_split G P T noP (W r)
    change TwoPathExtension.degree G.Adj (T.vertex (pick r))=CP r+CQ r+CZ r at equality
    omega
  have physicalOrder:Fintype.card V=p+q+2+Fintype.card Z := by
    have first:=TwoPathExtension.card_outside P
    have second:=TwoPathExtension.card_outside lifted
    simp only [Fintype.card_eq_nat_card] at first second ⊢
    change Nat.card (Outside P)=q+1+Nat.card Z at second
    omega
  let row (r : Fin 4) (z : Z) : Prop := G.Adj (T.vertex (pick r)) z.val.val
  let S (r : Fin 4) : Finset Z := Finset.univ.filter (row r)
  have edgeAt {r : Fin 4} {z : Z} (member : z∈S r) : row r z := (Finset.mem_filter.mp member).2
  have dis (a b : Fin 4) (order : a.val<b.val) : Disjoint (S a) (S b) := by
    apply Finset.disjoint_left.mpr
    intro z ha hb
    have offT : ∀ j,T.vertex j≠z.val.val := by
      intro j same
      exact z.property j (Subtype.ext same)
    have aa := a.isLt
    have bb := b.isLt
    obtain ⟨r,len,_,sh,R,start,finish,support⟩ := PathSegmentSplice.fresh_shortcut T (pick a) (pick b)
      (by dsimp only [pick];omega) (by dsimp only [pick];omega) z.val.val offT (edgeAt ha) (edgeAt hb).symm
    apply minimal r (by dsimp only [pick] at len;omega) sh R start finish
    intro i t
    rcases support t with ⟨j,same⟩ | same
    · rw [same];exact noP i j
    · rw [same];exact z.val.property i
  have pair : (↑(Finset.univ : Finset (Fin 4)) : Set (Fin 4)).PairwiseDisjoint S := by
    intro a _ b _ h
    rcases lt_or_gt_of_ne (show a.val≠b.val from fun e=>h (Fin.ext e)) with lt|gt
    · exact dis _ _ lt
    exact (dis _ _ gt).symm
  have counted (r : Fin 4) : CZ r=(S r).card := by
    have carried := ShortWindowDetours.exterior_contacts G P T noP (W r)
    change CZ r=Nat.card {z : Z // row r z} at carried
    exact carried.trans (Nat.card_eq_fintype_card.trans ((fanFact% Erdos556External.TwoPathExtension.filter_card) (row r)))
  have zBound : (∑ r : Fin 4,CZ r)≤Fintype.card Z := by
    simp only [counted]
    rw [←Finset.card_biUnion pair]
    exact Finset.card_le_univ _
  have enum : (Finset.univ : Finset (Fin 4))={0,1,2,3}:=by decide
  have h0:=split 0
  have h1:=split 1
  have h2:=split 2
  have h3:=split 3
  have q0:=qEach 0
  have q1:=qEach 1
  have q2:=qEach 2
  have q3:=qEach 3
  norm_num [enum] at pBound zBound q0 q1 q2 q3
  omega

theorem shorten {V : Type u} [Fintype V] {p q δ : Nat} (G : SimpleGraph V)
    (minimum : ∀v,δ≤degree G.Adj v)
    (margin : Fintype.card V≤4*δ+1) (pLong : 3≤p) (roof : p≤28) (wideRim : 16≤rim) (freeRim : p+2≤rim)
    (P : Path G.Adj (p+1)) (Q : Path G.Adj (q+1))
    (apart : ∀i j,P.vertex i≠Q.vertex j)
    (stuck : ¬ShortExteriorSplice.ExtendsBy P (rim-p)) (long : 4≤q) :
    ∃ r,4≤r ∧ r≤11 ∧ ∃ R : Path G.Adj (r+1), R.vertex 0=Q.vertex 0 ∧
      R.vertex (Fin.last r)=Q.vertex (Fin.last q) ∧ (∀ a b,P.vertex a≠R.vertex b) ∧ Shortest P R := by
  classical
  let permits (r : Nat) := 4≤r ∧ ∃ R : Path G.Adj (r+1), R.vertex 0=Q.vertex 0 ∧
      R.vertex (Fin.last r)=Q.vertex (Fin.last q) ∧ (∀ a b,P.vertex a≠R.vertex b)
  have start : ∃ r,permits r:=⟨q,long,Q,rfl,rfl,apart⟩
  obtain ⟨low,T,first,last,free⟩:=Nat.find_spec start
  have minimal : Shortest P T := by
    intro r lo sh R head tail clean
    exact Nat.find_min start sh ⟨lo,R,head.trans first,tail.trans last,clean⟩
  exact ⟨_,low,cap G minimum margin pLong roof wideRim freeRim P T free stuck minimal,T,first,last,free,minimal⟩

#print axioms shorten
end Erdos556External.OddFanMin
