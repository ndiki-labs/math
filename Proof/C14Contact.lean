module
import all C16ShortenBase
import all C16Splice
namespace Erdos556External.C14Grid
set_option autoImplicit false

def distance (a b : Nat) : Nat := (a-b)+(b-a)

def clash (width a b : Nat) : Bool :=
  decide (distance (a%width) (b%width)=3*distance (a/width) (b/width) ∨
    distance (a%width) (b%width)=3*distance (a/width) (b/width)+1 ∨
    distance (a%width) (b%width)+1=3*distance (a/width) (b/width))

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


private def grid9 : Certificate := .split 35 (.cover [[1, 2, 13, 14, 25, 26], [3, 4, 9], [5, 6, 17], [7, 8, 19, 20], [15, 16, 21, 27, 28], [18, 29, 30], [31, 32], [33]]) (.cover [[0, 1, 12, 13, 24, 25], [2, 3, 9], [4, 5, 10, 11], [6, 7, 18, 19], [8, 14, 15, 20, 21, 27], [16, 17, 22, 23, 28, 29], [26, 31, 32], [30], [33, 34]])
theorem grid_ok9 : verify 9 9 (List.range 36) grid9=true := by decide +kernel

private def grid10 : Certificate := .cover [[0, 1, 13, 14, 26, 27, 39], [2, 3, 10], [4, 5, 11, 12], [6, 7, 19], [8, 9, 15, 16, 22, 23, 30], [17, 18, 24, 25, 31, 32], [20, 21, 33, 34], [28, 29, 35, 36], [37, 38]]
theorem grid_ok10 : verify 10 10 (List.range 40) grid10=true := by decide +kernel

private def grid11 : Certificate := .cover [[0, 1, 14, 15, 28, 29, 42, 43], [2, 3, 11], [4, 5, 12, 13], [6, 7, 20, 21], [8, 9, 16, 17, 24, 25, 33], [10, 18, 19, 26, 27, 34, 35], [22, 23, 36, 37], [30, 31, 38, 39], [32, 40, 41]]
theorem grid_ok11 : verify 11 11 (List.range 44) grid11=true := by decide +kernel

end Erdos556External.C14Grid

namespace Erdos556External.C14Contact

open SimpleGraph Erdos556.OddWindows PathExtension TwoPathExtension
open PathDoubleSweep (contacts)
open C14Grid
open scoped BigOperators
set_option autoImplicit false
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

private theorem use_segment {V : Type u} {p q : Nat} (G : SimpleGraph V)
    (P : Path G.Adj (p+1)) (Q : Path G.Adj (q+1)) (apart : ∀ i j,P.vertex i≠Q.vertex j)
    {a b : Fin (p+1)} {i j : Fin (q+1)} (before : a.val<b.val) (order : i.val≤j.val)
    (room : b.val<a.val+(j.val-i.val+2)) (limit : a.val+(j.val-i.val+2)≤b.val+3)
    (one : G.Adj (P.vertex a) (Q.vertex i)) (two : G.Adj (P.vertex b) (Q.vertex j)) :
    ShortExteriorSplice.ExtendsBy P 3 := by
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
    (apart : ∀ i j,P.vertex i≠Q.vertex j) (absent : ¬ShortExteriorSplice.ExtendsBy P 3) (long : 9≤q)
    (capacity : ∀ S : Finset Nat, (∀ v∈S,v<4*(p+1)) →
      Independent (p+1) S → S.card≤p+1) :
    (∑ r : Fin 4,contacts P (Q.vertex ⟨3*r.val,by have := r.isLt;omega⟩))≤p+1 := by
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
    have payment : distance x.val.2.val y.val.2.val=3*distance x.val.1.val y.val.1.val ∨
        distance x.val.2.val y.val.2.val=3*distance x.val.1.val y.val.1.val+1 ∨
        distance x.val.2.val y.val.2.val+1=3*distance x.val.1.val y.val.1.val :=
      of_decide_eq_true hit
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
    (apart : ∀ i j,P.vertex i≠Q.vertex j) (absent : ¬Extends P) (wide : 9≤q)
    (low : 8≤p) (roof : p≤11) (stuck : ¬ShortExteriorSplice.ExtendsBy P (13-p)) :
    (∑ r : Fin 4,contacts P (Q.vertex ⟨3*r.val,by have := r.isLt;omega⟩))≤p+1 := by
  by_cases h : p=11
  · subst p
    exact C16FourContactBound.selected G P Q apart absent wide (by decide) (by decide)
  have short : ¬ShortExteriorSplice.ExtendsBy P 3 := by
    rintro ⟨d,lo,hi,rest⟩
    exact stuck ⟨d,lo,by omega,rest⟩
  apply from_independence G P Q apart short wide
  intro S bound ind
  rcases (show p=8 ∨ p=9 ∨ p=10 by omega) with rfl|rfl|rfl
  · exact sound grid_ok9 S (fun v hv=>List.mem_range.mpr (bound v hv)) ind
  · exact sound grid_ok10 S (fun v hv=>List.mem_range.mpr (bound v hv)) ind
  exact sound grid_ok11 S (fun v hv=>List.mem_range.mpr (bound v hv)) ind

#print axioms selected
end Erdos556External.C14Contact
