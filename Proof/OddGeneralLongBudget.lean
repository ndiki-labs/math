module
import all Odd67Routes

/-! The same long-detour certificate is valid throughout the range
where the path length is at most 126 and the remaining degree is at least m+7. -/
namespace Erdos556External.OddGeneralLongBudget
set_option autoImplicit false
set_option maxRecDepth 32768
set_option maxHeartbeats 4000000

def baseDegree (p : Nat) : Nat := max 38 ((p+3)/2)+7

def margin (free : Bool) (p q a δ : Nat) : Prop :=
  3*(a-1)+(if free then q+2 else 3*q)+(p+q+1)/((q+1)/4)<
    (if free then 17 else 21)+p+2 ∧
  a*((p+5)/2)/2+a*((q+2)/2)<(if free then 17 else 21)+(a-4)*δ+p+q+2

private instance (free : Bool) (p q a δ : Nat) : Decidable (margin free p q a δ) := by
  unfold margin
  infer_instance

private def enough (free : Bool) (p q : Nat) : Bool :=
  decide (margin free p q 4 (baseDegree p)) ||
    (decide (margin free p q 5 (baseDegree p)) || decide (margin free p q 6 (baseDegree p)))

private def verify (free : Bool) : Bool :=
  (List.range 110).all fun i =>
    let p := 17+i
    (List.range (Odd67Routes.width p-8)).all fun j => enough free p (7+j)

private theorem ordinary : verify false=true := by decide +kernel
private theorem triangles_absent : verify true=true := by decide +kernel

private theorem choose_sectors (free : Bool) {p q : Nat} (floor : 17≤p) (cap : p≤126)
    (lo : 7≤q) (hi : q+2≤Odd67Routes.width p) :
    ∃ a,4≤a ∧ a≤6 ∧ margin free p q a (baseDegree p) := by
  have checked : verify free=true := by
    cases free
    · exact ordinary
    exact triangles_absent
  have row := List.all_eq_true.mp checked (p-17) (List.mem_range.mpr (by omega))
  simp only [show 17+(p-17)=p by omega] at row
  have column := List.all_eq_true.mp row (q-7) (List.mem_range.mpr (by omega))
  simp only [show 7+(q-7)=q by omega] at column
  rcases Bool.or_eq_true_iff.mp column with a | other
  · exact ⟨4,by decide,by decide,of_decide_eq_true a⟩
  rcases Bool.or_eq_true_iff.mp other with a | a
  · exact ⟨5,by decide,by decide,of_decide_eq_true a⟩
  exact ⟨6,by decide,by decide,of_decide_eq_true a⟩

theorem lift (free : Bool) {m p q δ : Nat} (range : 38≤m) (degree : m+7≤δ)
    (last : p≤2*m-2) (floor : 17≤p) (cap : p≤126)
    (lo : 7≤q) (hi : q+2≤Odd67Routes.width p) :
    ∃ a,4≤a ∧ a≤6 ∧ margin free p q a δ := by
  obtain ⟨a,lower,upper,first,second⟩ := choose_sectors free floor cap lo hi
  refine ⟨a,lower,upper,first,?_⟩
  have leastM : max 38 ((p+3)/2)≤m := max_le range (by omega)
  have adequate : baseDegree p≤δ := by unfold baseDegree;omega
  have multiply := Nat.mul_le_mul_left (a-4) adequate
  omega

#print axioms lift
end Erdos556External.OddGeneralLongBudget
