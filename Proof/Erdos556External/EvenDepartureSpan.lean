module
import Lean.Elab.Tactic.Omega

/-! Christian Hissibini, private candidate. The long-range branch
of the departure count from r85 threshold38, section 3. Eight
consecutive gaps without a usable pair cost an extra `u`. -/
namespace Erdos556External.EvenDepartureSpan

set_option autoImplicit false

def shortCapacity (p : Nat) : Nat := 8*(p/16)+min 8 (p%16+1)

def shortCode (x : Nat) : Nat := 8*(x/16)+x%8

theorem short_code_bound {x p : Nat} (fits : x≤p) : shortCode x<shortCapacity p := by
  unfold shortCode shortCapacity
  have group : x/16≤p/16 := by omega
  by_cases sameGroup : x/16=p/16
  · have lastGroup : x%8≤p%16 := by omega
    have digit : x%8<8 := Nat.mod_lt _ (by decide)
    have before : 8*(x/16)+x%8<8*(p/16)+(x%8+1) := by omega
    exact Nat.lt_of_lt_of_le before (Nat.add_le_add_left (Nat.le_min.mpr ⟨by omega, by omega⟩) _)
  have previous : x/16<p/16 := by omega
  omega

theorem short_code_collision {x y : Nat} (same : shortCode x=shortCode y) :
    x=y ∨ x+8=y ∨ y+8=x := by
  unfold shortCode at same
  omega

def Enough (p u d : Nat) : Prop :=
  if u<14 then shortCapacity p<d else p<d-1+((d-1)/8)*u

instance (p u d : Nat) : Decidable (Enough p u d) := by
  unfold Enough
  infer_instance

private theorem span (x : Nat → Nat) (last : Nat)
    (strict : ∀ i j, i<j → j≤last → x i<x j)
    (a d : Nat) (inside : a+d≤last) : x a+d≤x (a+d) := by
  induction d with
  | zero => simp
  | succ d previous =>
    have prior := previous (by omega)
    have step := strict (a+d) (a+d+1) (by omega) (by omega)
    change x a+(d+1)≤x (a+d+1)
    omega

private theorem block (x : Nat → Nat) (last u a : Nat) (room : a+8≤last) (wide : 14≤u)
    (strict : ∀ i j, i<j → j≤last → x i<x j)
    (missing : ∀ i j, i<j → j≤last → x i+8≤x j → x i+u<x j) :
    x a+u+8≤x (a+8) := by
  have gap : ∃ d, d<8 ∧ x (a+d)+u<x (a+d+1) := by
    apply Classical.byContradiction
    intro absent
    have adjacent (d : Nat) (inside : d<8) : x (a+d+1)≤x (a+d)+7 := by
      apply Nat.le_of_not_gt
      intro far
      exact absent ⟨d, inside, missing (a+d) (a+d+1) (by omega) (by omega) (by omega)⟩
    have compact (d : Nat) (inside : d≤8) : x (a+d)≤x a+7 := by
      induction d with
      | zero => simp
      | succ d previous =>
        have prior := previous (by omega)
        have step := adjacent d (by omega)
        change x (a+d+1)≤x a+7
        apply Nat.le_of_not_gt
        intro far
        have jump := missing a (a+d+1) (by omega) (by omega) (by omega)
        omega
    have compressed := compact 8 (by decide)
    have expanded := span x last strict a 8 room
    omega
  obtain ⟨d, inside, jump⟩ := gap
  have before := span x last strict a d (by omega)
  have after := span x last strict (a+d+1) (7-d) (by omega)
  rw [show a+d+1+(7-d)=a+8 by omega] at after
  omega

theorem span_without_gap (x : Nat → Nat) (last u : Nat) (wide : 14≤u)
    (strict : ∀ i j, i<j → j≤last → x i<x j)
    (missing : ∀ i j, i<j → j≤last → x i+8≤x j → x i+u<x j) :
    last+(last/8)*u≤x last := by
  have blocks (b : Nat) (room : 8*b≤last) : b*(u+8)≤x (8*b) := by
    induction b with
    | zero => simp
    | succ b previous =>
      have prior := previous (by omega)
      have step := block x last u (8*b) (by omega) wide strict missing
      rw [Nat.succ_mul, show 8*(b+1)=8*b+8 by omega]
      omega
  let b := last/8
  have room : 8*b≤last := by dsimp only [b]; omega
  have fullBlocks := blocks b room
  have suffix := span x last strict (8*b) (last-8*b) (by omega)
  rw [show 8*b+(last-8*b)=last by omega] at suffix
  rw [Nat.mul_add, Nat.mul_comm b 8] at fullBlocks
  change last+b*u≤x last
  omega

theorem exists_gap (x : Nat → Nat) (last u p : Nat) (wide : 14≤u)
    (strict : ∀ i j, i<j → j≤last → x i<x j) (fits : x last≤p)
    (enough : p<last+(last/8)*u) :
    ∃ i j, i<j ∧ j≤last ∧ x i+8≤x j ∧ x j≤x i+u := by
  apply Classical.byContradiction
  intro absent
  have missing (i j : Nat) (ordered : i<j) (within : j≤last) (far : x i+8≤x j) :
      x i+u<x j :=
    Nat.lt_of_not_ge (fun near => absent ⟨i,j,ordered,within,far,near⟩)
  have lower := span_without_gap x last u wide strict missing
  omega

#print axioms exists_gap
#print axioms short_code_bound
#print axioms short_code_collision

end Erdos556External.EvenDepartureSpan
