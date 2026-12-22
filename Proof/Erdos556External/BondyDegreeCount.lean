module
import all Erdos556External.BondyShortening
import all Erdos556External.CutEdgeBudget

/-! Private #556, Christian Hissibini.
Strict edge-density part of Bondy1971: the chord pairing forces C_(n-1).
No equality classification, near-quarter Brandt theorem or finite chord
enumeration. All chords, degrees and cycles belong to the actual graph.
Named consumer: strict-quarter Hamiltonian pancyclicity induction.
-/
namespace Erdos556External.BondyDegreeCount
open RamseyC9 ExteriorBlockReduction BondyShortening
set_option autoImplicit false
universe u

private theorem spanning_surjective {n : Nat} (f : Fin n → Fin n) (injective : Function.Injective f) :
    ∀ v,∃ i,f i=v := by
  intro v
  apply Classical.byContradiction
  intro none
  have sub : v::(List.finRange n).map f ⊆ List.finRange n := fun _ _ => List.mem_finRange _
  have nd : ((List.finRange n).map f).Nodup :=
    (List.nodup_finRange n).map _ (fun _ _ different same => different (injective same))
  have absent : v ∉ (List.finRange n).map f := by
    intro member
    obtain ⟨i,_,same⟩ := List.mem_map.mp member
    exact none ⟨i,same⟩
  have count := (List.nodup_cons.mpr ⟨absent,nd⟩).length_le_of_subset sub
  simp only [List.length_cons,List.length_map,List.length_finRange] at count
  omega

private theorem labels_perm {n : Nat} (f : Fin n → Fin n) (injective : Function.Injective f) :
    ((List.finRange n).map f).Perm (List.finRange n) := by
  apply (List.perm_ext_iff_of_nodup
    ((List.nodup_finRange n).map _ (fun _ _ different same => different (injective same)))
    (List.nodup_finRange n)).mpr
  intro v
  simp only [List.mem_finRange,iff_true]
  obtain ⟨i,same⟩ := spanning_surjective f injective v
  exact List.mem_map.mpr ⟨i,List.mem_finRange i,same⟩

private theorem shift_injective {n : Nat} (r : Fin n) :
    Function.Injective (fun i : Fin n => cycleStep i r.val) := by
  intro a b same
  apply cycleRotation_injective r
  simpa only [cycleStep,Nat.add_comm] using same

private theorem count_or {V : Type u} (xs : List V) (p q : V → Bool)
    (disjoint : ∀ x,¬ (p x=true ∧ q x=true)) :
    xs.countP p+xs.countP q=xs.countP (fun x => p x || q x) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    cases hp : p x <;> cases hq : q x
    all_goals simp only [List.countP_cons,hp,hq,Bool.false_eq_true,ite_false,ite_true,
      Bool.false_or,Bool.true_or]
    all_goals first | omega | exact False.elim (disjoint x ⟨hp,hq⟩)

private theorem sum_add {V : Type u} (xs : List V) (f g : V → Nat) :
    (xs.map (fun x => f x+g x)).sum=(xs.map f).sum+(xs.map g).sum := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.map_cons,List.sum_cons,ih]
    omega

private theorem sum_perm {xs ys : List Nat} (permutation : xs.Perm ys) : xs.sum=ys.sum := by
  induction permutation with
  | nil => rfl
  | cons a _ ih => simpa only [List.sum_cons] using congrArg (a+·) ih
  | swap a b xs => simp only [List.sum_cons];omega
  | trans _ _ first second => exact first.trans second

theorem hamiltonian_predecessor_cycle {n : Nat} (G : Graph n) (four : 4 ≤ n)
    (cycle : Fin n → Fin n) (injective : Function.Injective cycle)
    (rim : ∀ i,G.Adj (cycle i) (cycle (cycleStep i 1)))
    (density : n*n < 4*G.edgeCount) : ContainsExact G (n-1) := by
  classical
  apply Classical.byContradiction
  intro noCycle
  let zero : Fin n := ⟨0,by omega⟩
  let last : Fin n := ⟨n-1,by omega⟩
  let two : Fin n := ⟨2,by omega⟩
  let rotated (i j : Fin n) := cycle (cycleStep i j.val)
  have rotatedInjective (i : Fin n) : Function.Injective (rotated i) := injective.comp (cycleRotation_injective i)
  have rotatedRim (i : Fin n) : ∀ j,G.Adj (rotated i j) (rotated i (cycleStep j 1)) := by
    intro j
    have same : cycleStep (cycleStep i j.val) 1=cycleStep i (cycleStep j 1).val := by
      apply Fin.ext
      change ((i.val+j.val)%n+1)%n=(i.val+(j.val+1)%n)%n
      rw [Nat.mod_add_mod,Nat.add_mod_mod,Nat.add_assoc]
    simpa only [rotated,same] using rim (cycleStep i j.val)
  have each (i : Fin n) :
      G.degreeIn (List.finRange n) (rotated i last)+G.degreeIn (List.finRange n) (rotated i zero) ≤ n := by
    let p := fun j => decide (G.Adj (rotated i last) (rotated i j))
    let q := fun j => decide (G.Adj (rotated i zero) (rotated i (cycleStep j 2)))
    have disjoint : ∀ j,¬ (p j=true ∧ q j=true) := by
      intro j both
      exact noCycle (two_chord_shortening G four (rotated i) (rotatedInjective i) (rotatedRim i) j
        (of_decide_eq_true both.1) (of_decide_eq_true both.2))
    have count := count_or (List.finRange n) p q disjoint
    have cap := List.countP_le_length (l := List.finRange n) (p := fun j => p j || q j)
    rw [List.length_finRange] at cap
    have left := (labels_perm (rotated i) (rotatedInjective i)).countP_eq
      (fun v => decide (G.Adj (rotated i last) v))
    have right := (labels_perm (fun j => rotated i (cycleStep j 2))
      ((rotatedInjective i).comp (shift_injective two))).countP_eq
      (fun v => decide (G.Adj (rotated i zero) v))
    simp only [List.countP_map] at left right
    change (List.finRange n).countP p=G.degreeIn (List.finRange n) (rotated i last) at left
    change (List.finRange n).countP q=G.degreeIn (List.finRange n) (rotated i zero) at right
    omega
  let f := fun i => G.degreeIn (List.finRange n) (rotated i last)
  let g := fun i => G.degreeIn (List.finRange n) (rotated i zero)
  have budget := CutEdgeBudget.row_sum_le (List.finRange n) (fun i => f i+g i) n (fun i _ => each i)
  rw [List.length_finRange,sum_add] at budget
  have firstPerm := (labels_perm (fun i => rotated i last) (injective.comp (shift_injective last))).map
    (G.degreeIn (List.finRange n))
  have secondPerm := (labels_perm (fun i => rotated i zero) (injective.comp (shift_injective zero))).map
    (G.degreeIn (List.finRange n))
  have firstSum := sum_perm firstPerm
  have secondSum := sum_perm secondPerm
  simp only [List.map_map,Function.comp_def] at firstSum secondSum
  have degree := G.degree_sum (List.finRange n)
  rw [G.edgeCountIn_finRange] at degree
  change ((List.finRange n).map f).sum=((List.finRange n).map (G.degreeIn (List.finRange n))).sum at firstSum
  change ((List.finRange n).map g).sum=((List.finRange n).map (G.degreeIn (List.finRange n))).sum at secondSum
  omega

#check hamiltonian_predecessor_cycle
#print axioms hamiltonian_predecessor_cycle

end Erdos556External.BondyDegreeCount

