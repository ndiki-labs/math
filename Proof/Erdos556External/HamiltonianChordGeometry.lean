module
import all Erdos556External.BondyShortening

/-! Private #556, Christian Hissibini.
Necessary geometry for Nikiforov--Schelp Lemma14 (v2, section4.1).
A pair of shifted ACTUAL chords shortens the simple cycle by one.
Transport the proved canonical two-chord construction by cyclic rotation.
No order enumeration, Ramsey number or stability theorem is assumed.
WIP: not yet independently admitted with its parity-kernel consumer.
-/
namespace Erdos556External.HamiltonianChordGeometry
open RamseyC9 ExteriorBlockReduction
set_option autoImplicit false

theorem short_cycle_of_shifted_chords {N n : Nat} (G : Graph N) (four : 4 ≤ n)
    (cycle : Fin n → Fin N) (injective : Function.Injective cycle)
    (rim : ∀ i,G.Adj (cycle i) (cycle (cycleStep i 1)))
    (a b : Fin n) (first : G.Adj (cycle a) (cycle b))
    (second : G.Adj (cycle (cycleStep a 2)) (cycle (cycleStep b 1))) :
    ContainsExact G (n-1) := by
  let start := cycleStep b 1
  let order := fun i : Fin n => cycle (cycleStep start i.val)
  let zero : Fin n := ⟨0,by omega⟩
  let last : Fin n := ⟨n-1,by omega⟩
  let j : Fin n := ⟨(a.val+n-start.val)%n,Nat.mod_lt _ (by omega)⟩
  have shifted (i : Fin n) (l : Nat) :
      cycleStep (cycleStep start i.val) l=cycleStep start (cycleStep i l).val := by
    apply Fin.ext
    change ((start.val+i.val)%n+l)%n=(start.val+(i.val+l)%n)%n
    rw [Nat.mod_add_mod,Nat.add_mod_mod,Nat.add_assoc]
  have lastIndex : cycleStep start last.val=b := by
    change cycleStep (cycleStep b 1) (n-1)=b
    rw [cycleStep_add,show 1+(n-1)=n by omega,cycleStep_period]
  have zeroIndex : cycleStep start zero.val=start := by
    apply Fin.ext
    change (start.val+0)%n=start.val
    rw [Nat.add_zero,Nat.mod_eq_of_lt start.isLt]
  have anchorIndex : cycleStep start j.val=a := by
    apply Fin.ext
    change (start.val+((a.val+n-start.val)%n))%n=a.val
    rw [Nat.add_mod_mod,show start.val+(a.val+n-start.val)=a.val+n by have := start.isLt;omega,
      Nat.add_mod_right,Nat.mod_eq_of_lt a.isLt]
  have twoIndex : cycleStep start (cycleStep j 2).val=cycleStep a 2 :=
    (shifted j 2).symm.trans (congrArg (fun x => cycleStep x 2) anchorIndex)
  have orderDistinct : Function.Injective order := injective.comp (cycleRotation_injective start)
  have orderRim : ∀ i,G.Adj (order i) (order (cycleStep i 1)) := by
    intro i
    simpa only [order,shifted] using rim (cycleStep start i.val)
  apply BondyShortening.two_chord_shortening G four order orderDistinct orderRim j
  · change G.Adj (cycle (cycleStep start last.val)) (cycle (cycleStep start j.val))
    rw [lastIndex,anchorIndex]
    exact G.symmetric first
  · change G.Adj (cycle (cycleStep start zero.val)) (cycle (cycleStep start (cycleStep j 2).val))
    rw [zeroIndex,twoIndex]
    exact G.symmetric second


theorem short_cycle_of_two_step_chord {N n : Nat} (G : Graph N) (four : 4 ≤ n)
    (cycle : Fin n → Fin N) (injective : Function.Injective cycle)
    (rim : ∀ i,G.Adj (cycle i) (cycle (cycleStep i 1)))
    (a : Fin n) (chord : G.Adj (cycle a) (cycle (cycleStep a 2))) :
    ContainsExact G (n-1) := by
  have back : cycleStep (cycleStep a 2) (n-2)=a := by
    rw [cycleStep_add,show 2+(n-2)=n by omega,cycleStep_period]
  let P := (G.path_along_cycle cycle injective rim (cycleStep a 2)
    (show n-2 < n by omega)).reframe rfl (congrArg cycle back)
  have actual : ContainsExact G (n-2+1) :=
    ⟨P.vertex,P.injective,G.cycle_embedding_of_closed_path P chord⟩
  have length : n-2+1=n-1 := by omega
  rwa [length] at actual

#check short_cycle_of_two_step_chord
#print axioms short_cycle_of_two_step_chord

#check short_cycle_of_shifted_chords
#print axioms short_cycle_of_shifted_chords
end Erdos556External.HamiltonianChordGeometry

