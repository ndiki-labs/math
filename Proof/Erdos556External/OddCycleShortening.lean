module
import all Erdos556External.HamiltonianChordGeometry

/-! Private #556, Christian Hissibini.
Necessary consumer: ConsecutiveCycleRequirement.Upper, still OPEN.
Károlyi--Rosta2001 Lemma2.1(1), pp90--91, visually reviewed primary PDF.
Construct the actual cyclic permutations; no order or shortcut is supplied.
WIP outside the admitted inventory; no master/Ramsey claim.
-/
namespace Erdos556External.OddCycleShortening
open RamseyC9 ExteriorBlockReduction HamiltonianChordGeometry
set_option autoImplicit false
set_option maxRecDepth 2048

private def doubleOrder {r : Nat} (i : Fin (2*r+1)) : Fin (2*r+1) :=
  ⟨if i.val≤r then 2*i.val else 2*(i.val-r-1)+1,by
    have bound := i.isLt
    split <;> omega⟩

private theorem double_injective (r : Nat) : Function.Injective (@doubleOrder r) := by
  intro i j equal
  have values := congrArg (fun q : Fin (2*r+1) => q.val) equal
  change (if i.val≤r then 2*i.val else 2*(i.val-r-1)+1)=
    (if j.val≤r then 2*j.val else 2*(j.val-r-1)+1) at values
  apply Fin.ext
  (repeat' (split at values)) <;> omega

private theorem double_surjective (r : Nat) : Function.Surjective (@doubleOrder r) := by
  intro j
  have bound := j.isLt
  by_cases even : j.val%2=0
  · let i : Fin (2*r+1) := ⟨j.val/2,by omega⟩
    refine ⟨i,?_⟩
    apply Fin.ext
    have low : i.val≤r := by dsimp only [i];omega
    simp only [doubleOrder,ite_eq_left low]
    dsimp only [i]
    omega
  · let i : Fin (2*r+1) := ⟨r+1+j.val/2,by omega⟩
    refine ⟨i,?_⟩
    apply Fin.ext
    have high : ¬ i.val≤r := by dsimp only [i];omega
    simp only [doubleOrder,ite_eq_right high]
    dsimp only [i]
    omega

private theorem double_step {r : Nat} (positive : 1≤r) (i : Fin (2*r+1)) :
    doubleOrder (cycleStep i 1)=cycleStep (doubleOrder i) 2 := by
  have bound := i.isLt
  by_cases last : i.val+1=2*r+1
  · have nextValue : (cycleStep i 1).val=0 := by
      change (i.val+1)%(2*r+1)=0
      rw [last,Nat.mod_self]
    have value : (doubleOrder i).val+2=2*r+1 := by
      simp only [doubleOrder]
      split <;> omega
    apply Fin.ext
    change (doubleOrder (cycleStep i 1)).val=((doubleOrder i).val+2)%(2*r+1)
    rw [value,Nat.mod_self]
    simp [doubleOrder,nextValue]
  · have nextValue : (cycleStep i 1).val=i.val+1 := Nat.mod_eq_of_lt (by omega)
    by_cases middle : i.val=r
    · have value : (doubleOrder i).val+2=(2*r+1)+1 := by
        simp only [doubleOrder,ite_eq_left (show i.val≤r by omega)]
        omega
      apply Fin.ext
      change (doubleOrder (cycleStep i 1)).val=((doubleOrder i).val+2)%(2*r+1)
      rw [value,Nat.add_mod_left,Nat.mod_eq_of_lt (show 1<2*r+1 by omega)]
      simp only [doubleOrder,nextValue,ite_eq_right (show ¬ i.val+1≤r by omega)]
      omega
    · have below : (doubleOrder i).val+2<2*r+1 := by
        simp only [doubleOrder]
        split <;> omega
      apply Fin.ext
      change (doubleOrder (cycleStep i 1)).val=((doubleOrder i).val+2)%(2*r+1)
      rw [Nat.mod_eq_of_lt below]
      simp only [doubleOrder,nextValue]
      (repeat' split) <;> omega

private def detourOrder {r : Nat} (three : 3≤r) (i : Fin (2*r)) : Fin (2*r+1) :=
  ⟨if i.val=0 then 0 else if i.val=1 then 3 else if i.val<r then 2*i.val+2
    else if i.val=r then 1 else if i.val=2*r-1 then 2 else 4*r-2*i.val+1,by
    have bound := i.isLt
    (repeat' split) <;> omega⟩

private theorem detour_injective {r : Nat} (three : 3≤r) :
    Function.Injective (detourOrder three) := by
  intro i j equal
  have bi := i.isLt
  have bj := j.isLt
  have values := congrArg (fun q : Fin (2*r+1) => q.val) equal
  simp only [detourOrder] at values
  apply Fin.ext
  (repeat' (split at values)) <;> omega

private theorem detour_jumps {r : Nat} (three : 3≤r) (i : Fin (2*r)) :
    let a := (detourOrder three i).val
    let b := (detourOrder three (cycleStep i 1)).val
    (b=a+2 ∨ b+(2*r+1)=a+2) ∨ (a=b+2 ∨ a+(2*r+1)=b+2) ∨
    (b=a+3 ∨ b+(2*r+1)=a+3) ∨ (a=b+3 ∨ a+(2*r+1)=b+3) := by
  have bound := i.isLt
  by_cases last : i.val+1=2*r
  · have nextValue : (cycleStep i 1).val=0 := by
      change (i.val+1)%(2*r)=0
      rw [last,Nat.mod_self]
    dsimp only
    have lastValue : i.val=2*r-1 := by omega
    simp [detourOrder,nextValue,lastValue,
      show 2*r-1≠0 by omega,show 2*r-1≠1 by omega,
      show ¬2*r-1<r by omega,show 2*r-1≠r by omega]
  · have nextValue : (cycleStep i 1).val=i.val+1 := Nat.mod_eq_of_lt (by omega)
    dsimp only
    simp only [detourOrder,nextValue]
    (repeat' split) <;> omega

private theorem gap_step {n jump : Nat} (a b : Fin n)
    (gap : b.val=a.val+jump ∨ b.val+n=a.val+jump) : b=cycleStep a jump := by
  apply Fin.ext
  change b.val=(a.val+jump)%n
  rcases gap with direct | wrap
  · rw [←direct,Nat.mod_eq_of_lt b.isLt]
  · rw [←wrap,Nat.add_mod_right,Nat.mod_eq_of_lt b.isLt]

private theorem cycle_from_two_and_three_chords {N r : Nat} (three : 3≤r)
    (H : Graph N) (cycle : Fin (2*r+1) → Fin N) (distinct : Function.Injective cycle)
    (twoChords : ∀ i,H.Adj (cycle i) (cycle (cycleStep i 2)))
    (threeChords : ∀ i,H.Adj (cycle i) (cycle (cycleStep i 3))) :
    ContainsExact H (2*r) := by
  refine ⟨cycle ∘ detourOrder three,distinct.comp (detour_injective three),?_⟩
  intro i
  rcases detour_jumps three i with forwardTwo | backwardTwo | forwardThree | backwardThree
  · have step := gap_step _ _ forwardTwo
    change H.Adj (cycle (detourOrder three i)) (cycle (detourOrder three (cycleStep i 1)))
    rw [step]
    exact twoChords _
  · have step := gap_step _ _ backwardTwo
    change H.Adj (cycle (detourOrder three i)) (cycle (detourOrder three (cycleStep i 1)))
    rw [step]
    exact H.symmetric (twoChords _)
  · have step := gap_step _ _ forwardThree
    change H.Adj (cycle (detourOrder three i)) (cycle (detourOrder three (cycleStep i 1)))
    rw [step]
    exact threeChords _
  · have step := gap_step _ _ backwardThree
    change H.Adj (cycle (detourOrder three i)) (cycle (detourOrder three (cycleStep i 1)))
    rw [step]
    exact H.symmetric (threeChords _)

private theorem double_two {r : Nat} (positive : 1≤r) (i : Fin (2*r+1)) :
    doubleOrder (cycleStep i 2)=cycleStep (doubleOrder i) 4 := by
  calc
    _ = doubleOrder (cycleStep (cycleStep i 1) 1) := by rw [cycleStep_add]
    _ = cycleStep (doubleOrder (cycleStep i 1)) 2 := double_step positive _
    _ = cycleStep (cycleStep (doubleOrder i) 2) 2 := by rw [double_step positive]
    _ = _ := cycleStep_add _ 2 2

private theorem jump_ne {n jump : Nat} (a : Fin n) (positive : 0<jump) (small : jump<n) :
    a≠cycleStep a jump := by
  intro same
  let zero : Fin n := ⟨0,by omega⟩
  let target : Fin n := ⟨jump,small⟩
  have zeroStep : cycleStep a zero.val=a := by
    apply Fin.ext
    change (a.val+0)%n=a.val
    rw [Nat.add_zero,Nat.mod_eq_of_lt a.isLt]
  have equal : cycleStep a zero.val=cycleStep a target.val := zeroStep.trans same
  have impossible := congrArg (fun q : Fin n => q.val) (cycleRotation_injective a equal)
  change 0=jump at impossible
  omega

theorem even_cycle_of_odd_cycle {N r : Nat} (three : 3≤r) (G H : Graph N)
    (cycle : Fin (2*r+1) → Fin N) (distinct : Function.Injective cycle)
    (rim : ∀ i,G.Adj (cycle i) (cycle (cycleStep i 1)))
    (covers : ∀ i j,i≠j → G.Adj (cycle i) (cycle j) ∨ H.Adj (cycle i) (cycle j)) :
    ContainsExact G (2*r) ∨ ContainsExact H (2*r) := by
  classical
  by_cases first : ContainsExact G (2*r)
  · exact Or.inl first
  by_cases second : ContainsExact H (2*r)
  · exact Or.inr second
  exfalso
  have twoChords (i) : H.Adj (cycle i) (cycle (cycleStep i 2)) := by
    rcases covers i (cycleStep i 2) (jump_ne i (by omega) (by omega)) with chord | good
    · have short := short_cycle_of_two_step_chord G (by omega) cycle distinct rim i chord
      exact False.elim (first (by simpa using short))
    · exact good
  let doubled := cycle ∘ (@doubleOrder r)
  have doubledDistinct : Function.Injective doubled := distinct.comp (double_injective r)
  have doubledRim : ∀ i,H.Adj (doubled i) (doubled (cycleStep i 1)) := by
    intro i
    change H.Adj (cycle (doubleOrder i)) (cycle (doubleOrder (cycleStep i 1)))
    rw [double_step (by omega)]
    exact twoChords _
  have fourChords (a) : G.Adj (cycle a) (cycle (cycleStep a 4)) := by
    obtain ⟨i,hit⟩ := double_surjective r a
    have different : doubleOrder i≠doubleOrder (cycleStep i 2) := by
      intro same
      exact jump_ne i (by omega) (by omega) (double_injective r same)
    rcases covers _ _ different with good | chord
    · have step := @double_two r (by omega) i
      rw [step,hit] at good
      exact good
    · have short := short_cycle_of_two_step_chord H (by omega) doubled doubledDistinct doubledRim i chord
      exact False.elim (second (by simpa using short))
  have threeChords (i) : H.Adj (cycle i) (cycle (cycleStep i 3)) := by
    rcases covers i (cycleStep i 3) (jump_ne i (by omega) (by omega)) with chord | good
    · have shifted : G.Adj (cycle (cycleStep (cycleStep i 3) 2)) (cycle (cycleStep i 1)) := by
        have edge := G.symmetric (fourChords (cycleStep i 1))
        rw [cycleStep_add] at edge ⊢
        exact edge
      have short := short_cycle_of_shifted_chords G (by omega) cycle distinct rim
        (cycleStep i 3) i (G.symmetric chord) shifted
      exact False.elim (first (by simpa using short))
    · exact good
  exact second (cycle_from_two_and_three_chords three H cycle distinct twoChords threeChords)

#check even_cycle_of_odd_cycle
#print axioms even_cycle_of_odd_cycle
end Erdos556External.OddCycleShortening
