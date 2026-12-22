module
import all Erdos556External.MaximalCycleReplacement

/-! Private #556, Christian Hissibini. Necessary continuation of KR4.3.
Candidate, not admitted. Keep the same real cycle and window family.
-/
namespace Erdos556External.AlternatingCycleWindow
open RamseyC9 ExteriorBlockReduction
set_option autoImplicit false

private def swapLastIndex (q : Nat) (positive : 1≤q) (i : Fin (q+1)) : Fin (q+1) :=
  if i=Fin.last q then ⟨q-1,by omega⟩
  else if i=⟨q-1,by omega⟩ then Fin.last q else i

private theorem last_ne_previous (q : Nat) (positive : 1≤q) :
    Fin.last q≠(⟨q-1,by omega⟩ : Fin (q+1)) := by
  intro equal
  have values := congrArg (fun i : Fin (q+1) => i.val) equal
  change q=q-1 at values
  omega

private theorem swapLast_last (q : Nat) (positive : 1≤q) :
    swapLastIndex q positive (Fin.last q)=⟨q-1,by omega⟩ := by
  simp [swapLastIndex]

private theorem swapLast_previous (q : Nat) (positive : 1≤q) :
    swapLastIndex q positive ⟨q-1,by omega⟩=Fin.last q := by
  simp [swapLastIndex,Ne.symm (last_ne_previous q positive)]

private theorem swapLast_injective (q : Nat) (positive : 1≤q) :
    Function.Injective (swapLastIndex q positive) := by
  have twice : ∀ i,swapLastIndex q positive (swapLastIndex q positive i)=i := by
    intro i
    by_cases last : i=Fin.last q
    · subst i
      rw [swapLast_last,swapLast_previous]
    · by_cases previous : i=(⟨q-1,by omega⟩ : Fin (q+1))
      · subst i
        rw [swapLast_previous,swapLast_last]
      · simp only [swapLastIndex,ite_eq_right last,ite_eq_right previous]
  intro i j equal
  have same := congrArg (swapLastIndex q positive) equal
  simpa only [twice] using same

noncomputable def Window.swapLastOuter {N L m : Nat} {H : Graph N} {cycle : Fin L → Fin N}
    {E : List (Fin N)} (W : Window H cycle E m)
    (previous : ∀ i : Fin W.anchors,i.val+2=W.anchors →
      H.Adj (W.outer (Fin.last W.anchors)) (cycle (cycleStep W.base (W.offset i)))) :
    Window H cycle E m := by
  let swap := swapLastIndex W.anchors W.positive
  let outer := W.outer ∘ swap
  refine { W with
    outer := outer
    outer_injective := W.outer_injective.comp (swapLast_injective _ _)
    outer_mem := fun i => W.outer_mem (swap i)
    left_edge := ?_
    right_edge := ?_ }
  · intro i
    have notLast : i.castSucc≠Fin.last W.anchors := by
      intro equal
      have values := congrArg (fun j : Fin (W.anchors+1) => j.val) equal
      have bound := i.isLt
      change i.val=W.anchors at values
      omega
    by_cases atPrevious : i.castSucc=(⟨W.anchors-1,by have := W.positive;omega⟩ : Fin (W.anchors+1))
    · have index : i=W.lastIndex := by
        apply Fin.ext
        exact congrArg (fun j : Fin (W.anchors+1) => j.val) atPrevious
      have next : i.succ=Fin.last W.anchors := Fin.ext (by
        change i.val+1=W.anchors
        have values := congrArg (fun j : Fin (W.anchors+1) => j.val) atPrevious
        have positive := W.positive
        change i.val=W.anchors-1 at values
        omega)
      have edge := H.symmetric (W.right_edge i)
      rw [next] at edge
      simpa only [outer,Function.comp_apply,swap,swapLastIndex,ite_eq_right notLast,
        ite_eq_left atPrevious] using edge
    · simpa only [outer,Function.comp_apply,swap,swapLastIndex,ite_eq_right notLast,
        ite_eq_right atPrevious] using W.left_edge i
  · intro i
    by_cases atLast : i.succ=Fin.last W.anchors
    · have current : i.castSucc=(⟨W.anchors-1,by have := W.positive;omega⟩ : Fin (W.anchors+1)) := by
        apply Fin.ext
        change i.val=W.anchors-1
        have values := congrArg (fun j : Fin (W.anchors+1) => j.val) atLast
        have positive := W.positive
        change i.val+1=W.anchors at values
        omega
      have edge := H.symmetric (W.left_edge i)
      simpa only [outer,Function.comp_apply,swap,atLast,swapLast_last,current] using edge
    · by_cases atPrevious : i.succ=(⟨W.anchors-1,by have := W.positive;omega⟩ : Fin (W.anchors+1))
      · have before : i.val+2=W.anchors := by
          have values := congrArg (fun j : Fin (W.anchors+1) => j.val) atPrevious
          have positive := W.positive
          change i.val+1=W.anchors-1 at values
          omega
        simpa only [outer,Function.comp_apply,swap,swapLastIndex,ite_eq_right atLast,
          ite_eq_left atPrevious] using H.symmetric (previous i before)
      · simpa only [outer,Function.comp_apply,swap,swapLastIndex,ite_eq_right atLast,
          ite_eq_right atPrevious] using W.right_edge i

private theorem Prepared.avoids_outer {N m : Nat} {G H : Graph N} (P : Prepared G H m)
    (w : Fin N) (avoid : ∀ k,w≠P.path.vertex k) : ∀ i,w≠P.window.outer i := by
  intro i equal
  let k : Fin (2*P.window.anchors+1) := ⟨2*i.val,by have := i.isLt;omega⟩
  have atOuter : P.path.vertex k=P.window.outer i := by
    rw [P.path_order]
    split
    · apply congrArg P.window.outer
      apply Fin.ext
      change (2*i.val)/2=i.val
      omega
    · rename_i odd
      change ¬(2*i.val)%2=0 at odd
      omega
  exact avoid k (equal.trans atOuter.symm)

private theorem complete_orientation {N m : Nat} {G H : Graph N} (P : Prepared G H m)
    (covers : ∀ x y,x≠y → G.Adj x y ∨ H.Adj x y) :
    ∀ x y,x≠y → (if P.red_first then G else H).Adj x y ∨ (if P.red_first then H else G).Adj x y := by
  intro x y different
  rcases covers x y different with first | second
  · cases flag : P.red_first <;> simp [first]
  · cases flag : P.red_first <;> simp [second]

private theorem red_maximum {N m : Nat} {G H : Graph N} (P : Prepared G H m) :
    ¬(if P.red_first then G else H).HasCycleAtLeast (P.length+1) := by
  cases flag : P.red_first
  · simpa [flag] using P.max_second
  · simpa [flag] using P.max_first

theorem recruit_far_endpoint_contacts {m : Nat} (six : 6≤m) (G H : Graph (3*m+1))
    (covers : ∀ x y,x≠y → G.Adj x y ∨ H.Adj x y)
    (noGodd : ¬ContainsExact G (2*m+1)) (noHodd : ¬ContainsExact H (2*m+1))
    (noGeven : ¬ContainsExact G (2*m+2)) (noHeven : ¬ContainsExact H (2*m+2)) :
    ∃ P : Prepared G H m,
      P.window.anchors+1<m → P.window.lastOffset+6≤P.length →
      ∃ fresh : Fin 2 → Fin (3*m+1),Function.Injective fresh ∧ (∀ i,fresh i∈P.E) ∧
        (∀ i k,fresh i≠P.path.vertex k) ∧
        (if P.red_first then G else H).Adj (P.window.outer (Fin.last P.window.anchors))
          (P.cycle (cycleStep P.window.base (P.window.lastOffset+1))) ∧
        (∀ i,(if P.red_first then G else H).Adj (fresh i)
            (P.cycle (cycleStep P.window.base P.window.lastOffset)) ∧
          (if P.red_first then G else H).Adj (fresh i)
            (P.cycle (cycleStep P.window.base (P.window.lastOffset+2)))) ∧
        ∀ gap : Nat,gap=1 ∨ gap=2 →
          (if P.red_first then H else G).Adj (P.window.outer (Fin.last P.window.anchors))
            (P.cycle (cycleStep (cycleStep P.window.base P.window.lastOffset) (2+gap))) ∧
          (if P.red_first then H else G).Adj (P.window.outer (Fin.last P.window.anchors))
            (P.cycle (cycleStep (cycleStep P.window.base P.window.lastOffset) (P.length-gap))) := by
  obtain ⟨P,forced⟩ := recruit_forced_contacts six G H covers noGodd noHodd noGeven noHeven
  refine ⟨P,?_⟩
  intro slack room
  obtain ⟨fresh,distinct,inE,avoid,endRed,_,contacts⟩ := forced slack room
  let R := if P.red_first then G else H
  let B := if P.red_first then H else G
  let base := cycleStep P.window.base P.window.lastOffset
  let finish := P.window.outer (Fin.last P.window.anchors)
  have freshOutside : ∀ i,fresh 0≠P.cycle i := P.outside _ (inE 0)
  have endOutside : ∀ i,finish≠P.cycle i := P.outside _ (P.window.outer_mem _)
  have different : finish≠fresh 0 := by
    apply Ne.symm
    simpa only [P.path.last] using avoid 0 (Fin.last (2*P.window.anchors))
  have first : R.Adj (fresh 0) (P.cycle (cycleStep base 0)) := by
    simpa only [base,cycleStep_add,Nat.add_zero] using (contacts 0).1
  have second : R.Adj (fresh 0) (P.cycle (cycleStep base 2)) := by
    simpa only [base,cycleStep_add] using (contacts 0).2
  have middle : R.Adj finish (P.cycle (cycleStep base 1)) := by
    simpa only [base,cycleStep_add] using endRed
  refine ⟨fresh,distinct,inE,avoid,endRed,contacts,?_⟩
  intro gap gapSize
  have noForward := MaximalCycleReplacement.two_contacts_forbid_forward_contacts (by omega) R P.cycle
    P.cycle_injective P.red_rim (red_maximum P) base (fresh 0) finish freshOutside endOutside
    different first second middle gap gapSize
  have noBackward := MaximalCycleReplacement.two_contacts_forbid_backward_contacts (by omega) R P.cycle
    P.cycle_injective P.red_rim (red_maximum P) base (fresh 0) finish freshOutside endOutside
    different first second middle gap gapSize
  constructor
  · rcases complete_orientation P covers finish _ (endOutside _) with red | blue
    · exact False.elim (noForward red)
    · exact blue
  · rcases complete_orientation P covers finish _ (endOutside _) with red | blue
    · exact False.elim (noBackward red)
    · exact blue

private theorem blue_before_red {N m : Nat} {G H : Graph N} (P : Prepared G H m)
    (covers : ∀ x y,x≠y → G.Adj x y ∨ H.Adj x y)
    (w : Fin N) (inside : w∈P.E) (i : Fin P.length)
    (contact : (if P.red_first then G else H).Adj w (P.cycle (cycleStep i 1))) :
    (if P.red_first then H else G).Adj w (P.cycle i) := by
  let R := if P.red_first then G else H
  rcases complete_orientation P covers w (P.cycle i) (P.outside w inside i) with red | blue
  · let first := Graph.SimplePath.one (R.symmetric red)
    have fresh : ∀ j,first.vertex j≠P.cycle (cycleStep i 1) := by
      intro j equal
      change (if j.val=0 then P.cycle i else w)=P.cycle (cycleStep i 1) at equal
      split at equal
      · exact Erdos556.next_ne (by have := P.four;omega) i (P.cycle_injective equal)
      · exact P.outside w inside _ equal
    let path := first.snoc (P.cycle (cycleStep i 1)) fresh contact
    have interior : ∀ j,0<j.val → j.val<2 → ∀ t,path.vertex j≠P.cycle t := by
      intro j positive before t
      have location : j=(⟨1,by decide⟩ : Fin 2).castSucc := Fin.ext (show j.val=1 by omega)
      rw [location]
      simpa only [path,Graph.SimplePath.snoc,Fin.lastCases_castSucc,first,Graph.SimplePath.one,
        ite_eq_right (show ¬(1 : Nat)=0 by decide)] using P.outside w inside t
    have impossible := R.longestCycle_ear_bound P.cycle P.cycle_injective P.red_rim (red_maximum P)
      i 1 (by omega) (by have := P.four;omega) (by omega) path interior
    omega
  · exact blue

private theorem previous_contact {N L m : Nat} {B : Graph N} {cycle : Fin L → Fin N}
    {E : List (Fin N)} (W : Window B cycle E m) (four : 4≤L)
    (far : ∀ gap : Nat,gap=1 ∨ gap=2 → B.Adj (W.outer (Fin.last W.anchors))
      (cycle (cycleStep (cycleStep W.base W.lastOffset) (L-gap)))) :
    ∀ i : Fin W.anchors,i.val+2=W.anchors →
      B.Adj (W.outer (Fin.last W.anchors)) (cycle (cycleStep W.base (W.offset i))) := by
  intro i before
  have position : (⟨i.val+1,by omega⟩ : Fin W.anchors)=W.lastIndex := Fin.ext (show i.val+1=W.anchors-1 by omega)
  have step := W.step ⟨i.val,by omega⟩
  rw [position] at step
  change W.lastOffset=W.offset i+1 ∨ W.lastOffset=W.offset i+2 at step
  have turn (gap : Nat) (small : gap≤2) (last : W.lastOffset=W.offset i+gap) :
      cycleStep (cycleStep W.base W.lastOffset) (L-gap)=cycleStep W.base (W.offset i) := by
    rw [cycleStep_add,show W.lastOffset+(L-gap)=W.offset i+L by omega,
      ←cycleStep_add,cycleStep_period]
  rcases step with one | two
  · simpa only [turn 1 (by omega) one] using far 1 (Or.inl rfl)
  · simpa only [turn 2 (by omega) two] using far 2 (Or.inr rfl)

private theorem force_previous_endpoint {N m : Nat} {G H : Graph N} (P : Prepared G H m)
    (covers : ∀ x y,x≠y → G.Adj x y ∨ H.Adj x y)
    (slack : P.window.anchors+1<m) (room : P.window.lastOffset+6≤P.length)
    (fresh : Fin N) (freshIn : fresh∈P.E) (avoid : ∀ k,fresh≠P.path.vertex k)
    (fresh0 : (if P.red_first then G else H).Adj fresh (P.cycle (cycleStep P.window.base P.window.lastOffset)))
    (fresh2 : (if P.red_first then G else H).Adj fresh (P.cycle (cycleStep P.window.base (P.window.lastOffset+2))))
    (far : ∀ gap : Nat,gap=1 ∨ gap=2 → (if P.red_first then H else G).Adj
      (P.window.outer (Fin.last P.window.anchors))
      (P.cycle (cycleStep (cycleStep P.window.base P.window.lastOffset) (P.length-gap)))) :
    (if P.red_first then G else H).Adj (P.window.outer P.window.lastIndex.castSucc)
      (P.cycle (cycleStep P.window.base (P.window.lastOffset+1))) ∧
    ∀ gap : Nat,gap=1 ∨ gap=2 →
      (if P.red_first then H else G).Adj (P.window.outer P.window.lastIndex.castSucc)
        (P.cycle (cycleStep (cycleStep P.window.base P.window.lastOffset) (2+gap))) ∧
      (if P.red_first then H else G).Adj (P.window.outer P.window.lastIndex.castSucc)
        (P.cycle (cycleStep (cycleStep P.window.base P.window.lastOffset) (P.length-gap))) := by
  let R := if P.red_first then G else H
  let B := if P.red_first then H else G
  let W := P.window
  have roomW : W.lastOffset+6≤P.length := room
  let base := cycleStep W.base W.lastOffset
  let finish := W.outer W.lastIndex.castSucc
  have freshAvoid := P.avoids_outer fresh avoid
  let swapped := W.swapLastOuter (previous_contact W P.four far)
  have swappedFresh : ∀ i,fresh≠swapped.outer i := by
    intro i
    exact freshAvoid (swapLastIndex W.anchors W.positive i)
  have blue1 : B.Adj fresh (P.cycle (cycleStep W.base (W.lastOffset+1))) := by
    have red : R.Adj fresh (P.cycle (cycleStep (cycleStep W.base (W.lastOffset+1)) 1)) := by
      simpa only [cycleStep_add,show W.lastOffset+1+1=W.lastOffset+2 by omega] using fresh2
    exact blue_before_red P covers fresh freshIn _ red
  have notBlue : ¬B.Adj finish (P.cycle (cycleStep W.base (W.lastOffset+1))) := by
    intro blue
    have endSwap : swapped.outer (Fin.last swapped.anchors)=finish := by
      change W.outer (swapLastIndex W.anchors W.positive (Fin.last W.anchors))=finish
      rw [swapLast_last]
      apply congrArg W.outer
      exact Fin.ext rfl
    have edge : B.Adj (swapped.outer (Fin.last swapped.anchors))
        (P.cycle (cycleStep swapped.base (swapped.lastOffset+1))) := by
      rw [endSwap]
      exact blue
    let extended := swapped.append slack 1 (Or.inl rfl) (by change W.lastOffset+1+4≤P.length;omega)
      fresh freshIn swappedFresh edge (B.symmetric blue1)
    have impossible := P.maximum extended
    change W.anchors+1≤W.anchors at impossible
    omega
  have endOutside : ∀ i,finish≠P.cycle i := P.outside _ (W.outer_mem _)
  have red : R.Adj finish (P.cycle (cycleStep W.base (W.lastOffset+1))) := by
    rcases complete_orientation P covers finish _ (endOutside _) with yes | no
    · exact yes
    · exact False.elim (notBlue no)
  refine ⟨red,?_⟩
  intro gap gapSize
  have different : finish≠fresh := Ne.symm (freshAvoid W.lastIndex.castSucc)
  have first : R.Adj fresh (P.cycle (cycleStep base 0)) := by
    simpa only [base,cycleStep_add,Nat.add_zero] using fresh0
  have second : R.Adj fresh (P.cycle (cycleStep base 2)) := by
    simpa only [base,cycleStep_add] using fresh2
  have middle : R.Adj finish (P.cycle (cycleStep base 1)) := by
    simpa only [base,cycleStep_add] using red
  have noForward := MaximalCycleReplacement.two_contacts_forbid_forward_contacts (by omega) R P.cycle
    P.cycle_injective P.red_rim (red_maximum P) base fresh finish (P.outside _ freshIn) endOutside
    different first second middle gap gapSize
  have noBackward := MaximalCycleReplacement.two_contacts_forbid_backward_contacts (by omega) R P.cycle
    P.cycle_injective P.red_rim (red_maximum P) base fresh finish (P.outside _ freshIn) endOutside
    different first second middle gap gapSize
  constructor
  · rcases complete_orientation P covers finish _ (endOutside _) with yes | no
    · exact False.elim (noForward yes)
    · exact no
  · rcases complete_orientation P covers finish _ (endOutside _) with yes | no
    · exact False.elim (noBackward yes)
    · exact no

theorem recruit_two_endpoint_contacts {m : Nat} (six : 6≤m) (G H : Graph (3*m+1))
    (covers : ∀ x y,x≠y → G.Adj x y ∨ H.Adj x y)
    (noGodd : ¬ContainsExact G (2*m+1)) (noHodd : ¬ContainsExact H (2*m+1))
    (noGeven : ¬ContainsExact G (2*m+2)) (noHeven : ¬ContainsExact H (2*m+2)) :
    ∃ P : Prepared G H m,
      P.window.anchors+1<m → P.window.lastOffset+6≤P.length →
      ∃ fresh : Fin 2 → Fin (3*m+1),Function.Injective fresh ∧ (∀ i,fresh i∈P.E) ∧
        (∀ i k,fresh i≠P.path.vertex k) ∧
        (∀ i,(if P.red_first then G else H).Adj (fresh i)
            (P.cycle (cycleStep P.window.base P.window.lastOffset)) ∧
          (if P.red_first then G else H).Adj (fresh i)
            (P.cycle (cycleStep P.window.base (P.window.lastOffset+2)))) ∧
        ∀ u,u=P.window.outer P.window.lastIndex.castSucc ∨ u=P.window.outer (Fin.last P.window.anchors) →
          (if P.red_first then G else H).Adj u (P.cycle (cycleStep P.window.base (P.window.lastOffset+1))) ∧
          ∀ gap : Nat,gap=1 ∨ gap=2 →
            (if P.red_first then H else G).Adj u
              (P.cycle (cycleStep (cycleStep P.window.base P.window.lastOffset) (2+gap))) ∧
            (if P.red_first then H else G).Adj u
              (P.cycle (cycleStep (cycleStep P.window.base P.window.lastOffset) (P.length-gap))) := by
  obtain ⟨P,forced⟩ := recruit_far_endpoint_contacts six G H covers noGodd noHodd noGeven noHeven
  refine ⟨P,?_⟩
  intro slack room
  obtain ⟨fresh,distinct,inE,avoid,endRed,contacts,far⟩ := forced slack room
  have previous := force_previous_endpoint P covers slack room (fresh 0) (inE 0) (avoid 0)
    (contacts 0).1 (contacts 0).2 (fun gap size => (far gap size).2)
  refine ⟨fresh,distinct,inE,avoid,contacts,?_⟩
  intro u either
  rcases either with first | second
  · subst u;exact previous
  · subst u;exact ⟨endRed,far⟩

#check recruit_two_endpoint_contacts
#print axioms recruit_two_endpoint_contacts
end Erdos556External.AlternatingCycleWindow
