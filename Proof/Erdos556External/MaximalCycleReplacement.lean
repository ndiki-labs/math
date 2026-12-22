module
import all Erdos556External.AlternatingWindowExtensions

/-! Private #556, Christian Hissibini. Structural support for the actual
KR2001 Lemma4.3 endpoint argument and the closure cases in4.4.
Replace a cycle vertex by a genuine exterior vertex, then apply the
accepted generic longest-cycle ear bound to an actual three-edge ear.
Candidate, not admitted. No graph enumeration.
-/
namespace Erdos556External.MaximalCycleReplacement
open RamseyC9 ExteriorBlockReduction
set_option autoImplicit false

private def patched {N L : Nat} (cycle : Fin L → Fin N) (skip : Fin L) (fresh : Fin N) : Fin L → Fin N :=
  fun i => if i=skip then fresh else cycle i

private theorem step_one_injective {L : Nat} (positive : 1≤L) :
    Function.Injective (fun i : Fin L => cycleStep i 1) := by
  intro i j equal
  have shifted := congrArg (fun t : Fin L => cycleStep t (L-1)) equal
  simpa only [cycleStep_add,show 1+(L-1)=L by omega,cycleStep_period] using shifted

private theorem position_ne {L : Nat} (base : Fin L) (a b : Nat) (aSmall : a<L) (bSmall : b<L)
    (different : a≠b) : cycleStep base a≠cycleStep base b := by
  intro equal
  have indices := cycleRotation_injective base
    (show cycleStep base (⟨a,aSmall⟩ : Fin L).val=cycleStep base (⟨b,bSmall⟩ : Fin L).val from equal)
  exact different (congrArg (fun t : Fin L => t.val) indices)

private theorem patched_injective {N L : Nat} (cycle : Fin L → Fin N)
    (distinct : Function.Injective cycle) (skip : Fin L) (fresh : Fin N)
    (outside : ∀ i,fresh≠cycle i) : Function.Injective (patched cycle skip fresh) := by
  intro i j equal
  by_cases first : i=skip
  · by_cases second : j=skip
    · exact first.trans second.symm
    · have impossible : fresh=cycle j := by simpa only [patched,ite_eq_left first,ite_eq_right second] using equal
      exact False.elim (outside j impossible)
  · by_cases second : j=skip
    · have impossible : cycle i=fresh := by simpa only [patched,ite_eq_right first,ite_eq_left second] using equal
      exact False.elim (outside i impossible.symm)
    · exact distinct (by simpa only [patched,ite_eq_right first,ite_eq_right second] using equal)

private theorem patched_rim {N L : Nat} (three : 3≤L) (R : Graph N)
    (cycle : Fin L → Fin N) (rim : ∀ i,R.Adj (cycle i) (cycle (cycleStep i 1)))
    (base : Fin L) (fresh : Fin N)
    (left : R.Adj fresh (cycle (cycleStep base 0)))
    (right : R.Adj fresh (cycle (cycleStep base 2))) :
    ∀ i,R.Adj (patched cycle (cycleStep base 1) fresh i)
      (patched cycle (cycleStep base 1) fresh (cycleStep i 1)) := by
  have zero : cycleStep base 0=base := by
    apply Fin.ext
    change (base.val+0)%L=base.val
    rw [Nat.add_zero,Nat.mod_eq_of_lt base.isLt]
  intro i
  by_cases first : i=cycleStep base 1
  · rw [first]
    have next : cycleStep (cycleStep base 1) 1=cycleStep base 2 := by rw [cycleStep_add]
    rw [next]
    simpa [patched,position_ne base 2 1 (by omega) (by omega) (by omega)] using right
  · by_cases second : cycleStep i 1=cycleStep base 1
    · have current : i=base := step_one_injective (by omega) second
      have edge : R.Adj (cycle i) fresh := by simpa only [current,zero] using R.symmetric left
      simpa only [patched,ite_eq_right first,ite_eq_left second] using edge
    · simpa only [patched,ite_eq_right first,ite_eq_right second] using rim i

private theorem removed_outside_patch {N L : Nat} (cycle : Fin L → Fin N)
    (distinct : Function.Injective cycle) (skip : Fin L) (fresh : Fin N)
    (outside : ∀ i,fresh≠cycle i) : ∀ i,cycle skip≠patched cycle skip fresh i := by
  intro i equal
  by_cases atSkip : i=skip
  · have impossible : cycle skip=fresh := by simpa only [patched,ite_eq_left atSkip] using equal
    exact outside skip impossible.symm
  · have same : cycle skip=cycle i := by simpa only [patched,ite_eq_right atSkip] using equal
    exact atSkip (distinct same).symm

private theorem exterior_outside_patch {N L : Nat} (cycle : Fin L → Fin N)
    (skip : Fin L) (fresh other : Fin N) (outside : ∀ i,other≠cycle i) (different : other≠fresh) :
    ∀ i,other≠patched cycle skip fresh i := by
  intro i equal
  by_cases atSkip : i=skip
  · exact different (by simpa only [patched,ite_eq_left atSkip] using equal)
  · exact outside i (by simpa only [patched,ite_eq_right atSkip] using equal)

theorem two_contacts_forbid_forward_contacts {N L : Nat} (five : 5≤L) (R : Graph N)
    (cycle : Fin L → Fin N) (distinct : Function.Injective cycle)
    (rim : ∀ i,R.Adj (cycle i) (cycle (cycleStep i 1)))
    (maximal : ¬R.HasCycleAtLeast (L+1)) (base : Fin L) (fresh finish : Fin N)
    (freshOutside : ∀ i,fresh≠cycle i) (finishOutside : ∀ i,finish≠cycle i)
    (different : finish≠fresh)
    (fresh0 : R.Adj fresh (cycle (cycleStep base 0)))
    (fresh2 : R.Adj fresh (cycle (cycleStep base 2)))
    (finish1 : R.Adj finish (cycle (cycleStep base 1)))
    (gap : Nat) (gapSize : gap=1 ∨ gap=2) :
    ¬R.Adj finish (cycle (cycleStep base (2+gap))) := by
  intro lastEdge
  let skip := cycleStep base 1
  let C := patched cycle skip fresh
  have cDistinct : Function.Injective C := patched_injective cycle distinct skip fresh freshOutside
  have cRim : ∀ i,R.Adj (C i) (C (cycleStep i 1)) :=
    patched_rim (by omega) R cycle rim base fresh fresh0 fresh2
  have gapPositive : 1≤gap := by rcases gapSize with first | second <;> omega
  have gapSmall : gap≤2 := by rcases gapSize with first | second <;> omega
  have skipOutside : ∀ i,cycle skip≠C i := removed_outside_patch cycle distinct skip fresh freshOutside
  have endOutside : ∀ i,finish≠C i := exterior_outside_patch cycle skip fresh finish finishOutside different
  have rimBack : R.Adj (cycle (cycleStep base 2)) (cycle skip) := by
    have edge := R.symmetric (rim skip)
    simpa only [skip,cycleStep_add] using edge
  let start := Graph.SimplePath.one rimBack
  have finishFresh : ∀ i,start.vertex i≠finish := by
    intro i equal
    change (if i.val=0 then cycle (cycleStep base 2) else cycle skip)=finish at equal
    split at equal <;> exact finishOutside _ equal.symm
  let middle := start.snoc finish finishFresh (R.symmetric finish1)
  have lastFresh : ∀ i,middle.vertex i≠cycle (cycleStep base (2+gap)) := by
    intro i
    induction i using Fin.lastCases with
    | last => simpa only [middle,Graph.SimplePath.snoc,Fin.lastCases_last] using finishOutside (cycleStep base (2+gap))
    | cast i =>
      simp only [middle,Graph.SimplePath.snoc,Fin.lastCases_castSucc]
      change (if i.val=0 then cycle (cycleStep base 2) else cycle skip)≠cycle (cycleStep base (2+gap))
      split
      · exact fun equal => position_ne base 2 (2+gap) (by omega) (by omega) (by omega) (distinct equal)
      · exact fun equal => position_ne base 1 (2+gap) (by omega) (by omega) (by omega) (distinct equal)
  let path := middle.snoc (cycle (cycleStep base (2+gap))) lastFresh lastEdge
  have sameStart : C (cycleStep base 2)=cycle (cycleStep base 2) := by
    simp only [C,patched,skip,ite_eq_right (position_ne base 2 1 (by omega) (by omega) (by omega))]
  have sameEnd : C (cycleStep (cycleStep base 2) gap)=cycle (cycleStep base (2+gap)) := by
    rw [cycleStep_add]
    simp only [C,patched,skip,ite_eq_right (position_ne base (2+gap) 1 (by omega) (by omega) (by omega))]
  let ear := path.reframe sameStart.symm sameEnd.symm
  have interior : ∀ i,0<i.val → i.val<3 → ∀ j,ear.vertex i≠C j := by
    intro i positive before j
    by_cases first : i.val=1
    · have index : i=((⟨1,by decide⟩ : Fin 2).castSucc).castSucc := Fin.ext first
      rw [index]
      simpa only [ear,Graph.SimplePath.reframe,path,middle,Graph.SimplePath.snoc,
        Fin.lastCases_castSucc,start,Graph.SimplePath.one,ite_eq_right (by decide : ¬(1 : Nat)=0)] using skipOutside j
    · have index : i=(Fin.last 2).castSucc := Fin.ext (show i.val=2 by omega)
      rw [index]
      simpa only [ear,Graph.SimplePath.reframe,path,middle,Graph.SimplePath.snoc,
        Fin.lastCases_castSucc,Fin.lastCases_last] using endOutside j
  have impossible := R.longestCycle_ear_bound C cDistinct cRim maximal (cycleStep base 2) gap
    (by omega) (by omega) (by omega) ear interior
  omega

private theorem reverse_next {L : Nat} (two : 2≤L) (i : Fin L) :
    cycleStep (cycleStep i 1).rev 1=i.rev := by
  apply Fin.ext
  have bound := i.isLt
  by_cases last : i.val+1=L
  · change (L-((i.val+1)%L+1)+1)%L=L-(i.val+1)
    rw [last,Nat.mod_self,show L-(0+1)+1=L by omega,Nat.mod_self]
    omega
  · have low : i.val+1<L := by omega
    change (L-((i.val+1)%L+1)+1)%L=L-(i.val+1)
    rw [Nat.mod_eq_of_lt low,Nat.mod_eq_of_lt (show L-(i.val+1+1)+1<L by omega)]
    omega

private theorem rotate_next {L : Nat} (base i : Fin L) :
    cycleStep (cycleStep base i.val) 1=cycleStep base (cycleStep i 1).val := by
  apply Fin.ext
  change ((base.val+i.val)%L+1)%L=(base.val+(i.val+1)%L)%L
  rw [Nat.mod_add_mod,Nat.add_mod_mod,Nat.add_assoc]

theorem two_contacts_forbid_backward_contacts {N L : Nat} (five : 5≤L) (R : Graph N)
    (cycle : Fin L → Fin N) (distinct : Function.Injective cycle)
    (rim : ∀ i,R.Adj (cycle i) (cycle (cycleStep i 1)))
    (maximal : ¬R.HasCycleAtLeast (L+1)) (base : Fin L) (fresh finish : Fin N)
    (freshOutside : ∀ i,fresh≠cycle i) (finishOutside : ∀ i,finish≠cycle i)
    (different : finish≠fresh)
    (fresh0 : R.Adj fresh (cycle (cycleStep base 0)))
    (fresh2 : R.Adj fresh (cycle (cycleStep base 2)))
    (finish1 : R.Adj finish (cycle (cycleStep base 1)))
    (gap : Nat) (gapSize : gap=1 ∨ gap=2) :
    ¬R.Adj finish (cycle (cycleStep base (L-gap))) := by
  let C : Fin L → Fin N := fun i => cycle (cycleStep base i.rev.val)
  let start : Fin L := ⟨L-3,by omega⟩
  have cDistinct : Function.Injective C := by
    intro i j equal
    exact Fin.rev_inj.mp (cycleRotation_injective base (distinct equal))
  have cRim : ∀ i,R.Adj (C i) (C (cycleStep i 1)) := by
    intro i
    have edge := R.symmetric (rim (cycleStep base (cycleStep i 1).rev.val))
    rw [rotate_next,reverse_next (by omega)] at edge
    exact edge
  have localPosition (j : Nat) (small : j≤4) :
      C (cycleStep start j)=cycle (cycleStep base (if j≤2 then 2-j else L+2-j)) := by
    apply congrArg cycle
    apply congrArg (cycleStep base)
    by_cases before : j≤2
    · simp only [ite_eq_left before]
      change L-((L-3+j)%L+1)=2-j
      rw [Nat.mod_eq_of_lt (show L-3+j<L by omega)]
      omega
    · simp only [ite_eq_right before]
      change L-((L-3+j)%L+1)=L+2-j
      rw [show L-3+j=L+(j-3) by omega,Nat.add_mod_left,
        Nat.mod_eq_of_lt (show j-3<L by omega)]
      omega
  have cFreshOutside : ∀ i,fresh≠C i := fun i => freshOutside _
  have cEndOutside : ∀ i,finish≠C i := fun i => finishOutside _
  have first : R.Adj fresh (C (cycleStep start 0)) := by
    rw [localPosition 0 (by omega)]
    exact fresh2
  have second : R.Adj fresh (C (cycleStep start 2)) := by
    rw [localPosition 2 (by omega)]
    exact fresh0
  have middle : R.Adj finish (C (cycleStep start 1)) := by
    rw [localPosition 1 (by omega)]
    exact finish1
  have forbidden := two_contacts_forbid_forward_contacts five R C cDistinct cRim maximal start fresh finish
    cFreshOutside cEndOutside different first second middle gap gapSize
  have positive : 1≤gap := by rcases gapSize with first | second <;> omega
  have gapSmall : gap≤2 := by rcases gapSize with first | second <;> omega
  rw [localPosition (2+gap) (by omega),ite_eq_right (show ¬2+gap≤2 by omega),
    show L+2-(2+gap)=L-gap by omega] at forbidden
  exact forbidden

#check two_contacts_forbid_forward_contacts
#check two_contacts_forbid_backward_contacts
end Erdos556External.MaximalCycleReplacement
