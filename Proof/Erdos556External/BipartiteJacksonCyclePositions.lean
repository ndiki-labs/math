module
import all Erdos556External.BipartiteJacksonCycleEdits

/-! Christian Hissibini. Rotate the real cycle, enumerate its two
parts exactly, and transport the necessary augmentations. -/
namespace Erdos556External.BipartiteJacksonCyclePositions

open SimpleGraph RamseyC9 Erdos556
open BipartiteJacksonConsumer (HasCycle)
open BipartiteDisconnectedGRS (Part)
set_option autoImplicit false
universe u

abbrev rotated {V : Type u} {n : Nat} (C : Fin n → V) (atIndex : Fin n) : Fin n → V :=
  fun i => C (cycleStep atIndex i.val)

theorem rotated_once {V : Type u} {n : Nat} {C : Fin n → V}
    (once : Function.Injective C) (base : Fin n) : Function.Injective (rotated C base) := by
  apply once.comp
  simpa only [cycleStep,Nat.add_comm] using cycleRotation_injective base

theorem rotated_rim {V : Type u} {G : SimpleGraph V} {n : Nat}
    {C : Fin n → V} (rim : ∀ i,G.Adj (C i) (C (Erdos556.next i))) (base : Fin n) (i : Fin n) :
    G.Adj (rotated C base i) (rotated C base (Erdos556.next i)) := by
  have same : cycleStep base (Erdos556.next i).val=Erdos556.next (cycleStep base i.val) := by
    apply Fin.ext
    change (base.val+(i.val+1)%n)%n=((base.val+i.val)%n+1)%n
    rw [Nat.add_mod_mod,Nat.mod_add_mod,Nat.add_assoc]
  change G.Adj (C (cycleStep base i.val)) (C (cycleStep base (Erdos556.next i).val))
  rw [same]
  exact rim _

theorem rotated_slot {V : Type u} {n : Nat} (C : Fin n → V) (base i : Fin n)
    (fits : base.val+i.val<n) : rotated C base i=C ⟨base.val+i.val,fits⟩ := by
  apply congrArg C
  exact Fin.ext (Nat.mod_eq_of_lt fits)

structure PairedCycle {V : Type u} (G : SimpleGraph V) (part : V → Bool) (q : Nat) where
  vertices : Fin (2*q) → V
  unique : Function.Injective vertices
  rim : ∀ i,G.Adj (vertices i) (vertices (Erdos556.next i))
  phase : ∀ i,part (vertices i)=decide (i.val%2=0)

namespace PairedCycle

def left {V : Type u} {G : SimpleGraph V} {part : V → Bool} {q : Nat}
    (C : PairedCycle G part q) (i : Fin q) : Part part false :=
  ⟨C.vertices ⟨2*i.val+1,by have := i.isLt;omega⟩,by
    rw [C.phase]
    have parity : (2*i.val+1)%2=1 := by omega
    simp [parity]⟩

def right {V : Type u} {G : SimpleGraph V} {part : V → Bool} {q : Nat}
    (C : PairedCycle G part q) (i : Fin q) : Part part true :=
  ⟨C.vertices ⟨2*i.val,by have := i.isLt;omega⟩,by
    rw [C.phase]
    have parity : (2*i.val)%2=0 := by omega
    simp [parity]⟩

theorem left_once {V : Type u} {G : SimpleGraph V} {part : V → Bool} {q : Nat}
    (C : PairedCycle G part q) : Function.Injective C.left := by
  intro i j same
  have indices := congrArg Fin.val (C.unique (congrArg Subtype.val same))
  exact Fin.ext (by change 2*i.val+1=2*j.val+1 at indices;omega)

theorem right_once {V : Type u} {G : SimpleGraph V} {part : V → Bool} {q : Nat}
    (C : PairedCycle G part q) : Function.Injective C.right := by
  intro i j same
  have indices := congrArg Fin.val (C.unique (congrArg Subtype.val same))
  exact Fin.ext (by change 2*i.val=2*j.val at indices;omega)

theorem on_side {V : Type u} {G : SimpleGraph V} {part : V → Bool} {q : Nat}
    (C : PairedCycle G part q) (i : Fin (2*q)) :
    (∃ j,(C.left j).val=C.vertices i) ∨ (∃ j,(C.right j).val=C.vertices i) := by
  let j : Fin q := ⟨i.val/2,by have := i.isLt;omega⟩
  by_cases even : i.val%2=0
  · right
    refine ⟨j,congrArg C.vertices (Fin.ext ?_)⟩
    dsimp only [j]
    omega
  left
  refine ⟨j,congrArg C.vertices (Fin.ext ?_)⟩
  dsimp only [j]
  omega

theorem left_external {V : Type u} {G : SimpleGraph V} {part : V → Bool} {q : Nat}
    (C : PairedCycle G part q) (x : Part part false) (off : ∀ j,C.left j≠x) :
    ∀ i,C.vertices i≠x.val := by
  intro i equal
  rcases C.on_side i with ⟨j,left⟩|⟨j,right⟩
  · exact off j (Subtype.ext (left.trans equal))
  · have gone : part (C.right j).val=false := (right.trans equal).symm ▸ x.property
    have trueHere := (C.right j).property
    simp_all

theorem right_external {V : Type u} {G : SimpleGraph V} {part : V → Bool} {q : Nat}
    (C : PairedCycle G part q) (y : Part part true) (off : ∀ j,C.right j≠y) :
    ∀ i,C.vertices i≠y.val := by
  intro i equal
  rcases C.on_side i with ⟨j,left⟩|⟨j,right⟩
  · have gone : part (C.left j).val=true := (left.trans equal).symm ▸ y.property
    have falseHere := (C.left j).property
    simp_all
  · exact off j (Subtype.ext (right.trans equal))

end PairedCycle

private theorem phase_from_first {V : Type u} {G : SimpleGraph V} {part : V → Bool}
    (proper : ∀ x y,G.Adj x y → part x≠part y) {q : Nat} (atLeastTwo : 2≤q)
    (C : Fin (2*q) → V) (rim : ∀ i,G.Adj (C i) (C (Erdos556.next i)))
    (starts : part (C ⟨0,by omega⟩)=true) :
    ∀ i,part (C i)=decide (i.val%2=0) := by
  have P (j : Nat) : ∀ inside : j<2*q,part (C ⟨j,inside⟩)=decide (j%2=0) := by
    induction j with
    | zero => intro inside;simpa using starts
    | succ j ih =>
      intro inside
      let atJ : Fin (2*q) := ⟨j,by omega⟩
      have after : Erdos556.next atJ=⟨j+1,inside⟩ :=
        Fin.ext (Nat.mod_eq_of_lt inside)
      have edge := rim atJ
      rw [after] at edge
      have flip := proper _ _ edge
      have earlier := ih (by omega)
      change part (C atJ)=decide (j%2=0) at earlier
      rw [earlier] at flip
      by_cases even : j%2=0
      · have oddNow : (j+1)%2≠0 := by omega
        rw [decide_eq_true even] at flip
        have notTrue : part (C ⟨j+1,inside⟩)≠true := flip.symm
        cases h : part (C ⟨j+1,inside⟩) <;> simp_all
      · have evenNow : (j+1)%2=0 := by omega
        rw [decide_eq_false even] at flip
        have notFalse : part (C ⟨j+1,inside⟩)≠false := flip.symm
        cases h : part (C ⟨j+1,inside⟩) <;> simp_all
  intro i
  exact P i.val i.isLt

theorem orient_cycle {V : Type u} {G : SimpleGraph V} {part : V → Bool}
    (proper : ∀ x y,G.Adj x y → part x≠part y) {q : Nat} (length : 2≤q)
    (cycle : HasCycle G (2*q)) : Nonempty (PairedCycle G part q) := by
  obtain ⟨C,injective,edges⟩ := cycle
  let zero : Fin (2*q) := ⟨0,by omega⟩
  let one : Fin (2*q) := ⟨1,by omega⟩
  by_cases starts : part (C zero)=true
  · exact ⟨⟨C,injective,edges,phase_from_first proper length C edges starts⟩⟩
  have nextZero : Erdos556.next zero=one := by
    apply Fin.ext
    change (0+1)%(2*q)=1
    exact Nat.mod_eq_of_lt (by omega)
  have opp := proper _ _ (edges zero)
  rw [nextZero] at opp
  have nextPart : part (C one)=true := by
    cases h₀ : part (C zero) <;> cases h₁ : part (C one) <;> simp_all
  have aligned : part (rotated C one zero)=true := by
    rw [rotated_slot C one zero (by change 1+0<2*q;omega)]
    exact nextPart
  exact ⟨⟨rotated C one,rotated_once injective one,rotated_rim edges one,
    phase_from_first proper length (rotated C one) (rotated_rim edges one) aligned⟩⟩

#check orient_cycle
#print axioms orient_cycle

end Erdos556External.BipartiteJacksonCyclePositions
