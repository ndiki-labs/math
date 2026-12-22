module
import all Erdos556External.AlternatingWindowClosure

/-! Private #556, Christian Hissibini. Necessary actual path frames for
KR4.4 profile consumers, including q=1. Candidate, not admitted.
-/
namespace Erdos556External.AlternatingCycleWindow
open RamseyC9 ExteriorBlockReduction
set_option autoImplicit false

theorem Window.offset_before_last {N L m : Nat} {H : Graph N} {cycle : Fin L → Fin N}
    {E : List (Fin N)} (W : Window H cycle E m) (i : Fin W.anchors) : W.offset i≤W.lastOffset := by
  by_cases before : i.val<W.anchors-1
  · exact Nat.le_of_lt (W.strict i W.lastIndex before)
  · have index : i=W.lastIndex := Fin.ext (show i.val=W.anchors-1 by have := i.isLt;omega)
    rw [index]
    exact Nat.le_refl _

theorem Prepared.cycle_position_outside_path {N m : Nat} {G H : Graph N} (P : Prepared G H m)
    (r : Nat) (after : P.window.lastOffset<r) (small : r<P.length) :
    ∀ k,P.cycle (cycleStep P.window.base r)≠P.path.vertex k := by
  intro k equal
  rw [P.path_order] at equal
  split at equal
  · exact P.outside _ (P.window.outer_mem _) _ equal.symm
  · let i : Fin P.window.anchors := ⟨k.val/2,by have := k.isLt;omega⟩
    have cap := P.window.offset_before_last i
    have span := P.window.span i
    have four := P.four
    have indices := cycleRotation_injective P.window.base
      (show cycleStep P.window.base (⟨r,small⟩ : Fin P.length).val=
        cycleStep P.window.base (⟨P.window.offset i,by omega⟩ : Fin P.length).val from P.cycle_injective equal)
    have values := congrArg (fun j : Fin P.length => j.val) indices
    change r=P.window.offset i at values
    omega

theorem Prepared.cycle_positions_ne {N m : Nat} {G H : Graph N} (P : Prepared G H m)
    (r s : Nat) (rSmall : r<P.length) (sSmall : s<P.length) (different : r≠s) :
    P.cycle (cycleStep P.window.base r)≠P.cycle (cycleStep P.window.base s) := by
  intro equal
  have indices := cycleRotation_injective P.window.base
    (show cycleStep P.window.base (⟨r,rSmall⟩ : Fin P.length).val=
      cycleStep P.window.base (⟨s,sSmall⟩ : Fin P.length).val from P.cycle_injective equal)
  exact different (congrArg (fun i : Fin P.length => i.val) indices)

theorem Prepared.path_last_interior {N m : Nat} {G H : Graph N} (P : Prepared G H m) :
    P.path.vertex ⟨2*P.window.anchors-1,by have := P.window.positive;omega⟩=
      P.cycle (cycleStep P.window.base P.window.lastOffset) := by
  have positive := P.window.positive
  rw [P.path_order]
  split
  · rename_i even
    change (2*P.window.anchors-1)%2=0 at even
    omega
  · apply congrArg P.cycle
    apply congrArg (cycleStep P.window.base)
    apply congrArg P.window.offset
    apply Fin.ext
    change (2*P.window.anchors-1)/2=P.window.anchors-1
    omega

theorem Prepared.path_first_interior {N m : Nat} {G H : Graph N} (P : Prepared G H m) :
    P.path.vertex ⟨1,by have := P.window.positive;omega⟩=P.cycle P.window.base := by
  have positive := P.window.positive
  rw [P.path_order]
  split
  · rename_i even
    change (1 : Nat)%2=0 at even
    omega
  · have zeroOffset : P.window.offset ⟨(1 : Nat)/2,by omega⟩=0 := by
      simp only [show (1 : Nat)/2=0 by decide]
      exact P.window.first_zero
    change P.cycle (cycleStep P.window.base (P.window.offset ⟨(1 : Nat)/2,by omega⟩))=P.cycle P.window.base
    rw [zeroOffset]
    apply congrArg P.cycle
    apply Fin.ext
    change (P.window.base.val+0)%P.length=P.window.base.val
    rw [Nat.add_zero,Nat.mod_eq_of_lt P.window.base.isLt]

noncomputable def Prepared.withoutLastOuter {N m : Nat} {G H : Graph N} (P : Prepared G H m) :
    (if P.red_first then H else G).SimplePath (2*P.window.anchors-1)
      (P.window.outer 0) (P.cycle (cycleStep P.window.base P.window.lastOffset)) := by
  have positive := P.window.positive
  let finish : Fin (2*P.window.anchors+1) := ⟨2*P.window.anchors-1,by omega⟩
  exact (P.path.segment ⟨0,by omega⟩ finish (by change (0 : Nat)≤2*P.window.anchors-1;omega)).reframe
    P.path.first P.path_last_interior

theorem Prepared.withoutLast_vertex {N m : Nat} {G H : Graph N} (P : Prepared G H m)
    (i : Fin (2*P.window.anchors-1+1)) :
    P.withoutLastOuter.vertex i=P.path.vertex ⟨i.val,by have := i.isLt;have := P.window.positive;omega⟩ := by
  change P.path.vertex ⟨0+i.val,by omega⟩=P.path.vertex ⟨i.val,by have := i.isLt;have := P.window.positive;omega⟩
  apply congrArg P.path.vertex
  exact Fin.ext (Nat.zero_add _)

theorem Prepared.withoutLast_old_end_fresh {N m : Nat} {G H : Graph N} (P : Prepared G H m) :
    ∀ i,P.window.outer (Fin.last P.window.anchors)≠P.withoutLastOuter.vertex i := by
  intro i equal
  rw [P.withoutLast_vertex] at equal
  have same := P.path.injective (P.path.last.trans equal)
  have values := congrArg (fun j : Fin (2*P.window.anchors+1) => j.val) same
  change 2*P.window.anchors=i.val at values
  have bound := i.isLt
  have positive := P.window.positive
  omega

noncomputable def Prepared.withoutFirstOuter {N m : Nat} {G H : Graph N} (P : Prepared G H m) :
    (if P.red_first then H else G).SimplePath (2*P.window.anchors-1)
      (P.cycle P.window.base) (P.window.outer (Fin.last P.window.anchors)) := by
  have positive := P.window.positive
  exact (P.path.segment ⟨1,by omega⟩ (Fin.last (2*P.window.anchors))
    (by change (1 : Nat)≤2*P.window.anchors;omega)).reframe
    P.path_first_interior P.path.last

theorem Prepared.withoutFirst_vertex {N m : Nat} {G H : Graph N} (P : Prepared G H m)
    (i : Fin (2*P.window.anchors-1+1)) :
    P.withoutFirstOuter.vertex i=P.path.vertex ⟨1+i.val,by have := i.isLt;have := P.window.positive;omega⟩ := rfl

theorem Prepared.withoutFirst_old_start_fresh {N m : Nat} {G H : Graph N} (P : Prepared G H m) :
    ∀ i,P.window.outer 0≠P.withoutFirstOuter.vertex i := by
  intro i equal
  rw [P.withoutFirst_vertex] at equal
  have same := P.path.injective (P.path.first.trans equal)
  have values := congrArg (fun j : Fin (2*P.window.anchors+1) => j.val) same
  change 0=1+i.val at values
  omega

#check Prepared.withoutLastOuter
#check Prepared.withoutFirstOuter
end Erdos556External.AlternatingCycleWindow
