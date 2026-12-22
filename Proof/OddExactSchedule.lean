module
import all OddTightActualStop
import all OddSmallShore
namespace Erdos556External.OddExactSchedule
open OddTightSchedule
open Odd62LayerSchedule (outsideCap)
set_option autoImplicit false
set_option maxHeartbeats 4000000
private theorem advance_of_check {m edgeFloor target prior next t u : Nat}
    (check : stepOK m edgeFloor target prior next=true)
    (low : prior≤t) (monotone : t≤u)
    (budget : t<target → edgeFloor≤bound m t u) :
    next≤u := by
  obtain ⟨roof, rows⟩ := Bool.and_eq_true_iff.mp check
  have targetRoof : next≤target := of_decide_eq_true roof
  by_cases final : next≤u
  · exact final
  have early : t<target := by omega
  have domain : t-prior∈List.range (target-prior) := List.mem_range.mpr (by omega)
  have row := List.all_eq_true.mp rows (t-prior) domain
  rw [show prior+(t-prior)=t by omega] at row
  have strict := of_decide_eq_true row
  have upper : u-2≤(next-1)-2 := by omega
  have compare := Nat.mul_le_mul upper upper
  have actual := budget early
  change bound m t (next-1)<edgeFloor at strict
  unfold bound at strict actual
  omega

private theorem reach_target_aux
    {m edgeFloor target : Nat} (order : Nat → Nat)
    (monotone : ∀ j, order j≤order (j+1))
    (budget : ∀ j, j≤m-5 → order j<target →
      edgeFloor≤bound m (order j) (order (j+1)))
    (steps : List Nat) {j prior : Nat}
    (check : scheduleOK m edgeFloor target prior steps=true)
    (room : j+steps.length≤m-5)
    (low : prior≤order j) : target≤order (j+steps.length) := by
  induction steps generalizing j prior with
  | nil =>
    have done : target≤prior := of_decide_eq_true (by simpa [scheduleOK] using check)
    simpa using Nat.le_trans done low
  | cons next tail ih =>
    obtain ⟨step,rest⟩ := Bool.and_eq_true_iff.mp check
    have advance := advance_of_check step low (monotone j) (budget j (by simp at room;omega))
    have nextRoom : j+1+tail.length≤m-5 := by simpa [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using room
    simpa [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using ih rest nextRoom advance

theorem stop (p : Profile)
    (space : p.steps.length+(6*p.m-p.target)+1≤p.m-6)
    (order : Nat → Nat)
    (initial : 4*p.m-1≤order 0)
    (monotone : ∀ j,order j≤order (j+1))
    (budget : ∀ j, j≤p.m-5 → order j<p.target →
      p.edgeFloor≤OddTightSchedule.bound p.m (order j) (order (j+1)))
    (noLarge : ∀ j,j≤p.m-6 → order j≤6*p.m) :
    ∃ j, j≤p.m-6 ∧ p.target≤order j ∧ order (j+1)=order j := by
  let a := p.steps.length
  let b := 6*p.m-p.target+1
  have first : p.target≤order a := by
    simpa [a] using reach_target_aux order monotone budget _ p.schedule (by omega) initial
  by_contra found
  have climb (k : Nat) (bound : k≤b) : p.target+k≤order (a+k) := by
    induction k with
    | zero => simpa using first
    | succ k ih =>
      have prev := ih (by omega)
      have step : order (a+k)<order (a+k+1) := by
        have low := monotone (a+k)
        by_contra! high
        have room : a+b≤p.m-6 := by dsimp [a,b];omega
        exact found ⟨a+k,by omega,by omega,by omega⟩
      rw [show a+(k+1)=a+k+1 by omega]
      omega
  have last := climb b (Nat.le_refl _)
  have strict := noLarge (a+b) (by dsimp [a,b];omega)
  dsimp [b] at last strict
  omega

#print axioms stop
end Erdos556External.OddExactSchedule
