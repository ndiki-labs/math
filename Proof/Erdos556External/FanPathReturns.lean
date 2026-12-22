module
import all Erdos556External.FanReturnCore
import all Erdos556.DistinctRepresentatives

/-! Private #556, Christian Hissibini. Next-window development.
The selected witnesses must be actual distinct indices, with two small
terminal pools handled before the uniformly large internal pools.
No helper in this module is a separately admitted progress unit. -/
namespace Erdos556External.FanPathReturns
open Erdos556 DistinctRepresentatives
set_option autoImplicit false

/-- Choose both terminal witnesses first, then all internal witnesses
outside them. Every selected index belongs to its actual pool. -/
theorem end_anchored_representatives {g t : Nat}
    (ends : Fin 2 → List (Fin g)) (middle : Fin t → List (Fin g))
    (endDistinct : ∀ i,(ends i).Nodup) (middleDistinct : ∀ i,(middle i).Nodup)
    (endEnough : ∀ i,2≤(ends i).length) (middleEnough : ∀ i,t+2≤(middle i).length) :
    ∃ order : Fin (t+2) → Fin g,Function.Injective order ∧
      order ⟨0,by omega⟩∈ends 0 ∧ order (Fin.last (t+1))∈ends 1 ∧
      ∀ i : Fin t,order i.castSucc.succ∈middle i := by
  classical
  obtain ⟨E,ei,em⟩ := select 2 ends endDistinct endEnough
  obtain ⟨M,mi,ms⟩ := selectAvoiding t middle [E 0,E 1] middleDistinct
    (by intro i;simpa using middleEnough i)
  have mm := fun i => (ms i).1
  have mf := fun i => (ms i).2
  have apart (i : Fin t) (j : Fin 2) : M i≠E j := by
    intro same
    apply mf i
    have cases : j=0 ∨ j=1 := by
      have bound := j.isLt
      by_cases zero : j.val=0
      · exact Or.inl (Fin.ext zero)
      · exact Or.inr (Fin.ext (by omega))
    rcases cases with rfl | rfl <;> simp [same]
  refine ⟨FanReturnCore.assemble E M,FanReturnCore.assemble_injective E M ei mi apart,?_,?_,?_⟩
  · rw [FanReturnCore.assemble_first];exact em 0
  · rw [FanReturnCore.assemble_last];exact em 1
  · intro i
    rw [FanReturnCore.assemble_middle];exact mm i

#print axioms Erdos556External.FanPathReturns.end_anchored_representatives

/-- Turn the chosen real witnesses into a disjoint alternating return
and close the actual path. The two terminal pools may be small; all
internal pools have the uniform capacity proved by the fan budget. -/
theorem cycle_from_real_pools {N m D g t : Nat}
    (colour : EdgeColouring N) (c : Fin 3)
    (p : OddWindows.Path (fun x y => colour x y=c) (D+1))
    (W : Fin g → Fin N) (A : Fin (t+1) → Fin N)
    (wi : Function.Injective W) (ai : Function.Injective A)
    (wa : ∀ i j,W i≠A j) (pw : ∀ i j,p.vertex i≠W j) (pa : ∀ i j,p.vertex i≠A j)
    (first last : List (Fin g)) (middle : Fin t → List (Fin g))
    (firstDistinct : first.Nodup) (lastDistinct : last.Nodup)
    (middleDistinct : ∀ i,(middle i).Nodup)
    (firstEnough : 2≤first.length) (lastEnough : 2≤last.length)
    (middleEnough : ∀ i,t+2≤(middle i).length)
    (firstEdges : ∀ j∈first,colour (p.vertex ⟨D,by omega⟩) (W j)=c ∧ colour (W j) (A 0)=c)
    (lastEdges : ∀ j∈last,colour (A (Fin.last t)) (W j)=c ∧ colour (W j) (p.vertex ⟨0,by omega⟩)=c)
    (middleEdges : ∀ i j,j∈middle i → colour (A i.castSucc) (W j)=c ∧ colour (W j) (A i.succ)=c)
    (length : D+2*(t+2)=2*m+1) : MonochromaticCycle (2*m+1) colour := by
  let ends := fun i : Fin 2 => if i=0 then first else last
  have endDistinct : ∀ i,(ends i).Nodup := by
    intro i;dsimp only [ends];split <;> assumption
  have endEnough : ∀ i,2≤(ends i).length := by
    intro i;dsimp only [ends];split <;> assumption
  obtain ⟨order,injective,firstIn,lastIn,middleIn⟩ := end_anchored_representatives
    ends middle endDistinct middleDistinct endEnough middleEnough
  have firstMember : order ⟨0,by omega⟩∈first := by simpa [ends] using firstIn
  have lastMember : order (Fin.last (t+1))∈last := by simpa [ends] using lastIn
  exact FanReturnCore.cycle_from_actual_order colour c p W A wi ai wa pw pa order injective
    (firstEdges _ firstMember) (lastEdges _ lastMember) (fun i => middleEdges i _ (middleIn i)) length

#print axioms Erdos556External.FanPathReturns.cycle_from_real_pools


noncomputable def contacts {N g : Nat} (colour : EdgeColouring N) (c : Fin 3)
    (W : Fin g → Fin N) (x : Fin N) : List (Fin g) := by
  classical
  exact (List.finRange g).filter (fun j => decide (colour x (W j)=c))

noncomputable def missing {N g : Nat} (colour : EdgeColouring N) (c : Fin 3)
    (W : Fin g → Fin N) (x : Fin N) : List (Fin g) := by
  classical
  exact (List.finRange g).filter (fun j => decide (colour x (W j)≠c))

theorem mem_contacts {N g : Nat} (colour : EdgeColouring N) (c : Fin 3)
    (W : Fin g → Fin N) (x : Fin N) (j : Fin g) :
    j∈contacts colour c W x ↔ colour x (W j)=c := by
  classical
  simp [contacts]

theorem mem_missing {N g : Nat} (colour : EdgeColouring N) (c : Fin 3)
    (W : Fin g → Fin N) (x : Fin N) (j : Fin g) :
    j∈missing colour c W x ↔ colour x (W j)≠c := by
  classical
  simp [missing]

/-- Unweighted red and green returns from actual fan defects. Internal
pools are derived from the full witness set; terminal pools are derived
from actual endpoint contacts. Neither pools nor matching are supplied. -/
theorem cycle_from_fan_bounds {N m D g t h : Nat}
    (colour : EdgeColouring N) (symmetric : ∀ x y,colour x y=colour y x) (c : Fin 3)
    (p : OddWindows.Path (fun x y => colour x y=c) (D+1))
    (W : Fin g → Fin N) (A : Fin (t+1) → Fin N)
    (wi : Function.Injective W) (ai : Function.Injective A)
    (wa : ∀ i j,W i≠A j) (pw : ∀ i j,p.vertex i≠W j) (pa : ∀ i j,p.vertex i≠A j)
    (defects : ∀ i,(missing colour c W (A i)).length≤h)
    (left : h+2≤(contacts colour c W (p.vertex ⟨0,by omega⟩)).length)
    (right : h+2≤(contacts colour c W (p.vertex ⟨D,by omega⟩)).length)
    (room : t+2+2*h≤g) (length : D+2*(t+2)=2*m+1) :
    MonochromaticCycle (2*m+1) colour := by
  classical
  let first := available (contacts colour c W (p.vertex ⟨D,by omega⟩)) (missing colour c W (A 0))
  let last := available (contacts colour c W (p.vertex ⟨0,by omega⟩)) (missing colour c W (A (Fin.last t)))
  let middle := fun i : Fin t => available (List.finRange g)
    (missing colour c W (A i.castSucc)++missing colour c W (A i.succ))
  have cDistinct : ∀ x,(contacts colour c W x).Nodup := fun x => (List.nodup_finRange g).filter _
  have firstEnough : 2≤first.length := by
    have budget : (contacts colour c W (p.vertex ⟨D,by omega⟩)).length≤first.length+
      (missing colour c W (A 0)).length := available_budget _ _ (cDistinct _)
    have bad := defects 0
    omega
  have lastEnough : 2≤last.length := by
    have budget : (contacts colour c W (p.vertex ⟨0,by omega⟩)).length≤last.length+
      (missing colour c W (A (Fin.last t))).length := available_budget _ _ (cDistinct _)
    have bad := defects (Fin.last t)
    omega
  have middleEnough : ∀ i,t+2≤(middle i).length := by
    intro i
    have budget := available_budget (List.finRange g)
      (missing colour c W (A i.castSucc)++missing colour c W (A i.succ)) (List.nodup_finRange g)
    change (List.finRange g).length≤(middle i).length+_ at budget
    simp only [List.length_finRange,List.length_append] at budget
    have leftBad := defects i.castSucc
    have rightBad := defects i.succ
    omega
  have good (x : Fin N) (j : Fin g) (away : j∉missing colour c W x) : colour x (W j)=c := by
    apply Classical.byContradiction
    intro bad
    exact away ((mem_missing colour c W x j).mpr bad)
  apply cycle_from_real_pools colour c p W A wi ai wa pw pa first last middle
    ((cDistinct _).filter _) ((cDistinct _).filter _) (fun _ => (List.nodup_finRange g).filter _)
    firstEnough lastEnough middleEnough
  · intro j hj
    obtain ⟨contact,away⟩ := (mem_available j _ _).mp hj
    exact ⟨(mem_contacts colour c W _ j).mp contact,(symmetric _ _).trans (good _ j away)⟩
  · intro j hj
    obtain ⟨contact,away⟩ := (mem_available j _ _).mp hj
    exact ⟨good _ j away,(symmetric _ _).trans ((mem_contacts colour c W _ j).mp contact)⟩
  · intro i j hj
    have away := ((mem_available j _ _).mp hj).2
    exact ⟨good _ j (fun bad => away (List.mem_append_left _ bad)),
      (symmetric _ _).trans (good _ j (fun bad => away (List.mem_append_right _ bad)))⟩
  · exact length

#print axioms Erdos556External.FanPathReturns.cycle_from_fan_bounds

end Erdos556External.FanPathReturns
