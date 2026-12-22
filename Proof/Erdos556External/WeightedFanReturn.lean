module
import all Erdos556External.FanPathReturns
import all Erdos556External.WeightedWitnessMatching

/-! Private #556, Christian Hissibini. Actual weighted red return.
The four B anchors occupy positions0,1,2,last. Terminal admissibility
is three actual contacts, not five. All internal pools are derived from
real witness defects; the sorted matching is transported back to the
actual graph order and the common geometry closes the exact cycle. -/
namespace Erdos556External.WeightedFanReturn
open Erdos556 DistinctRepresentatives FanPathReturns
set_option autoImplicit false

theorem cycle_from_weighted_fans {N m D g n : Nat}
    (colour : EdgeColouring N) (symmetric : ∀ x y,colour x y=colour y x) (c : Fin 3)
    (p : OddWindows.Path (fun x y => colour x y=c) (D+1))
    (W : Fin g → Fin N) (A : Fin (n+5) → Fin N)
    (wi : Function.Injective W) (ai : Function.Injective A)
    (wa : ∀ i j,W i≠A j) (pw : ∀ i j,p.vertex i≠W j) (pa : ∀ i j,p.vertex i≠A j)
    (defects : ∀ i,(missing colour c W (A i)).length≤3)
    (special : ∀ i,i.val≤2 ∨ i.val=n+4 → (missing colour c W (A i)).length≤1)
    (left : 3≤(contacts colour c W (p.vertex ⟨0,by omega⟩)).length)
    (right : 3≤(contacts colour c W (p.vertex ⟨D,by omega⟩)).length)
    (room : n+8≤g) (length : D+2*(n+6)=2*m+1) : MonochromaticCycle (2*m+1) colour := by
  classical
  let first := available (contacts colour c W (p.vertex ⟨D,by omega⟩)) (missing colour c W (A 0))
  let last := available (contacts colour c W (p.vertex ⟨0,by omega⟩)) (missing colour c W (A (Fin.last (n+4))))
  let middle := fun i : Fin (n+4) => available (List.finRange g)
    (missing colour c W (A i.castSucc)++missing colour c W (A i.succ))
  have cDistinct : ∀ x,(contacts colour c W x).Nodup := fun _ => (List.nodup_finRange g).filter _
  have firstEnough : 2≤first.length := by
    have budget : (contacts colour c W (p.vertex ⟨D,by omega⟩)).length≤first.length+
      (missing colour c W (A 0)).length := available_budget _ _ (cDistinct _)
    have bad := special 0 (Or.inl (by simp))
    omega
  have lastEnough : 2≤last.length := by
    have budget : (contacts colour c W (p.vertex ⟨0,by omega⟩)).length≤last.length+
      (missing colour c W (A (Fin.last (n+4)))).length := available_budget _ _ (cDistinct _)
    have bad := special (Fin.last (n+4)) (Or.inr rfl)
    omega
  let ends := fun i : Fin 2 => if i=0 then first else last
  have endDistinct : ∀ i,(ends i).Nodup := by
    intro i
    dsimp only [ends]
    split <;> exact (cDistinct _).filter _
  have endEnough : ∀ i,2≤(ends i).length := by
    intro i
    dsimp only [ends]
    split <;> assumption
  obtain ⟨E,ei,em⟩ := select 2 ends endDistinct endEnough
  let banned := [E 0,E 1]
  have banLen : banned.length=2 := rfl
  have budget : ∀ i : Fin (n+4),g≤(middle i).length+
      (missing colour c W (A i.castSucc)).length+(missing colour c W (A i.succ)).length := by
    intro i
    have bound := available_budget (List.finRange g)
      (missing colour c W (A i.castSucc)++missing colour c W (A i.succ)) (List.nodup_finRange g)
    change (List.finRange g).length≤(middle i).length+_ at bound
    simp only [List.length_finRange,List.length_append] at bound
    omega
  have weak : ∀ i : Fin (n+4),3≤i.val → i.val<n+3 → n+banned.length≤(middle i).length := by
    intro i _ _
    have count := budget i
    have firstBad := defects i.castSucc
    have lastBad := defects i.succ
    omega
  have medium : n+2+banned.length≤(middle ⟨2,by omega⟩).length ∧
      n+2+banned.length≤(middle (Fin.last (n+3))).length := by
    constructor
    · let i : Fin (n+4) := ⟨2,by omega⟩
      have count := budget i
      have firstBad := special i.castSucc (Or.inl (by change (2 : Nat)≤2;omega))
      have lastBad := defects i.succ
      change n+2+banned.length≤(middle i).length
      omega
    · let i := Fin.last (n+3)
      have count := budget i
      have firstBad := defects i.castSucc
      have lastBad := special i.succ (Or.inr rfl)
      change n+2+banned.length≤(middle i).length
      omega
  have strong : n+4+banned.length≤(middle ⟨0,by omega⟩).length ∧
      n+4+banned.length≤(middle ⟨1,by omega⟩).length := by
    constructor
    · let i : Fin (n+4) := ⟨0,by omega⟩
      have count := budget i
      have firstBad := special i.castSucc (Or.inl (by change (0 : Nat)≤2;omega))
      have lastBad := special i.succ (Or.inl (by change (1 : Nat)≤2;omega))
      change n+4+banned.length≤(middle i).length
      omega
    · let i : Fin (n+4) := ⟨1,by omega⟩
      have count := budget i
      have firstBad := special i.castSucc (Or.inl (by change (1 : Nat)≤2;omega))
      have lastBad := special i.succ (Or.inl (by change (2 : Nat)≤2;omega))
      change n+4+banned.length≤(middle i).length
      omega
  obtain ⟨M,mi,member⟩ := WeightedWitnessMatching.weighted_middle_select middle banned
    (fun _ => (List.nodup_finRange g).filter _) weak medium strong
  have apart : ∀ i j,M i≠E j := by
    intro i j equal
    have absent := (member i).2
    apply absent
    have values : j=0 ∨ j=1 := by
      have bound := j.isLt
      by_cases zero : j.val=0
      · exact Or.inl (Fin.ext zero)
      · exact Or.inr (Fin.ext (by change j.val=1;omega))
    rcases values with rfl | rfl <;> simp [banned,equal]
  let order := FanReturnCore.assemble E M
  have injective : Function.Injective order := FanReturnCore.assemble_injective E M ei mi apart
  have good (x : Fin N) (j : Fin g) (away : j∉missing colour c W x) : colour x (W j)=c := by
    apply Classical.byContradiction
    intro bad
    exact away ((mem_missing colour c W x j).mpr bad)
  apply FanReturnCore.cycle_from_actual_order colour c p W A wi ai wa pw pa order injective
  · have chosen : E 0∈first := by simpa [ends] using em 0
    obtain ⟨contact,away⟩ := (mem_available _ _ _).mp chosen
    change colour (p.vertex ⟨D,by omega⟩) (W (FanReturnCore.assemble E M ⟨0,by omega⟩))=c ∧
      colour (W (FanReturnCore.assemble E M ⟨0,by omega⟩)) (A 0)=c
    rw [FanReturnCore.assemble_first]
    exact ⟨(mem_contacts colour c W _ _).mp contact,(symmetric _ _).trans (good _ _ away)⟩
  · have chosen : E 1∈last := by simpa [ends] using em 1
    obtain ⟨contact,away⟩ := (mem_available _ _ _).mp chosen
    change colour (A (Fin.last (n+4))) (W (FanReturnCore.assemble E M (Fin.last (n+5))))=c ∧
      colour (W (FanReturnCore.assemble E M (Fin.last (n+5)))) (p.vertex ⟨0,by omega⟩)=c
    rw [FanReturnCore.assemble_last]
    exact ⟨good _ _ away,(symmetric _ _).trans ((mem_contacts colour c W _ _).mp contact)⟩
  · intro i
    change colour (A i.castSucc) (W (FanReturnCore.assemble E M i.castSucc.succ))=c ∧
      colour (W (FanReturnCore.assemble E M i.castSucc.succ)) (A i.succ)=c
    rw [FanReturnCore.assemble_middle]
    have away := ((mem_available _ _ _).mp (member i).1).2
    exact ⟨good _ _ (fun bad => away (List.mem_append_left _ bad)),
      (symmetric _ _).trans (good _ _ (fun bad => away (List.mem_append_right _ bad)))⟩
  · exact length

#print axioms Erdos556External.WeightedFanReturn.cycle_from_weighted_fans
end Erdos556External.WeightedFanReturn
