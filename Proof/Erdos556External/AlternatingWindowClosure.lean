module
import all Erdos556External.AlternatingWindowSpan
import all Erdos556External.SimplePathClosure

/-! Private #556, Christian Hissibini. Actual KR4.4 easy closure and
reduction to the singleton-collision obligation. Candidate, not admitted.
No attachment, reserve or disjointness is supplied to the final producer.
-/
namespace Erdos556External.AlternatingCycleWindow
open RamseyC9 ExteriorBlockReduction
set_option autoImplicit false

def Prepared.tailPosition {N m : Nat} {G H : Graph N} (P : Prepared G H m) (j : Fin 4) : Fin P.length :=
  cycleStep P.window.base (P.window.lastOffset+1+j.val)

def Prepared.commonTail {N m : Nat} {G H : Graph N} (P : Prepared G H m) (u v : Fin N) (j : Fin 4) : Prop :=
  (if P.red_first then H else G).Adj u (P.cycle (P.tailPosition j)) ∧
    (if P.red_first then H else G).Adj v (P.cycle (P.tailPosition j))

private theorem offset_le_last {N L m : Nat} {H : Graph N} {cycle : Fin L → Fin N}
    {E : List (Fin N)} (W : Window H cycle E m) (i : Fin W.anchors) : W.offset i≤W.lastOffset := by
  by_cases before : i.val<W.anchors-1
  · exact Nat.le_of_lt (W.strict i W.lastIndex before)
  · have index : i=W.lastIndex := Fin.ext (show i.val=W.anchors-1 by have := i.isLt;omega)
    rw [index]
    exact Nat.le_refl _

private theorem tail_position_injective {N m : Nat} {G H : Graph N} (P : Prepared G H m)
    (room : P.window.lastOffset+5≤P.length) : Function.Injective P.tailPosition := by
  intro i j equal
  have iSmall : P.window.lastOffset+1+i.val<P.length := by have := i.isLt;omega
  have jSmall : P.window.lastOffset+1+j.val<P.length := by have := j.isLt;omega
  have indices := cycleRotation_injective P.window.base
    (show cycleStep P.window.base (⟨P.window.lastOffset+1+i.val,iSmall⟩ : Fin P.length).val=
      cycleStep P.window.base (⟨P.window.lastOffset+1+j.val,jSmall⟩ : Fin P.length).val from equal)
  have values := congrArg (fun k : Fin P.length => k.val) indices
  change P.window.lastOffset+1+i.val=P.window.lastOffset+1+j.val at values
  exact Fin.ext (by omega)

private theorem tail_outside_path {N m : Nat} {G H : Graph N} (P : Prepared G H m)
    (room : P.window.lastOffset+5≤P.length) (j : Fin 4) :
    ∀ k,P.cycle (P.tailPosition j)≠P.path.vertex k := by
  intro k equal
  rw [P.path_order] at equal
  split at equal
  · exact P.outside _ (P.window.outer_mem _) _ equal.symm
  · let i : Fin P.window.anchors := ⟨k.val/2,by have := k.isLt;omega⟩
    have cap := offset_le_last P.window i
    have jSmall : P.window.lastOffset+1+j.val<P.length := by have := j.isLt;omega
    have span := P.window.span i
    have indices := cycleRotation_injective P.window.base
      (show cycleStep P.window.base (⟨P.window.lastOffset+1+j.val,jSmall⟩ : Fin P.length).val=
        cycleStep P.window.base (⟨P.window.offset i,by omega⟩ : Fin P.length).val from P.cycle_injective equal)
    have values := congrArg (fun t : Fin P.length => t.val) indices
    change P.window.lastOffset+1+j.val=P.window.offset i at values
    omega

private theorem orient_cover {N m : Nat} {G H : Graph N} (P : Prepared G H m)
    (covers : ∀ x y,x≠y → G.Adj x y ∨ H.Adj x y) :
    ∀ x y,x≠y → (if P.red_first then G else H).Adj x y ∨ (if P.red_first then H else G).Adj x y := by
  intro x y different
  rcases covers x y different with first | second
  · cases flag : P.red_first <;> simp [first]
  · cases flag : P.red_first <;> simp [second]

private theorem red_max {N m : Nat} {G H : Graph N} (P : Prepared G H m) :
    ¬(if P.red_first then G else H).HasCycleAtLeast (P.length+1) := by
  cases flag : P.red_first
  · simpa [flag] using P.max_second
  · simpa [flag] using P.max_first

private theorem recruit_common_tail {N m : Nat} {G H : Graph N} (P : Prepared G H m)
    (covers : ∀ x y,x≠y → G.Adj x y ∨ H.Adj x y)
    (u v : Fin N) (uIn : u∈P.E) (vIn : v∈P.E) (different : u≠v) :
    ∃ j : Fin 4,P.commonTail u v j := by
  have common := MaximalCycleWindows.four_consecutive_have_common_complement_neighbour P.four
    (if P.red_first then G else H) (if P.red_first then H else G) (orient_cover P covers)
    P.cycle P.cycle_injective P.red_rim (red_max P) u v
    (fun i => Ne.symm (P.outside u uIn i)) (fun i => Ne.symm (P.outside v vIn i)) different
    (cycleStep P.window.base (P.window.lastOffset+1))
  obtain ⟨j,edges⟩ := common
  exact ⟨j,by simpa only [Prepared.commonTail,Prepared.tailPosition,cycleStep_add] using edges⟩

private theorem close_at_distinct_tail_positions {N m : Nat} {G H : Graph N} (P : Prepared G H m)
    (room : P.window.lastOffset+5≤P.length) (u : Fin N) (inside : u∈P.E)
    (avoid : ∀ k,u≠P.path.vertex k) (i j : Fin 4) (different : i≠j)
    (first : P.commonTail u (P.window.outer 0) i)
    (last : P.commonTail u (P.window.outer (Fin.last P.window.anchors)) j) :
    ContainsExact (if P.red_first then H else G) (2*P.window.anchors+4) := by
  let B := if P.red_first then H else G
  apply SimplePathClosure.close_through_three_clean_vertices B P.path
    (by have := P.window.positive;omega) (P.cycle (P.tailPosition j)) u (P.cycle (P.tailPosition i))
    (tail_outside_path P room j) avoid (tail_outside_path P room i)
  · exact Ne.symm (P.outside u inside _)
  · intro equal
    exact different ((tail_position_injective P room (P.cycle_injective equal)).symm)
  · exact P.outside u inside _
  · exact last.2
  · exact B.symmetric last.1
  · exact first.1
  · exact B.symmetric first.2

theorem recruit_closure_or_singleton_collision {m : Nat} (six : 6≤m) (G H : Graph (3*m+1))
    (covers : ∀ x y,x≠y → G.Adj x y ∨ H.Adj x y)
    (noGodd : ¬ContainsExact G (2*m+1)) (noHodd : ¬ContainsExact H (2*m+1))
    (noGeven : ¬ContainsExact G (2*m+2)) (noHeven : ¬ContainsExact H (2*m+2)) :
    ∃ P : Prepared G H m,
      (P.window.anchors+1<m → P.length≤P.window.lastOffset+6 ∧
        (P.length=P.window.lastOffset+6 →
          ∃ k,P.path.vertex k=P.cycle (cycleStep (cycleStep P.window.base P.window.lastOffset) (P.length-1)))) ∧
      (P.window.lastOffset+5≤P.length → ∃ u∈P.E,(∀ k,u≠P.path.vertex k) ∧
        (ContainsExact (if P.red_first then H else G) (2*P.window.anchors+4) ∨
          ∃ z : Fin 4,P.commonTail u (P.window.outer 0) z ∧
            P.commonTail u (P.window.outer (Fin.last P.window.anchors)) z ∧
            ∀ j : Fin 4,P.commonTail u (P.window.outer 0) j ∨
              P.commonTail u (P.window.outer (Fin.last P.window.anchors)) j → j=z)) := by
  obtain ⟨P,_,_,span⟩ := recruit_window_span six G H covers noGodd noHodd noGeven noHeven
  refine ⟨P,span,?_⟩
  intro room
  obtain ⟨fresh,_,inE,_,avoid⟩ := P.reserves 1 (by have := P.stock;have := P.window.bounded;omega)
  let u := fresh 0
  have uIn : u∈P.E := inE 0
  have uAvoid : ∀ k,u≠P.path.vertex k := avoid 0
  have notFirst : u≠P.window.outer 0 := by simpa only [P.path.first] using uAvoid ⟨0,by omega⟩
  have notLast : u≠P.window.outer (Fin.last P.window.anchors) := by
    simpa only [P.path.last] using uAvoid (Fin.last (2*P.window.anchors))
  obtain ⟨i,first⟩ := recruit_common_tail P covers u _ uIn (P.window.outer_mem 0) notFirst
  obtain ⟨j,last⟩ := recruit_common_tail P covers u _ uIn (P.window.outer_mem _) notLast
  refine ⟨u,uIn,uAvoid,?_⟩
  by_cases closed : ContainsExact (if P.red_first then H else G) (2*P.window.anchors+4)
  · exact Or.inl closed
  · have pairs : ∀ a b : Fin 4,P.commonTail u (P.window.outer 0) a →
        P.commonTail u (P.window.outer (Fin.last P.window.anchors)) b → a=b := by
      intro a b left right
      apply Classical.byContradiction
      intro different
      exact closed (close_at_distinct_tail_positions P room u uIn uAvoid a b different left right)
    have same := pairs i j first last
    refine Or.inr ⟨i,first,?_,?_⟩
    · exact same ▸ last
    · intro k either
      rcases either with left | right
      · exact (pairs k j left last).trans same.symm
      · exact (pairs i k first right).symm

#check recruit_closure_or_singleton_collision
#print axioms recruit_closure_or_singleton_collision
end Erdos556External.AlternatingCycleWindow
