module
import all Erdos556External.DiscreteConvexThreeCut
import all Erdos556External.AdaptiveTwoCutExecutableSound

/-! Christian Hissibini, private. Finite three-part checks for the
five adapted odd orders beginning at half-length 123. Each row checks
only vertices of the piecewise convex cells, through two endpoint orders. -/
namespace Erdos556External.Odd123TripleCheck

open DiscreteConvexCutEnds AdaptiveCutCaps AdaptiveTwoCutExecutableSound
set_option autoImplicit false

def anchors (m s : Nat) : List Nat := [(s+3)/4+m/8+1,2*m,4*m,s-1]

def check (m s a b : Nat) : Bool :=
  let lo := (s+3)/4+m/8+1
  let c := s+60-a-b
  if lo≤a ∧ a<s ∧ lo≤b ∧ b<s ∧ lo≤c ∧ c<s then
    decide (AdaptiveTwoCutExecutable.cap m (m/8) a+AdaptiveTwoCutExecutable.cap m (m/8) b+
      AdaptiveTwoCutExecutable.cap m (m/8) c≤AdaptiveTwoCutExecutable.cap m (m/8) s)
  else true

def verify (m : Nat) : Bool :=
  (List.range (4*m+1)).all fun i=>
    let s := 4*m+1+i
    (anchors m s).all fun a=>(anchors m s).all fun b=>check m s a b

private theorem intervals {m s x : Nat} (room : 2*(m/8-1)+1≤m)
    (lo : (s+3)/4+m/8+1≤x) (hi : x≤s-1) :
    ∃ a b,(s+3)/4+m/8+1≤a ∧ a≤x ∧ x≤b ∧ b≤s-1 ∧
      a∈anchors m s ∧ b∈anchors m s ∧ Convex (cap m (m/8-1)) a b := by
  let L := (s+3)/4+m/8+1
  let U := s-1
  by_cases small : x≤2*m
  · refine ⟨L,min U (2*m),Nat.le_refl _,lo,Nat.le_min.mpr ⟨hi,small⟩,Nat.min_le_left _ _,?_,?_,?_⟩
    · simp [anchors,L]
    · by_cases base : U≤2*m
      · simp [Nat.min_eq_left base,anchors,U]
      simp [Nat.min_eq_right (by omega : 2*m≤U),anchors]
    exact convex_small (Nat.min_le_right _ _)
  by_cases middle : x≤4*m
  · refine ⟨max L (2*m),min U (4*m),Nat.le_max_left _ _,Nat.max_le.mpr ⟨lo,by omega⟩,
      Nat.le_min.mpr ⟨hi,middle⟩,Nat.min_le_left _ _,?_,?_,?_⟩
    · by_cases base : 2*m≤L
      · simp [Nat.max_eq_left base,anchors,L]
      simp [Nat.max_eq_right (by omega : L≤2*m),anchors]
    · by_cases base : U≤4*m
      · simp [Nat.min_eq_left base,anchors,U]
      simp [Nat.min_eq_right (by omega : 4*m≤U),anchors]
    exact convex_middle (Nat.le_max_right _ _) (Nat.min_le_right _ _)
  refine ⟨max L (4*m),U,Nat.le_max_left _ _,Nat.max_le.mpr ⟨lo,by omega⟩,hi,Nat.le_refl _,?_,?_,?_⟩
  · by_cases base : 4*m≤L
    · simp [Nat.max_eq_left base,anchors,L]
    simp [Nat.max_eq_right (by omega : L≤4*m),anchors]
  · simp [anchors,U]
  exact convex_ramp room (Nat.le_max_right _ _)

private theorem cap_monotone {m C x y : Nat} (room : 2*C+1≤m) (ordered : x≤y) :
    cap m C x≤cap m C y := by
  have step (q : Nat) : cap m C q≤cap m C (q+1) := by
    by_cases small : q+1≤2*m
    · rw [cap_small (by omega : q≤2*m),cap_small small]
      exact Nat.choose_le_choose 2 (by omega)
    by_cases middle : q+1≤4*m
    · rw [cap_middle (by omega : 2*m≤q) (by omega),cap_middle (by omega : 2*m≤q+1) middle]
      exact Nat.add_le_add_left (Nat.choose_le_choose 2 (by omega)) _
    rw [cap_ramp room (by omega : 4*m≤q),cap_ramp room (by omega : 4*m≤q+1),
      VariableHereditaryCore.ceiling_step m C q (by omega)]
    omega
  exact monotone_nat_of_le_succ step ordered

theorem verified_groups {m s t a b c : Nat} (large : 123≤m) (report : verify m=true)
    (lower : 4*m+1≤s) (upper : s≤8*m+1) (few : t≤30) (total : a+b+c=s+2*t)
    (ordered : a≤b ∧ a≤c)
    (aIn : (s+3)/4+m/8+1≤a ∧ a<s)
    (bIn : (s+3)/4+m/8+1≤b ∧ b<s)
    (cIn : (s+3)/4+m/8+1≤c ∧ c<s) :
    cap m (m/8-1) a+cap m (m/8-1) b+cap m (m/8-1) c≤cap m (m/8-1) s := by
  let L := (s+3)/4+m/8+1
  let U := s-1
  let C := m/8-1
  let A := a+(60-2*t)
  have room : 2*C+1≤m := by dsimp only [C];omega
  have positive : 1≤m/8 := by omega
  have padded : A+b+c=s+60 := by dsimp only [A];omega
  have aRoom : L≤A ∧ A≤U := by dsimp only [L,A,U];omega
  have grow : cap m C a≤cap m C A := cap_monotone room (by dsimp only [A];omega)
  have index : s-(4*m+1)∈List.range (4*m+1) := List.mem_range.mpr (by omega)
  unfold verify at report
  have row := List.all_eq_true.mp report (s-(4*m+1)) index
  rw [show 4*m+1+(s-(4*m+1))=s by omega] at row
  change cap m C a+cap m C b+cap m C c≤cap m C s
  suffices top : cap m C A+cap m C b+cap m C c≤cap m C s by omega
  apply DiscreteConvexThreeCut.of_two_endpoints (anchors := fun x=>x∈anchors m s)
    (lo := L) (hi := U) (total := s+60) (fun _=>intervals room) ?_
    aRoom ⟨bIn.1,by dsimp only [U];omega⟩ ⟨cIn.1,by dsimp only [U];omega⟩ padded
  intro x y z xl xh yl yh zl zh full atX atY
  have first := List.all_eq_true.mp row x atX
  have checkY := List.all_eq_true.mp first y atY
  have last : s+60-x-y=z := by omega
  have admitted : L≤x ∧ x<s ∧ L≤y ∧ y<s ∧ L≤z ∧ z<s := by
    refine ⟨xl,?_,yl,?_,zl,?_⟩ <;> dsimp only [U] at * <;> omega
  unfold check at checkY
  rw [last] at checkY
  change (if L≤x ∧ x<s ∧ L≤y ∧ y<s ∧ L≤z ∧ z<s then _ else true)=true at checkY
  rw [if_pos admitted] at checkY
  have dry := of_decide_eq_true checkY
  simpa only [cap_matches positive room] using dry

#print axioms verified_groups

end Erdos556External.Odd123TripleCheck
