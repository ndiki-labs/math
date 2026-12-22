module
import all Erdos556External.OddRamp76Cuts

/-! Christian Hissibini, private. The degree drops determine the convex
intervals used to check every late separator budget in the variable ramp. -/
namespace Erdos556External.OddRamp76CutNumbers

open OddRamp76Cuts DiscreteConvexCutEnds
set_option autoImplicit false

private theorem middle_bounds (m : Nat) : 4*m+9≤middle m ∧ middle m≤4*m+13 := by
  unfold middle
  omega

private def loss (m s : Nat) : Nat :=
  (headSurplus m-13)*(s-(middle m-1))+(s-(middle m+3))+(s-(middle m+7))+(s-(middle m+11))+(s-(4*m+136))

private theorem loss_step (m p : Nat) :
    loss m (p+1)+excess m (p+1)=loss m p+headSurplus m := by
  unfold loss excess middle headSurplus
  split_ifs <;> omega

def fastCap (m s : Nat) : Nat :=
  if s≤4*m then AdaptiveCutCaps.cap m 13 s
  else VariableHereditaryCore.ceiling m (headSurplus m-1) s-loss m s

private theorem compensated (m : Nat) (room : 39≤m) (s : Nat) (lower : 4*m≤s) :
    cap m s+loss m s=VariableHereditaryCore.ceiling m (headSurplus m-1) s := by
  have stock := headSurplus_bounds m
  have fits : 2*(headSurplus m-1)+1≤m := by omega
  induction s with
  | zero => omega
  | succ p ih =>
    by_cases base : p+1=4*m
    · rw [base,cap_small (Nat.le_refl _),AdaptiveCutCaps.cap_ramp (by omega : 2*13+1≤m) (Nat.le_refl _)]
      rw [VariableHereditaryCore.base_value m 13 (by omega),
        VariableHereditaryCore.base_value m (headSurplus m-1) fits]
      have zero : loss m (4*m)=0 := by
        unfold loss
        have mid := middle_bounds m
        rw [Nat.sub_eq_zero_of_le (show 4*m≤middle m-1 by omega),Nat.mul_zero,
          Nat.sub_eq_zero_of_le (show 4*m≤middle m+3 by omega),
          Nat.sub_eq_zero_of_le (show 4*m≤middle m+7 by omega),
          Nat.sub_eq_zero_of_le (show 4*m≤middle m+11 by omega),
          Nat.sub_eq_zero_of_le (show 4*m≤4*m+136 by omega)]
      rw [zero,Nat.add_zero]
    have prior := ih (by omega)
    have step := VariableHereditaryCore.ceiling_step m (headSurplus m-1) p (by omega)
    have lost := loss_step m p
    have degreePositive : 1≤degree m (p+1) := by
      unfold degree excess
      split_ifs <;> omega
    rw [cap_step (by omega),step]
    unfold degree at degreePositive ⊢
    omega

theorem fastCap_matches (m s : Nat) (room : 39≤m) : fastCap m s=cap m s := by
  by_cases small : s≤4*m
  · rw [fastCap,ite_eq_left small,cap_small small]
  rw [fastCap,ite_eq_right small]
  have eq := compensated m room s (by omega)
  omega

theorem cap_head {m s : Nat} (room : 39≤m) (lower : 4*m<s) (head : s<middle m) :
    cap m s=VariableHereditaryCore.ceiling m (headSurplus m-1) s := by
  have noLoss : loss m s=0 := by
    have bounds := middle_bounds m
    have z : s-(middle m-1)=0 := by omega
    unfold loss
    rw [z,Nat.mul_zero]
    omega
  rw [←fastCap_matches m s room,fastCap,ite_eq_right (Nat.not_le.mpr lower),noLoss,Nat.sub_zero]

def cells (m s : Nat) : List (Nat × Nat) :=
  [(0,2*m), (2*m+1,2*m+1), (2*m+2,4*m), (4*m,middle m-1),
    (middle m-1,middle m+3), (middle m+3,middle m+7),
    (middle m+7,middle m+11), (middle m+11,4*m+136), (4*m+136,s)]

private theorem covering {m s x : Nat} (upper : x≤s) :
    ∃ l r, (l,r)∈cells m s ∧ l≤x ∧ x≤r := by
  by_cases small : x≤2*m
  · exact ⟨0,2*m,by simp [cells],by omega,small⟩
  by_cases single : x=2*m+1
  · exact ⟨2*m+1,2*m+1,by simp [cells],by omega,by omega⟩
  by_cases medium : x≤4*m
  · exact ⟨2*m+2,4*m,by simp [cells],by omega,medium⟩
  by_cases first : x≤middle m-1
  · exact ⟨4*m,middle m-1,by simp [cells],by omega,first⟩
  by_cases second : x≤middle m+3
  · exact ⟨middle m-1,middle m+3,by simp [cells],by omega,second⟩
  by_cases third : x≤middle m+7
  · exact ⟨middle m+3,middle m+7,by simp [cells],by omega,third⟩
  by_cases fourth : x≤middle m+11
  · exact ⟨middle m+7,middle m+11,by simp [cells],by omega,fourth⟩
  by_cases fifth : x≤4*m+136
  · exact ⟨middle m+11,4*m+136,by simp [cells],by omega,fifth⟩
  exact ⟨4*m+136,s,by simp [cells],by omega,upper⟩

private theorem convex_ramp_cell {m lo hi : Nat} (head : 4*m≤lo)
    (same : ∀ x,lo≤x → x+2≤hi → excess m (x+1)=excess m (x+2)) :
    Convex (cap m) lo hi := by
  intro x lower upper
  have first := cap_step (m := m) (p := x) (by omega)
  have second := cap_step (m := m) (p := x+1) (by omega)
  have equal := same x lower upper
  rw [show x+1+1=x+2 by omega] at second
  unfold degree at first second
  omega

set_option maxHeartbeats 1600000 in
private theorem convex_cells {m s lo hi : Nat} (cell : (lo,hi)∈cells m s) :
    Convex (cap m) lo hi := by
  have bounds := middle_bounds m
  simp only [cells,List.mem_cons,List.not_mem_nil,or_false] at cell
  rcases cell with eq | eq | eq | eq | eq | eq | eq | eq | eq <;> cases eq
  · intro x low high
    rw [cap_small (by omega : x≤4*m),cap_small (by omega : x+1≤4*m),cap_small (by omega : x+2≤4*m)]
    exact AdaptiveCutCaps.convex_small (m := m) (C := 13) (Nat.le_refl _) x low high
  · intro x low high
    omega
  · intro x low high
    rw [cap_small (by omega : x≤4*m),cap_small (by omega : x+1≤4*m),cap_small (by omega : x+2≤4*m)]
    exact AdaptiveCutCaps.convex_middle (m := m) (C := 13) (by omega) (Nat.le_refl _) x low high
  all_goals
    apply convex_ramp_cell (by omega)
    intro x lower upper
    unfold excess
    split_ifs <;> omega

private theorem credit_small {m t a : Nat} (small : a≤2*m) :
    separatorCredit m t a=Nat.choose t 2 := by
  have exact := cap_small (m := m) (s := a) (by omega)
  rw [AdaptiveCutCaps.cap_small small] at exact
  rw [separatorCredit,SeparatorCreditActual.sizeCredit,ite_eq_left (by omega),exact]
  simp [SeparatorCreditArithmetic.credit]

private theorem credit_large {m t a : Nat} (large : 2*m+2≤a) :
    separatorCredit m t a=0 := by
  rw [separatorCredit,SeparatorCreditActual.sizeCredit,ite_eq_right (by omega)]

private theorem constant_credit {m s lo hi t a : Nat} (room : 27≤m) (cell : (lo,hi)∈cells m s)
    (lower : lo≤a) (upper : a≤hi) :
    separatorCredit m t a=separatorCredit m t lo := by
  have bounds := middle_bounds m
  simp only [cells,List.mem_cons,List.not_mem_nil,or_false] at cell
  rcases cell with eq | eq | eq | eq | eq | eq | eq | eq | eq <;> cases eq
  · rw [credit_small upper,credit_small (by omega : 0≤2*m)]
  · rw [show a=2*m+1 by omega]
  all_goals
    rw [credit_large (by omega),credit_large (by omega)]

private def lowerEnd (m s t : Nat) (a b : Nat × Nat) : Nat :=
  max (max a.1 (degree m s+1)) (s+t-min b.2 (s-1))

private def upperEnd (m s t : Nat) (a b : Nat × Nat) : Nat :=
  min (min a.2 (s-1)) (s+t-max b.1 (degree m s+1))

private def fastCredit (m t a : Nat) : Nat :=
  SeparatorCreditActual.sizeCredit m a t (fastCap m a)

private def endpointOK (m s t x : Nat) : Bool :=
  let y := s+t-x
  decide (fastCap m x+fastCap m y≤fastCap m s+max (fastCredit m t x) (fastCredit m t y))

private def checkPair (m s t : Nat) (a b : Nat × Nat) : Bool :=
  let l := lowerEnd m s t a b
  let r := upperEnd m s t a b
  if l≤r then endpointOK m s t l && endpointOK m s t r else true

def row (m s t : Nat) : Bool :=
  (cells m s).all fun a => (cells m s).all fun b => checkPair m s t a b

def verify (m : Nat) : Bool :=
  (List.range (8*m+2-middle m)).all fun i =>
    let s := middle m+i
    (List.range (links m s)).all fun t => row m s t

theorem checked_cut_certificate {m : Nat} (room : 39≤m) (checked : verify m=true) :
    CutCertificate m := by
  intro s t a b late top few degreeA degreeB properA properB sum
  have index : s-middle m∈List.range (8*m+2-middle m) := List.mem_range.mpr (by omega)
  have atS := List.all_eq_true.mp checked _ index
  have atT := List.all_eq_true.mp atS t (List.mem_range.mpr (by
    simpa only [show middle m+(s-middle m)=s by omega] using few))
  have block : row m s t=true := by
    simpa only [show middle m+(s-middle m)=s by omega] using atT
  obtain ⟨la,ra,first,inAL,inAR⟩ := covering (m := m) (Nat.le_of_lt properA)
  obtain ⟨lb,rb,second,inBL,inBR⟩ := covering (m := m) (Nat.le_of_lt properB)
  let L := lowerEnd m s t (la,ra) (lb,rb)
  let U := upperEnd m s t (la,ra) (lb,rb)
  have hL : L≤a := by
    change max (max la (degree m s+1)) (s+t-min rb (s-1))≤a
    have together : b≤min rb (s-1) := Nat.le_min.mpr ⟨inBR,by omega⟩
    apply Nat.max_le.mpr
    exact ⟨Nat.max_le.mpr ⟨inAL,degreeA⟩,by omega⟩
  have hU : a≤U := by
    change a≤min (min ra (s-1)) (s+t-max lb (degree m s+1))
    have together : max lb (degree m s+1)≤b := Nat.max_le.mpr ⟨inBL,degreeB⟩
    apply Nat.le_min.mpr
    exact ⟨Nat.le_min.mpr ⟨inAR,by omega⟩,by omega⟩
  have aLo : la≤L := (Nat.le_max_left _ _).trans (Nat.le_max_left _ _)
  have aHi : U≤ra := (Nat.min_le_left _ _).trans (Nat.min_le_left _ _)
  have bLo : lb≤s+t-U := by
    have high : U≤s+t-max lb (degree m s+1) := Nat.min_le_right _ _
    have below := Nat.le_max_left lb (degree m s+1)
    have fits : max lb (degree m s+1)≤b := Nat.max_le.mpr ⟨inBL,degreeB⟩
    omega
  have bHi : s+t-L≤rb := by
    have low : s+t-min rb (s-1)≤L := Nat.le_max_right _ _
    have below := Nat.min_le_left rb (s-1)
    omega
  have roomU : U≤s+t := (Nat.min_le_right _ _).trans (Nat.sub_le _ _)
  have convexA : Convex (cap m) L U := fun x lo hi => convex_cells first x (aLo.trans lo) (hi.trans aHi)
  have convexB : Convex (cap m) (s+t-U) (s+t-L) :=
    fun x lo hi => convex_cells second x (bLo.trans lo) (hi.trans bHi)
  have convex : Convex (fun x=>cap m x+cap m (s+t-x)) L U := by
    simpa only [Nat.add_zero] using glued (separator := 0) roomU
      (by simpa only [Nat.add_zero] using convexA) convexB
  have cA {x : Nat} (lo : la≤x) (hi : x≤ra) :
      separatorCredit m t x=separatorCredit m t a :=
    (constant_credit (by omega) first lo hi).trans (constant_credit (by omega) first inAL inAR).symm
  have cB {x : Nat} (lo : lb≤x) (hi : x≤rb) :
      separatorCredit m t x=separatorCredit m t b :=
    (constant_credit (by omega) second lo hi).trans (constant_credit (by omega) second inBL inBR).symm
  have raw := List.all_eq_true.mp (List.all_eq_true.mp block _ first) _ second
  change (if L≤U then endpointOK m s t L && endpointOK m s t U else true)=true at raw
  rw [ite_eq_left (hL.trans hU)] at raw
  obtain ⟨left,right⟩ := Bool.and_eq_true_iff.mp raw
  have sound (x : Nat) (lo : L≤x) (hi : x≤U) (pass : endpointOK m s t x=true) :
      cap m x+cap m (s+t-x)≤cap m s+max (separatorCredit m t a) (separatorCredit m t b) := by
    change decide (fastCap m x+fastCap m (s+t-x)≤
      fastCap m s+max (fastCredit m t x) (fastCredit m t (s+t-x)))=true at pass
    have evaluated := of_decide_eq_true pass
    simp only [fastCredit,fastCap_matches _ _ room] at evaluated
    change cap m x+cap m (s+t-x)≤
      cap m s+max (separatorCredit m t x) (separatorCredit m t (s+t-x)) at evaluated
    rw [cA (aLo.trans lo) (hi.trans aHi),cB (by omega : lb≤s+t-x) (by omega : s+t-x≤rb)] at evaluated
    exact evaluated
  have bound := of_endcaps convex hL hU (sound L (Nat.le_refl _) (hL.trans hU) left)
    (sound U (hL.trans hU) (Nat.le_refl _) right)
  simpa only [show s+t-a=b by omega] using bound

#print axioms fastCap_matches
#print axioms cap_head
#print axioms checked_cut_certificate

end Erdos556External.OddRamp76CutNumbers
