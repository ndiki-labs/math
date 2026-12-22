module
import all Erdos556External.Odd112CreditFormula
import all Erdos556External.AdaptiveTwoCutExecutableSound

/-! Christian Hissibini, private. Check the corrected three-part
separator budget on the endpoints of the actual convex cells. The
cut order is retained because it controls both saved credits. -/
namespace Erdos556External.Odd112TripleCertificate

open AdaptiveCutCaps AdaptiveTwoCutExecutableSound Odd112CreditFormula
open DiscreteConvexCutEnds DiscreteConvexCreditCut
set_option autoImplicit false

def anchors (m s : Nat) : List Nat := [(s+3)/4+(max 14 (m/8))+1,2*m,2*m+1,2*m+2,4*m,s-1]

def check (m s t x y : Nat) : Bool :=
  let lo := (s+3)/4+(max 14 (m/8))+1
  let z := s+2*t-x-y
  if lo≤x ∧ x<s ∧ lo≤y ∧ y<s ∧ lo≤z ∧ z<s then
    let f := AdaptiveTwoCutExecutable.cap m ((max 14 (m/8)))
    let κ := formula m t
    decide (f x+f y+f z≤f s+bestTwo (κ x) (κ y) (κ z))
  else true

def verify (m : Nat) : Bool :=
  (List.range (4*m+1)).all fun i=>
    let s := 4*m+1+i
    (List.range 31).all fun t=>
      (anchors m s).all fun x=>(anchors m s).all fun y=>check m s t x y

private theorem pieces {m s t x : Nat} (room : 2*((max 14 (m/8))-1)+1≤m)
    (lower : (s+3)/4+(max 14 (m/8))+1≤x) (upper : x≤s-1) :
    ∃ l r,(s+3)/4+(max 14 (m/8))+1≤l ∧ l≤x ∧ x≤r ∧ r≤s-1 ∧
      l∈anchors m s ∧ r∈anchors m s ∧ Convex (cap m ((max 14 (m/8))-1)) l r ∧
      ∀ w,l≤w → w≤r → formula m t w=formula m t x := by
  let L := (s+3)/4+(max 14 (m/8))+1
  let U := s-1
  by_cases low : x≤2*m
  · refine ⟨L,min U (2*m),Nat.le_refl _,lower,Nat.le_min.mpr ⟨upper,low⟩,Nat.min_le_left _ _,?_,?_,
      convex_small (Nat.min_le_right _ _),?_⟩
    · simp [anchors,L]
    · by_cases base : U≤2*m
      · simp [Nat.min_eq_left base,anchors,U]
      simp [Nat.min_eq_right (by omega : 2*m≤U),anchors]
    intro w _ hi
    have atMost := hi.trans (Nat.min_le_right U (2*m))
    simp only [formula,if_pos low,if_pos atMost]
  by_cases singled : x=2*m+1
  · refine ⟨x,x,lower,Nat.le_refl _,Nat.le_refl _,upper,?_,?_,?_,?_⟩
    · simp [anchors,singled]
    · simp [anchors,singled]
    · intro z zl zh
      omega
    intro w lw uw
    rw [show w=x by omega]
  by_cases middle : x≤4*m
  · refine ⟨max L (2*m+2),min U (4*m),Nat.le_max_left _ _,
      Nat.max_le.mpr ⟨lower,by omega⟩,Nat.le_min.mpr ⟨upper,middle⟩,Nat.min_le_left _ _,?_,?_,?_,?_⟩
    · by_cases base : 2*m+2≤L
      · simp [Nat.max_eq_left base,anchors,L]
      simp [Nat.max_eq_right (by omega : L≤2*m+2),anchors]
    · by_cases base : U≤4*m
      · simp [Nat.min_eq_left base,anchors,U]
      simp [Nat.min_eq_right (by omega : 4*m≤U),anchors]
    · exact convex_middle ((by omega : 2*m≤2*m+2).trans (Nat.le_max_right _ _)) (Nat.min_le_right _ _)
    intro w lo _
    have above := (Nat.le_max_right L (2*m+2)).trans lo
    simp only [formula,if_neg low,if_neg singled,if_neg (by omega : ¬w≤2*m),if_neg (by omega : w≠2*m+1)]
  refine ⟨max L (4*m),U,Nat.le_max_left _ _,Nat.max_le.mpr ⟨lower,by omega⟩,upper,Nat.le_refl _,?_,?_,
    convex_ramp room (Nat.le_max_right _ _),?_⟩
  · by_cases base : 4*m≤L
    · simp [Nat.max_eq_left base,anchors,L]
    simp [Nat.max_eq_right (by omega : L≤4*m),anchors]
  · simp [anchors,U]
  intro w lo _
  have above := (Nat.le_max_right L (4*m)).trans lo
  have twice : 2≤m := by omega
  simp only [formula,if_neg low,if_neg singled,if_neg (by omega : ¬w≤2*m),if_neg (by omega : w≠2*m+1)]

theorem groups {m s t a b c : Nat} (large : 111≤m) (checked : verify m=true)
    (lower : 4*m+1≤s) (upper : s≤8*m+1) (few : t≤30)
    (aIn : (s+3)/4+(max 14 (m/8))+1≤a ∧ a<s) (bIn : (s+3)/4+(max 14 (m/8))+1≤b ∧ b<s)
    (cIn : (s+3)/4+(max 14 (m/8))+1≤c ∧ c<s)
    (orderA : a≤b) (orderB : b≤c) (sum : a+b+c=s+2*t) :
    cap m ((max 14 (m/8))-1) a+cap m ((max 14 (m/8))-1) b+cap m ((max 14 (m/8))-1) c≤
      cap m ((max 14 (m/8))-1) s+formula m t a+formula m t b := by
  let L := (s+3)/4+(max 14 (m/8))+1
  let U := s-1
  let f := cap m ((max 14 (m/8))-1)
  let κ := formula m t
  have room : 2*((max 14 (m/8))-1)+1≤m := by omega
  have positive : 1≤(max 14 (m/8)) := by omega
  have total := DiscreteConvexCreditCut.of_two_endpoints (f := f) (κ := κ)
    (anchors := fun x=>x∈anchors m s) (lo := L) (hi := U) (total := s+2*t) (bound := f s)
    (fun _=>pieces room) (by
      intro x y z xl xh yl yh zl zh mass atX atY
      have index : s-(4*m+1)∈List.range (4*m+1) := List.mem_range.mpr (by omega)
      unfold verify at checked
      have atS := List.all_eq_true.mp checked _ index
      rw [show 4*m+1+(s-(4*m+1))=s by omega] at atS
      have atT := List.all_eq_true.mp atS t (List.mem_range.mpr (by omega))
      have atRow := List.all_eq_true.mp (List.all_eq_true.mp atT x atX) y atY
      have last : s+2*t-x-y=z := by omega
      have admitted : L≤x ∧ x<s ∧ L≤y ∧ y<s ∧ L≤z ∧ z<s := by
        refine ⟨xl,?_,yl,?_,zl,?_⟩ <;> dsimp only [U] at * <;> omega
      unfold check at atRow
      rw [last] at atRow
      change (if L≤x ∧ x<s ∧ L≤y ∧ y<s ∧ L≤z ∧ z<s then _ else true)=true at atRow
      rw [if_pos admitted] at atRow
      have bound := of_decide_eq_true atRow
      simpa only [f,κ,cap_matches positive room] using bound)
    ⟨aIn.1,by dsimp only [U];omega⟩ ⟨bIn.1,by dsimp only [U];omega⟩
    ⟨cIn.1,by dsimp only [U];omega⟩ sum
  have changeCredit := two_smallest (m := m) (t := t) orderA orderB
  change _≤f s+bestTwo (formula m t a) (formula m t b) (formula m t c) at total
  rw [changeCredit] at total
  simpa only [f,Nat.add_assoc] using total


end Erdos556External.Odd112TripleCertificate
