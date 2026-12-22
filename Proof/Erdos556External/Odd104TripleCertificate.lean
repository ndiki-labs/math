module
public meta import Lean.PrivateName
import all Erdos556External.Odd112CreditFormula
import all Erdos556External.AdaptiveTwoCutExecutableSound
import Lean

/-! Christian Hissibini, private. At the uniform surplus thirteen,
the budget covers the triples whose largest part is outside the
geometric closure range. One coordinate keeps its own lower bound. -/
namespace Erdos556External.Odd104TripleCertificate

open AdaptiveCutCaps AdaptiveTwoCutExecutableSound Odd112CreditFormula
open DiscreteConvexCutEnds DiscreteConvexCreditCut OddAdaptiveTwoCutFrontier
set_option autoImplicit false

macro "restrictedPairFact%" name:ident : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `Erdos556External.DiscreteConvexThreeCut name.getId))

def anchors (m lo hi : Nat) : List Nat := [lo,2*m,2*m+1,2*m+2,4*m,hi]

def ordinaryLower (offset s : Nat) : Nat := (s+3)/4+offset+1

def wideLower (m offset s t : Nat) : Nat :=
  let d := degreeAfter s offset t
  if m-1≤d then max (ordinaryLower offset s) (2*d+t-4) else ordinaryLower offset s

def check (m offset s t x y z : Nat) : Bool :=
  let lo := ordinaryLower offset s
  let wide := wideLower m offset s t
  if lo≤x ∧ x<s ∧ lo≤y ∧ y<s ∧ wide≤z ∧ z<s then
    let f := AdaptiveTwoCutExecutable.cap m offset
    let κ := formula m t
    decide (f x+f y+f z≤f s+bestTwo (κ x) (κ y) (κ z))
  else true

def row (m offset s t : Nat) : Bool :=
  let endpoints := wideLower m offset s t::anchors m (ordinaryLower offset s) (s-1)
  endpoints.all fun x=>endpoints.all fun y=>
    let z := s+2*t-x-y
    check m offset s t x y z && (check m offset s t x z y && check m offset s t z x y)

def verify_at (m offset : Nat) : Bool :=
  (List.range (4*m+1)).all fun i=>(List.range 31).all fun t=>row m offset (4*m+1+i) t

private theorem pieces {m C t x L U : Nat} (room : 2*C+1≤m)
    (lower : L≤x) (upper : x≤U) :
    ∃ l r,L≤l ∧ l≤x ∧ x≤r ∧ r≤U ∧
      l∈anchors m L U ∧ r∈anchors m L U ∧ Convex (cap m C) l r ∧
      ∀ w,l≤w → w≤r → formula m t w=formula m t x := by
  by_cases low : x≤2*m
  · refine ⟨L,min U (2*m),Nat.le_refl _,lower,Nat.le_min.mpr ⟨upper,low⟩,Nat.min_le_left _ _,?_,?_,
      convex_small (Nat.min_le_right _ _),?_⟩
    · simp [anchors]
    · by_cases base : U≤2*m
      · simp [Nat.min_eq_left base,anchors]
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
      · simp [Nat.max_eq_left base,anchors]
      simp [Nat.max_eq_right (by omega : L≤2*m+2),anchors]
    · by_cases base : U≤4*m
      · simp [Nat.min_eq_left base,anchors]
      simp [Nat.min_eq_right (by omega : 4*m≤U),anchors]
    · exact convex_middle ((by omega : 2*m≤2*m+2).trans (Nat.le_max_right _ _)) (Nat.min_le_right _ _)
    intro w lo _
    have above := (Nat.le_max_right L (2*m+2)).trans lo
    simp only [formula,if_neg low,if_neg singled,if_neg (by omega : ¬w≤2*m),if_neg (by omega : w≠2*m+1)]
  refine ⟨max L (4*m),U,Nat.le_max_left _ _,Nat.max_le.mpr ⟨lower,by omega⟩,upper,Nat.le_refl _,?_,?_,
    convex_ramp room (Nat.le_max_right _ _),?_⟩
  · by_cases base : 4*m≤L
    · simp [Nat.max_eq_left base,anchors]
    simp [Nat.max_eq_right (by omega : L≤4*m),anchors]
  · simp [anchors]
  intro w lo _
  have above := (Nat.le_max_right L (4*m)).trans lo
  have positive : 1≤m := by omega
  simp only [formula,if_neg low,if_neg singled,if_neg (by omega : ¬w≤2*m),if_neg (by omega : w≠2*m+1)]

private theorem endpoint_reduce {f κ : Nat→Nat} {anchor : Nat→Prop}
    {lo wide hi total bound : Nat}
    (piecesOrd : ∀ x,lo≤x → x≤hi → ∃ l r,lo≤l ∧ l≤x ∧ x≤r ∧ r≤hi ∧ anchor l ∧ anchor r ∧
      Convex f l r ∧ ∀ w,l≤w → w≤r → κ w=κ x)
    (piecesWide : ∀ x,wide≤x → x≤hi → ∃ l r,wide≤l ∧ l≤x ∧ x≤r ∧ r≤hi ∧ anchor l ∧ anchor r ∧
      Convex f l r ∧ ∀ w,l≤w → w≤r → κ w=κ x)
    (checked : ∀ a b c,lo≤a → a≤hi → lo≤b → b≤hi → wide≤c → c≤hi → a+b+c=total →
      ((anchor a ∧ anchor b) ∨ (anchor a ∧ anchor c) ∨ (anchor b ∧ anchor c)) →
      f a+f b+f c≤bound+bestTwo (κ a) (κ b) (κ c))
    {x y z : Nat} (xIn : lo≤x ∧ x≤hi) (yIn : lo≤y ∧ y≤hi) (zIn : wide≤z ∧ z≤hi)
    (sum : x+y+z=total) : f x+f y+f z≤bound+bestTwo (κ x) (κ y) (κ z) := by
  obtain ⟨lx,rx,loX,xL,xH,hiX,inLX,inRX,cx,kx⟩ := piecesOrd x xIn.1 xIn.2
  obtain ⟨ly,ry,loY,yL,yH,hiY,inLY,inRY,cy,ky⟩ := piecesOrd y yIn.1 yIn.2
  obtain ⟨lz,rz,loZ,zL,zH,hiZ,inLZ,inRZ,cz,kz⟩ := piecesWide z zIn.1 zIn.2
  obtain ⟨a,b,al,ar,bl,br,firstMass,firstGain,firstEnd⟩ :=
    (restrictedPairFact% Erdos556External.DiscreteConvexThreeCut.push_pair) ⟨xL,xH⟩ ⟨yL,yH⟩ cx cy
  rcases firstEnd with aEnd | bEnd
  · have atA : anchor a := by rcases aEnd with rfl | rfl <;> assumption
    have creditA := kx a al ar
    obtain ⟨v,w,vl,vr,wl,wr,mass,gain,endpoint⟩ :=
      (restrictedPairFact% Erdos556External.DiscreteConvexThreeCut.push_pair) ⟨bl,br⟩ ⟨zL,zH⟩ cy cz
    have creditV := ky v vl vr
    have creditW := kz w wl wr
    have position : (anchor a ∧ anchor v) ∨ (anchor a ∧ anchor w) ∨ (anchor v ∧ anchor w) := by
      rcases endpoint with atV | atW
      · exact Or.inl ⟨atA,by rcases atV with rfl | rfl <;> assumption⟩
      exact Or.inr (Or.inl ⟨atA,by rcases atW with rfl | rfl <;> assumption⟩)
    have pass := checked a v w (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega) (by omega) position
    rw [creditA,creditV,creditW] at pass
    omega
  have atB : anchor b := by rcases bEnd with rfl | rfl <;> assumption
  have creditB := ky b bl br
  obtain ⟨v,w,vl,vr,wl,wr,mass,gain,endpoint⟩ :=
    (restrictedPairFact% Erdos556External.DiscreteConvexThreeCut.push_pair) ⟨al,ar⟩ ⟨zL,zH⟩ cx cz
  have creditV := kx v vl vr
  have creditW := kz w wl wr
  have position : (anchor v ∧ anchor b) ∨ (anchor v ∧ anchor w) ∨ (anchor b ∧ anchor w) := by
    rcases endpoint with atV | atW
    · exact Or.inl ⟨by rcases atV with rfl | rfl <;> assumption,atB⟩
    exact Or.inr (Or.inr ⟨atB,by rcases atW with rfl | rfl <;> assumption⟩)
  have pass := checked v b w (by omega) (by omega) (by omega) (by omega)
    (by omega) (by omega) (by omega) position
  rw [creditV,creditB,creditW] at pass
  omega

private theorem actual_check {m offset s t a b c : Nat} (positive : 1≤offset) (room : 2*(offset-1)+1≤m) (checked : check m offset s t a b c=true)
    (ha : ordinaryLower offset s≤a ∧ a<s) (hb : ordinaryLower offset s≤b ∧ b<s)
    (hc : wideLower m offset s t≤c ∧ c<s) :
    cap m (offset-1) a+cap m (offset-1) b+cap m (offset-1) c≤cap m (offset-1) s+bestTwo (formula m t a) (formula m t b) (formula m t c) := by
  unfold check at checked
  rw [if_pos (show ordinaryLower offset s≤a ∧ a<s ∧ ordinaryLower offset s≤b ∧ b<s ∧
    wideLower m offset s t≤c ∧ c<s from ⟨ha.1,ha.2,hb.1,hb.2,hc.1,hc.2⟩)] at checked
  have bound := of_decide_eq_true checked
  simpa only [cap_matches positive room] using bound

theorem groups_at {m offset s t a b c : Nat} (positive : 1≤offset) (room : 2*(offset-1)+1≤m)
    (checked : verify_at m offset=true)
    (lower : 4*m+1≤s) (upper : s≤8*m+1) (few : t≤30)
    (aIn : ordinaryLower offset s≤a ∧ a<s) (bIn : ordinaryLower offset s≤b ∧ b<s)
    (cIn : ordinaryLower offset s≤c ∧ c<s) (orderA : a≤b) (orderB : b≤c)
    (sum : a+b+c=s+2*t) :
    (m-1≤degreeAfter s offset t ∧ c-t+5≤2*degreeAfter s offset t) ∨
      cap m (offset-1) a+cap m (offset-1) b+cap m (offset-1) c≤cap m (offset-1) s+formula m t a+formula m t b := by
  classical
  by_cases geometric : m-1≤degreeAfter s offset t ∧ c-t+5≤2*degreeAfter s offset t
  · exact Or.inl geometric
  right
  let lo := ordinaryLower offset s
  let hi := s-1
  let wide := wideLower m offset s t
  let anchor (x : Nat) : Prop := x∈wide::anchors m lo hi
  have cutFits : t≤c := by have bound:=cIn.2;omega
  have wideIn : wide≤c := by
    dsimp only [wide,wideLower]
    split
    · rename_i degree
      apply Nat.max_le.mpr
      exact ⟨cIn.1,by omega⟩
    exact cIn.1
  have rowIndex := List.mem_range.mpr (show s-(4*m+1)<4*m+1 by omega)
  unfold verify_at at checked
  have rowAt := List.all_eq_true.mp (List.all_eq_true.mp checked _ rowIndex) t
    (List.mem_range.mpr (by omega))
  rw [show 4*m+1+(s-(4*m+1))=s by omega] at rowAt
  have ordinaryAnchors : ∀ x,x∈anchors m lo hi → anchor x :=
    fun _ h=>List.mem_cons_of_mem _ h
  have wideAnchors : ∀ x,x∈anchors m wide hi → anchor x := by
    intro x h
    simp [anchor,anchors] at h ⊢
    tauto
  have chosen := endpoint_reduce (f := cap m (offset-1)) (κ := formula m t)
    (anchor := anchor) (lo := lo) (wide := wide) (hi := hi) (total := s+2*t) (bound := cap m (offset-1) s)
    (by
      intro x low high
      obtain ⟨l,r,ll,lx,xr,rh,al,ar,cv,co⟩ := pieces (t := t) room low high
      exact ⟨l,r,ll,lx,xr,rh,ordinaryAnchors _ al,ordinaryAnchors _ ar,cv,co⟩)
    (by
      intro x low high
      obtain ⟨l,r,ll,lx,xr,rh,al,ar,cv,co⟩ := pieces (t := t) room low high
      exact ⟨l,r,ll,lx,xr,rh,wideAnchors _ al,wideAnchors _ ar,cv,co⟩)
    (by
      intro x y z xl xh yl yh zl zh mass loc
      have hx : lo≤x ∧ x<s := ⟨xl,by dsimp only [hi] at xh;omega⟩
      have hy : lo≤y ∧ y<s := ⟨yl,by dsimp only [hi] at yh;omega⟩
      have hz : wide≤z ∧ z<s := ⟨zl,by dsimp only [hi] at zh;omega⟩
      have lookup (i j : Nat) (atI : anchor i) (atJ : anchor j) := by
        exact List.all_eq_true.mp (List.all_eq_true.mp rowAt i atI) j atJ
      rcases loc with ⟨atX,atY⟩ | ⟨atX,atZ⟩ | ⟨atY,atZ⟩
      · have raw := (Bool.and_eq_true_iff.mp (lookup x y atX atY)).1
        rw [show s+2*t-x-y=z by omega] at raw
        exact actual_check positive room raw hx hy hz
      · have raw := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (lookup x z atX atZ)).2).1
        rw [show s+2*t-x-z=y by omega] at raw
        exact actual_check positive room raw hx hy hz
      have raw := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (lookup y z atY atZ)).2).2
      rw [show s+2*t-y-z=x by omega] at raw
      exact actual_check positive room raw hx hy hz)
    ⟨aIn.1,by dsimp only [hi];omega⟩ ⟨bIn.1,by dsimp only [hi];omega⟩
    ⟨wideIn,by dsimp only [hi];omega⟩ sum
  rw [two_smallest (m := m) (t := t) orderA orderB] at chosen
  simpa only [Nat.add_assoc] using chosen

def verify (m : Nat) : Bool := verify_at m 13

theorem groups {m s t a b c : Nat} (large : 104≤m) (checked : verify m=true)
    (lower : 4*m+1≤s) (upper : s≤8*m+1) (few : t≤30)
    (aIn : ordinaryLower 13 s≤a ∧ a<s) (bIn : ordinaryLower 13 s≤b ∧ b<s)
    (cIn : ordinaryLower 13 s≤c ∧ c<s) (orderA : a≤b) (orderB : b≤c)
    (sum : a+b+c=s+2*t) :
    (m-1≤degreeAfter s 13 t ∧ c-t+5≤2*degreeAfter s 13 t) ∨
      cap m 12 a+cap m 12 b+cap m 12 c≤cap m 12 s+formula m t a+formula m t b :=
  groups_at (offset := 13) (by decide) (by omega) checked lower upper few aIn bIn cIn orderA orderB sum

#print axioms groups_at
#print axioms groups

end Erdos556External.Odd104TripleCertificate
