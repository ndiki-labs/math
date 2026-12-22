module
import all C13Order47OppositeCharge

/-! Christian Hissibini, private. Check bipartite sizes, losses and the
coupled contact ledger for at least three removed pentagons. -/
namespace Erdos556External.C13Order47PureNumbers

open C13HeavyPentagonBudget (heavyPack)
open C13Order44PureNumbers (sidesDebt)
open C13Order45PureNumbers (saving)
open C13Order47OppositeCharge (debt ready)
open C13OppositeTerminalBudget (rate)
set_option autoImplicit false
set_option maxRecDepth 32768
set_option maxHeartbeats 0

def leastPairs (t : Nat) : Nat := [0,0,0,6,5,4,2].getD t 0
def extra (t : Nat) : Nat := [0,0,0,14,48,100,186].getD t 0

private abbrev score (t h a b i : Nat) : Prop :=
  let d := t*(t-1)
  let s := 2*(a*b)-(i*i+i)
  let j := min (d-h-s) ((t-h)*(t-h-1))
  6*d+4*h+j≤extra t+5*s+2*(leastPairs t*(2*t-a-b))

private theorem score_checked : ∀ t h a b i : Fin 7,
    3≤t.val → h.val≤t.val → a.val≤t.val → b.val≤t.val →
    i.val≤a.val → i.val≤b.val → a.val+b.val≤t.val+i.val →
    h.val+(2*(a.val*b.val)-(i.val*i.val+i.val))≤t.val*(t.val-1) →
    score t.val h.val a.val b.val i.val := by decide +kernel

theorem support_cap (t h j s a b i q : Nat) (lower : 3≤t) (upper : t≤6)
    (left : h≤t) (mid : j≤(t-h)*(t-h-1)) (slots : h+j+s≤t*(t-1))
    (aFit : a≤t) (bFit : b≤t) (ia : i≤a) (ib : i≤b) (united : a+b≤t+i)
    (width : 2*(a*b)≤s+i*i+i) (enough : leastPairs t≤q) :
    6*(t*(t-1))+4*h+j≤extra t+5*s+2*(q*(2*t-a-b)) := by
  let S := 2*(a*b)-(i*i+i)
  have hS : S≤s := by dsimp [S];omega
  have test := score_checked ⟨t,by omega⟩ ⟨h,by omega⟩ ⟨a,by omega⟩ ⟨b,by omega⟩
    ⟨i,by omega⟩ lower left aFit bFit ia ib united (by change h+S≤t*(t-1);omega)
  unfold score at test
  change 6*(t*(t-1))+4*h+min (t*(t-1)-h-S) ((t-h)*(t-h-1)) ≤
    extra t+5*S+2*(leastPairs t*(2*t-a-b)) at test
  have jFit : j≤min (t*(t-1)-h-S) ((t-h)*(t-h-1)) := le_min (by omega) mid
  have monotone := Nat.mul_le_mul_right (2*t-a-b) enough
  omega

def base (t a b d : Nat) : Nat := a*b-d+heavyPack t+2*(a+b)*t
def marked (t a b p q d : Nat) : Nat :=
  a*b-d+heavyPack t+t*(2*(a+b)-saving a b p d-saving b a q d)
def pairs (a b d : Nat) : Nat :=
  C13TerminalEndpointPairs.number (2*((a*b-d-1)/(a+b))+2)

abbrev remaining (t a b d : Nat) : Prop :=
  t=3 ∧ ((a=14 ∧ b=18 ∧ d≤2) ∨ (a=15 ∧ b=17 ∧ d≤50) ∨
    (a=16 ∧ b=16 ∧ d≤9) ∨ (a=15 ∧ b=17 ∧ d=56))

private def line (t a b p q d : Nat) : Bool :=
  decide ((389≤marked t a b p q d ∧ (4*(a+b)<a*b-d → 389≤base t a b d-2*t)) →
    (leastPairs t≤pairs a b d ∧ 0<a*b-d ∧ 2*((a*b-d-1)/(a+b))+2≤49) ∧
    (778≤2*(a*b-d)+10*t+4*((a+b)*t)+extra t → remaining t a b d))

private def table (t a : Nat) : Bool :=
  let b := 47-5*t-a
  if a+b=47-5*t ∧ a≤b ∧ b≤20 then
    (List.range (a+1)).all (fun p=>(List.range (b+1)).all (fun q=>
      let lo := sidesDebt a b p q
      let hi := min (a*b) (a*b+heavyPack t+2*(a+b)*t-389)
      (List.range (hi+1-lo)).all (fun k=>line t a b p q (k+lo))))
  else true

private theorem checked : ∀ t : Fin 7,3≤t.val →
    (List.range 21).all (table t.val)=true := by decide +kernel

theorem profile (t a b p q d : Nat) (lo : 3≤t) (hi : t≤6) (size : a+b=47-5*t)
    (order : a≤b) (small : b≤20) (left : p≤a) (right : q≤b)
    (budget : sidesDebt a b p q≤d) (nonneg : d≤a*b) (coarse : 389+d≤a*b+heavyPack t+2*(a+b)*t)
    (mark : 389≤marked t a b p q d) (windows : 4*(a+b)<a*b-d → 389≤base t a b d-2*t) :
    (leastPairs t≤pairs a b d ∧ 0<a*b-d ∧ 2*((a*b-d-1)/(a+b))+2≤49) ∧
    (778≤2*(a*b-d)+10*t+4*((a+b)*t)+extra t → remaining t a b d) := by
  have atA := List.all_eq_true.mp (checked ⟨t,by omega⟩ lo) a (List.mem_range.mpr (by omega))
  unfold table at atA
  rw [show 47-5*t-a=b by omega,ite_eq_left ⟨size,order,small⟩] at atA
  have atP := List.all_eq_true.mp atA p (List.mem_range.mpr (by omega))
  have atQ := List.all_eq_true.mp atP q (List.mem_range.mpr (by omega))
  have upper : d≤min (a*b) (a*b+heavyPack t+2*(a+b)*t-389) := le_min nonneg (by omega)
  have entry := List.all_eq_true.mp atQ (d-sidesDebt a b p q) (List.mem_range.mpr (by
    change d-sidesDebt a b p q<min (a*b) (a*b+heavyPack t+2*(a+b)*t-389)+1-sidesDebt a b p q
    omega))
  rw [Nat.sub_add_cancel budget] at entry
  exact (of_decide_eq_true entry : _ → _) ⟨mark,windows⟩

def limit (d : Nat) : Nat := if d=56 then 4 else 5

private def closeRow (a b d p q : Nat) : Bool :=
  decide (debt 5 (limit d) p q≤d →
    ready a b 5 (limit d) (a-p) (b-q) ∧ a*b-d+heavyPack 3+3*rate 32 (a-p) (b-q)<389)

private def closeCases : List (Nat × Nat × Nat) :=
  ((List.range 3).map (fun d=>(14,18,d)))++
  ((List.range 51).map (fun d=>(15,17,d)))++
  ((List.range 10).map (fun d=>(16,16,d)))++[(15,17,56)]

private theorem opposite_checked : closeCases.all (fun (a,b,d)=>
    (List.range (a+1)).all (fun p=>(List.range (b+1)).all (fun q=>closeRow a b d p q)))=true := by
  decide +kernel

theorem opposite (t a b d p q : Nat) (shape : remaining t a b d) (left : p≤a) (right : q≤b)
    (paid : debt 5 (limit d) p q≤d) :
    ready a b 5 (limit d) (a-p) (b-q) ∧ a*b-d+heavyPack 3+3*rate 32 (a-p) (b-q)<389 := by
  have here : (a,b,d)∈closeCases := by
    rcases shape.2 with ⟨rfl,rfl,h⟩|⟨rfl,rfl,h⟩|⟨rfl,rfl,h⟩|⟨rfl,rfl,rfl⟩
    · simp [closeCases,show d<3 by omega]
    · simp [closeCases,show d<51 by omega]
    · simp [closeCases,show d<10 by omega]
    simp [closeCases]
  have atD := List.all_eq_true.mp opposite_checked (a,b,d) here
  have atP := List.all_eq_true.mp atD p (List.mem_range.mpr (by omega))
  have atQ := List.all_eq_true.mp atP q (List.mem_range.mpr (by omega))
  exact (of_decide_eq_true atQ : _ → _) paid

#print axioms support_cap
#print axioms profile
#print axioms opposite
end Erdos556External.C13Order47PureNumbers

