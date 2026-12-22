module
import all C13Order48ThresholdContact
import all C13Order48Profiles
import all C13LateTwoWindowLedger

/-! Christian Hissibini, private. Reflect the actual two-pentagon
threshold budgets at order 48 using only the selected parameters. -/
namespace Erdos556External.C13Order48PairNumbers

open C13Order48ThresholdRoutes (cost)
open C13Order48ThresholdContact (capTwo)
open C13Order44PureNumbers (sidesDebt)
set_option autoImplicit false
set_option maxRecDepth 32768
set_option maxHeartbeats 0

structure Parameters where
  h : Nat
  l : Nat
  u : Nat
  v : Nat

def choose (a k d : Nat) : Parameters :=
  if a=18 then
    if k=0 then ⟨6,5,10,9⟩ else if k=1 then ⟨6,5,11,10⟩ else ⟨7,6,11,10⟩
  else
    if k=0 then if d=30 then ⟨4,4,6,8⟩ else ⟨6,6,9,10⟩
    else if k=1 then ⟨5,5,10,10⟩ else if 104≤d then ⟨7,7,10,10⟩ else ⟨6,6,10,10⟩

abbrev sizes (a b : Nat) : Prop := (a=18 ∧ b=20) ∨ (a=19 ∧ b=19)
abbrev cuts (k : Nat) : Prop := k=0 ∨ k=1 ∨ k=10

abbrev valid (a b k : Nat) (Q : Parameters) : Prop :=
  2*Q.h+5≤b ∧ 2*Q.l+5≤a ∧ Q.h+2≤Q.u ∧ Q.u≤b-Q.h ∧ Q.l+2≤Q.v ∧ Q.v≤a-Q.l ∧
  (0<k→b<2*Q.u) ∧ (0<k→a<2*Q.v)

def base (a b d k : Nat) : Nat := a*b-d+10+k

def corrected (a b d k : Nat) : Nat :=
  base a b d k+2*(76-C13Order48ShoreSaving.saving a b d-C13Order48ShoreSaving.saving b a d)

def marked (a b d k p q : Nat) : Nat :=
  base a b d k+2*(76-C13Order45PureNumbers.saving a b p d-C13Order45PureNumbers.saving b a q d)

def window (a b d k : Nat) : Nat :=
  C13LateWindowSchedule.credit 2 (if 2≤k then 0 else 2) (C13Order48PathOrders.order a b (a*b-d))

def spent (a b : Nat) (Q : Parameters) (p q r s : Nat) : Nat :=
  let L := cost b Q.h Q.u p r
  let R := cost a Q.l Q.v q s
  max (max L R) (L+R-p*q)

/-- For fixed weak-set sizes and left retained threshold, the most
expensive admissible right threshold dominates the smaller ones. -/
def lastIndex (a b d : Nat) (Q : Parameters) (p q r : Nat) : Nat :=
  let left := cost b Q.h Q.u p r
  let base := q*(Q.l+1)
  let step := a-Q.v+1-(Q.l+1)
  if step=0 then q else min q ((min d (d+p*q-left)-base)/step)

private theorem shiftedMax (a s t c : Nat) (h : s≤t) :
    max (a-s) c≤max (a-t) c+(t-s) := by
  exact max_le (by have := Nat.le_max_left (a-t) c; omega)
    (by have := Nat.le_max_right (a-t) c; omega)

private theorem row_mono (a p s t k : Nat) (h : s≤t) :
    C13Order47TwoShoreBudget.rowCap a p s k≤C13Order47TwoShoreBudget.rowCap a p t k := by
  unfold C13Order47TwoShoreBudget.rowCap
  split
  · split
    · have bound := shiftedMax a s t 2 h
      omega
    · have bound := shiftedMax a s t 4 h
      omega
  split
  · exact min_le_min (le_refl _) (by omega)
  · exact le_refl _

private theorem cap_mono (a b h l u v p q r s t k : Nat) (ordered : s≤t) :
    capTwo a b h l u v p q r s k≤capTwo a b h l u v p q r t k := by
  have row := Nat.add_le_add_left (row_mono b q s t k ordered) (C13Order47TwoShoreBudget.rowCap a p r k)
  unfold capTwo
  split
  · apply min_le_min row
    have inner : max (a-r) (b-s)≤max (a-r) (b-t)+(t-s) := by
      apply max_le
      · exact (Nat.le_max_left _ _).trans (Nat.le_add_right _ _)
      have bound := Nat.le_max_right (a-r) (b-t)
      omega
    split
    · have add : max (max (a-r) (b-s)) 4≤max (max (a-r) (b-t)) 4+(t-s) := by
        exact max_le (inner.trans (Nat.add_le_add_right (Nat.le_max_left _ _) _))
          ((Nat.le_max_right _ _).trans (Nat.le_add_right _ _))
      omega
    have add : max (max (a-r) (b-s)) 2≤max (max (a-r) (b-t)) 2+(t-s) := by
      exact max_le (inner.trans (Nat.add_le_add_right (Nat.le_max_left _ _) _))
        ((Nat.le_max_right _ _).trans (Nat.le_add_right _ _))
    omega
  exact row

def highCheck (a b d k : Nat) : Bool :=
  let Q := choose a k d
  (List.range (min a (d/(Q.h+1))+1)).all (fun p=>
    (List.range (min b (d/(Q.l+1))+1)).all (fun q=>
      (List.range (min p (d/(b-Q.u+1))+1)).all (fun r=>
        let s := lastIndex a b d Q p q r
        decide (spent a b Q p q r s≤d →
          base a b d k+capTwo a b Q.h Q.l Q.u Q.v p q r s k<391))))

private def stage (a b d k : Nat) : Bool :=
  if d≤28 ∨ a*b-d<219 then true else
  if base a b d k+152<391+window a b d k ∨ corrected a b d k<391 then true else
  (List.range (a+1)).all (fun p=>(List.range (b+1)).all (fun q=>
    decide (sidesDebt a b p q≤d→marked a b d k p q<391))) || highCheck a b d k

private def score (x d : Nat) : Bool :=
    ([0,1,10] : List Nat).all (fun k=>
      decide (valid (18+x) (20-x) k (choose (18+x) k d)) &&
      stage (18+x) (20-x) d k)

private theorem check_0 : ∀ x : Fin 2,∀ j : Fin 8,score x.val (0+j.val)=true := by decide +kernel
private theorem check_1 : ∀ x : Fin 2,∀ j : Fin 8,score x.val (8+j.val)=true := by decide +kernel
private theorem check_2 : ∀ x : Fin 2,∀ j : Fin 8,score x.val (16+j.val)=true := by decide +kernel
private theorem check_3 : ∀ x : Fin 2,∀ j : Fin 8,score x.val (24+j.val)=true := by decide +kernel
private theorem check_4 : ∀ x : Fin 2,∀ j : Fin 8,score x.val (32+j.val)=true := by decide +kernel
private theorem check_5 : ∀ x : Fin 2,∀ j : Fin 8,score x.val (40+j.val)=true := by decide +kernel
private theorem check_6 : ∀ x : Fin 2,∀ j : Fin 8,score x.val (48+j.val)=true := by decide +kernel
private theorem check_7 : ∀ x : Fin 2,∀ j : Fin 8,score x.val (56+j.val)=true := by decide +kernel
private theorem check_8 : ∀ x : Fin 2,∀ j : Fin 8,score x.val (64+j.val)=true := by decide +kernel
private theorem check_9 : ∀ x : Fin 2,∀ j : Fin 8,score x.val (72+j.val)=true := by decide +kernel
private theorem check_10 : ∀ x : Fin 2,∀ j : Fin 8,score x.val (80+j.val)=true := by decide +kernel
private theorem check_11 : ∀ x : Fin 2,∀ j : Fin 8,score x.val (88+j.val)=true := by decide +kernel
private theorem check_12 : ∀ x : Fin 2,∀ j : Fin 8,score x.val (96+j.val)=true := by decide +kernel
private theorem check_13 : ∀ x : Fin 2,∀ j : Fin 8,score x.val (104+j.val)=true := by decide +kernel
private theorem check_14 : ∀ x : Fin 2,∀ j : Fin 8,score x.val (112+j.val)=true := by decide +kernel
private theorem check_15 : ∀ x : Fin 2,∀ j : Fin 8,score x.val (120+j.val)=true := by decide +kernel
private theorem check_16 : ∀ x : Fin 2,∀ j : Fin 8,score x.val (128+j.val)=true := by decide +kernel
private theorem check_17 : ∀ x : Fin 2,∀ j : Fin 8,score x.val (136+j.val)=true := by decide +kernel


private theorem checked : ∀ x : Fin 2,∀ d : Fin 143,score x.val d.val=true := by
  intro x d
  have fits : d.val/8<18 := by have := d.isLt; omega
  let j : Fin 8 := ⟨d.val%8,Nat.mod_lt _ (by decide)⟩
  have split : 8*(d.val/8)+j.val=d.val := Nat.div_add_mod _ _
  have chunks (b : Fin 18) : score x.val (8*b.val+j.val)=true := by
    fin_cases b <;> first
    | exact check_0 x j
    | exact check_1 x j
    | exact check_2 x j
    | exact check_3 x j
    | exact check_4 x j
    | exact check_5 x j
    | exact check_6 x j
    | exact check_7 x j
    | exact check_8 x j
    | exact check_9 x j
    | exact check_10 x j
    | exact check_11 x j
    | exact check_12 x j
    | exact check_13 x j
    | exact check_14 x j
    | exact check_15 x j
    | exact check_16 x j
    | exact check_17 x j
  exact split ▸ chunks ⟨d.val/8,fits⟩

theorem evaluate (a b d k : Nat) (shape : sizes a b) (cut : cuts k) (small : d≤142) :
    valid a b k (choose a k d) ∧
    (219≤a*b-d → 391+window a b d k≤base a b d k+152 → 391≤corrected a b d k →
      ∀ p q,p≤a→q≤b→sidesDebt a b p q≤d→391≤marked a b d k p q→
      d≤28 ∨ highCheck a b d k=true) := by
  have aMin : 18≤a := by rcases shape with h|h <;> omega
  have aMax : a≤19 := by rcases shape with h|h <;> omega
  have bEq : b=20-(a-18) := by rcases shape with h|h <;> omega
  have test := checked ⟨a-18,by omega⟩ ⟨d,by omega⟩
  have atK := List.all_eq_true.mp (show (score (a-18) d)=true from test) k (show k∈([0,1,10] : List Nat) from by simpa using cut)
  change (decide (valid (18+(a-18)) (20-(a-18)) k (choose (18+(a-18)) k d)) &&
      stage (18+(a-18)) (20-(a-18)) d k)=true at atK
  rw [show 18+(a-18)=a by omega,←bEq] at atK
  obtain ⟨v,row⟩ := Bool.and_eq_true_iff.mp atK
  refine ⟨of_decide_eq_true v,?_⟩
  intro edgeF windows prescribed p q hp hq paid saved
  by_cases low : d≤28
  · exact Or.inl low
  by_cases high : highCheck a b d k=true
  · exact Or.inr high
  unfold stage at row
  have h : ¬(d≤28 ∨ a*b-d<219) := by omega
  have exact : ¬(base a b d k+152<391+window a b d k ∨ corrected a b d k<391) := by omega
  rw [ite_eq_right h,ite_eq_right exact] at row
  have row := (Bool.or_eq_true_iff.mp row).resolve_right high
  have pRow := List.all_eq_true.mp row p (List.mem_range.mpr (by omega))
  have qRow := List.all_eq_true.mp pRow q (List.mem_range.mpr (by omega))
  exact False.elim ((Nat.not_lt_of_ge saved) ((of_decide_eq_true qRow : _ → _) paid))

private theorem floor (b h u p r d : Nat) (hu : h+2≤u) (fit : u≤b-h)
    (rFit : r≤p) (paid : cost b h u p r≤d) :
    p≤d/(h+1) ∧ r≤d/(b-u+1) := by
  have enough : h+1≤b-u+1 := by omega
  unfold cost at paid
  refine ⟨(Nat.le_div_iff_mul_le (by omega)).mpr (by omega),?_⟩
  apply (Nat.le_div_iff_mul_le (by omega)).mpr
  have equal : r*(b-u+1)=r*(b-u+1-(h+1))+r*(h+1) := by
    rw [Nat.mul_sub_left_distrib]
    have hh := Nat.mul_le_mul_left r enough
    omega
  have compared := Nat.mul_le_mul_right (h+1) rFit
  omega

private theorem last_index (a b d p q r s : Nat) (Q : Parameters)
    (small : s≤q) (paid : spent a b Q p q r s≤d) :
    s≤lastIndex a b d Q p q r ∧ spent a b Q p q r (lastIndex a b d Q p q r)≤d := by
  let L := cost b Q.h Q.u p r
  let B := q*(Q.l+1)
  let step := a-Q.v+1-(Q.l+1)
  let ceiling := min d (d+p*q-L)
  let z := if step=0 then q else min q ((ceiling-B)/step)
  have left : L≤d := (max_le_iff.mp (max_le_iff.mp paid).1).1
  have rawRight : B+s*step=cost a Q.l Q.v q s := rfl
  have right : B+s*step≤d := rawRight.symm ▸ (max_le_iff.mp (max_le_iff.mp paid).1).2
  have joint := (max_le_iff.mp paid).2
  change L+cost a Q.l Q.v q s-p*q≤d at joint
  rw [←rawRight] at joint
  have rightJoint : B+s*step≤d+p*q-L := by omega
  have admissible : B+s*step≤ceiling := le_min right rightJoint
  have floorB : B≤ceiling := (Nat.le_add_right _ _).trans admissible
  have loss : z*step≤ceiling-B := by
    by_cases positive : 0<step
    · have nz : step≠0 := Nat.ne_of_gt positive
      have fit : z≤(ceiling-B)/step := by simpa only [z,ite_eq_right nz] using (min_le_right q ((ceiling-B)/step))
      exact (Nat.le_div_iff_mul_le positive).mp fit
    have zero : step=0 := by omega
    simp [zero]
  have paidZ : B+z*step≤ceiling := by omega
  have aRoom : B+z*step≤d := paidZ.trans (min_le_left _ _)
  have bRoom : B+z*step≤d+p*q-L := paidZ.trans (min_le_right _ _)
  change s≤z ∧ max (max L (B+z*step)) (L+(B+z*step)-p*q)≤d
  refine ⟨?_,max_le (max_le left aRoom) (by omega)⟩
  by_cases positive : 0<step
  · dsimp only [z]
    rw [if_neg (Nat.ne_of_gt positive)]
    exact le_min small ((Nat.le_div_iff_mul_le positive).mpr (by omega))
  have zero : step=0 := by omega
  simpa only [z,ite_eq_left zero] using small

theorem high (a b d k p q r s : Nat) (parameters : valid a b k (choose a k d))
    (checked : highCheck a b d k=true) (pFit : p≤a) (qFit : q≤b) (rFit : r≤p) (sFit : s≤q)
    (paid : spent a b (choose a k d) p q r s≤d) :
    let Q := choose a k d
    base a b d k+capTwo a b Q.h Q.l Q.u Q.v p q r s k<391 := by
  let Q := choose a k d
  have rowPaid := max_le_iff.mp (max_le_iff.mp paid).1
  have ⟨hp,hr⟩ := floor b Q.h Q.u p r d parameters.2.2.1 parameters.2.2.2.1 rFit rowPaid.1
  have ⟨hq,_⟩ := floor a Q.l Q.v q s d parameters.2.2.2.2.1 parameters.2.2.2.2.2.1 sFit rowPaid.2
  unfold highCheck at checked
  have P := List.all_eq_true.mp checked p (List.mem_range.mpr (by change p<min a (d/(Q.h+1))+1;omega))
  have Q' := List.all_eq_true.mp P q (List.mem_range.mpr (by change q<min b (d/(Q.l+1))+1;omega))
  have R := List.all_eq_true.mp Q' r (List.mem_range.mpr (by change r<min p (d/(b-Q.u+1))+1;omega))
  have ⟨up,stillPaid⟩ := last_index a b d p q r s Q sFit paid
  have result := (of_decide_eq_true R : _ → _) stillPaid
  exact (Nat.add_le_add_left (cap_mono a b Q.h Q.l Q.u Q.v p q r s _ k up) _).trans_lt result

#print axioms evaluate
#print axioms high
end Erdos556External.C13Order48PairNumbers

